#import <AudioToolbox/AudioToolbox.h>
#import <Cocoa/Cocoa.h>
#import <Metal/Metal.h>
#import <QuartzCore/CAMetalLayer.h>

#include <math.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * Xylem Reusable macOS Platform Backend (Cocoa + Metal + CoreAudio)
 * Built once inside `libs/platform/` with zero third-party C libraries.
 * ============================================================================ */

typedef float xy_vec2 __attribute__((ext_vector_type(2)));
typedef float xy_vec4 __attribute__((ext_vector_type(4)));

typedef struct {
    xy_vec4 pos;
    xy_vec4 color;
    xy_vec2 uv;
    uint32_t tex_id;
    uint32_t pad;
} XyPlatVertex;

_Static_assert(sizeof(XyPlatVertex) == 48, "XyPlatVertex must be 48 bytes");
_Static_assert(offsetof(XyPlatVertex, pos) == 0, "pos offset must be 0");
_Static_assert(offsetof(XyPlatVertex, color) == 16, "color offset must be 16");
_Static_assert(offsetof(XyPlatVertex, uv) == 32, "uv offset must be 32");
_Static_assert(offsetof(XyPlatVertex, tex_id) == 40, "tex_id offset must be 40");

typedef struct {
    int32_t kind;
    int32_t code;
    float x;
    float y;
} XyPlatRawEvent;

_Static_assert(sizeof(XyPlatRawEvent) == 16, "XyPlatRawEvent must be 16 bytes");

typedef struct {
    const uint8_t *ptr;
    int64_t len;
} XyStrSlice;

typedef struct {
    const XyPlatVertex *ptr;
    int64_t len;
} XyVertexView;

typedef struct {
    const xy_vec4 *ptr;
    int64_t len;
} XyVec4View;

typedef struct {
    const uint8_t *ptr;
    int64_t len;
} XyByteView;

typedef struct {
    uint8_t *ptr;
    int64_t len;
} XyMutByteView;

typedef struct {
    const uint32_t *ptr;
    int64_t len;
} XyU32View;

typedef struct {
    const float *ptr;
    int64_t len;
} XyF32View;

typedef struct {
    XyPlatRawEvent *ptr;
    int64_t len;
} XyMutEventView;

typedef struct {
    xy_vec4 c0;
    xy_vec4 c1;
    xy_vec4 c2;
    xy_vec4 c3;
} XyMvpUniform;

_Static_assert(sizeof(XyMvpUniform) == 64, "XyMvpUniform must be 64 bytes");

enum {
    XY_EVT_NONE = 0,
    XY_EVT_CLOSE = 1,
    XY_EVT_RESIZE = 2,
    XY_EVT_KEY_DOWN = 3,
    XY_EVT_KEY_UP = 4,
    XY_EVT_MOUSE_MOVE = 5,
    XY_EVT_MOUSE_DOWN = 6,
    XY_EVT_MOUSE_UP = 7
};

#define XY_MAX_WINDOWS 16
#define XY_MAX_EVENTS 256
#define XY_MAX_TEXTURES 256
#define XY_MAX_AUDIO 16
#define XY_AUDIO_RING_CAP 131072
#define XY_AUDIO_NUM_BUFS 3
#define XY_AUDIO_BUF_FRAMES 1024

static NSString *const kXyMetalShaderSource =
    @"#include <metal_stdlib>\n"
     "using namespace metal;\n"
     "struct VertexIn {\n"
     "  float4 pos;\n"
     "  float4 color;\n"
     "  float2 uv;\n"
     "  uint tex_id;\n"
     "  uint pad;\n"
     "};\n"
     "struct Uniforms {\n"
     "  float4x4 mvp;\n"
     "};\n"
     "struct VertexOut {\n"
     "  float4 position [[position]];\n"
     "  float4 color;\n"
     "  float2 uv;\n"
     "};\n"
     "vertex VertexOut xy_vs(const device VertexIn *verts [[buffer(0)]],\n"
     "                       constant Uniforms &u [[buffer(1)]],\n"
     "                       uint vid [[vertex_id]]) {\n"
     "  VertexOut out;\n"
     "  out.position = u.mvp * verts[vid].pos;\n"
     "  out.color = verts[vid].color;\n"
     "  out.uv = verts[vid].uv;\n"
     "  return out;\n"
     "}\n"
     "fragment float4 xy_fs(VertexOut in [[stage_in]],\n"
     "                      texture2d<float> tex [[texture(0)]],\n"
     "                      sampler samp [[sampler(0)]]) {\n"
     "  return tex.sample(samp, in.uv) * in.color;\n"
     "}\n";

static id<MTLRenderPipelineState> xy_build_pipeline(id<MTLDevice> dev, MTLPixelFormat fmt) {
    NSError *err = nil;
    id<MTLLibrary> lib = [dev newLibraryWithSource:kXyMetalShaderSource options:nil error:&err];
    if (!lib) {
        return nil;
    }
    id<MTLFunction> vs = [lib newFunctionWithName:@"xy_vs"];
    id<MTLFunction> fs = [lib newFunctionWithName:@"xy_fs"];
    if (!vs || !fs) {
        return nil;
    }
    MTLRenderPipelineDescriptor *desc = [[MTLRenderPipelineDescriptor alloc] init];
    desc.vertexFunction = vs;
    desc.fragmentFunction = fs;
    desc.colorAttachments[0].pixelFormat = fmt;
    desc.colorAttachments[0].blendingEnabled = YES;
    desc.colorAttachments[0].rgbBlendOperation = MTLBlendOperationAdd;
    desc.colorAttachments[0].alphaBlendOperation = MTLBlendOperationAdd;
    desc.colorAttachments[0].sourceRGBBlendFactor = MTLBlendFactorSourceAlpha;
    desc.colorAttachments[0].sourceAlphaBlendFactor = MTLBlendFactorSourceAlpha;
    desc.colorAttachments[0].destinationRGBBlendFactor = MTLBlendFactorOneMinusSourceAlpha;
    desc.colorAttachments[0].destinationAlphaBlendFactor = MTLBlendFactorOneMinusSourceAlpha;
    return [dev newRenderPipelineStateWithDescriptor:desc error:&err];
}

static id<MTLSamplerState> xy_build_sampler(id<MTLDevice> dev) {
    MTLSamplerDescriptor *sd = [[MTLSamplerDescriptor alloc] init];
    sd.minFilter = MTLSamplerMinMagFilterNearest;
    sd.magFilter = MTLSamplerMinMagFilterNearest;
    sd.sAddressMode = MTLSamplerAddressModeClampToEdge;
    sd.tAddressMode = MTLSamplerAddressModeClampToEdge;
    return [dev newSamplerStateWithDescriptor:sd];
}

static id<MTLTexture> xy_build_white_texture(id<MTLDevice> dev) {
    MTLTextureDescriptor *td =
        [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA8Unorm
                                                           width:1
                                                          height:1
                                                       mipmapped:NO];
    td.usage = MTLTextureUsageShaderRead;
    id<MTLTexture> tex = [dev newTextureWithDescriptor:td];
    uint8_t white[4] = {255, 255, 255, 255};
    [tex replaceRegion:MTLRegionMake2D(0, 0, 1, 1) mipmapLevel:0 withBytes:white bytesPerRow:4];
    return tex;
}

static XyMvpUniform xy_mvp_from_view(XyVec4View mvp) {
    XyMvpUniform u;
    if (mvp.ptr && mvp.len >= 4) {
        u.c0 = mvp.ptr[0];
        u.c1 = mvp.ptr[1];
        u.c2 = mvp.ptr[2];
        u.c3 = mvp.ptr[3];
    } else {
        u.c0 = (xy_vec4){1.0f, 0.0f, 0.0f, 0.0f};
        u.c1 = (xy_vec4){0.0f, 1.0f, 0.0f, 0.0f};
        u.c2 = (xy_vec4){0.0f, 0.0f, 1.0f, 0.0f};
        u.c3 = (xy_vec4){0.0f, 0.0f, 0.0f, 1.0f};
    }
    return u;
}

/* ============================================================================
 * Interactive Cocoa + Metal Window State
 * ============================================================================ */

@class XyPlatView;
@class XyPlatWinDelegate;

typedef struct {
    bool in_use;
    bool should_close;
    int32_t width;
    int32_t height;
    NSWindow *window;
    XyPlatView *view;
    XyPlatWinDelegate *delegate;
    CAMetalLayer *metal_layer;
    id<MTLDevice> device;
    id<MTLCommandQueue> queue;
    id<MTLRenderPipelineState> pipeline;
    id<MTLSamplerState> sampler;
    id<MTLTexture> white_tex;
    id<MTLTexture> pixel_tex;
    int32_t pixel_tex_w;
    int32_t pixel_tex_h;
    id<MTLTexture> textures[XY_MAX_TEXTURES];
    id<CAMetalDrawable> cur_drawable;
    id<MTLCommandBuffer> cur_cmd_buf;
    id<MTLRenderCommandEncoder> cur_encoder;
    XyPlatRawEvent events[XY_MAX_EVENTS];
    int32_t ev_head;
    int32_t ev_tail;
} XyWindowSlot;

static XyWindowSlot g_windows[XY_MAX_WINDOWS];
static bool g_nsapp_init = false;

static void xy_win_push_event(XyWindowSlot *slot, int32_t kind, int32_t code, float x, float y) {
    if (!slot || !slot->in_use) {
        return;
    }
    int32_t next_tail = (slot->ev_tail + 1) % XY_MAX_EVENTS;
    if (next_tail == slot->ev_head) {
        slot->ev_head = (slot->ev_head + 1) % XY_MAX_EVENTS;
    }
    slot->events[slot->ev_tail].kind = kind;
    slot->events[slot->ev_tail].code = code;
    slot->events[slot->ev_tail].x = x;
    slot->events[slot->ev_tail].y = y;
    slot->ev_tail = next_tail;
}

@interface XyPlatView : NSView
@property (nonatomic, assign) int32_t slotIndex;
@end

@implementation XyPlatView

- (BOOL)acceptsFirstResponder {
    return YES;
}

- (void)pushMouseEvent:(NSEvent *)event kind:(int32_t)kind code:(int32_t)code {
    if (self.slotIndex < 0 || self.slotIndex >= XY_MAX_WINDOWS) return;
    NSPoint pt = [self convertPoint:event.locationInWindow fromView:nil];
    float x = (float)pt.x;
    float y = (float)(self.bounds.size.height - pt.y);
    xy_win_push_event(&g_windows[self.slotIndex], kind, code, x, y);
}

- (void)keyDown:(NSEvent *)event {
    if (self.slotIndex < 0 || self.slotIndex >= XY_MAX_WINDOWS) return;
    xy_win_push_event(&g_windows[self.slotIndex], XY_EVT_KEY_DOWN, (int32_t)event.keyCode, 0.0f, 0.0f);
}

- (void)keyUp:(NSEvent *)event {
    if (self.slotIndex < 0 || self.slotIndex >= XY_MAX_WINDOWS) return;
    xy_win_push_event(&g_windows[self.slotIndex], XY_EVT_KEY_UP, (int32_t)event.keyCode, 0.0f, 0.0f);
}

- (void)mouseMoved:(NSEvent *)event {
    [self pushMouseEvent:event kind:XY_EVT_MOUSE_MOVE code:0];
}

- (void)mouseDragged:(NSEvent *)event {
    [self pushMouseEvent:event kind:XY_EVT_MOUSE_MOVE code:0];
}

- (void)mouseDown:(NSEvent *)event {
    [self pushMouseEvent:event kind:XY_EVT_MOUSE_DOWN code:0];
}

- (void)mouseUp:(NSEvent *)event {
    [self pushMouseEvent:event kind:XY_EVT_MOUSE_UP code:0];
}

- (void)rightMouseDown:(NSEvent *)event {
    [self pushMouseEvent:event kind:XY_EVT_MOUSE_DOWN code:1];
}

- (void)rightMouseUp:(NSEvent *)event {
    [self pushMouseEvent:event kind:XY_EVT_MOUSE_UP code:1];
}

@end

@interface XyPlatWinDelegate : NSObject<NSWindowDelegate>
@property (nonatomic, assign) int32_t slotIndex;
@end

@implementation XyPlatWinDelegate

- (BOOL)windowShouldClose:(NSWindow *)sender {
    (void)sender;
    if (self.slotIndex >= 0 && self.slotIndex < XY_MAX_WINDOWS) {
        XyWindowSlot *slot = &g_windows[self.slotIndex];
        slot->should_close = true;
        xy_win_push_event(slot, XY_EVT_CLOSE, 0, 0.0f, 0.0f);
    }
    return NO;
}

- (void)windowDidResize:(NSNotification *)notification {
    (void)notification;
    if (self.slotIndex >= 0 && self.slotIndex < XY_MAX_WINDOWS) {
        XyWindowSlot *slot = &g_windows[self.slotIndex];
        if (slot->in_use && slot->view && slot->metal_layer) {
            NSRect b = slot->view.bounds;
            slot->width = (int32_t)b.size.width;
            slot->height = (int32_t)b.size.height;
            CGFloat scale = slot->window.backingScaleFactor > 0.0 ? slot->window.backingScaleFactor : 1.0;
            slot->metal_layer.drawableSize = CGSizeMake(b.size.width * scale, b.size.height * scale);
            xy_win_push_event(slot, XY_EVT_RESIZE, 0, (float)slot->width, (float)slot->height);
        }
    }
}

@end

static XyWindowSlot *xy_get_window(int64_t handle) {
    int64_t idx = handle - 1;
    if (idx < 0 || idx >= XY_MAX_WINDOWS) return NULL;
    if (!g_windows[idx].in_use) return NULL;
    return &g_windows[idx];
}

int64_t xy_plat_window_open(XyStrSlice title, int64_t width, int64_t height) {
    @autoreleasepool {
        if (width <= 0 || height <= 0 || width > 8192 || height > 8192) {
            return -1;
        }
        int32_t free_idx = -1;
        for (int32_t i = 0; i < XY_MAX_WINDOWS; i++) {
            if (!g_windows[i].in_use) {
                free_idx = i;
                break;
            }
        }
        if (free_idx < 0) {
            return -2;
        }
        if (!g_nsapp_init) {
            [NSApplication sharedApplication];
            [NSApp setActivationPolicy:NSApplicationActivationPolicyRegular];
            [NSApp finishLaunching];
            g_nsapp_init = true;
        }
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) {
            return -3;
        }
        id<MTLCommandQueue> queue = [dev newCommandQueue];
        id<MTLRenderPipelineState> pipe = xy_build_pipeline(dev, MTLPixelFormatBGRA8Unorm);
        id<MTLSamplerState> samp = xy_build_sampler(dev);
        id<MTLTexture> white = xy_build_white_texture(dev);
        if (!queue || !pipe || !samp || !white) {
            return -4;
        }

        NSString *nsTitle = @"Xylem";
        if (title.ptr && title.len > 0) {
            NSString *decoded = [[NSString alloc] initWithBytes:title.ptr
                                                         length:(NSUInteger)title.len
                                                       encoding:NSUTF8StringEncoding];
            if (decoded) {
                nsTitle = decoded;
            }
        }

        NSRect frame = NSMakeRect(120.0, 120.0, (CGFloat)width, (CGFloat)height);
        NSWindowStyleMask style = NSWindowStyleMaskTitled | NSWindowStyleMaskClosable |
                                  NSWindowStyleMaskMiniaturizable | NSWindowStyleMaskResizable;
        NSWindow *win = [[NSWindow alloc] initWithContentRect:frame
                                                    styleMask:style
                                                      backing:NSBackingStoreBuffered
                                                        defer:NO];
        if (!win) {
            return -5;
        }
        [win setTitle:nsTitle];
        [win setAcceptsMouseMovedEvents:YES];

        XyPlatView *view = [[XyPlatView alloc] initWithFrame:NSMakeRect(0, 0, (CGFloat)width, (CGFloat)height)];
        view.slotIndex = free_idx;
        view.wantsLayer = YES;

        CAMetalLayer *layer = [CAMetalLayer layer];
        layer.device = dev;
        layer.pixelFormat = MTLPixelFormatBGRA8Unorm;
        layer.framebufferOnly = YES;
        CGFloat scale = win.backingScaleFactor > 0.0 ? win.backingScaleFactor : 1.0;
        layer.contentsScale = scale;
        layer.drawableSize = CGSizeMake((CGFloat)width * scale, (CGFloat)height * scale);
        view.layer = layer;

        XyPlatWinDelegate *del = [[XyPlatWinDelegate alloc] init];
        del.slotIndex = free_idx;
        win.delegate = del;
        win.contentView = view;
        [win makeFirstResponder:view];
        [win makeKeyAndOrderFront:nil];
        [NSApp activateIgnoringOtherApps:YES];

        XyWindowSlot *slot = &g_windows[free_idx];
        slot->in_use = true;
        slot->should_close = false;
        slot->width = (int32_t)width;
        slot->height = (int32_t)height;
        slot->window = win;
        slot->view = view;
        slot->delegate = del;
        slot->metal_layer = layer;
        slot->device = dev;
        slot->queue = queue;
        slot->pipeline = pipe;
        slot->sampler = samp;
        slot->white_tex = white;
        slot->pixel_tex = nil;
        slot->pixel_tex_w = 0;
        slot->pixel_tex_h = 0;
        slot->cur_drawable = nil;
        slot->cur_cmd_buf = nil;
        slot->cur_encoder = nil;
        slot->ev_head = 0;
        slot->ev_tail = 0;
        for (int32_t t = 0; t < XY_MAX_TEXTURES; t++) {
            slot->textures[t] = nil;
        }
        return (int64_t)(free_idx + 1);
    }
}

void xy_plat_window_close(int64_t handle) {
    @autoreleasepool {
        XyWindowSlot *slot = xy_get_window(handle);
        if (!slot) return;
        if (slot->cur_encoder) {
            [slot->cur_encoder endEncoding];
            slot->cur_encoder = nil;
        }
        slot->cur_cmd_buf = nil;
        slot->cur_drawable = nil;
        for (int32_t t = 0; t < XY_MAX_TEXTURES; t++) {
            slot->textures[t] = nil;
        }
        slot->pixel_tex = nil;
        slot->white_tex = nil;
        slot->sampler = nil;
        slot->pipeline = nil;
        slot->queue = nil;
        slot->device = nil;
        slot->metal_layer = nil;
        if (slot->window) {
            slot->window.delegate = nil;
            [slot->window orderOut:nil];
            [slot->window close];
            slot->window = nil;
        }
        slot->view = nil;
        slot->delegate = nil;
        slot->in_use = false;
    }
}

int64_t xy_plat_window_poll_events(int64_t handle, XyMutEventView out_events) {
    @autoreleasepool {
        XyWindowSlot *slot = xy_get_window(handle);
        if (!slot) return 0;
        NSEvent *ev = nil;
        while ((ev = [NSApp nextEventMatchingMask:NSEventMaskAny
                                        untilDate:[NSDate distantPast]
                                           inMode:NSDefaultRunLoopMode
                                          dequeue:YES]) != nil) {
            [NSApp sendEvent:ev];
        }
        [NSApp updateWindows];
        int64_t count = 0;
        while (slot->ev_head != slot->ev_tail && count < out_events.len) {
            out_events.ptr[count] = slot->events[slot->ev_head];
            slot->ev_head = (slot->ev_head + 1) % XY_MAX_EVENTS;
            count++;
        }
        return count;
    }
}

bool xy_plat_window_should_close(int64_t handle) {
    XyWindowSlot *slot = xy_get_window(handle);
    if (!slot) return true;
    return slot->should_close;
}

int64_t xy_plat_window_width(int64_t handle) {
    XyWindowSlot *slot = xy_get_window(handle);
    return slot ? (int64_t)slot->width : 0;
}

int64_t xy_plat_window_height(int64_t handle) {
    XyWindowSlot *slot = xy_get_window(handle);
    return slot ? (int64_t)slot->height : 0;
}

/* ============================================================================
 * Interactive Metal Frame & Texture API
 * ============================================================================ */

int64_t xy_plat_gfx_begin_frame(int64_t handle, float r, float g, float b, float a) {
    @autoreleasepool {
        XyWindowSlot *slot = xy_get_window(handle);
        if (!slot || !slot->metal_layer || !slot->queue) return -1;
        id<CAMetalDrawable> drawable = [slot->metal_layer nextDrawable];
        if (!drawable) return -2;
        id<MTLCommandBuffer> cmdBuf = [slot->queue commandBuffer];
        if (!cmdBuf) return -3;
        MTLRenderPassDescriptor *pass = [MTLRenderPassDescriptor renderPassDescriptor];
        pass.colorAttachments[0].texture = drawable.texture;
        pass.colorAttachments[0].loadAction = MTLLoadActionClear;
        pass.colorAttachments[0].storeAction = MTLStoreActionStore;
        pass.colorAttachments[0].clearColor = MTLClearColorMake(r, g, b, a);
        id<MTLRenderCommandEncoder> enc = [cmdBuf renderCommandEncoderWithDescriptor:pass];
        if (!enc) return -4;
        [enc setRenderPipelineState:slot->pipeline];
        [enc setFragmentSamplerState:slot->sampler atIndex:0];
        slot->cur_drawable = drawable;
        slot->cur_cmd_buf = cmdBuf;
        slot->cur_encoder = enc;
        return 0;
    }
}

int64_t xy_plat_gfx_draw_vertices(int64_t handle, XyVertexView verts, XyVec4View mvp, int64_t tex_id) {
    @autoreleasepool {
        XyWindowSlot *slot = xy_get_window(handle);
        if (!slot || !slot->cur_encoder) return -1;
        if (!verts.ptr || verts.len <= 0) return 0;
        id<MTLTexture> tex = slot->white_tex;
        if (tex_id > 0 && tex_id <= XY_MAX_TEXTURES && slot->textures[tex_id - 1] != nil) {
            tex = slot->textures[tex_id - 1];
        }
        XyMvpUniform u = xy_mvp_from_view(mvp);
        NSUInteger vbytes = (NSUInteger)verts.len * sizeof(XyPlatVertex);
        id<MTLBuffer> vbuf = [slot->device newBufferWithBytes:verts.ptr
                                                       length:vbytes
                                                      options:MTLResourceStorageModeShared];
        if (!vbuf) return -2;
        [slot->cur_encoder setVertexBuffer:vbuf offset:0 atIndex:0];
        [slot->cur_encoder setVertexBytes:&u length:sizeof(XyMvpUniform) atIndex:1];
        [slot->cur_encoder setFragmentTexture:tex atIndex:0];
        [slot->cur_encoder drawPrimitives:MTLPrimitiveTypeTriangle
                              vertexStart:0
                              vertexCount:(NSUInteger)verts.len];
        return verts.len;
    }
}

int64_t xy_plat_gfx_end_frame(int64_t handle) {
    @autoreleasepool {
        XyWindowSlot *slot = xy_get_window(handle);
        if (!slot || !slot->cur_encoder || !slot->cur_cmd_buf || !slot->cur_drawable) return -1;
        [slot->cur_encoder endEncoding];
        [slot->cur_cmd_buf presentDrawable:slot->cur_drawable];
        [slot->cur_cmd_buf commit];
        slot->cur_encoder = nil;
        slot->cur_cmd_buf = nil;
        slot->cur_drawable = nil;
        return 0;
    }
}

int64_t xy_plat_gfx_upload_texture(int64_t handle, int64_t w, int64_t h, XyByteView rgba) {
    @autoreleasepool {
        XyWindowSlot *slot = xy_get_window(handle);
        if (!slot || !slot->device) return -1;
        if (w <= 0 || h <= 0 || w > 8192 || h > 8192) return -2;
        if (!rgba.ptr || rgba.len < w * h * 4) return -3;
        int32_t tidx = -1;
        for (int32_t i = 0; i < XY_MAX_TEXTURES; i++) {
            if (slot->textures[i] == nil) {
                tidx = i;
                break;
            }
        }
        if (tidx < 0) return -4;
        MTLTextureDescriptor *td =
            [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA8Unorm
                                                               width:(NSUInteger)w
                                                              height:(NSUInteger)h
                                                           mipmapped:NO];
        td.usage = MTLTextureUsageShaderRead;
        id<MTLTexture> tex = [slot->device newTextureWithDescriptor:td];
        if (!tex) return -5;
        [tex replaceRegion:MTLRegionMake2D(0, 0, (NSUInteger)w, (NSUInteger)h)
               mipmapLevel:0
                 withBytes:rgba.ptr
               bytesPerRow:(NSUInteger)(w * 4)];
        slot->textures[tidx] = tex;
        return (int64_t)(tidx + 1);
    }
}

void xy_plat_gfx_free_texture(int64_t handle, int64_t tex_id) {
    @autoreleasepool {
        XyWindowSlot *slot = xy_get_window(handle);
        if (!slot) return;
        if (tex_id > 0 && tex_id <= XY_MAX_TEXTURES) {
            slot->textures[tex_id - 1] = nil;
        }
    }
}

int64_t xy_plat_gfx_present_pixels(int64_t handle, int64_t w, int64_t h, XyU32View rgba_u32) {
    @autoreleasepool {
        XyWindowSlot *slot = xy_get_window(handle);
        if (!slot || !slot->cur_encoder || !slot->device) return -1;
        if (w <= 0 || h <= 0 || w > 8192 || h > 8192) return -2;
        if (!rgba_u32.ptr || rgba_u32.len < w * h) return -3;
        if (!slot->pixel_tex || slot->pixel_tex_w != (int32_t)w || slot->pixel_tex_h != (int32_t)h) {
            MTLTextureDescriptor *td =
                [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA8Unorm
                                                                   width:(NSUInteger)w
                                                                  height:(NSUInteger)h
                                                               mipmapped:NO];
            td.usage = MTLTextureUsageShaderRead;
            slot->pixel_tex = [slot->device newTextureWithDescriptor:td];
            slot->pixel_tex_w = (int32_t)w;
            slot->pixel_tex_h = (int32_t)h;
        }
        if (!slot->pixel_tex) return -4;
        [slot->pixel_tex replaceRegion:MTLRegionMake2D(0, 0, (NSUInteger)w, (NSUInteger)h)
                           mipmapLevel:0
                             withBytes:rgba_u32.ptr
                           bytesPerRow:(NSUInteger)(w * 4)];
        xy_vec4 white = (xy_vec4){1.0f, 1.0f, 1.0f, 1.0f};
        XyPlatVertex quad[6] = {
            {(xy_vec4){-1.0f,  1.0f, 0.0f, 1.0f}, white, (xy_vec2){0.0f, 0.0f}, 0, 0},
            {(xy_vec4){ 1.0f,  1.0f, 0.0f, 1.0f}, white, (xy_vec2){1.0f, 0.0f}, 0, 0},
            {(xy_vec4){ 1.0f, -1.0f, 0.0f, 1.0f}, white, (xy_vec2){1.0f, 1.0f}, 0, 0},
            {(xy_vec4){-1.0f,  1.0f, 0.0f, 1.0f}, white, (xy_vec2){0.0f, 0.0f}, 0, 0},
            {(xy_vec4){ 1.0f, -1.0f, 0.0f, 1.0f}, white, (xy_vec2){1.0f, 1.0f}, 0, 0},
            {(xy_vec4){-1.0f, -1.0f, 0.0f, 1.0f}, white, (xy_vec2){0.0f, 1.0f}, 0, 0},
        };
        XyMvpUniform id_mvp;
        id_mvp.c0 = (xy_vec4){1.0f, 0.0f, 0.0f, 0.0f};
        id_mvp.c1 = (xy_vec4){0.0f, 1.0f, 0.0f, 0.0f};
        id_mvp.c2 = (xy_vec4){0.0f, 0.0f, 1.0f, 0.0f};
        id_mvp.c3 = (xy_vec4){0.0f, 0.0f, 0.0f, 1.0f};
        [slot->cur_encoder setVertexBytes:quad length:sizeof(quad) atIndex:0];
        [slot->cur_encoder setVertexBytes:&id_mvp length:sizeof(XyMvpUniform) atIndex:1];
        [slot->cur_encoder setFragmentTexture:slot->pixel_tex atIndex:0];
        [slot->cur_encoder drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:6];
        return 0;
    }
}

/* ============================================================================
 * Headless Offscreen Metal Render (Real GPU Pipeline + CPU Fallback for VMs)
 * ============================================================================ */

static uint8_t xy_clamp_u8(float v) {
    if (v <= 0.0f) return 0;
    if (v >= 1.0f) return 255;
    return (uint8_t)(v * 255.0f + 0.5f);
}

static xy_vec4 xy_mul_mvp(XyMvpUniform u, xy_vec4 v) {
    return u.c0 * v[0] + u.c1 * v[1] + u.c2 * v[2] + u.c3 * v[3];
}

static void xy_software_render_fallback(int64_t w, int64_t h,
                                        float cr, float cg, float cb, float ca,
                                        XyVertexView verts, XyMvpUniform u,
                                        uint8_t *out_rgba) {
    uint8_t bg[4] = {xy_clamp_u8(cr), xy_clamp_u8(cg), xy_clamp_u8(cb), xy_clamp_u8(ca)};
    for (int64_t i = 0; i < w * h; i++) {
        out_rgba[i * 4 + 0] = bg[0];
        out_rgba[i * 4 + 1] = bg[1];
        out_rgba[i * 4 + 2] = bg[2];
        out_rgba[i * 4 + 3] = bg[3];
    }
    for (int64_t i = 0; i + 2 < verts.len; i += 3) {
        xy_vec4 p0 = xy_mul_mvp(u, verts.ptr[i + 0].pos);
        xy_vec4 p1 = xy_mul_mvp(u, verts.ptr[i + 1].pos);
        xy_vec4 p2 = xy_mul_mvp(u, verts.ptr[i + 2].pos);
        if (fabsf(p0[3]) < 1e-6f || fabsf(p1[3]) < 1e-6f || fabsf(p2[3]) < 1e-6f) continue;
        float x0 = (p0[0] / p0[3] * 0.5f + 0.5f) * (float)w;
        float y0 = (0.5f - p0[1] / p0[3] * 0.5f) * (float)h;
        float x1 = (p1[0] / p1[3] * 0.5f + 0.5f) * (float)w;
        float y1 = (0.5f - p1[1] / p1[3] * 0.5f) * (float)h;
        float x2 = (p2[0] / p2[3] * 0.5f + 0.5f) * (float)w;
        float y2 = (0.5f - p2[1] / p2[3] * 0.5f) * (float)h;
        int64_t minX = (int64_t)floorf(fminf(x0, fminf(x1, x2)));
        int64_t maxX = (int64_t)ceilf(fmaxf(x0, fmaxf(x1, x2)));
        int64_t minY = (int64_t)floorf(fminf(y0, fminf(y1, y2)));
        int64_t maxY = (int64_t)ceilf(fmaxf(y0, fmaxf(y1, y2)));
        if (minX < 0) minX = 0;
        if (minY < 0) minY = 0;
        if (maxX >= w) maxX = w - 1;
        if (maxY >= h) maxY = h - 1;
        float area = (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0);
        if (fabsf(area) < 1e-5f) continue;
        xy_vec4 col = verts.ptr[i].color;
        float a = fminf(fmaxf(col[3], 0.0f), 1.0f);
        for (int64_t py = minY; py <= maxY; py++) {
            for (int64_t px = minX; px <= maxX; px++) {
                float sx = (float)px + 0.5f;
                float sy = (float)py + 0.5f;
                float w0 = ((x2 - x1) * (sy - y1) - (y2 - y1) * (sx - x1)) / area;
                float w1 = ((x0 - x2) * (sy - y2) - (y0 - y2) * (sx - x2)) / area;
                float w2 = ((x1 - x0) * (sy - y0) - (y1 - y0) * (sx - x0)) / area;
                if (w0 >= 0.0f && w1 >= 0.0f && w2 >= 0.0f) {
                    int64_t off = (py * w + px) * 4;
                    float dr = (float)out_rgba[off + 0] / 255.0f;
                    float dg = (float)out_rgba[off + 1] / 255.0f;
                    float db = (float)out_rgba[off + 2] / 255.0f;
                    out_rgba[off + 0] = xy_clamp_u8(col[0] * a + dr * (1.0f - a));
                    out_rgba[off + 1] = xy_clamp_u8(col[1] * a + dg * (1.0f - a));
                    out_rgba[off + 2] = xy_clamp_u8(col[2] * a + db * (1.0f - a));
                    out_rgba[off + 3] = 255;
                }
            }
        }
    }
}

/* Returns 1 if rendered on real Metal GPU, 2 if rendered via CPU fallback, < 0 on error. */
int64_t xy_plat_headless_render(int64_t width, int64_t height,
                                float clear_r, float clear_g, float clear_b, float clear_a,
                                XyVertexView verts, XyVec4View mvp,
                                XyMutByteView out_rgba) {
    @autoreleasepool {
        if (width <= 0 || height <= 0 || width > 4096 || height > 4096) {
            return -1;
        }
        int64_t need = width * height * 4;
        if (!out_rgba.ptr || out_rgba.len < need) {
            return -2;
        }
        XyMvpUniform u = xy_mvp_from_view(mvp);
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) {
            xy_software_render_fallback(width, height, clear_r, clear_g, clear_b, clear_a,
                                        verts, u, out_rgba.ptr);
            return 2;
        }
        id<MTLCommandQueue> queue = [dev newCommandQueue];
        id<MTLRenderPipelineState> pipe = xy_build_pipeline(dev, MTLPixelFormatRGBA8Unorm);
        id<MTLSamplerState> samp = xy_build_sampler(dev);
        id<MTLTexture> white = xy_build_white_texture(dev);
        if (!queue || !pipe || !samp || !white) {
            xy_software_render_fallback(width, height, clear_r, clear_g, clear_b, clear_a,
                                        verts, u, out_rgba.ptr);
            return 2;
        }
        MTLTextureDescriptor *td =
            [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA8Unorm
                                                               width:(NSUInteger)width
                                                              height:(NSUInteger)height
                                                           mipmapped:NO];
        td.usage = MTLTextureUsageRenderTarget | MTLTextureUsageShaderRead;
        td.storageMode = MTLStorageModeShared;
        id<MTLTexture> target = [dev newTextureWithDescriptor:td];
        if (!target) {
            return -3;
        }
        id<MTLCommandBuffer> cmdBuf = [queue commandBuffer];
        MTLRenderPassDescriptor *pass = [MTLRenderPassDescriptor renderPassDescriptor];
        pass.colorAttachments[0].texture = target;
        pass.colorAttachments[0].loadAction = MTLLoadActionClear;
        pass.colorAttachments[0].storeAction = MTLStoreActionStore;
        pass.colorAttachments[0].clearColor = MTLClearColorMake(clear_r, clear_g, clear_b, clear_a);
        id<MTLRenderCommandEncoder> enc = [cmdBuf renderCommandEncoderWithDescriptor:pass];
        if (verts.ptr && verts.len > 0) {
            [enc setRenderPipelineState:pipe];
            [enc setFragmentSamplerState:samp atIndex:0];
            [enc setFragmentTexture:white atIndex:0];
            NSUInteger vbytes = (NSUInteger)verts.len * sizeof(XyPlatVertex);
            id<MTLBuffer> vbuf = [dev newBufferWithBytes:verts.ptr
                                                  length:vbytes
                                                 options:MTLResourceStorageModeShared];
            if (vbuf) {
                [enc setVertexBuffer:vbuf offset:0 atIndex:0];
                [enc setVertexBytes:&u length:sizeof(XyMvpUniform) atIndex:1];
                [enc drawPrimitives:MTLPrimitiveTypeTriangle
                        vertexStart:0
                        vertexCount:(NSUInteger)verts.len];
            }
        }
        [enc endEncoding];
        [cmdBuf commit];
        [cmdBuf waitUntilCompleted];
        if (cmdBuf.status != MTLCommandBufferStatusCompleted) {
            return -4;
        }
        [target getBytes:out_rgba.ptr
             bytesPerRow:(NSUInteger)(width * 4)
              fromRegion:MTLRegionMake2D(0, 0, (NSUInteger)width, (NSUInteger)height)
             mipmapLevel:0];
        return 1;
    }
}

/* ============================================================================
 * CoreAudio AudioQueue Streaming Output
 * ============================================================================ */

typedef struct {
    bool in_use;
    bool closing;
    int32_t sample_rate;
    int32_t channels;
    AudioQueueRef queue;
    AudioQueueBufferRef bufs[XY_AUDIO_NUM_BUFS];
    pthread_mutex_t mu;
    float *ring;
    int32_t ring_head;
    int32_t ring_tail;
    int32_t ring_count;
} XyAudioSlot;

static XyAudioSlot g_audio[XY_MAX_AUDIO];

static void xy_audio_callback(void *user_data, AudioQueueRef aq, AudioQueueBufferRef buf) {
    XyAudioSlot *slot = (XyAudioSlot *)user_data;
    if (!slot || !buf || !buf->mAudioData) return;
    int32_t total_floats = (int32_t)(buf->mAudioDataBytesCapacity / sizeof(float));
    float *dst = (float *)buf->mAudioData;
    pthread_mutex_lock(&slot->mu);
    if (slot->closing || !slot->ring) {
        memset(dst, 0, (size_t)total_floats * sizeof(float));
        pthread_mutex_unlock(&slot->mu);
        buf->mAudioDataByteSize = (UInt32)((size_t)total_floats * sizeof(float));
        return;
    }
    int32_t avail = slot->ring_count;
    int32_t take = avail < total_floats ? avail : total_floats;
    for (int32_t i = 0; i < take; i++) {
        dst[i] = slot->ring[slot->ring_head];
        slot->ring_head = (slot->ring_head + 1) % XY_AUDIO_RING_CAP;
    }
    slot->ring_count -= take;
    if (take < total_floats) {
        memset(dst + take, 0, (size_t)(total_floats - take) * sizeof(float));
    }
    pthread_mutex_unlock(&slot->mu);
    buf->mAudioDataByteSize = (UInt32)((size_t)total_floats * sizeof(float));
    AudioQueueEnqueueBuffer(aq, buf, 0, NULL);
}

static XyAudioSlot *xy_get_audio(int64_t handle) {
    int64_t idx = handle - 1;
    if (idx < 0 || idx >= XY_MAX_AUDIO) return NULL;
    if (!g_audio[idx].in_use) return NULL;
    return &g_audio[idx];
}

int64_t xy_plat_audio_open(int64_t sample_rate, int64_t channels) {
    if (sample_rate <= 0 || sample_rate > 192000 || (channels != 1 && channels != 2)) {
        return -1;
    }
    int32_t free_idx = -1;
    for (int32_t i = 0; i < XY_MAX_AUDIO; i++) {
        if (!g_audio[i].in_use) {
            free_idx = i;
            break;
        }
    }
    if (free_idx < 0) return -2;

    XyAudioSlot *slot = &g_audio[free_idx];
    memset(slot, 0, sizeof(*slot));
    slot->ring = (float *)calloc(XY_AUDIO_RING_CAP, sizeof(float));
    if (!slot->ring) return -3;
    pthread_mutex_init(&slot->mu, NULL);
    slot->sample_rate = (int32_t)sample_rate;
    slot->channels = (int32_t)channels;
    slot->closing = false;

    AudioStreamBasicDescription fmt;
    memset(&fmt, 0, sizeof(fmt));
    fmt.mSampleRate = (Float64)sample_rate;
    fmt.mFormatID = kAudioFormatLinearPCM;
    fmt.mFormatFlags = kAudioFormatFlagIsFloat | kAudioFormatFlagIsPacked;
    fmt.mBytesPerPacket = (UInt32)(channels * (int64_t)sizeof(float));
    fmt.mFramesPerPacket = 1;
    fmt.mBytesPerFrame = fmt.mBytesPerPacket;
    fmt.mChannelsPerFrame = (UInt32)channels;
    fmt.mBitsPerChannel = 32;

    OSStatus st = AudioQueueNewOutput(&fmt, xy_audio_callback, slot, NULL, NULL, 0, &slot->queue);
    if (st != noErr || !slot->queue) {
        pthread_mutex_destroy(&slot->mu);
        free(slot->ring);
        slot->ring = NULL;
        return -4;
    }

    UInt32 buf_bytes = (UInt32)(XY_AUDIO_BUF_FRAMES * (int64_t)fmt.mBytesPerFrame);
    for (int32_t b = 0; b < XY_AUDIO_NUM_BUFS; b++) {
        if (AudioQueueAllocateBuffer(slot->queue, buf_bytes, &slot->bufs[b]) != noErr) {
            AudioQueueDispose(slot->queue, true);
            slot->queue = NULL;
            pthread_mutex_destroy(&slot->mu);
            free(slot->ring);
            slot->ring = NULL;
            return -5;
        }
        memset(slot->bufs[b]->mAudioData, 0, buf_bytes);
        slot->bufs[b]->mAudioDataByteSize = buf_bytes;
        AudioQueueEnqueueBuffer(slot->queue, slot->bufs[b], 0, NULL);
    }

    if (AudioQueueStart(slot->queue, NULL) != noErr) {
        AudioQueueDispose(slot->queue, true);
        slot->queue = NULL;
        pthread_mutex_destroy(&slot->mu);
        free(slot->ring);
        slot->ring = NULL;
        return -6;
    }

    slot->in_use = true;
    return (int64_t)(free_idx + 1);
}

int64_t xy_plat_audio_push(int64_t handle, XyF32View samples) {
    XyAudioSlot *slot = xy_get_audio(handle);
    if (!slot || !samples.ptr || samples.len <= 0) return 0;
    pthread_mutex_lock(&slot->mu);
    int32_t free_space = XY_AUDIO_RING_CAP - slot->ring_count;
    int64_t take = samples.len < (int64_t)free_space ? samples.len : (int64_t)free_space;
    for (int64_t i = 0; i < take; i++) {
        slot->ring[slot->ring_tail] = samples.ptr[i];
        slot->ring_tail = (slot->ring_tail + 1) % XY_AUDIO_RING_CAP;
    }
    slot->ring_count += (int32_t)take;
    pthread_mutex_unlock(&slot->mu);
    return take;
}

int64_t xy_plat_audio_queued(int64_t handle) {
    XyAudioSlot *slot = xy_get_audio(handle);
    if (!slot) return 0;
    pthread_mutex_lock(&slot->mu);
    int64_t n = (int64_t)slot->ring_count;
    pthread_mutex_unlock(&slot->mu);
    return n;
}

void xy_plat_audio_close(int64_t handle) {
    XyAudioSlot *slot = xy_get_audio(handle);
    if (!slot) return;
    pthread_mutex_lock(&slot->mu);
    slot->closing = true;
    pthread_mutex_unlock(&slot->mu);
    if (slot->queue) {
        AudioQueueStop(slot->queue, true);
        AudioQueueDispose(slot->queue, true);
        slot->queue = NULL;
    }
    pthread_mutex_destroy(&slot->mu);
    free(slot->ring);
    slot->ring = NULL;
    slot->in_use = false;
}
