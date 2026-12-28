#include <stddef.h>
#include <stdint.h>

typedef float xy_vec3 __attribute__((ext_vector_type(3)));
typedef float xy_vec4 __attribute__((ext_vector_type(4)));

typedef struct {
  xy_vec3 pos;
  xy_vec4 color;
  uint32_t entity_id;
} CEcsVertex;

typedef struct {
  const CEcsVertex *ptr;
  int64_t len;
} XyEcsVertexView;

typedef struct {
  float *ptr;
  int64_t len;
} XyMutFloat32View;

int64_t xy_ecs_submit_vertices(XyEcsVertexView v) {
  if (sizeof(CEcsVertex) != 48 || offsetof(CEcsVertex, color) != 16 ||
      offsetof(CEcsVertex, entity_id) != 32) {
    return -999;
  }
  if (!v.ptr) return -888;
  int64_t checksum = 0;
  for (int64_t i = 0; i < v.len; i++) {
    int64_t px = (int64_t)(v.ptr[i].pos[0] * 10.0f);
    int64_t py = (int64_t)(v.ptr[i].pos[1] * 10.0f);
    int64_t pz = (int64_t)(v.ptr[i].pos[2] * 10.0f);
    int64_t alpha = (int64_t)(v.ptr[i].color[3] * 10.0f);
    checksum += px + py + pz + alpha + (int64_t)v.ptr[i].entity_id * 100;
  }
  return checksum;
}

void xy_ecs_fill_heightmap(XyMutFloat32View dst, float scale) {
  for (int64_t i = 0; i < dst.len; i++) {
    dst.ptr[i] = scale * (float)(i + 1);
  }
}
