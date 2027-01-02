// Optional end-to-end desk test. Node 22+, sqlite3 and a local Firefox.
// No packages, network fixtures, browser profile or real sessions required.
// node Tests/SessionBrowser.mjs out/session
import assert from 'node:assert/strict';
import {execFileSync, spawn} from 'node:child_process';
import {once} from 'node:events';
import {mkdirSync, mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve} from 'node:path';
import {setTimeout as wait} from 'node:timers/promises';

const firefox = process.env.FIREFOX || (process.platform === 'darwin'
  ? '/Applications/Firefox.app/Contents/MacOS/firefox' : 'firefox');
const binary = resolve(process.argv[2] || 'out/session');
const fixtures = resolve(import.meta.dirname, '../examples/session_engine/fixtures/desk');
const min = '-9223372036854775808', max = '9223372036854775807';
const ids = ['41', '57', '63', '82', min, max];
const text = `</p></script><img src=x> &\n\0\r\n\u2028'"Δ😀\rnext`;
let views = 0, entries = 0;

// Minimal WebDriver BiDi client. Talk only to our own ephemeral process.
async function withBrowser(home, script, test) {
  const profile = join(home, 'profile');
  mkdirSync(profile);
  writeFileSync(join(profile, 'user.js'), `user_pref("javascript.enabled", ${script});\n`);
  const proc = spawn(firefox, ['--headless', '--no-remote', '--profile', profile,
    '--remote-debugging-port', '0', 'about:blank']);
  let socket;
  try {
    const port = await new Promise((ok, fail) => {
      let log = '';
      const timer = setTimeout(() => fail(Error('Firefox startup timed out')), 12000);
      proc.once('error', fail);
      for (const stream of [proc.stdout, proc.stderr]) stream.on('data', chunk => {
        log = (log + chunk).slice(-4096);
        const m = log.match(/listening on ws:\/\/[\w.]+:(\d+)/);
        if (m) { clearTimeout(timer); ok(m[1]); }
      });
    });
    socket = new WebSocket(`ws://127.0.0.1:${port}/session`);
    await once(socket, 'open', {signal: AbortSignal.timeout(5000)});
    let seq = 0;
    // Commands are strictly sequential. No BiDi event subscriptions.
    async function call(method, params = {}) {
      const reply = once(socket, 'message', {signal: AbortSignal.timeout(12000)});
      socket.send(JSON.stringify({id: ++seq, method, params}));
      const {id, result, error, message} = JSON.parse((await reply)[0].data);
      assert.equal(id, seq);
      if (error) throw Error(`${method}: ${message}`);
      return result;
    }
    await call('session.new', {capabilities: {}});
    try { await test(call); } finally { await call('browser.close').catch(() => {}); }
  } finally {
    socket?.close();
    if (proc.exitCode === null && proc.pid) {
      await once(proc, 'exit', {signal: AbortSignal.timeout(2000)}).catch(() => proc.kill());
    }
  }
}

const labels = {delta: 'Assistant', submit: 'User', tool: 'Tool call', returned: 'Tool result'};
const fixed = {finish: 'Response finished', cancel: 'Cancellation requested', cancelled: 'Cancellation confirmed'};
const badges = {delta: 'Streaming', submit: 'Streaming', returned: 'Streaming', tool: 'Awaiting tool',
  finish: 'Completed', cancel: 'Cancelling', cancelled: 'Cancelled'};
function expected([generation, tag, frame, value]) {
  return [tag === 'submit' ? `Generation ${generation}` : null, labels[tag] || 'System',
    (fixed[tag] ?? value).replace(/\r\n?/g, '\n').replace(/\0/g, '�'),
    ['finish', 'delta', 'tool', 'returned'].includes(tag) ? `Frame ${frame}` : null];
}

async function exercise(script) {
  const home = mkdtempSync(join(tmpdir(), 'xylem-browser-'));
  const db = join(home, 'demo.sqlite');
  const exec = (cmd, ...args) => execFileSync(cmd, args.map(String), {encoding: 'utf8', timeout: 8000}).trim();
  const sql = (stmt, write = false) => exec('sqlite3', '-batch', '-init', '/dev/null',
    ...(write ? [] : ['-readonly']), db, stmt);
  function append(id, start, rows) {
    const batch = join(home, 'batch.json');
    writeFileSync(batch, `[1,${id},${JSON.stringify(rows)}]`);
    assert.match(exec(binary, 'append', db, start, batch), /^saved /);
  }
  try {
    for (const id of ids.slice(0, 4)) exec(binary, 'append', db, 0, join(fixtures, `${id}.json`));
    append(min, 0, [[1, 'submit', 0, '💡 &<>'.repeat(17) + '\rnext line']]);
    append(max, 0, [[1, 'submit', 0, 'large id']]);
    await withBrowser(home, script, async call => {
      const [{context}] = (await call('browsingContext.getTree')).contexts;
      const viewport = width => call('browsingContext.setViewport', {context, viewport: {width, height: 832}});
      async function evaluate(expression) {
        const r = await call('script.evaluate', {expression, target: {context}, awaitPromise: true});
        if (r.type === 'exception') throw Error(r.exceptionDetails.text);
        return r.result.value;
      }
      const get = async expr => JSON.parse(await evaluate(`JSON.stringify(${expr})`));
      async function until(expr) {
        const start = Date.now();
        while (!await evaluate(expr)) {
          if (Date.now() - start > 7000) throw Error(`timeout: ${expr}`);
          await wait(60);
        }
      }
      const mode = `document.querySelector('.mode')?.textContent`;
      async function check(id) {
        const payloads = sql(`SELECT payload FROM event_v1 WHERE session=${id} ORDER BY pos`).split('\n');
        assert.equal(exec(binary, 'read', db, id, 0), `[1,${id},[${payloads.join(',')}]]`);
        const rows = payloads.map(x => JSON.parse(x));
        const count = rows.length, badge = badges[rows.at(-1)[1]];
        await until(`document.readyState === 'complete' && document.querySelector('[aria-current] .sid')?.textContent === '${id}'`);
        await until(`${mode} === '${script ? 'Read only · live' : 'Read only'}'`);
        await until(`document.querySelectorAll('ol>li').length === ${count}`);
        assert.deepEqual(await get(`[...document.querySelectorAll('nav .sid')].map(el => el.textContent)`), ids);
        assert.deepEqual(await get(`['h1','.heading .badge','[aria-current] .badge','.count'].map(s => document.querySelector(s).textContent)`),
          [`Session ${id}`, badge, badge, `${count} accepted event${count === 1 ? '' : 's'}`]);
        assert.equal(await evaluate(`!!document.querySelector('img,iframe,form,button,object,link')`), false);
        const actual = await get(`[...document.querySelectorAll('ol>li')].map(row =>
          ['h2','.role','p,code','.frame'].map(sel => row.querySelector(sel)?.textContent ?? null))`);
        assert.deepEqual(actual, rows.map(expected));
        assert.equal(await evaluate('document.documentElement.scrollWidth <= document.documentElement.clientWidth'), true);
        entries += count;
        views++;
      }
      async function click(slot) {
        await evaluate(`document.querySelectorAll('nav a')[${slot}].click()`);
        await check(ids[slot]);
      }
      // Keep handles on real EventSources so we can simulate late delivery.
      if (script) await call('script.addPreloadScript', {functionDeclaration: `() => {
        window.sources = [];
        window.EventSource = class extends EventSource {
          constructor(...args) { super(...args); sources.push(this); }
        };
      }`});
      const server = spawn(binary, ['desk', db, '256', ...ids]);
      try {
        const url = (await once(server.stdout, 'data', {signal: AbortSignal.timeout(8000)}))[0].toString().trim();
        assert.match(url, /^http:\/\/127\.0\.0\.1:\d+\/[a-f0-9]{48}\/$/);
        await viewport(1280);
        await call('browsingContext.navigate', {context, url, wait: 'complete'});
        await check('41');
        await click(1);
        await click(2); // 57 and 63 have equal initial cursors.
        if (!script) { await click(3); return; }
        append('57', 2, [[1, 'delta', 2, 'a late frame from 57']]);
        append('63', 2, [[1, 'returned', 1, text]]);
        await check('63');
        await evaluate('history.back()');
        await check('57');
        await evaluate('history.forward()');
        await check('63');
        sql('ALTER TABLE event_v1 RENAME TO offline', true);
        await until(`${mode} === 'Reconnecting…'`);
        sql('ALTER TABLE offline RENAME TO event_v1', true);
        append('63', 3, [[1, 'finish', 1, '']]);
        await check('63');
        await click(3);
        append('82', 4, [[2, 'submit', 0, 'retry'], [2, 'cancel', 0, '']]);
        await check('82');
        append('82', 6, [[2, 'cancelled', 0, '']]);
        await check('82');
        await click(1);
        append('57', 3, Array.from({length: 130}, (_, i) => [1, 'delta', i + 3, i === 68 ? text : `item ${i}`]));
        await check('57');
        const offsets = await get(`sources.map(s => new URL(s.url).searchParams.get('after'))`);
        for (const start of ['3', '67', '131']) assert.ok(offsets.includes(start));
        await call('browsingContext.reload', {context, wait: 'complete'});
        await check('57');
        await viewport(320);
        await click(4);
        append(min, 1, [[1, 'delta', 1, text]]);
        await check(min);
        await click(5);
        assert.ok(await evaluate(`document.querySelector('[aria-current]').getBoundingClientRect().bottom <=
          document.querySelector('nav').getBoundingClientRect().bottom + 1`));
        append(max, 1, [[1, 'delta', 1, 'exact identifiers']]);
        await check(max);
        // A stale callback with the right next ID must be inert. The current
        // source must reject another key even with the right next position.
        assert.deepEqual(await get(`(() => {
          const data = JSON.stringify([['li',[],['stale']],['span',[['class','badge']],['stale']],'stale']);
          dispatchEvent(new Event('pageshow'));
          const old = sources.at(-1);
          dispatchEvent(new Event('pagehide'));
          dispatchEvent(new Event('pageshow'));
          old.onmessage({lastEventId:'${max}:3', data});
          old.onerror({});
          const before = ${mode};
          sources.at(-1).onmessage({lastEventId:'${min}:3', data});
          return [before, ${mode}, document.querySelectorAll('ol>li').length];
        })()`), ['Read only', 'Update rejected', 2]);
        await evaluate(`dispatchEvent(new Event('pageshow'))`);
        await check(max);
        await viewport(990);
        await click(0);
        await viewport(390);
        await click(3);
      } finally { server.kill(); }
    });
  } finally { rmSync(home, {recursive: true, force: true}); }
}

await exercise(true);
await exercise(false);
console.log(`Firefox: ${views} views, ${entries} entries matched SQLite and the CLI`);
