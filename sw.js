// Install the entire app as one revision. Leave unrelated projects on this origin alone.
const CACHE = "gto-review-v29-1";
const ROOT = self.registration.scope;
const CORE = ["index.html","drills.js","native.js","preflop.dat","mtt.js","mttui.js","manifest.webmanifest","apple-touch-icon.png","icon-192.png","icon-512.png"];
const shell = new Set(CORE.map(file => new URL(file, ROOT).href));
self.addEventListener("install", event => {
  event.waitUntil((async () => {
    const c = await caches.open(CACHE);
    await c.addAll([...shell].map(url => new Request(url, {cache:"reload"})));
    await self.skipWaiting();
  })());
});
self.addEventListener("activate", event => {
  event.waitUntil((async () => {
    const old = (await caches.keys()).filter(key => /^gto-review-v\d+(?:-\d+)?$/.test(key) && key !== CACHE);
    await Promise.all(old.map(key => caches.delete(key)));
    await self.clients.claim();
  })());
});
self.addEventListener("fetch", event => {
  const req = event.request;
  if (req.method !== "GET") return;
  const url = new URL(req.url);
  url.search = ""; url.hash = "";
  const key = url.href === ROOT ? new URL("index.html", ROOT).href : url.href;
  if (!shell.has(key)) return;
  event.respondWith((async () => {
    const cache = await caches.open(CACHE);
    const hit = await cache.match(key);
    if (hit) return hit;
    const res = await fetch(req);
    if (res.ok && !res.redirected) event.waitUntil(cache.put(key, res.clone()).catch(()=>{}));
    return res;
  })());
});
