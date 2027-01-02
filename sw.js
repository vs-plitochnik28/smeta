// Офлайн-режим. Все файлы одной версии скачиваются вместе и меняются вместе.
// При каждом обновлении приложения нужно увеличить номер в CACHE.
const CACHE = 'smeta-v16';
const FILES = ['./', './index.html', './plan.js', './three.min.js', './manifest.json', './icon-192.png', './icon-512.png',
  './apple-touch-icon.png', './fonts/manrope-cyrillic.woff2', './fonts/manrope-latin.woff2', './fonts/manrope-latin-ext.woff2',
  './fonts/tenor-cyrillic.woff2', './fonts/tenor-latin.woff2', './doc-marble.jpg', './doc-gold.jpg', './doc-logo.png'];

self.addEventListener('install', e => {
  e.waitUntil(caches.open(CACHE).then(c => c.addAll(FILES.map(f => new Request(f, { cache: 'reload' })))).then(() => self.skipWaiting()));
});
self.addEventListener('activate', e => {
  e.waitUntil(caches.keys()
    .then(keys => Promise.all(keys.filter(k => k.startsWith('smeta-') && k !== CACHE).map(k => caches.delete(k))))
    .then(() => self.clients.claim()));
});
self.addEventListener('fetch', e => {
  const url = new URL(e.request.url);
  if (e.request.method !== 'GET' || url.origin !== location.origin) return;
  const key = e.request.mode === 'navigate' ? './index.html' : e.request;
  e.respondWith((async () => {
    const cache = await caches.open(CACHE);
    const hit = await cache.match(key, { ignoreSearch: true });
    return hit || fetch(e.request);
  })());
});
