// מטמון קודם (פתיחה מהירה), עדכון דרך גרסה חדשה של הקובץ הזה
const CACHE = 'machberet-v85';
const FILES = ['./', './index.html', './style.css', './app.js', './manifest.webmanifest',
  './icon.svg', './icon-192.png', './icon-512.png', './icon-maskable.png',
  './lib/pdf.min.js', './lib/pdf.worker.min.js', './lib/pdf-lib.min.js'];

self.addEventListener('install', (e) => {
  // ?v= עם מספר הגרסה: עוקף גם את המטמון של שרת GitHub (עד 10 דק'), כדי שגרסה חדשה לא תישמר עם קובץ ישן.
  // החיפוש ב-fetch מתעלם מ-?v= (ignoreSearch), אז הבקשות הרגילות מוצאות אותם
  e.waitUntil(caches.open(CACHE).then((c) => c.addAll(FILES.map((f) => new Request(f + '?v=' + CACHE, { cache: 'reload' })))));
  self.skipWaiting();
});

self.addEventListener('activate', (e) => {
  e.waitUntil(
    caches.keys()
      .then((ks) => Promise.all(ks.filter((k) => k !== CACHE).map((k) => caches.delete(k))))
      .then(() => self.clients.claim())
  );
});

// פתיחה מהירה: הקבצים נפתחים מיד מהמטמון של הגרסה הזו (בלי לחכות לרשת; קודם חיכינו עד 4 שניות לכל קובץ = מסך לבן).
// עדכון: הדפדפן בודק את sw.js בכל פתיחה; גרסה חדשה (CACHE אחר) מורידה את כל הקבצים מראש, ואז האפליקציה נטענת מחדש לבד
// (רק בשניות הראשונות אחרי הפתיחה, כשלא כותבים) או בפתיחה הבאה. כל הקבצים תמיד מאותה גרסה.
self.addEventListener('fetch', (e) => {
  const req = e.request;
  if (req.method !== 'GET' || new URL(req.url).origin !== location.origin) return;
  e.respondWith((async () => {
    const c = await caches.open(CACHE);
    const hit = (await c.match(req, { ignoreSearch: true })) || (req.mode === 'navigate' ? await c.match('./index.html') : null);
    if (hit) return hit;
    try {
      const r = await fetch(req);
      if (r.ok) c.put(req, r.clone());
      return r;
    } catch {
      return Response.error();
    }
  })());
});
