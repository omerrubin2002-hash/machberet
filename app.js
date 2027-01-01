'use strict';
(function () {
  // ===================== קבועים =====================
  const PAGE_W0 = 1000, PAGE_H0 = 1425, GRID = 25; // גובה = 57 משבצות שלמות
  let PAGE_H = PAGE_H0; // גובה העמוד הנוכחי (דף שגדל מתארך)
  let PAGE_W = PAGE_W0; // רוחב העמוד הנוכחי (דף אינסופי מתרחב)
  const LINE_GAP = 35, LINE_TOP = 105, MARGIN_X = PAGE_W0 - 75; // דף שורות (קו שוליים מימין)
  const PAPER = {
    light: { page: '#ffffff', grid: '#d3deea', line: '#c5d3e3', margin: '#f0b4b4', desk: '#e9e7e2', engMinor: '#d6eadb', engMajor: '#9ccaa5', div: '#9fb3c8' },
    dark: { page: '#1f2023', grid: '#353d48', line: '#3b4656', margin: '#6b3c3c', desk: '#121214', engMinor: '#253229', engMajor: '#3e5c45', div: '#5a6b80' },
  };
  const PAPER_TYPES = ['blank', 'lines', 'grid', 'eng', 'cornell'];
  const ENG_MINOR = 12.5, ENG_MAJOR = 62.5;               // הנדסאי: משבצת קטנה, וקו עבה כל 5
  const CORNELL_X = PAGE_W0 - 280; // קורנל: עמודת הערות מימין, סיכום 270 מעל תחתית הדף
  const PEN_TYPES = ['felt', 'fountain', 'fine', 'brush', 'pencil'];
  const PEN_SIZES = [1.5, 2.5, 3.5, 5, 7, 10];   // עובי בסיס ביחידות דף (דף = 1000 יחידות רוחב)
  const PEN_DOTS = [3, 4.5, 6, 8, 10.5, 13];     // גודל הנקודה בכפתור
  // עובי קו חדש. נובע רגיל דק ב-25% (בקשת המשתמש, 7.28); קווים שכבר נכתבו שומרים את העובי שלהם
  const penSize = (type, i) => PEN_SIZES[i] * (type === 'fountain' ? 0.75 : 1);
  const PEN_DEFAULT_IDX = { felt: 2, fountain: 2, fine: 2, brush: 3, pencil: 2 };
  const HL_SIZES = [8, 12, 16, 22, 28, 36];
  const HL_DOTS = [6, 8, 10, 12, 14, 16];
  const TEXT_FS = [12, 15, 19, 24, 32, 42];      // הקלדה: גודל גופן ביחידות דף (משבצת = 25)
  const TEXT_DOTS = [11, 13, 15, 17, 20, 23];
  const HL_ALPHA = 0.42;
  const BASE_COLORS = ['#1a1a1a', '#1e4fd8', '#d32020', '#138a3a'];
  const HL_COLORS = ['#fdd835', '#7cd65a', '#ff8ac4', '#5ec8f2'];
  const MARGIN = 24;
  const MIN_DIST = 0.3;                    // מרחק מינימלי בין נקודות שנשמרות
  const ERASER_SIZES = [8, 16, 28];        // רדיוס המחק בפיקסלים של מסך: קטן, בינוני, גדול
  const ERASER_DOTS = [12, 20, 32];        // גודל העיגול בתפריט
  const ERASER_DYN_MAX = 40;               // מחק דינמי גדל עד כאן (יותר מהגדול), או לפחות פי 1.6
  const PALM_MS = 300;                     // כמה זמן אחרי הרמת העט מתעלמים ממגע חדש
  const HOVER_MS = 150;                    // ריחוף העט מעל המסך חוסם מגע רק לרגע קצר
  const TOUCH_SLOP = 12;                   // אצבע צריכה לזוז כך כדי להתחיל גלילה (כף יד שנחה לא תזיז)
  const PALM_SIZE = 50;                    // מגע רחב מזה = כף יד
  const TAP_MS = 350, TAP_SLOP = 18;       // הקשה בשתיים/שלוש אצבעות: קצרה ובלי תזוזה (אחרת זה זום)
  const SEL_BLUE = '#1e4fd8';
  const PALETTE = [
    '#000000', '#4a4a4a', '#8c8c8c', '#6d3b1f', '#a0522d', '#c98a4b',
    '#b71c1c', '#e53935', '#f06292', '#ad1457', '#8e24aa', '#5e35b1',
    '#1a237e', '#1e4fd8', '#039be5', '#00838f', '#00897b', '#2e7d32',
    '#7cb342', '#c0ca33', '#fdd835', '#ffb300', '#fb8c00', '#f4511e',
  ];

  const $ = (s) => document.querySelector(s);
  const stage = $('#stage'), mainC = $('#main'), overC = $('#over');
  let mctx, octx, inkC, ictx;

  let W = 0, H = 0, dpr = 1, stageLeft = 0, stageTop = 0;
  const view = { s: 1, ox: 0, oy: 0 };
  let rendered = { s: 1, ox: 0, oy: 0 };
  let lastRenderMs = 0, lastRenderAt = 0, raf = 0, firstLayout = true;
  let strokes = [];                        // ממוינים לפי id (= סדר יצירה)
  let images = [];                         // תמונות בעמוד (מצוירות מתחת לכתב), לפי סדר הוספה

  // מצבי עבודה (מוגדרים כאן כי הציור משתמש בהם)
  let live = null;        // הקו שנכתב עכשיו
  let eraseState = null;  // מחיקה בגרירה
  let lassoLive = null;   // לאסו שמצויר עכשיו
  let sel = null;         // בחירה פעילה
  let selDrag = null;     // הזזה / שינוי גודל של הבחירה
  let renderHide = null, renderExtra = null; // בזמן גרירת בחירה: מה להסתיר / להוסיף בדף
  let penIsDown = false, lastPenAt = -1e9;
  let shapeLive = null;   // צורה שמצוירת עכשיו בכלי הצורות
  let shapeEdit = null;   // הצורה האחרונה (ידיות לגרירת פינות/קצוות): { st, drag }
  let laserLive = null, laserPts = [], laserRaf = 0; // מצביע לייזר (לא נשמר)

  // מחברת ועמוד פתוחים
  let curNb = null, curPage = null, curType = 'grid', loading = true, pageDirty = false, viewOnly = false;
  const lib = { folders: new Map(), notebooks: new Map() };

  // ===================== הגדרות =====================
  const validIdx = (i) => Number.isInteger(i) && i >= 0 && i < 6;
  const settings = (() => {
    let s = {};
    try { s = JSON.parse(localStorage.getItem('machberet.settings')) || {}; } catch (e) { /* ignore */ }
    const oldIdx = [1, 2, 4][s.sizeIdx];
    const pens = {};
    for (const t of PEN_TYPES) {
      const o = (s.pens && s.pens[t]) || {};
      pens[t] = {
        color: typeof o.color === 'string' ? o.color : (t === 'fountain' && typeof s.color === 'string' ? s.color : BASE_COLORS[0]),
        sizeIdx: validIdx(o.sizeIdx) ? o.sizeIdx : (t === 'fountain' && oldIdx !== undefined ? oldIdx : PEN_DEFAULT_IDX[t]),
      };
    }
    const h = s.hl || {};
    const colors = (a) => (Array.isArray(a) ? a.filter((c) => typeof c === 'string').slice(0, 20) : []);
    const penColors = colors(s.penColors).length ? colors(s.penColors) : BASE_COLORS.concat(colors(s.custom)).slice(0, 20);
    const hlColors = colors(s.hlColors).length ? colors(s.hlColors) : HL_COLORS.slice();
    return {
      penColors, hlColors,
      lassoMode: s.lassoMode === 'whole' ? 'whole' : 'cut',
      tool: ['pen', 'hl', 'eraser', 'lasso', 'shape', 'laser', 'text'].includes(s.tool) ? s.tool : 'pen',
      text: { // הקלדה: גודל וצבע משלה (הצבעים מרשימת העט)
        color: s.text && typeof s.text.color === 'string' ? s.text.color : BASE_COLORS[0],
        sizeIdx: s.text && validIdx(s.text.sizeIdx) ? s.text.sizeIdx : 1,
      },
      shape: {
        kind: s.shape && ['line', 'arrow', 'rect', 'ellipse', 'tri', 'rtri', 'etri', 'r45', 'r30', 'tape'].includes(s.shape.kind) ? s.shape.kind : 'line',
        snap: !(s.shape && s.shape.snap === false),
        tape: s.shape && /^#[0-9a-f]{6}$/i.test(s.shape.tape) ? s.shape.tape : '#f2c14e', // צבע סרט ההסתרה
      },
      holdShape: s.holdShape !== false, // החזקת העט בסוף צורה = צורה נקייה
      recentNbs: Array.isArray(s.recentNbs) ? s.recentNbs.filter((x) => typeof x === 'string').slice(0, 8) : [], // מעבר מהיר
      laserKeep: s.laserKeep === true, // מצביע לייזר: הסימון נשאר עד החלפת כלי (כבוי = נעלם לבד)
      // ציור באצבע: auto = רק במכשיר שהעט עוד לא נגע בו אף פעם (penSeen), on = תמיד, off = אף פעם
      finger: ['auto', 'on', 'off'].includes(s.finger) ? s.finger : 'auto',
      penSeen: !!s.penSeen,
      cross: s.cross !== false, // כתיבה בין עמודים בגלילה רציפה
      ppTitles: s.ppTitles !== false, // רשימת העמודים: כותרת + תקציר ליד כל עמוד (כבוי = רק תמונות, כמו פעם)
      lastInk: s.lastInk === 'hl' ? 'hl' : 'pen',
      penType: PEN_TYPES.includes(s.penType) ? s.penType : 'fountain',
      pens,
      hl: {
        color: typeof h.color === 'string' ? h.color : HL_COLORS[0],
        sizeIdx: validIdx(h.sizeIdx) ? h.sizeIdx : 3,
        mode: h.mode === 'smart' ? 'smart' : 'free',
      },
      fastInk: s.fastInk !== false,
      eraserMode: s.eraserMode === 'area' ? 'area' : 'stroke',
      eraserSize: [0, 1, 2].includes(s.eraserSize) ? s.eraserSize : 1,
      eraserDynamic: s.eraserDynamic !== false,
      dark: s.dark === true,
      barHidden: s.barHidden === true,
      nb: typeof s.nb === 'string' ? s.nb : '',
      page: typeof s.page === 'string' ? s.page : '',
      libSort: ['updated', 'name', 'created'].includes(s.libSort) ? s.libSort : 'updated',
      lastBackup: +s.lastBackup || 0,
      sideShut: Array.isArray(s.sideShut) ? s.sideShut.filter((x) => typeof x === 'string') : [], // סרגל הצד: תיקיות מקופלות
      ppW: +s.ppW > 0 ? +s.ppW : 0, ppWC: +s.ppWC > 0 ? +s.ppWC : 0, // רוחב רשימת העמודים שנבחר בגרירה: לשוניות / עמודות (0 = הרגיל)
      ppCols: s.ppCols === true, // מחברות מחוברות: זו ליד זו (אחרת לשוניות)
      splitAt: +s.splitAt > 0 && +s.splitAt < 1 ? +s.splitAt : 0.5, // מסך מפוצל: מקום הקו
      filesShut: s.filesShut === true, // סרגל הצד: "הקלטות" ו"קובצי PDF" מוסתרים
      pdfs: Array.isArray(s.pdfs) ? s.pdfs.filter((p) => p && typeof p.uri === 'string').slice(0, 30) : [], // PDF שיוצאו באפליקציה: { uri, name, at }
      stkAt: +s.stkAt || 0, // שינוי אחרון במדבקות (כדי שייכנס לגיבוי האוטומטי)
      continuous: s.continuous === true,
      ai: (() => { // model ריק = המודל האוטומטי (auto), ואם אין = GEMINI_MODEL
        const a = s.ai && typeof s.ai === 'object' ? s.ai : {}, u = a.auto && typeof a.auto === 'object' ? a.auto : {};
        const nm = (v) => (typeof v === 'string' ? v.replace(/[^\w.\-]/g, '').slice(0, 60) : '');
        return { model: nm(a.model), auto: { main: nm(u.main), lite: nm(u.lite), prevMain: nm(u.prevMain), prevLite: nm(u.prevLite), at: +u.at || 0 } };
      })(),
      drive: (() => { // גיבוי ל-Google Drive
        const d = s.drive && typeof s.drive === 'object' ? s.drive : {};
        const o = { on: d.on === true, email: typeof d.email === 'string' ? d.email : '', folderId: typeof d.folderId === 'string' ? d.folderId : '',
          lastUp: +d.lastUp || 0, sig: typeof d.sig === 'string' ? d.sig : '', manual: d.manual === true, aud: {} };
        // הקלטות שכבר עלו ל-Drive כקובץ נפרד (id → גודל), כדי שכל גיבוי לא יעלה את הקול מחדש
        if (d.aud && typeof d.aud === 'object') for (const k in d.aud) if (/^rec:/.test(k) && +d.aud[k] > 0) o.aud[k] = +d.aud[k];
        // חיבור קבוע (Apps Script). קודם לא נשמר בטעינה, ואחרי פתיחה מחדש האפליקציה ניסתה להתחבר בחלון של Google
        const sc = d.script;
        if (sc && typeof sc.url === 'string' && typeof sc.key === 'string' && sc.url && sc.key) o.script = { url: sc.url, key: sc.key };
        return o;
      })(),
    };
  })();
  // הדף מצויר בקנבס רגיל (גלילה חלקה). במצב "כתיבה מהירה" יש קנבס אטום נוסף בהשהיה נמוכה (#ink):
  // הוא מוצג כמעט תמיד מעל הדף עם העתק שלו (ראה render), והקו מצויר על שניהם.
  // (קודם כל הדף היה בהשהיה נמוכה וזה האט את הגלילה; ושכבה שקופה בהשהיה נמוכה מוצגת שחורה בטאבלט.)
  mctx = mainC.getContext('2d', { alpha: false });
  octx = overC.getContext('2d');
  inkC = $('#ink');
  ictx = settings.fastInk ? inkC.getContext('2d', { desynchronized: true, alpha: false }) : null;
  function saveSettings() {
    try { localStorage.setItem('machberet.settings', JSON.stringify(settings)); } catch (e) { /* ignore */ }
  }
  // הכלי שהגדלים והצבעים בסרגל שייכים לו (עט או מדגש)
  function inkTool() { return settings.tool === 'pen' || settings.tool === 'hl' || settings.tool === 'text' ? settings.tool : settings.lastInk; }
  function ink(k) { return k === 'hl' ? settings.hl : k === 'text' ? settings.text : settings.pens[settings.penType]; }
  function colorList() { return inkTool() === 'hl' ? settings.hlColors : settings.penColors; }

  // ===================== אחסון (IndexedDB) =====================
  const DB = (() => {
    let dbp = null;
    function open() {
      if (!dbp) {
        const mine = dbp = new Promise((res, rej) => {
          const r = indexedDB.open('machberet', 3);
          r.onupgradeneeded = (ev) => {
            const db = r.result;
            if (ev.oldVersion < 1) db.createObjectStore('strokes', { keyPath: 'id' }).createIndex('page', 'page');
            if (ev.oldVersion < 2) {
              db.createObjectStore('folders', { keyPath: 'id' });
              db.createObjectStore('notebooks', { keyPath: 'id' });
              db.createObjectStore('thumbs', { keyPath: 'page' });
            }
            if (ev.oldVersion < 3) {
              db.createObjectStore('images', { keyPath: 'id' }).createIndex('page', 'page'); // תמונות בעמוד
              db.createObjectStore('files', { keyPath: 'id' });                              // קובצי PDF מיובאים
            }
          };
          r.onsuccess = () => {
            const db = r.result;
            // חיבור שהמערכת סגרה (אנדרואיד אחרי זמן בלי שימוש) / גרסה חדשה של המאגר: בפעם הבאה פותחים חיבור חדש
            db.onclose = () => { if (dbp === mine) dbp = null; };
            db.onversionchange = () => { db.close(); if (dbp === mine) dbp = null; };
            res(db);
          };
          r.onerror = () => { if (dbp === mine) dbp = null; rej(r.error); }; // לא להישאר תקוע בשגיאה עד פתיחה מחדש
        });
      }
      return dbp;
    }
    // טרנזקציה אחת; מחזיר את תוצאת הבקשה ש-fn מחזירה (אם יש), אחרי שהטרנזקציה הושלמה
    async function run(stores, mode, fn, again) {
      const db = await open();
      let t;
      try {
        if (mode === 'readwrite') {
          try { t = db.transaction(stores, mode, { durability: 'strict' }); } catch (e) { t = db.transaction(stores, mode); }
        } else t = db.transaction(stores, mode);
      } catch (e) { // החיבור נסגר בלי הודעה: חיבור חדש וניסיון אחד נוסף
        if (again || !e || e.name !== 'InvalidStateError') throw e;
        dbp = null;
        return run(stores, mode, fn, true);
      }
      return new Promise((res, rej) => {
        const out = fn((n) => t.objectStore(n));
        t.oncomplete = () => res(out instanceof IDBRequest ? out.result : out);
        t.onerror = () => rej(t.error);
        t.onabort = () => rej(t.error);
      });
    }
    const store = (k) => (k.img ? 'images' : 'strokes');
    const putAll = (s, list) => list.forEach((k) => s(store(k)).put(k.img ? imgRec(k) : strokeRec(k)));
    const delAll = (s, list) => list.forEach((k) => s(store(k)).delete(k.id));
    return {
      load: (page) => run('strokes', 'readonly', (s) => s('strokes').index('page').getAll(page)),
      loadImgs: (page) => run('images', 'readonly', (s) => s('images').index('page').getAll(page)),
      put: (list) => run(['strokes', 'images'], 'readwrite', (s) => putAll(s, list)),
      del: (list) => run(['strokes', 'images'], 'readwrite', (s) => delAll(s, list)),
      swap: (del, put) => run(['strokes', 'images'], 'readwrite', (s) => { delAll(s, del); putAll(s, put); }), // הכול או כלום
      getFile: (id) => run('files', 'readonly', (s) => s('files').get(id)),
      putFile: (r) => run('files', 'readwrite', (s) => { s('files').put(r); }),
      fileIds: () => run('files', 'readonly', (s) => s('files').getAllKeys()),
      delFiles: (ids) => run('files', 'readwrite', (s) => ids.forEach((id) => s('files').delete(id))),
      // שמירת קובץ ומחיקת החלקים שלו בפעולה אחת (איחוד הקלטה)
      mergeFile: (r, delIds) => run('files', 'readwrite', (s) => { s('files').put(r); delIds.forEach((id) => s('files').delete(id)); }),
      putImgRecs: (list) => run('images', 'readwrite', (s) => list.forEach((r) => s('images').put(r))),
      all: (store) => run(store, 'readonly', (s) => s(store).getAll()),
      putRec: (store, r) => run(store, 'readwrite', (s) => { s(store).put(r); }),
      putRecs: (store, list) => run(store, 'readwrite', (s) => list.forEach((r) => s(store).put(r))), // הכול או כלום
      delRec: (store, key) => run(store, 'readwrite', (s) => { s(store).delete(key); }),
      getThumb: (page) => run('thumbs', 'readonly', (s) => s('thumbs').get(page)).then((r) => (r ? r.blob : null)),
      putThumb: (page, blob) => run('thumbs', 'readwrite', (s) => { s('thumbs').put({ page, blob }); }),
      delThumbs: (pages) => run('thumbs', 'readwrite', (s) => pages.forEach((p) => s('thumbs').delete(p))),
      // מחיקת עמודים: כל הקווים שלהם והתמונה המוקטנת
      delPages: (pages) => run(['strokes', 'images', 'thumbs'], 'readwrite', (s) => {
        for (const name of ['strokes', 'images']) {
          const st = s(name), idx = st.index('page');
          for (const p of pages) {
            const q = idx.getAllKeys(p);
            q.onsuccess = () => q.result.forEach((k) => st.delete(k));
          }
        }
        for (const p of pages) s('thumbs').delete(p);
      }),
      restoreAll: (folders, nbs, strokes, pages, imgs, files) => run(['folders', 'notebooks', 'strokes', 'thumbs', 'images', 'files'], 'readwrite', (s) => {
        folders.forEach((f) => s('folders').put(f));
        nbs.forEach((n) => s('notebooks').put(n));
        strokes.forEach((r) => s('strokes').put(r));
        imgs.forEach((r) => s('images').put(r));
        files.forEach((r) => s('files').put(r));
        pages.forEach((p) => s('thumbs').delete(p));
      }),
      putStrokeRecs: (list) => run('strokes', 'readwrite', (s) => list.forEach((r) => s('strokes').put(r))),
    };
  })();

  let saveChain = Promise.resolve();
  // שמירה שנכשלה: האזהרה נשארת עד שהכתב של העמוד נשמר באמת. pages: עמוד → הקווים שלו (null = העמוד הפתוח), again: פעולות לחזור עליהן
  let saveFail = null;
  function noteSaveFail(fn) {
    const first = !saveFail;
    if (first) saveFail = { pages: new Map(), again: [], wait: 4000 };
    if (curPage && !saveFail.pages.has(curPage)) saveFail.pages.set(curPage, null);
    if (fn) saveFail.again.push(fn);
    if (first) setTimeout(repairSave, saveFail.wait);
  }
  function repairSave() {
    const S = saveFail;
    if (!S) return;
    const later = () => { S.wait = Math.min(60e3, S.wait * 2); setTimeout(repairSave, S.wait); };
    if (busy() || loading) { setTimeout(repairSave, 2000); return; }
    saveChain = saveChain.then(async () => {
      let reopen = false;
      for (const [pid, items] of [...S.pages]) {
        const list = items || (pid === curPage && !loading ? strokes.concat(images) : null);
        if (!list) continue; // העמוד באמצע טעינה: נשאר ברשימה
        if (list.length) await DB.put(list);
        if (items && pid === curPage) reopen = true;
        S.pages.delete(pid);
      }
      if (curNb) await DB.putRec('notebooks', curNb);
      while (S.again.length) { await S.again[0](); S.again.shift(); }
      if (S.pages.size) { later(); return; }
      saveFail = null;
      setStatus('');
      if (reopen && !busy()) { const n = curNb, p = curPage; setTimeout(() => { if (curNb === n && curPage === p && !busy()) openPage(n.id, p); }, 0); }
    }).catch((err) => { console.error(err); later(); });
  }
  // again: אפשר לחזור על הפעולה מאוחר יותר בלי נזק (למשל חלק של הקלטה, עם מזהה משלו)
  function persist(fn, again) {
    // כישלון רגעי (המאגר נסגר ברקע, המערכת עמוסה): ניסיון אחד נוסף באותו מקום בתור. קודם הקו נשאר רק בזיכרון
    const p = saveChain.then(fn).catch((err) => { console.error(err); return new Promise((r) => setTimeout(r, 400)).then(fn); });
    saveChain = p.then(
      () => {},
      (err) => { console.error(err); setStatus('⚠ השמירה נכשלה, מנסה שוב'); noteSaveFail(again && fn); }
    );
    return p;
  }
  function setStatus(t) { $('#status').textContent = t; }

  // ===================== גאומטריית קו =====================
  // נקודות גולמיות: מערך שטוח [x, y, לחץ, ...]. הקו מצויר כאיחוד של עיגולים
  // ו"קפסולות" בין נקודות מוחלקות, כך שהעובי משתנה בצורה רציפה.
  // סוגי קו: felt (עובי אחיד), fountain (לפי לחץ), brush (לחץ + מתחדד בקצוות), pencil (מרקם), hl (מדגש)
  // סוגים שמתחדדים בקצוות: מכחול (חזק), נובע דק (בעדינות)
  const tapers = (type) => type === 'brush' || type === 'fine';
  function brushTL(size, type) { return type === 'fine' ? size * 4 + 5 : size * 6 + 6; } // אורך ההתחדדות בקצוות
  function baseRadius(st, p) {
    switch (st.type) {
      case 'felt': return st.size * 0.45;
      case 'hl': return st.size * 0.5;
      case 'pencil': return st.size * (0.5 + 0.6 * p) * 0.5;
      case 'brush': return st.size * (0.2 + 1.3 * p) * 0.5;
      case 'fine': return st.size * (0.28 + 0.32 * p) * 0.5; // נובע דק: דק יותר, טווח לחץ צר
      default: return st.size * (0.35 + 0.95 * p) * 0.5;
    }
  }
  function radiusAt(st, p, s) {
    const r = baseRadius(st, p);
    if (!tapers(st.type)) return r;
    const tl = Math.max(0.5, Math.min(brushTL(st.size, st.type), st.total * 0.45));
    let f = Math.min(1, s / tl, (st.total - s) / tl);
    if (!(f > 0)) f = 0;
    f = f * (2 - f);
    return r * (st.type === 'fine' ? 0.4 + 0.6 * f : 0.08 + 0.92 * f);
  }

  const A = [0, 0, 0], B = [0, 0, 0], C = [0, 0, 0], D = [0, 0, 0];
  function sp(pts, n, i, o) { // נקודה מוחלקת i
    if (i <= 0 || i >= n - 1) {
      const j = (i <= 0 ? 0 : n - 1) * 3;
      o[0] = pts[j]; o[1] = pts[j + 1]; o[2] = pts[j + 2];
      return;
    }
    const a = (i - 1) * 3, b = i * 3, c = (i + 1) * 3;
    o[0] = 0.25 * pts[a] + 0.5 * pts[b] + 0.25 * pts[c];
    o[1] = 0.25 * pts[a + 1] + 0.5 * pts[b + 1] + 0.25 * pts[c + 1];
    o[2] = 0.25 * pts[a + 2] + 0.5 * pts[b + 2] + 0.25 * pts[c + 2];
  }

  function addDot(path, x, y, r) {
    path.moveTo(x + r, y);
    path.arc(x, y, r, 0, Math.PI * 2);
    path.closePath();
  }

  function addCapsule(path, x1, y1, r1, x2, y2, r2) {
    const dx = x2 - x1, dy = y2 - y1, d = Math.hypot(dx, dy);
    if (d > Math.abs(r1 - r2) + 1e-6) {
      // כיווני המשיקים בעזרת וקטור יחידה (כמו cos/sin של זווית הקו ± הזווית של הפרש הרדיוסים, בלי טריגונומטריה: פי ~2.5 מהר)
      const ux = dx / d, uy = dy / d, ca = (r1 - r2) / d, sa = Math.sqrt(Math.max(0, 1 - ca * ca));
      const c1 = ux * ca - uy * sa, s1 = uy * ca + ux * sa, c2 = ux * ca + uy * sa, s2 = uy * ca - ux * sa;
      const ax1 = x1 + r1 * c1, ay1 = y1 + r1 * s1, bx1 = x2 + r2 * c1, by1 = y2 + r2 * s1;
      const bx2 = x2 + r2 * c2, by2 = y2 + r2 * s2, ax2 = x1 + r1 * c2, ay2 = y1 + r1 * s2;
      const area = (ax1 * by1 - bx1 * ay1) + (bx1 * by2 - bx2 * by1) + (bx2 * ay2 - ax2 * by2) + (ax2 * ay1 - ax1 * ay2);
      // כל תתי-המסלולים באותו כיוון סיבוב כדי שהמילוי יהיה איחוד בלי חורים
      if (area >= 0) { path.moveTo(ax1, ay1); path.lineTo(bx1, by1); path.lineTo(bx2, by2); path.lineTo(ax2, ay2); }
      else { path.moveTo(ax2, ay2); path.lineTo(bx2, by2); path.lineTo(bx1, by1); path.lineTo(ax1, ay1); }
      path.closePath();
    }
    addDot(path, x2, y2, r2);
  }

  // לכמה חלקים לחלק את הקטע B-C (משתמש ב-A,B,C,D): לפי האורך, ובנקודות דלילות גם לפי הפנייה (אחרת אות קטנה יוצאת מצולע)
  function curveSteps(d, len) {
    const steps = Math.max(1, Math.ceil(d / len));
    if (d <= 0.4) return steps;
    const ax = C[0] - A[0], ay = C[1] - A[1], bx = D[0] - B[0], by = D[1] - B[1];
    return Math.max(steps, Math.min(10, Math.ceil(Math.abs(Math.atan2(ax * by - ay * bx, ax * bx + ay * by)) / 0.15)));
  }

  // מקטע i: מנקודה מוחלקת i ל-i+1, בעקומת Catmull-Rom.
  // st = { type, size, arc (אורך מצטבר לכל נקודה, רק למכחול), total }
  function emitSegment(path, pts, n, i, st) {
    sp(pts, n, i - 1, A); sp(pts, n, i, B); sp(pts, n, i + 1, C); sp(pts, n, i + 2, D);
    const d = Math.hypot(C[0] - B[0], C[1] - B[1]);
    const steps = curveSteps(d, 2);
    const ar = st.arc;
    const s0 = ar ? ar[Math.min(i, n - 1)] : 0, s1 = ar ? ar[Math.min(i + 1, n - 1)] : 0;
    let px = B[0], py = B[1], pr = radiusAt(st, B[2], s0);
    for (let k = 1; k <= steps; k++) {
      const t = k / steps, t2 = t * t, t3 = t2 * t;
      const x = 0.5 * (2 * B[0] + (C[0] - A[0]) * t + (2 * A[0] - 5 * B[0] + 4 * C[0] - D[0]) * t2 + (3 * B[0] - A[0] - 3 * C[0] + D[0]) * t3);
      const y = 0.5 * (2 * B[1] + (C[1] - A[1]) * t + (2 * A[1] - 5 * B[1] + 4 * C[1] - D[1]) * t2 + (3 * B[1] - A[1] - 3 * C[1] + D[1]) * t3);
      const r = radiusAt(st, B[2] + (C[2] - B[2]) * t, s0 + (s1 - s0) * t);
      addCapsule(path, px, py, pr, x, y, r);
      px = x; py = y; pr = r;
    }
  }
  function startDot(path, pts, n, st) {
    sp(pts, n, 0, B);
    addDot(path, B[0], B[1], radiusAt(st, B[2], 0));
  }
  function addPoly(path, V) { // מצולע באותו כיוון סיבוב כמו הקפסולות (איחוד בלי חורים)
    let area = 0;
    for (let i = 0; i < V.length; i++) { const a = V[i], b = V[(i + 1) % V.length]; area += a[0] * b[1] - b[0] * a[1]; }
    const W = area >= 0 ? V : V.slice().reverse();
    path.moveTo(W[0][0], W[0][1]);
    for (let i = 1; i < W.length; i++) path.lineTo(W[i][0], W[i][1]);
    path.closePath();
  }
  // צורה (קו / חץ / מלבן / משולש…): קטעים ישרים בלי החלקה, ופינות חדות (בלי זה ההחלקה של כתב היד מעגלת את הפינות)
  function buildShapePath(st) {
    const p = new Path2D(), P = st.pts, n = st.n, r = baseRadius(st, P[2]); // (לא radiusAt: במכחול / נובע דק זה ההתחדדות בהתחלה = דק מאוד)
    addDot(p, P[0], P[1], r);
    for (let i = 0; i < n - 1; i++) addCapsule(p, P[i * 3], P[i * 3 + 1], r, P[i * 3 + 3], P[i * 3 + 4], r);
    const closed = n > 3 && Math.hypot(P[0] - P[(n - 1) * 3], P[1] - P[(n - 1) * 3 + 1]) < 0.01;
    for (let i = closed ? 0 : 1; i < n - 1; i++) {
      const h = i ? i - 1 : n - 2, x = P[i * 3], y = P[i * 3 + 1];
      let ax = x - P[h * 3], ay = y - P[h * 3 + 1], bx = P[i * 3 + 3] - x, by = P[i * 3 + 4] - y;
      const la = Math.hypot(ax, ay), lb = Math.hypot(bx, by);
      if (la < 1e-6 || lb < 1e-6) continue;
      ax /= la; ay /= la; bx /= lb; by /= lb;
      const cr = ax * by - ay * bx, dot = ax * bx + ay * by;
      if (Math.abs(cr) < 0.17 && dot > 0) continue; // כמעט ישר: לא פינה
      const cosHalf = Math.sqrt(Math.max(0, (1 + dot) / 2)); // חצי הפנייה
      if (cosHalf < 1 / 3) continue; // פינה חדה מאוד (ראש חץ): חוד ארוך מדי, נשאר עגול
      const sg = cr > 0 ? 1 : -1; // הצד החיצוני של הפנייה
      const n1 = [ay * sg, -ax * sg], n2 = [by * sg, -bx * sg];
      let mx = n1[0] + n2[0], my = n1[1] + n2[1];
      const ml = Math.hypot(mx, my) || 1, L = r / cosHalf;
      mx = mx / ml * L; my = my / ml * L;
      addPoly(p, [[x, y], [x + n1[0] * r, y + n1[1] * r], [x + mx, y + my], [x + n2[0] * r, y + n2[1] * r]]);
    }
    return p;
  }
  function buildPath(st) {
    if (st.type === 'tape') { const b = tapeBox(st), t = new Path2D(); t.rect(b[0], b[1], b[2] - b[0], b[3] - b[1]); return t; }
    if (st.shape && st.shape.k !== 'ellipse') return buildShapePath(st);
    const p = new Path2D();
    startDot(p, st.pts, st.n, st);
    for (let i = 0; i < st.n - 1; i++) emitSegment(p, st.pts, st.n, i, st);
    return p;
  }

  function makeStroke(rec) {
    const pts = rec.pts instanceof Float32Array ? rec.pts : Float32Array.from(rec.pts);
    const n = pts.length / 3;
    const type = rec.type || 'fountain';
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    for (let i = 0; i < pts.length; i += 3) {
      const x = pts[i], y = pts[i + 1];
      if (x < x0) x0 = x; if (x > x1) x1 = x;
      if (y < y0) y0 = y; if (y > y1) y1 = y;
    }
    let arc = null, total = 0;
    if (tapers(type)) {
      arc = new Float32Array(n);
      for (let i = 1; i < n; i++) arc[i] = arc[i - 1] + Math.hypot(pts[i * 3] - pts[i * 3 - 3], pts[i * 3 + 1] - pts[i * 3 - 2]);
      total = arc[n - 1];
    }
    const pad = rec.size * 1.5;
    // t = מתי הקו נכתב (מילישניות), לניגון ההקלטה מהרגע הזה
    const st = { id: rec.id, page: rec.page, type, color: rec.color, size: rec.size, t: rec.t, pts, n, arc, total, bbox: [x0 - pad, y0 - pad, x1 + pad, y1 + pad], path: null };
    if (rec.g) st.g = rec.g; // חלק מגזיר (העתקת אזור): כל מי שיש לו אותו g באותו עמוד נבחר וזז יחד
    if (validShape(rec.shape)) st.shape = { k: rec.shape.k, p: Array.from(rec.shape.p) }; // צורה: נקודות השליטה (לעריכה אחר כך)
    return st;
  }
  const SHAPE_NPTS = { line: 4, arrow: 4, rect: 4, ellipse: 4, tri: 6, quad: 8 };
  // צורה חופשית מהחזקת העט: pl = קו שבור פתוח (3-8 נקודות), pg = מצולע סגור (5-8 פינות)
  const SHAPE_VAR = { pl: [6, 16], pg: [10, 16] };
  function validShape(s) {
    if (!s || !s.p) return false;
    const n = s.p.length, v = SHAPE_VAR[s.k];
    if (!(v ? n >= v[0] && n <= v[1] && n % 2 === 0 : SHAPE_NPTS[s.k] === n)) return false;
    return Array.prototype.every.call(s.p, (x) => typeof x === 'number' && isFinite(x));
  }

  // ===================== תמונות =====================
  // תמונה בעמוד: מרכז (cx,cy), גודל לפני סיבוב (iw,ih), זווית בכל מעלה (ang, עם כיוון השעון),
  // וחיתוך [שמאל, עליון, ימין, תחתון] בשברים של התמונה המקורית. הקובץ עצמו (blob) נשמר ברשומה.
  function makeImg(r) {
    const crop = Array.isArray(r.crop) && r.crop.length === 4 ? r.crop.slice() : [0, 0, 1, 1];
    let cx = r.cx, cy = r.cy, iw = r.iw, ih = r.ih, ang = r.ang || 0;
    if (typeof cx !== 'number') { // רשומה ישנה: מלבן מוצג (x,y,w,h) + סיבוב ברבעים
      const rot = (((r.rot || 0) % 360) + 360) % 360, odd = rot % 180 !== 0;
      cx = r.x + r.w / 2; cy = r.y + r.h / 2; iw = odd ? r.h : r.w; ih = odd ? r.w : r.h; ang = rot;
    }
    const im = {
      id: r.id, page: r.page, img: true, blob: r.blob, mime: r.mime || (r.blob && r.blob.type) || 'image/png',
      cx, cy, iw, ih, ang: ((ang % 360) + 360) % 360, crop,
    };
    if (r.g) im.g = r.g;
    if (r.ink) im.ink = r.ink; // טקסט שהומר מכתב יד: הכתב המקורי שמור כאן (חזרה לכתב)
    im.corners = [];
    for (const [lx, ly] of [[-iw / 2, -ih / 2], [iw / 2, -ih / 2], [iw / 2, ih / 2], [-iw / 2, ih / 2]]) im.corners.push(...imgWorld(im, lx, ly));
    im.bbox = polyBox(im.corners);
    return im;
  }
  function strokeRec(k) { return { id: k.id, page: k.page, type: k.type, color: k.color, size: k.size, pts: k.pts, t: k.t, shape: k.shape, g: k.g }; }
  function imgRec(k) { return { id: k.id, page: k.page, blob: k.blob, mime: k.mime, cx: k.cx, cy: k.cy, iw: k.iw, ih: k.ih, ang: k.ang, crop: k.crop, ink: k.ink, g: k.g }; }
  // נקודה במערכת של התמונה (ממרכזה, לפני סיבוב) <-> נקודה בדף
  function imgWorld(im, lx, ly) {
    const a = im.ang * Math.PI / 180, c = Math.cos(a), s = Math.sin(a);
    return [im.cx + lx * c - ly * s, im.cy + lx * s + ly * c];
  }
  function imgLocal(im, x, y) {
    const a = im.ang * Math.PI / 180, c = Math.cos(a), s = Math.sin(a), dx = x - im.cx, dy = y - im.cy;
    return [dx * c + dy * s, -dx * s + dy * c];
  }
  const bmpCache = new WeakMap(); // blob -> ImageBitmap / Promise / 'bad'
  function imgBitmap(im) { const v = im.blob && bmpCache.get(im.blob); return v && typeof v === 'object' && !(v instanceof Promise) ? v : null; }
  function decodeImg(im) {
    if (!im.blob) return Promise.resolve(null);
    let v = bmpCache.get(im.blob);
    if (!v) {
      v = createImageBitmap(im.blob).then(
        (b) => { bmpCache.set(im.blob, b); assetReady(); return b; },
        (err) => { console.error(err); bmpCache.set(im.blob, 'bad'); return null; });
      bmpCache.set(im.blob, v);
    }
    return v instanceof Promise ? v : Promise.resolve(v === 'bad' ? null : v);
  }
  function drawImg(ctx, im) {
    const b = imgBitmap(im);
    ctx.globalAlpha = 1;
    ctx.save();
    ctx.translate(im.cx, im.cy);
    ctx.rotate(im.ang * Math.PI / 180);
    if (!b) { decodeImg(im); ctx.fillStyle = 'rgba(128,128,128,0.15)'; ctx.fillRect(-im.iw / 2, -im.ih / 2, im.iw, im.ih); ctx.restore(); return; }
    const c = im.crop, sx = c[0] * b.width, sy = c[1] * b.height, sw = (c[2] - c[0]) * b.width, sh = (c[3] - c[1]) * b.height;
    ctx.imageSmoothingEnabled = true;
    ctx.imageSmoothingQuality = 'medium';
    ctx.drawImage(b, sx, sy, sw, sh, -im.iw / 2, -im.ih / 2, im.iw, im.ih);
    ctx.restore();
  }

  // ===================== רקע PDF (עמוד מיובא) =====================
  // העמוד שומר רק הפניה: { file, n (מספר עמוד), h (גובה ביחידות דף) }. הציור נעשה ב-pdf.js לתמונה
  // ברזולוציה שמתאימה לזום, אחת בכל פעם, ולא בזמן שהעט כותב.
  function baseH(pg) { return pg && pg.bg ? pg.bg.h : PAGE_H0; }
  function pageH(pg) { return (pg && pg.h) || baseH(pg); }
  function pageW(pg) { return (pg && !pg.bg && pg.w > PAGE_W0 && pg.w) || PAGE_W0; } // דף אינסופי: רחב יותר
  let pdfjsP = null;
  function loadPdfjs() {
    if (!pdfjsP) {
      pdfjsP = import('./lib/pdf.min.js').then((m) => { m.GlobalWorkerOptions.workerSrc = 'lib/pdf.worker.min.js'; return m; });
      pdfjsP.catch(() => { pdfjsP = null; });
    }
    return pdfjsP;
  }
  async function fileBytes(id) {
    const r = await DB.getFile(id);
    if (!r || !r.blob) throw new Error('nofile');
    return new Uint8Array(await r.blob.arrayBuffer());
  }
  const pdfDocs = new Map(); // file id -> Promise<PDFDocumentProxy>
  // משחרר PDF מהזיכרון (גם מה-Worker של pdf.js); ייפתח שוב מהמכשיר כשצריך
  function dropPdf(id) {
    const p = pdfDocs.get(id);
    pdfDocs.delete(id);
    if (p) p.then((d) => d && d.destroy && d.destroy()).catch(() => {});
  }
  // לא משחררים: PDF של המחברת הפתוחה, PDF שהיה בשימוש בדקה האחרונה (ייצוא), או שמוחזק (ייבוא באמצע)
  const PDF_KEEP = 3, pdfUsed = new Map(), pdfPin = new Set();
  function getPdf(id) {
    pdfUsed.set(id, Date.now());
    let p = pdfDocs.get(id);
    if (p) { pdfDocs.delete(id); pdfDocs.set(id, p); return p; } // אחרון בשימוש = בסוף
    p = (async () => { const pdfjs = await loadPdfjs(); return pdfjs.getDocument({ data: await fileBytes(id), isEvalSupported: false }).promise; })();
    p.catch(() => { if (pdfDocs.get(id) === p) pdfDocs.delete(id); });
    pdfDocs.set(id, p);
    trimPdfs();
    return p;
  }
  function trimPdfs() {
    if (pdfDocs.size <= PDF_KEEP) return;
    const inUse = new Set();
    for (const nb of [curNb, split && split.nb]) if (nb) for (const pg of nb.pages) if (pg.bg) inUse.add(pg.bg.file);
    for (const id of [...pdfDocs.keys()]) { // הישנים קודם
      if (pdfDocs.size <= PDF_KEEP) break;
      if (!inUse.has(id) && !pdfPin.has(id) && Date.now() - (pdfUsed.get(id) || 0) > 60e3) { dropPdf(id); pdfUsed.delete(id); }
    }
  }
  // תמונת עמוד PDF מלא: עד ~7 מיליון פיקסלים (בערך רזולוציית המסך), עד 6 עמודים בזיכרון.
  // בזום, החלק שעל המסך מצויר חד בנפרד (bgDetail), אז אין צורך בתמונה ענקית של כל העמוד.
  // תמונת PDF שצוירה הופכת ל-ImageBitmap: נטענת לכרטיס הגרפי פעם אחת, במקום להעתיק אותה מחדש בכל פריים של גלילה
  // (קנבס ש-pdf.js צייר עליו עובר לרוב לזיכרון רגיל, וזה גורם לגלילה לפגר אחרי האצבע)
  async function toBitmap(c) {
    if (!window.createImageBitmap) return c;
    try { const b = await createImageBitmap(c); c.width = 0; return b; } catch (e) { return c; }
  }
  function freeBmp(x) { if (!x) return; if (x.close) x.close(); else x.width = 0; }

  const BG_KEEP = 6, bgCache = new Map(), bgQueue = [];
  let bgBusy = false, bgTimer = 0;
  function bgMaxPx(pg) { return Math.max(64, Math.min(4096, Math.sqrt(7e6 * PAGE_W / pg.bg.h))); }
  function bgEntry(pg) {
    const k = pg.bg.file + ':' + pg.bg.n;
    let e = bgCache.get(k);
    if (e) { bgCache.delete(k); bgCache.set(k, e); return e; }
    e = { pg, c: null, w: 0, want: 0, queued: false, err: false, waiters: [] };
    bgCache.set(k, e);
    for (const [kk, x] of bgCache) {
      if (bgCache.size <= BG_KEEP * (split ? 2 : 1)) break;
      if (x !== e && !x.queued && !x.waiters.length) { freeBmp(x.c); bgCache.delete(kk); }
    }
    return e;
  }
  function bgKick(ms) { if (!bgTimer) bgTimer = setTimeout(() => { bgTimer = 0; bgPump(); }, ms); }
  function bgCanvas(pg, px) {
    const e = bgEntry(pg);
    px = Math.min(Math.ceil(px), bgMaxPx(pg));
    if (!e.err && e.w < px * 0.97 && e.want < px) {
      e.want = px;
      if (!e.queued) { e.queued = true; bgQueue.push(e); bgKick(e.c ? 150 : 0); }
    }
    return e.c;
  }
  function bgReady(pg, px) {
    const e = bgEntry(pg);
    bgCanvas(pg, px);
    if (e.err || (e.c && !e.queued)) return Promise.resolve();
    return new Promise((res) => e.waiters.push(res));
  }
  async function bgPump() {
    if (bgBusy || !bgQueue.length) return;
    if (live || penIsDown || gesture || inertia) { bgKick(300); return; } // לא באמצע כתיבה או גלילה (ציור PDF תוקע)
    bgBusy = true;
    const e = bgQueue.shift();
    try {
      const doc = await getPdf(e.pg.bg.file);
      const page = await doc.getPage(e.pg.bg.n);
      const v1 = page.getViewport({ scale: 1 });
      const vp = page.getViewport({ scale: e.want / v1.width });
      const c = document.createElement('canvas');
      c.width = Math.max(1, Math.round(vp.width)); c.height = Math.max(1, Math.round(vp.height));
      const g = c.getContext('2d');
      g.fillStyle = '#fff'; g.fillRect(0, 0, c.width, c.height);
      await page.render({ canvasContext: g, viewport: vp }).promise;
      const bmp = await toBitmap(c);
      freeBmp(e.c);
      e.c = bmp; e.w = bmp.width;
    } catch (err) { console.error(err); e.err = true; }
    e.queued = false;
    bgBusy = false;
    if (!e.err && e.w < e.want * 0.97) { e.queued = true; bgQueue.push(e); }
    else { const w = e.waiters; e.waiters = []; w.forEach((f) => f()); }
    assetReady(e.pg.bg);
    bgPump();
  }
  // vis: התחום הנראה במסך (רק בציור הראשי). אם התמונה של כל העמוד לא חדה מספיק לזום הזה,
  // מציירים מעליה את החלק שעל המסך ברזולוציה מלאה (bgDetail), אחרי שהתנועה נעצרת
  function drawBg(ctx, pg, vis) {
    if (!pg || !pg.bg) return;
    const a = Math.abs(ctx.getTransform().a), px = a * PAGE_W;
    const c = bgCanvas(pg, px);
    ctx.globalAlpha = 1;
    ctx.imageSmoothingEnabled = true;
    if (c) ctx.drawImage(c, 0, 0, PAGE_W, pg.bg.h);
    if (!vis) return;
    const e = bgEntry(pg);
    if (e.err || (c && e.w >= px * 0.97)) return; // התמונה המלאה מספיקה
    const key = pg.bg.file + ':' + pg.bg.n, y1 = Math.min(vis[3], pg.bg.h);
    if (y1 <= vis[1]) return;
    const D = bgDetail;
    if (D && D.key === key && Math.abs(D.a - a) < a * 0.01) {
      ctx.drawImage(D.c, D.x0, D.y0, D.x1 - D.x0, D.y1 - D.y0);
      if (D.x0 <= vis[0] + 1 && D.y0 <= vis[1] + 1 && D.x1 >= vis[2] - 1 && D.y1 >= y1 - 1) return; // מכסה את המסך
    }
    clearTimeout(detailTimer);
    detailTimer = setTimeout(() => renderDetail(pg, key, a, vis[0], vis[1], vis[2], y1), 250);
  }
  let bgDetail = null, detailTimer = 0, detailTask = null;
  async function renderDetail(pg, key, a, x0, y0, x1, y1) {
    if (live || penIsDown || gesture || inertia) { detailTimer = setTimeout(() => renderDetail(pg, key, a, x0, y0, x1, y1), 300); return; }
    if (curPg() !== pg || Math.abs(view.s * dpr - a) > a * 0.01) return; // התצוגה כבר השתנתה
    // קצת שוליים מסביב, כדי שגלילה קטנה לא תצריך ציור חדש
    const mx = (x1 - x0) * 0.15, my = (y1 - y0) * 0.15;
    x0 = Math.max(0, x0 - mx); y0 = Math.max(0, y0 - my); x1 = Math.min(PAGE_W, x1 + mx); y1 = Math.min(pg.bg.h, y1 + my);
    if (detailTask) { try { detailTask.cancel(); } catch (err) { /* ignore */ } }
    try {
      const doc = await getPdf(pg.bg.file), page = await doc.getPage(pg.bg.n);
      const v1 = page.getViewport({ scale: 1 }), vp = page.getViewport({ scale: a * PAGE_W / v1.width });
      const c = document.createElement('canvas');
      c.width = Math.max(1, Math.ceil((x1 - x0) * a)); c.height = Math.max(1, Math.ceil((y1 - y0) * a));
      const g = c.getContext('2d');
      g.fillStyle = '#fff'; g.fillRect(0, 0, c.width, c.height);
      const task = page.render({ canvasContext: g, viewport: vp, transform: [1, 0, 0, 1, -x0 * a, -y0 * a] });
      detailTask = task;
      await task.promise;
      if (detailTask !== task) return;
      detailTask = null;
      const x1n = x0 + c.width / a, y1n = y0 + c.height / a, bmp = await toBitmap(c);
      if (bgDetail) freeBmp(bgDetail.c);
      bgDetail = { key, a, x0, y0, x1: x1n, y1: y1n, c: bmp };
      requestRender();
    } catch (err) { if (!err || err.name !== 'RenderingCancelledException') console.error(err); }
  }
  // רקע / תמונה מוכנים: מציירים מחדש
  // bg = עמוד PDF שסיים להיטען: זורקים רק את התמונות של העמודים עם הרקע הזה (קודם: של כל העמודים השכנים,
  // ובמחברת PDF הם נבנו מחדש כל הזמן בגלילה)
  let assetRaf = 0, assetAll = false;
  const assetBgs = new Set();
  function assetReady(bg) {
    if (bg) assetBgs.add(bg.file + ':' + bg.n); else assetAll = true;
    if (assetRaf) return;
    assetRaf = requestAnimationFrame(() => {
      assetRaf = 0;
      const all = assetAll, keys = new Set(assetBgs);
      assetAll = false; assetBgs.clear();
      const drop = () => {
        for (const [id, o] of others) {
          const pg = all ? null : curNb && curNb.pages.find((p) => p.id === id);
          if (all || (pg && pg.bg && keys.has(pg.bg.file + ':' + pg.bg.n))) freeOther(o);
        }
        const cp = curPg();
        if (all || (cp && cp.bg && keys.has(cp.bg.file + ':' + cp.bg.n))) invalidateCache();
      };
      drop();
      requestRender();
      if (split) { withSide(drop); scheduleSide(); }
    });
  }

  let lastId = 0;
  function newId() {
    let id = Date.now() * 100;
    if (id <= lastId) id = lastId + 1;
    lastId = id;
    return id;
  }

  // ===================== סגנון דיו =====================
  // עיפרון: מילוי במרקם גרגירי בצבע הקו (גרגר בגודל פיקסל מסך, לא תלוי בזום)
  const patCache = new WeakMap();
  function hexRgb(c) {
    const m = /^#?([0-9a-f]{6})$/i.exec(c);
    const v = m ? parseInt(m[1], 16) : 0;
    return [(v >> 16) & 255, (v >> 8) & 255, v & 255];
  }
  function pencilPattern(ctx, color) {
    let m = patCache.get(ctx);
    if (!m) { m = new Map(); patCache.set(ctx, m); }
    let pat = m.get(color);
    if (!pat) {
      const c = document.createElement('canvas');
      c.width = c.height = 64;
      const g = c.getContext('2d'), img = g.createImageData(64, 64), [r, gg, b] = hexRgb(color);
      let seed = 1234567;
      const rnd = () => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x7fffffff; };
      for (let i = 0; i < img.data.length; i += 4) {
        const v = rnd();
        img.data[i] = r; img.data[i + 1] = gg; img.data[i + 2] = b;
        img.data[i + 3] = v < 0.5 ? 235 : v < 0.75 ? 150 : v < 0.88 ? 70 : 0;
      }
      g.putImageData(img, 0, 0);
      pat = ctx.createPattern(c, 'repeat');
      m.set(color, pat);
    }
    const a = ctx.getTransform().a || 1, q = dpr / a;
    if (pat.setTransform) pat.setTransform(new DOMMatrix([q, 0, 0, q, 0, 0]));
    return pat;
  }
  // דף כהה: דיו שחור/אפור כהה מוצג בהיר (רק בתצוגה, הצבע השמור לא משתנה)
  let inkDark = false;
  const darkMap = new Map();
  function shownColor(c) {
    if (!inkDark) return c;
    let m = darkMap.get(c);
    if (m === undefined) {
      const [r, g, b] = hexRgb(c), mx = Math.max(r, g, b), mn = Math.min(r, g, b), l = (mx + mn) / 510;
      if (mx - mn < 48 && l < 0.45) {
        const v = Math.round(236 - l * 200).toString(16).padStart(2, '0');
        m = '#' + v + v + v;
      } else m = c;
      darkMap.set(c, m);
    }
    return m;
  }
  function applyInk(ctx, st) {
    const c = shownColor(st.color);
    if (st.type === 'tape') { ctx.globalAlpha = 0.55; ctx.fillStyle = c; } // בזמן הציור: רואים מה מכסים
    else if (st.type === 'hl') { ctx.globalAlpha = HL_ALPHA; ctx.fillStyle = c; }
    else { ctx.globalAlpha = 1; ctx.fillStyle = st.type === 'pencil' ? pencilPattern(ctx, c) : c; }
  }
  // סרט הסתרה (להוראה): מלבן אטום שמסתיר את מה שמתחתיו. נשמר כמו כל קו (type 'tape'), כך שביטול, לאסו, גיבוי והעתקה עובדים.
  // הקשה מגלה / מסתירה. מה שגלוי נשמר רק בזיכרון: בפתיחה הבאה של האפליקציה הכול שוב מוסתר.
  const TAPE_COLORS = [['#f2c14e', 'צהוב'], ['#f2a0b5', 'ורוד'], ['#8fcf9f', 'ירוק'], ['#8bb8f0', 'כחול'], ['#c3a6e8', 'סגול'], ['#a3a3a3', 'אפור']], tapeOpen = new Set();
  const tapeBox = (st) => (st.shape ? polyBox(st.shape.p) : st.bbox);
  const inBox = (b, x, y) => x >= b[0] && x <= b[2] && y >= b[1] && y <= b[3];
  const tapeShut = (st) => st.type === 'tape' && !tapeOpen.has(st.id);
  function drawInk(ctx, st) {
    if (!st.path) st.path = buildPath(st);
    if (st.type === 'tape') {
      const open = tapeOpen.has(st.id);
      ctx.fillStyle = ctx.strokeStyle = shownColor(st.color);
      ctx.globalAlpha = open ? 0.1 : 1;
      ctx.fill(st.path);
      if (open) { // גלוי: רק מסגרת מקווקוות, כדי לדעת איפה להקיש כדי להסתיר שוב
        ctx.globalAlpha = 0.9; ctx.lineWidth = 1.5;
        ctx.setLineDash([7, 5]); ctx.stroke(st.path); ctx.setLineDash([]);
      }
      ctx.globalAlpha = 1;
      return;
    }
    applyInk(ctx, st);
    ctx.fill(st.path);
  }

  // ===================== ציור =====================
  function setWorld(ctx, v) { ctx.setTransform(dpr * v.s, 0, 0, dpr * v.s, dpr * v.ox, dpr * v.oy); }

  function fillWorld(ctx, path, st) {
    setWorld(ctx, rendered);
    ctx.save();
    ctx.beginPath(); ctx.rect(0, 0, PAGE_W, PAGE_H); ctx.clip();
    applyInk(ctx, st);
    ctx.fill(path);
    ctx.restore();
  }

  let overlayDirty = false;
  function clearOverlay() {
    if (!overlayDirty) return;
    octx.setTransform(1, 0, 0, 1, 0, 0);
    octx.clearRect(0, 0, overC.width, overC.height);
    overlayDirty = false;
  }

  // רקע הדף לפי הסוג (ריק / שורות / משבצות), בתחום הנראה בלבד
  // גודל משבצת לכל עמוד (pg.gs ביחידות דף; ריק = 25 = ~5.25 מ"מ ב-A4)
  const validGs = (v) => typeof v === 'number' && v >= 8 && v <= 120 && isFinite(v);
  const gsOf = (pg) => (pg && validGs(pg.gs) ? pg.gs : GRID);
  function drawPaper(ctx, type, dark, lw, vx0, vy0, vx1, vy1, gs) {
    const G = gs || GRID;
    const P = dark ? PAPER.dark : PAPER.light;
    ctx.globalAlpha = 1;
    ctx.fillStyle = P.page;
    ctx.fillRect(0, 0, PAGE_W, PAGE_H);
    if (type === 'blank') return;
    ctx.lineWidth = lw;
    ctx.beginPath();
    const x0 = Math.max(0, vx0), x1 = Math.min(PAGE_W, vx1), y0 = Math.max(0, vy0), y1 = Math.min(PAGE_H, vy1);
    if (type === 'eng') {
      const lines = (step, major) => {
        ctx.beginPath();
        for (let x = Math.ceil(x0 / step) * step; x <= x1; x += step) {
          if (x <= 0 || x >= PAGE_W || (!major && x % ENG_MAJOR === 0)) continue;
          ctx.moveTo(x, y0); ctx.lineTo(x, y1);
        }
        for (let y = Math.ceil(y0 / step) * step; y <= y1; y += step) {
          if (y <= 0 || y >= PAGE_H || (!major && y % ENG_MAJOR === 0)) continue;
          ctx.moveTo(x0, y); ctx.lineTo(x1, y);
        }
      };
      lines(ENG_MINOR, false); ctx.strokeStyle = P.engMinor; ctx.lineWidth = lw; ctx.stroke();
      lines(ENG_MAJOR, true); ctx.strokeStyle = P.engMajor; ctx.lineWidth = lw * 1.5; ctx.stroke();
      return;
    }
    if (type === 'cornell') {
      for (let y = LINE_TOP + Math.max(0, Math.ceil((vy0 - LINE_TOP) / LINE_GAP)) * LINE_GAP; y <= vy1 && y < PAGE_H - 30; y += LINE_GAP) {
        ctx.moveTo(x0, y); ctx.lineTo(x1, y);
      }
      ctx.strokeStyle = P.line;
      ctx.stroke();
      ctx.beginPath();
      ctx.moveTo(0, LINE_TOP - LINE_GAP); ctx.lineTo(PAGE_W, LINE_TOP - LINE_GAP); // כותרת
      ctx.moveTo(CORNELL_X, LINE_TOP - LINE_GAP); ctx.lineTo(CORNELL_X, PAGE_H - 270);  // עמודת הערות
      ctx.moveTo(0, PAGE_H - 270); ctx.lineTo(PAGE_W, PAGE_H - 270);                      // סיכום
      ctx.strokeStyle = P.div;
      ctx.lineWidth = lw * 2;
      ctx.stroke();
      return;
    }
    if (type === 'lines') {
      for (let y = LINE_TOP + Math.max(0, Math.ceil((vy0 - LINE_TOP) / LINE_GAP)) * LINE_GAP; y <= vy1 && y < PAGE_H - 30; y += LINE_GAP) {
        ctx.moveTo(x0, y); ctx.lineTo(x1, y);
      }
      ctx.strokeStyle = P.line;
      ctx.stroke();
      if (MARGIN_X >= vx0 && MARGIN_X <= vx1) {
        ctx.beginPath();
        ctx.moveTo(MARGIN_X, Math.max(0, vy0)); ctx.lineTo(MARGIN_X, Math.min(PAGE_H, vy1));
        ctx.strokeStyle = P.margin;
        ctx.stroke();
      }
      return;
    }
    for (let x = Math.ceil(vx0 / G) * G; x <= vx1; x += G) {
      if (x <= 0 || x >= PAGE_W) continue;
      ctx.moveTo(x, vy0); ctx.lineTo(x, vy1);
    }
    for (let y = Math.ceil(vy0 / G) * G; y <= vy1; y += G) {
      if (y <= 0 || y >= PAGE_H) continue;
      ctx.moveTo(vx0, y); ctx.lineTo(vx1, y);
    }
    ctx.strokeStyle = P.grid;
    ctx.stroke();
  }

  // דף + קווים, בתחום הנראה בלבד
  function drawPage(ctx, gridLW, vx0, vy0, vx1, vy1) {
    drawPaper(ctx, curType, settings.dark, gridLW, vx0, vy0, vx1, vy1, gsOf(curPg()));
    drawBg(ctx, curPg(), ctx === mctx && !sideDraw ? [vx0, vy0, vx1, vy1] : null);
    ctx.save();
    ctx.beginPath(); ctx.rect(0, 0, PAGE_W, PAGE_H); ctx.clip();
    const vis = (b) => !(b[2] < vx0 || b[0] > vx1 || b[3] < vy0 || b[1] > vy1);
    for (const im of images) {
      if (renderHide && renderHide.has(im.id)) continue;
      if (vis(im.bbox)) drawImg(ctx, im);
    }
    for (const st of strokes) {
      if (renderHide && renderHide.has(st.id)) continue;
      if (vis(st.bbox)) drawInk(ctx, st);
    }
    if (renderExtra) for (const st of renderExtra) if (vis(st.bbox)) drawInk(ctx, st);
    ctx.restore();
  }

  function drawDesk(ctx, s) {
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.globalAlpha = 1;
    ctx.fillStyle = settings.dark ? PAPER.dark.desk : PAPER.light.desk;
    ctx.fillRect(0, 0, ctx.canvas.width, ctx.canvas.height);
    setWorld(ctx, view);
    ctx.fillStyle = 'rgba(0,0,0,0.10)';
    ctx.fillRect(2 / s, 3 / s, PAGE_W, PAGE_H);
  }

  // ===================== גלילה רציפה בין עמודים (אופציה בתפריט) =====================
  // העמוד הפעיל (curPage) נשאר במערכת הצירים הרגילה; שאר העמודים מצוירים מעליו/מתחתיו לקריאה,
  // ונגיעה בעט בעמוד אחר (או גלילה אליו) הופכת אותו לפעיל בלי שהמסך זז.
  const GAP = 30;
  let others = new Map(); // (מתחלף עם הצד השני במסך מפוצל) id -> { strokes, cache }
  // שחרור התמונה של עמוד שכן מיד (באנדרואיד הזיכרון של קנבס משתחרר רק כשהגודל מתאפס). לא את התמונה שמוצגת עכשיו
  function freeOther(info) {
    if (!info) return;
    if (info.cache && info.cache !== cache) info.cache.width = 0;
    info.cache = null;
  }
  function dropOther(id) { freeOther(others.get(id)); others.delete(id); }
  function clearOthers() { for (const o of others.values()) freeOther(o); others.clear(); }
  const contOn = () => !!(settings.continuous && curNb && !loading);
  function withH(h, fn, w) {
    const sv = PAGE_H, sw = PAGE_W; PAGE_H = h; PAGE_W = w || PAGE_W0;
    try { return fn(); } finally { PAGE_H = sv; PAGE_W = sw; }
  }
  function stackPages() {
    const out = [];
    let y = 0, cur = 0;
    for (const pg of curNb.pages) {
      const h = pg.id === curPage ? PAGE_H : pageH(pg), w = pg.id === curPage ? PAGE_W : pageW(pg);
      out.push({ pg, y, h, w });
      if (pg.id === curPage) cur = y;
      y += h + GAP;
    }
    for (const o of out) o.rel = o.y - cur;
    return out;
  }
  function loadOther(id) {
    if (others.has(id)) return;
    const info = { strokes: null, images: [], cache: null }, map = others;
    map.set(id, info);
    saveChain.then(() => Promise.all([DB.load(id), DB.loadImgs(id)])).then(([recs, ims]) => {
      if (map.get(id) !== info) return;
      info.images = ims.map(makeImg);
      info.strokes = recs.map(makeStroke);
      if (map !== others) { scheduleSide(); return; }
      requestRender();
      scheduleWarm(300);
    }).catch((err) => { console.error(err); map.delete(id); });
  }
  // העמודים השכנים נטענים מראש, והתמונה שלהם מוכנה ברגעים שקטים (לא באמצע גלילה, אז הגלילה לא נתקעת)
  function preloadNeighbors() {
    const i = curNb.pages.findIndex((p) => p.id === curPage);
    for (const j of [i + 1, i - 1]) { const p = curNb.pages[j]; if (p && p.id !== curPage && !others.has(p.id)) loadOther(p.id); }
  }
  let warmTimer = 0;
  function scheduleWarm(ms) { if (!warmTimer) warmTimer = setTimeout(warmOthers, ms); }
  function warmOthers() {
    warmTimer = 0;
    if (!contOn()) return;
    if (live || penIsDown || gesture) { scheduleWarm(300); return; }
    // בתנופה (האצבע כבר למעלה): רק עמוד שנראה במסך ועוד אין לו תמונה מוכנה. בנייה אחת עדיפה על ציור כל הקווים בכל פריים
    const onScreen = inertia ? (o) => o.rel < (H - view.oy) / view.s && o.rel + o.h > -view.oy / view.s : null;
    const cur = curNb.pages.findIndex((p) => p.id === curPage);
    const list = stackPages().filter((o) => o.pg.id !== curPage)
      .sort((a, b) => Math.abs(curNb.pages.indexOf(a.pg) - cur) - Math.abs(curNb.pages.indexOf(b.pg) - cur));
    for (const o of list) {
      if (onScreen && !onScreen(o)) continue;
      const info = others.get(o.pg.id);
      if (info && info.strokes && !info.cache) { otherCache(o, info); scheduleWarm(inertia ? 150 : 80); return; } // אחד בכל פעם
    }
  }
  const otherScale = (h) => Math.min(1, 4096 / h);
  function otherCache(o, info) {
    if (info.cache) return info.cache;
    const cs = Math.min(otherScale(o.h), 4096 / o.w), c = document.createElement('canvas');
    c.width = Math.ceil(o.w * cs); c.height = Math.ceil(o.h * cs);
    const g = c.getContext('2d');
    g.setTransform(cs, 0, 0, cs, 0, 0);
    withH(o.h, () => {
      drawPaper(g, o.pg.type, settings.dark, dpr / cs, 0, 0, PAGE_W, o.h, gsOf(o.pg));
      drawBg(g, o.pg);
      g.save(); g.beginPath(); g.rect(0, 0, PAGE_W, o.h); g.clip();
      for (const im of info.images) drawImg(g, im);
      for (const st of info.strokes) drawInk(g, st);
      g.restore();
    }, o.w);
    info.cache = c;
    return c;
  }
  function drawOthers(ctx, s, fast) {
    if (!contOn()) return;
    preloadNeighbors();
    const vy0 = -view.oy / s, vy1 = (H - view.oy) / s;
    const vx0 = Math.max(0, -view.ox / s);
    for (const o of stackPages()) {
      if (o.pg.id === curPage || o.rel > vy1 || o.rel + o.h < vy0) continue;
      const vx1 = Math.min(o.w, (W - view.ox) / s);
      if (!others.has(o.pg.id)) loadOther(o.pg.id);
      const info = others.get(o.pg.id);
      setWorld(ctx, view);
      ctx.translate(0, o.rel);
      ctx.globalAlpha = 1;
      ctx.fillStyle = 'rgba(0,0,0,0.10)';
      ctx.fillRect(2 / s, 3 / s, o.w, o.h);
      // בתנועה: מהתמונה המוכנה. אם עוד אין, מציירים רק את החלק שעל המסך (ולא בונים תמונה של כל העמוד באמצע הגלילה)
      // גם בציור הרגיל, כשהתמונה המוכנה חדה מספיק לזום הזה (זום רחוק): לא לצייר את כל הקווים בכל פריים
      if (info.strokes && info.cache && (fast || s * dpr <= (info.cache.width / o.w) * 1.25)) { ctx.imageSmoothingEnabled = true; ctx.drawImage(info.cache, 0, 0, o.w, o.h); continue; }
      if (info.strokes && !info.cache) scheduleWarm(400);
      const ly0 = Math.max(0, vy0 - o.rel), ly1 = Math.min(o.h, vy1 - o.rel);
      withH(o.h, () => {
        drawPaper(ctx, o.pg.type, settings.dark, 1 / s, vx0, ly0, vx1, ly1, gsOf(o.pg));
        drawBg(ctx, o.pg);
        if (!info.strokes) return;
        ctx.save(); ctx.beginPath(); ctx.rect(0, 0, PAGE_W, o.h); ctx.clip();
        for (const im of info.images) { const b = im.bbox; if (!(b[2] < vx0 || b[0] > vx1 || b[3] < ly0 || b[1] > ly1)) drawImg(ctx, im); }
        for (const st of info.strokes) { const b = st.bbox; if (!(b[2] < vx0 || b[0] > vx1 || b[3] < ly0 || b[1] > ly1)) drawInk(ctx, st); }
        ctx.restore();
      }, o.w);
    }
    setWorld(ctx, view);
  }
  function pruneOthers() {
    const i = curNb.pages.findIndex((p) => p.id === curPage);
    for (const id of [...others.keys()]) {
      const j = curNb.pages.findIndex((p) => p.id === id);
      if (j < 0 || Math.abs(j - i) > 2) dropOther(id);
    }
  }
  // הופך עמוד אחר לפעיל; התצוגה מתוקנת כך שהמסך לא זז
  function setActive(id) {
    if (!contOn() || busy() || id === curPage) return false;
    const info = others.get(id), o = stackPages().find((x) => x.pg.id === id);
    if (!info || !info.strokes || !o) return false;
    clearSelection();
    saveCurThumb();
    // העמוד שעוזבים: מקבל תמונה מוקטנת מהתמונה השמורה (העתקה מהירה, במקום לצייר את כל העמוד מחדש)
    let keep = null;
    if (cacheValid && cache) {
      const cs = Math.min(otherScale(PAGE_H), 4096 / PAGE_W);
      keep = document.createElement('canvas');
      keep.width = Math.ceil(PAGE_W * cs); keep.height = Math.ceil(PAGE_H * cs);
      const kg = keep.getContext('2d');
      kg.imageSmoothingEnabled = true;
      kg.drawImage(cache, 0, 0, keep.width, keep.height);
    }
    others.set(curPage, { strokes, images, cache: keep });
    others.delete(id);
    const pg = o.pg;
    curPage = pg.id; curType = pg.type; PAGE_H = pageH(pg); PAGE_W = pageW(pg); strokes = info.strokes; images = info.images; pageDirty = false;
    settings.page = pg.id; saveSettings();
    if (curNb.last !== pg.id) { curNb.last = pg.id; saveRec('notebooks', curNb); }
    const h = historyFor(pg.id);
    undoStack = h.u; redoStack = h.r;
    updateUndoUI();
    view.oy += o.rel * view.s;
    for (const L of laserPts) for (let i = 1; i < L.length; i += 2) L[i] -= o.rel; // סימוני המצביע נשארים באותו מקום במסך
    invalidateCache();
    // בינתיים התמונה המוכנה של העמוד החדש משמשת לתנועה; תמונה חדה נבנית ברגע שקט
    if (info.cache) { cache = info.cache; cacheScale = info.cache.width / PAGE_W; cacheValid = true; cacheLow = true; scheduleCache(); }
    pruneOthers(); updatePageUI();
    if (!pagesPanel.hidden) renderPagesPanel();
    render();
    return true;
  }
  // בסוף גלילה: העמוד שבמרכז המסך הופך לפעיל (וגם מספר העמוד בסרגל מתעדכן)
  function followScroll() {
    if (!contOn() || busy()) return;
    const cy = (H / 2 - view.oy) / view.s;
    if (cy >= -GAP / 2 && cy <= PAGE_H + GAP / 2) return;
    for (const o of stackPages()) {
      if (o.pg.id !== curPage && cy >= o.rel - GAP / 2 && cy <= o.rel + o.h + GAP / 2) {
        if (!setActive(o.pg.id)) { loadOther(o.pg.id); setTimeout(followScroll, 300); }
        return;
      }
    }
  }

  // ציור מלא וחד של מה שעל המסך
  function render() {
    if (raf) { cancelAnimationFrame(raf); raf = 0; }
    if (fastRaf) { cancelAnimationFrame(fastRaf); fastRaf = 0; }
    const t0 = performance.now();
    const ctx = mctx, s = view.s, ox = view.ox, oy = view.oy;
    // שכבת "כתיבה מהירה": הסתרה / הצגה שלה מהבהבת בטאבלט, ולכן היא מוצגת כמעט תמיד ומקבלת העתק של כל ציור
    // רגוע של הדף (אחרי שרבוט, ביטול, הרמת העט...). מוסתרת רק בזמן תנועה (גלילה / זום / תנופה), שם זה לא מורגש,
    // ומוצגת שוב בציור שבסוף התנועה — כך שבתחילת כתיבה היא כבר מוצגת ואין החלפה
    // גם באמצע קו: אם הדף צויר מחדש (רקע PDF / תמונה שסיימו להיטען), השכבה מתעדכנת ולא נשארת עם הדף הישן
    const moving = !!(gesture || inertia);
    if (moving) inkStale();
    drawDesk(ctx, s);
    drawOthers(ctx, s, false);
    const vx0 = Math.max(0, -ox / s), vy0 = Math.max(0, -oy / s);
    const vx1 = Math.min(PAGE_W, (W - ox) / s), vy1 = Math.min(PAGE_H, (H - oy) / s);
    if (vx1 > vx0 && vy1 > vy0) {
      drawPage(ctx, 1 / s, vx0, vy0, vx1, vy1);
      if (live && live.n && live.type !== 'hl' && !live.shaped) { // מדגש בזמן כתיבה מצויר בשכבה העליונה
        const p = new Path2D();
        startDot(p, live.pts, live.n, live);
        for (let i = 0; i < live.next; i++) emitSegment(p, live.pts, live.n, i, live);
        ctx.save();
        ctx.beginPath(); ctx.rect(0, 0, PAGE_W, PAGE_H); ctx.clip();
        applyInk(ctx, live);
        ctx.fill(p);
        ctx.restore();
      }
    }
    if (ictx && !moving) {
      ictx.setTransform(1, 0, 0, 1, 0, 0);
      ictx.globalAlpha = 1;
      if (mainC.width && mainC.height) ictx.drawImage(mainC, 0, 0); // קנבס בגודל 0 (האפליקציה עוד נפתחת) זורק שגיאה
      inkC.style.visibility = 'visible';
    }
    rendered = { s, ox, oy };
    fromCache = false;
    lastRenderAt = performance.now();
    lastRenderMs = lastRenderAt - t0;
    if (sel) drawSelOverlay();
    else if (shapeEdit) drawShapeHandles();
    laserRedraw();
  }

  // תמונה של הדף כולו, להזזה וזום חלקים (מציירים ממנה בזמן תנועה, ובסוף ציור חד)
  let cache = null, cacheValid = false, cacheScale = 1, cacheTimer = 0, fromCache = false, fastRaf = 0, cacheLow = false;
  function buildCache() {
    const cs = Math.min(4096 / PAGE_H, 4096 / PAGE_W, Math.sqrt(12e6 / (PAGE_W * PAGE_H)), Math.max(1, fitScale() * dpr * 1.25));
    if (cacheLow) { cache = null; cacheLow = false; } // התמונה הזמנית שייכת עכשיו לעמוד אחר: לא מציירים עליה
    if (!cache) cache = document.createElement('canvas');
    const w = Math.ceil(PAGE_W * cs), h = Math.ceil(PAGE_H * cs);
    if (cache.width !== w || cache.height !== h) { cache.width = w; cache.height = h; }
    cacheScale = cs;
    const c = cache.getContext('2d');
    c.setTransform(cs, 0, 0, cs, 0, 0);
    drawPage(c, dpr / cs, 0, 0, PAGE_W, PAGE_H);
    cacheValid = true;
  }
  function cacheAdd(st) {
    if (!cacheValid) return;
    const c = cache.getContext('2d');
    c.setTransform(cacheScale, 0, 0, cacheScale, 0, 0);
    c.save();
    c.beginPath(); c.rect(0, 0, PAGE_W, PAGE_H); c.clip();
    drawInk(c, st);
    c.restore();
  }
  function invalidateCache() { cacheValid = false; scheduleCache(); }
  function scheduleCache() {
    clearTimeout(cacheTimer);
    cacheTimer = setTimeout(() => {
      if (cacheValid && !cacheLow) return;
      if (live || eraseState || lassoLive || selDrag || gesture || inertia || shapeLive || laserLive || penIsDown ||
        performance.now() - lastPenAt < 1200) { scheduleCache(); return; } // לא ברווח קצר בין שני קווים (מצייר את כל הדף = תקיעה)
      buildCache();
    }, 700);
  }
  function drawFromCache() {
    fastRaf = 0;
    inkStale();
    if (!cacheValid) buildCache();
    const ctx = mctx, s = view.s;
    drawDesk(ctx, s);
    drawOthers(ctx, s, true);
    ctx.imageSmoothingEnabled = true;
    ctx.drawImage(cache, 0, 0, PAGE_W, PAGE_H);
    rendered = { s, ox: view.ox, oy: view.oy };
    fromCache = true;
    if (sel) drawSelOverlay();
    else if (shapeEdit) drawShapeHandles();
    laserRedraw();
  }

  function requestRender() {
    if (fastRaf) { cancelAnimationFrame(fastRaf); fastRaf = 0; }
    if (!raf) raf = requestAnimationFrame(() => { raf = 0; render(); });
  }
  function ensureRendered() {
    if (raf || fastRaf || fromCache || rendered.s !== view.s || rendered.ox !== view.ox || rendered.oy !== view.oy) render();
  }

  // בזמן גלילה/זום: אם ציור מלא מהיר, מציירים מלא כל פריים; אחרת מציירים מהתמונה השמורה
  // בזמן תנועת אצבע/תנופה: מהתמונה השמורה (ציור אחד לכרטיס הגרפי) אם היא מוכנה ולא מטושטשת מדי בזום הזה.
  // הזמן שהכרטיס הגרפי מבזבז על ציור כל הקווים לא נמדד ב-JS, ולכן לא סומכים רק על lastRenderMs.
  function viewChanged() {
    const moving = !!(gesture || inertia);
    const cacheOk = cacheValid && view.s * dpr <= cacheScale * 1.6;
    if (lastRenderMs < 8 && !(moving && cacheOk)) { requestRender(); return; }
    if (moving && !cacheValid) { requestRender(); return; } // לא בונים תמונה באמצע תנועה
    if (raf) { cancelAnimationFrame(raf); raf = 0; }
    if (!fastRaf) fastRaf = requestAnimationFrame(drawFromCache);
  }

  // ===================== תצוגה (זום וגלילה) =====================
  function fitScale() { return (W - 2 * MARGIN) / PAGE_W0; }
  // דף אינסופי: אפשר להקטין עד שכל הדף נראה
  function minScale() { return Math.min(fitScale(), (W - 2 * MARGIN) / PAGE_W, (H - 2 * MARGIN) / PAGE_H); }
  function maxScale() { return fitScale() * 6; }
  function clampScale(s) { return Math.max(minScale(), Math.min(maxScale(), s)); }
  function clampView() {
    const pw = PAGE_W * view.s, ph = PAGE_H * view.s;
    if (pw + 2 * MARGIN <= W) view.ox = (W - pw) / 2;
    else view.ox = Math.max(W - pw - MARGIN, Math.min(MARGIN, view.ox));
    // בגלילה רציפה הגבולות הם של כל העמודים יחד
    let top = 0, bottom = PAGE_H;
    if (contOn()) { const sp = stackPages(), l = sp[sp.length - 1]; top = sp[0].rel; bottom = l.rel + l.h; }
    const th = (bottom - top) * view.s;
    if (ph + 2 * MARGIN <= H && th === ph) view.oy = (H - ph) / 2;
    else if (th + 2 * MARGIN <= H) view.oy = (H - th) / 2 - top * view.s;
    else view.oy = Math.max(H - bottom * view.s - MARGIN, Math.min(MARGIN - top * view.s, view.oy));
  }
  function fitWidth() {
    view.s = fitScale(); view.ox = MARGIN; view.oy = MARGIN;
    clampView();
  }

  // fromBar: גובה הסרגל השתנה (שורה שנייה נוספה/ירדה): הדף נשאר בדיוק באותו מקום במסך, בלי קפיצה
  // fromBar === 'split': המסך התפצל / חזר / הקו זז: הזום משתנה יחד עם הרוחב
  function resize(fromBar) {
    placeSplit();
    const r = stage.getBoundingClientRect(), oldTop = stageTop, oldW = W;
    if (!r.width || !r.height) return; // המסך עוד לא קיבל גודל (הפעלה): יגיע אירוע resize נוסף
    let cx = 0, cy = 0;
    if (!firstLayout) { cx = (W / 2 - view.ox) / view.s; cy = (H / 2 - view.oy) / view.s; }
    W = r.width; H = r.height; stageLeft = r.left; stageTop = r.top;
    dpr = window.devicePixelRatio || 1;
    // גודל הקנבסים רק אם באמת השתנה: איפוס מוחק אותם, ושכבת "כתיבה מהירה" (אטומה) נעשית שחורה לרגע
    const cw = Math.round(W * dpr), ch = Math.round(H * dpr);
    if (mainC.width !== cw || mainC.height !== ch) {
      for (const c of [mainC, overC, inkC]) { c.width = cw; c.height = ch; }
      if (ictx) inkC.style.visibility = 'hidden'; // באמצע כתיבה: ממשיכים על הקנבס הראשי (שם הכול כבר מצויר)
      overlayDirty = false;
    } else { overlayDirty = true; clearOverlay(); }
    invalidateCache();
    if (firstLayout) { fitWidth(); firstLayout = false; }
    else if (fromBar === true) { view.s = clampScale(view.s); view.oy -= r.top - oldTop; clampView(); }
    else if (fromBar === 'split') refit(oldW);
    else {
      view.s = clampScale(view.s);
      view.ox = W / 2 - cx * view.s; view.oy = H / 2 - cy * view.s;
      clampView();
    }
    render();
    if (split) sizeSide(fromBar === true ? r.top - oldTop : 0);
  }
  window.addEventListener('resize', resize);
  // גובה הסרגל (שורה אחת או שתיים במסך צר): התפריטים נפתחים מתחתיו, והדף מתאים את עצמו כשהגובה משתנה
  (() => {
    const bar = $('#bar');
    let lastH = -1;
    const upd = () => {
      const h = bar.offsetHeight;
      if (h === lastH) return;
      const first = lastH < 0;
      lastH = h;
      document.documentElement.style.setProperty('--barH', h + 'px');
      if (!first) resize(true); // מיד (לפני שהמסך מצויר), אחרת לפריים אחד הדף מוצג מתוח/מוזז
    };
    if (window.ResizeObserver) new ResizeObserver(upd).observe(bar);
    upd();
  })();

  // ===================== מסך מפוצל: שתי מחברות זו ליד זו =====================
  // הצד הפעיל הוא הדף הרגיל (#stage), וכל הכלים עובדים עליו כמו תמיד. הצד השני (#side) הוא תמונה של העמוד שלו, והמצב
  // שלו שמור ב-split. נגיעה בצד השני מחליפה ביניהם: #stage עובר למקום שלו, וכל צד נשאר במקומו על המסך.
  const work = $('#work'), side = $('#side'), sideC = $('#sideC'), splitBar = $('#splitBar'), SPLIT_BAR = 24, SPLIT_MIN = 220;
  let split = null, sctx = null, sideDraw = false, sideTimer = 0;
  const takeState = () => ({ nb: curNb, page: curPage, type: curType, ph: PAGE_H, pw: PAGE_W, strokes, images, others, W, H,
    view: { s: view.s, ox: view.ox, oy: view.oy }, cache, cacheValid, cacheScale, cacheLow });
  function setState(o) {
    curNb = o.nb; curPage = o.page; curType = o.type; PAGE_H = o.ph; PAGE_W = o.pw; strokes = o.strokes; images = o.images; others = o.others; W = o.W; H = o.H;
    Object.assign(view, o.view); cache = o.cache; cacheValid = o.cacheValid; cacheScale = o.cacheScale; cacheLow = o.cacheLow;
  }
  // מריץ fn כאילו הצד השני הוא הפעיל (ציור, חישובי תצוגה). הכול סינכרוני, והמצב של הצד הפעיל חוזר מיד
  function withSide(fn) {
    const S = split, a = takeState(), m = mctx, h = renderHide, x = renderExtra, l = loading;
    setState(S); mctx = sctx; renderHide = renderExtra = null; loading = false; sideDraw = true;
    try { fn(); } finally {
      Object.assign(S, takeState());
      setState(a); mctx = m; renderHide = h; renderExtra = x; loading = l; sideDraw = false;
    }
  }
  function drawSide() {
    clearTimeout(sideTimer); sideTimer = 0;
    if (!split || !sctx || !sideC.width) return;
    withSide(() => {
      const s = view.s;
      drawDesk(sctx, s);
      if (!split.ready) return;
      drawOthers(sctx, s, false);
      const x0 = Math.max(0, -view.ox / s), y0 = Math.max(0, -view.oy / s), x1 = Math.min(PAGE_W, (W - view.ox) / s), y1 = Math.min(PAGE_H, (H - view.oy) / s);
      if (x1 > x0 && y1 > y0) drawPage(sctx, 1 / s, x0, y0, x1, y1);
    });
  }
  // ציור חוזר של הצד השני (PDF / תמונה שנטענו, מצב כהה): אף פעם לא באמצע כתיבה או גלילה
  function scheduleSide() {
    if (!split || sideTimer) return;
    sideTimer = setTimeout(() => { sideTimer = 0; if (live || penIsDown || gesture || inertia) scheduleSide(); else drawSide(); }, 60);
  }
  function placeSplit() {
    const on = !!split;
    work.classList.toggle('split', on);
    side.hidden = splitBar.hidden = !on;
    if (!on) { stage.style.flex = stage.style.order = ''; return; }
    const w = work.clientWidth, max = Math.max(SPLIT_MIN, w - SPLIT_BAR - SPLIT_MIN);
    const left = Math.round(Math.max(SPLIT_MIN, Math.min(max, w * settings.splitAt - SPLIT_BAR / 2))), right = w - SPLIT_BAR - left;
    stage.style.flex = '0 0 ' + (split.right ? right : left) + 'px'; stage.style.order = split.right ? 3 : 1;
    side.style.flex = '0 0 ' + (split.right ? left : right) + 'px'; side.style.order = split.right ? 1 : 3;
  }
  // הרוחב השתנה: הזום משתנה באותו יחס (רוחב דף מלא נשאר רוחב דף מלא), וראש המסך נשאר באותו מקום בדף
  function refit(oldW) {
    const k = fitScale() / Math.max(0.01, (oldW - 2 * MARGIN) / PAGE_W0), top = -view.oy / view.s, cx = (oldW / 2 - view.ox) / view.s;
    view.s = clampScale(view.s * k);
    view.ox = W / 2 - cx * view.s; view.oy = -top * view.s;
    clampView();
  }
  function sizeSide(dTop) {
    const r = side.getBoundingClientRect(), cw = Math.round(r.width * dpr), ch = Math.round(r.height * dpr);
    if (!cw || !ch) return;
    if (!sctx) sctx = sideC.getContext('2d', { alpha: false });
    if (sideC.width !== cw || sideC.height !== ch) { sideC.width = cw; sideC.height = ch; }
    withSide(() => {
      const oldW = W;
      W = r.width; H = r.height; cacheValid = false;
      if (!oldW) fitWidth(); else if (Math.abs(oldW - W) > 0.5) refit(oldW); else { view.oy -= dTop; clampView(); }
    });
    drawSide();
  }
  async function loadSide() {
    const S = split;
    try {
      await saveChain;
      const [recs, ims] = await Promise.all([DB.load(S.page), DB.loadImgs(S.page)]);
      if (split !== S || S.ready) return;
      S.images = ims.map(makeImg).sort((a, b) => a.id - b.id);
      S.strokes = recs.map(makeStroke).sort((a, b) => a.id - b.id);
      for (const l of [S.images, S.strokes]) if (l.length) lastId = Math.max(lastId, l[l.length - 1].id);
      S.cacheValid = false; S.ready = true;
      drawSide();
    } catch (err) { console.error(err); if (split === S) { closeSplit(); toast('לא הצלחתי לפתוח את המחברת השנייה. אפשר לנסות שוב.'); } }
  }
  // מצב חדש לצד השני: המחברת בעמוד האחרון שלה
  function sideState(nb) {
    const pg = nb.pages.find((p) => p.id === nb.last) || nb.pages[0];
    return { nb, page: pg.id, type: pg.type, ph: pageH(pg), pw: pageW(pg), strokes: [], images: [], others: new Map(), W: 0, H: 0,
      view: { s: 1, ox: 0, oy: MARGIN }, cache: null, cacheValid: false, cacheScale: 1, cacheLow: false, ready: false };
  }
  // התוכן של הצד השני השתנה במאגר (שחזור, המרת כתב): טוענים אותו מחדש
  function sideReload() {
    if (!split) return;
    if (!nbAlive(split.nb)) { closeSplit(); return; }
    const old = split;
    split = Object.assign(sideState(old.nb), { right: old.right });
    freeSide(old); sizeSide(0); loadSide();
  }
  function freeSide(S) {
    for (const o of S.others.values()) freeOther(o);
    S.others.clear();
    if (S.cache && S.cache !== cache) S.cache.width = 0;
  }
  function openSplit(nb) {
    if (!nb || !curNb || loading || !nbAlive(nb)) return;
    if (nb === curNb || (split && split.nb === nb)) { toast('המחברת הזו כבר פתוחה'); return; }
    if (work.clientWidth < 2 * SPLIT_MIN + SPLIT_BAR) { toast('המסך צר מדי לשתי מחברות'); return; }
    flushLive(); clearSelection(); closePops();
    const old = split;
    split = sideState(nb);
    split.right = old ? old.right : true; // המחברת שהייתה פתוחה נשארת בימין
    if (old) { freeSide(old); sizeSide(0); } else resize('split');
    loadSide();
  }
  function closeSplit() {
    if (!split) return;
    const S = split;
    flushLive();
    split = null;
    clearTimeout(sideTimer); sideTimer = 0; sideT.clear();
    freeSide(S);
    sideC.width = sideC.height = 0;
    resize('split');
  }
  // הצד השני הופך לפעיל. הקו הראשון שם לא הולך לאיבוד: הכול בזיכרון, אז ההחלפה מיידית
  function swapSides() {
    const S = split;
    if (!S || !S.ready || loading || !curNb) return false;
    flushLive();
    if (busy()) return false;
    cancelTouchGesture();
    clearSelection(); dropShapeEdit(); laserClear();
    saveCurThumb();
    if (saveFail && saveFail.pages.has(curPage) && !saveFail.pages.get(curPage)) saveFail.pages.set(curPage, strokes.concat(images)); // כמו במעבר עמוד
    ensureRendered();
    const a = takeState();
    sideC.width = mainC.width; sideC.height = mainC.height;
    sctx.drawImage(mainC, 0, 0); // הצד שעוזבים נשאר על המסך בדיוק כמו שהיה
    clearTimeout(sideTimer); sideTimer = 0;
    setState(S);
    Object.assign(S, a); S.right = !S.right;
    placeSplit();
    const r = stage.getBoundingClientRect(), cw = Math.round(r.width * dpr), ch = Math.round(r.height * dpr);
    stageLeft = r.left; stageTop = r.top; W = r.width; H = r.height;
    if (mainC.width !== cw || mainC.height !== ch) {
      for (const c of [mainC, overC, inkC]) { c.width = cw; c.height = ch; }
      if (ictx) inkC.style.visibility = 'hidden';
      overlayDirty = false;
    } else { overlayDirty = true; clearOverlay(); }
    pageDirty = false;
    settings.nb = curNb.id; settings.page = curPage; saveSettings();
    const h = historyFor(curPage);
    undoStack = h.u; redoStack = h.r;
    updateUndoUI(); updatePageUI(); updateUI();
    ppNb = null;
    if (!pagesPanel.hidden) renderPagesPanel();
    if (!cacheValid) scheduleCache();
    render();
    return true;
  }
  // פעולה שחיכתה (תמונה שנטענת, הדבקת סיכום) ובינתיים עברו צד: חוזרים לעמוד שבו התחילה
  function backTo(pid) { if (split && split.page === pid) swapSides(); }
  // נגיעה בצד השני: עט / עכבר = מיד. אצבע = רק כשהיא זזה או בהקשה (כף יד שנחה שם בזמן כתיבה לא מחליפה צד)
  const sideT = new Map();
  function takeOver(list) {
    if (!swapSides()) return;
    for (const e of list) {
      try { stage.setPointerCapture(e.pointerId); } catch (err) { /* ignore */ }
      onDown(e);
    }
  }
  side.addEventListener('pointerdown', (e) => {
    if (!split || !split.ready || loading || (e.pointerType === 'mouse' && e.button !== 0)) return;
    if (e.pointerType !== 'touch') { sideT.clear(); takeOver([e]); return; }
    if (penIsDown || busy() || touches.size || fingerPid !== null || performance.now() - lastPenAt < PALM_MS || Math.max(e.width || 0, e.height || 0) > PALM_SIZE) return;
    sideT.set(e.pointerId, e);
  });
  side.addEventListener('pointermove', (e) => {
    const d = sideT.get(e.pointerId);
    if (!d) return;
    if (penIsDown || Math.max(e.width || 0, e.height || 0) > PALM_SIZE) { sideT.delete(e.pointerId); return; }
    if (Math.hypot(e.clientX - d.clientX, e.clientY - d.clientY) < TOUCH_SLOP) return;
    const list = [...sideT.values()];
    sideT.clear();
    takeOver(list);
  });
  side.addEventListener('pointerup', (e) => { if (sideT.delete(e.pointerId) && !sideT.size && !penIsDown) swapSides(); });
  side.addEventListener('pointercancel', (e) => sideT.delete(e.pointerId));
  side.addEventListener('contextmenu', (e) => e.preventDefault());
  side.addEventListener('wheel', (e) => { e.preventDefault(); if (!busy()) swapSides(); }, { passive: false });
  // הקו שבאמצע: גרירה מזיזה רק את הקו, והדפים מתאימים את עצמם בשחרור
  (() => {
    let d = null;
    splitBar.addEventListener('pointerdown', (e) => {
      if (e.button > 0 || e.target.closest('#splitX') || busy()) return;
      e.preventDefault(); closePops();
      d = { id: e.pointerId, x: e.clientX, dx: 0 };
      try { splitBar.setPointerCapture(e.pointerId); } catch (err) { /* ignore */ }
      splitBar.classList.add('drag');
    });
    splitBar.addEventListener('pointermove', (e) => {
      if (!d || e.pointerId !== d.id) return;
      const r = work.getBoundingClientRect(), b = splitBar.offsetLeft;
      d.dx = Math.max(SPLIT_MIN - b, Math.min(r.width - SPLIT_MIN - SPLIT_BAR - b, e.clientX - d.x));
      splitBar.style.transform = 'translateX(' + d.dx + 'px)';
    });
    const up = (e) => {
      if (!d || e.pointerId !== d.id) return;
      const dx = e.type === 'pointerup' ? d.dx : 0;
      d = null;
      const at = (splitBar.offsetLeft + dx + SPLIT_BAR / 2) / work.clientWidth;
      splitBar.classList.remove('drag'); splitBar.style.transform = '';
      if (Math.abs(dx) < 4 || !split) return;
      settings.splitAt = at; saveSettings();
      flushLive();
      resize('split');
    };
    splitBar.addEventListener('pointerup', up);
    splitBar.addEventListener('pointercancel', up);
  })();
  $('#splitX').addEventListener('click', closeSplit);

  const wx = (cx) => (cx - stageLeft - view.ox) / view.s;
  const wy = (cy) => (cy - stageTop - view.oy) / view.s;

  // ===================== ביטול / שחזור =====================
  let undoStack = [], redoStack = [];     // לכל עמוד היסטוריה משלו (histories)
  const histories = new Map();
  function insertSorted(st) {
    let lo = 0, hi = strokes.length;
    while (lo < hi) { const m = (lo + hi) >> 1; if (strokes[m].id < st.id) lo = m + 1; else hi = m; }
    strokes.splice(lo, 0, st);
    return lo === strokes.length - 1;
  }
  // רשימות פעולה מכילות גם קווים וגם תמונות (it.img); תמונות נשמרות בנפרד ומצוירות מתחת לכתב
  function addStrokes(list, noRender, noSave) {
    if (!list.length) return;
    pageDirty = true;
    for (const st of list) {
      if (st.img) {
        let i = images.length;
        while (i > 0 && images[i - 1].id > st.id) i--;
        images.splice(i, 0, st);
        invalidateCache();
      } else if (insertSorted(st)) cacheAdd(st);
      else invalidateCache();
    }
    if (!noSave) persist(() => DB.put(list));
    if (!noRender) requestRender();
  }
  function removeStrokes(list, noSave) {
    if (!list.length) return;
    pageDirty = true;
    const ids = new Set(list.map((s) => s.id));
    strokes = strokes.filter((s) => !ids.has(s.id));
    if (list.some((s) => s.img)) images = images.filter((s) => !ids.has(s.id));
    invalidateCache();
    if (!noSave) persist(() => DB.del(list));
    requestRender();
  }
  // החלפה (הזזה, צבע, צורה, מחיקת שטח): המחיקה וההוספה נשמרות בפעולה אחת. קודם היו שתיים, ואם האפליקציה
  // נסגרה ביניהן הכתב הישן כבר נמחק והחדש עוד לא נשמר
  function swapStrokes(rem, add, noRender) {
    if (!rem.length && !add.length) return;
    removeStrokes(rem, true); addStrokes(add, noRender, true);
    persist(() => DB.swap(rem, add));
  }
  function pushAction(a) {
    undoStack.push(a);
    if (undoStack.length > 500) undoStack.shift();
    redoStack.length = 0;
    updateUndoUI();
    saveUndoSoon();
  }
  // ----- ביטול/שחזור נשמרים גם אחרי יציאה מהעמוד או מהאפליקציה (לכל עמוד, 50 הפעולות האחרונות) -----
  // נשמר במאגר files בשם 'undo:<עמוד>'. נמחק כשהעמוד נמחק סופית (gcFiles).
  const UNDO_KEEP = 50;
  const undoItem = (k) => (k.img ? Object.assign(imgRec(k), { img: true }) : strokeRec(k));
  const undoBack = (r) => (r.img ? makeImg(r) : makeStroke(r));
  let undoTimer = 0, undoPid = null;
  function saveUndoSoon() {
    if (!curPage) return;
    if (undoPid && undoPid !== curPage) saveUndoNow();
    undoPid = curPage;
    clearTimeout(undoTimer);
    undoTimer = setTimeout(() => { if (live || penIsDown) saveUndoSoon(); else saveUndoNow(); }, 1500); // לא באמצע קו (עד 50 פעולות: כבד)
  }
  function saveUndoNow() {
    clearTimeout(undoTimer); undoTimer = 0;
    const pid = undoPid; undoPid = null;
    const h = pid && histories.get(pid);
    if (!h) return;
    if (h.loading) { undoPid = pid; undoTimer = setTimeout(saveUndoNow, 1000); return; } // מחכים שההיסטוריה הישנה תיטען
    const ser = (list) => list.slice(-UNDO_KEEP).map((a) => ({ add: a.add.map(undoItem), remove: a.remove.map(undoItem) }));
    const rec = { id: 'undo:' + pid, u: ser(h.u), r: ser(h.r) };
    persist(() => DB.putFile(rec));
  }
  // היסטוריה של עמוד: מהזיכרון, ואם אין, נטענת מהמכשיר
  function historyFor(pid) {
    // עמודים אחרים: בזיכרון רק 50 הפעולות האחרונות (כמו מה שנשמר במכשיר), כדי שהזיכרון לא יגדל לאורך זמן
    for (const [id, o] of histories) {
      if (id === pid || o.loading) continue;
      if (o.u.length > UNDO_KEEP) o.u.splice(0, o.u.length - UNDO_KEEP);
      if (o.r.length > UNDO_KEEP) o.r.splice(0, o.r.length - UNDO_KEEP);
    }
    let h = histories.get(pid);
    if (h) return h;
    h = { u: [], r: [], loading: true };
    histories.set(pid, h);
    DB.getFile('undo:' + pid).then((rec) => {
      if (rec) { // מה שנעשה בזמן הטעינה נשאר אחרון בתור; "שחזור" ישן רק אם עוד לא נעשה כלום
        const de = (a) => ({ add: a.add.map(undoBack), remove: a.remove.map(undoBack) });
        const fresh = h.u.length > 0;
        h.u.unshift(...(rec.u || []).map(de));
        if (!fresh && !h.r.length) h.r.push(...(rec.r || []).map(de));
      }
    }).catch((err) => console.error(err)).finally(() => { h.loading = false; if (curPage === pid) updateUndoUI(); });
    return h;
  }
  function commit(a, alreadyDrawn) {
    swapStrokes(a.remove, a.add, alreadyDrawn);
    pushAction(a);
    maybeGrow(a.add);
  }
  function busy() { return live || eraseState || lassoLive || selDrag || shapeLive || laserLive || (shapeEdit && shapeEdit.drag); }
  function undo() {
    if (busy() || viewOnly || loading) return;
    const a = undoStack.pop(); if (!a) return;
    clearSelection();
    swapStrokes(a.add, a.remove);
    if (a.other) otherDel(a.other); // חלקים של אותו קו בעמוד שכן
    redoStack.push(a); updateUndoUI(); saveUndoSoon();
  }
  function redo() {
    if (busy() || viewOnly || loading) return;
    const a = redoStack.pop(); if (!a) return;
    clearSelection();
    swapStrokes(a.remove, a.add);
    if (a.other) otherAdd(a.other);
    undoStack.push(a); updateUndoUI(); saveUndoSoon();
  }
  function updateUndoUI() {
    $('#undo').disabled = !undoStack.length;
    $('#redo').disabled = !redoStack.length;
  }

  // ===================== עט ומדגש: כתיבה =====================
  function pressureOf(e) {
    if (e.pointerType === 'mouse') return 0.5;
    let p = e.pressure;
    if (!(p > 0)) p = live && live.n ? live.pts[live.n * 3 - 1] : 0.3;
    return Math.min(1, p);
  }

  function addLivePoint(x, y, p) {
    const L = live;
    if (L.n > 0) {
      const j = (L.n - 1) * 3, dx = x - L.pts[j], dy = y - L.pts[j + 1], d2 = dx * dx + dy * dy;
      if (d2 < MIN_DIST * MIN_DIST) return;
      L.arc.push(L.arc[L.n - 1] + Math.sqrt(d2));
    } else L.arc.push(0);
    L.pts.push(x, y, p);
    L.n++;
  }

  // מקטעים סופיים (שלא ישתנו) נכנסים לקנבס הראשי, ובכתיבה מהירה גם לשכבה המהירה שמוצגת מעליו.
  // "הזנב" (שעוד משתנה) בשכבה העליונה.
  function liveDraw() {
    const L = live;
    if (L.type === 'hl') { liveDrawHL(); return; }
    const p = new Path2D();
    let any = false;
    const brush = tapers(L.type), tl = brushTL(L.size, L.type);
    // במכחול: הקטע האחרון (באורך ההתחדדות) נשאר בשכבה העליונה עד הרמת העט
    while (L.next <= L.n - 4 && (!brush || L.arc[L.n - 1] - L.arc[L.next + 1] > tl)) {
      emitSegment(p, L.pts, L.n, L.next, L); L.next++; any = true;
    }
    if (any) { fillWorld(mctx, p, L); if (L.fast) fillWorld(ictx, p, L); }
    clearOverlay();
    const k = Math.max(0, L.next - 2);
    const tail = L.pts.slice(k * 3);
    const tn = tail.length / 3;
    if (tn - 1 > L.next - k) {
      const tst = { type: L.type, size: L.size, color: L.color, arc: brush ? L.arc.slice(k) : null, total: Infinity };
      const t = new Path2D();
      for (let i = L.next - k; i < tn - 1; i++) emitSegment(t, tail, tn, i, tst);
      fillWorld(octx, t, L);
      overlayDirty = true;
    }
  }

  // מדגש חכם: פס ישר מההתחלה לסוף (כמעט אופקי = אופקי בדיוק)
  function smartPts(L) {
    const x0 = L.pts[0], y0 = L.pts[1], j = (L.n - 1) * 3;
    const x1 = L.pts[j];
    let y1 = L.pts[j + 1];
    if (Math.abs(y1 - y0) < Math.abs(x1 - x0) * Math.tan(10 * Math.PI / 180)) y1 = y0;
    return [x0, y0, 0.5, x1, y1, 0.5];
  }
  // מדגש שקוף: מציירים את כולו בכל פעם בשכבה העליונה (כדי שלא ייווצרו כתמים כהים בחפיפות)
  function liveDrawHL() {
    const L = live;
    let p;
    if (L.smart) {
      p = buildPath(makeStroke({ type: 'hl', size: L.size, pts: smartPts(L) }));
    } else {
      while (L.next <= L.n - 4) { emitSegment(L.hlPath, L.pts, L.n, L.next, L); L.next++; }
      p = new Path2D(L.hlPath);
      for (let i = L.next; i < L.n - 1; i++) emitSegment(p, L.pts, L.n, i, L);
    }
    overlayDirty = true;
    clearOverlay();
    fillWorld(octx, p, L);
    overlayDirty = true;
  }

  function startStroke(e, x, y) {
    const hl = settings.tool === 'hl';
    const k = ink(settings.tool);
    live = {
      pointerId: e.pointerId, pts: [], arc: [], n: 0, next: 0, total: Infinity,
      type: hl ? 'hl' : settings.penType, color: k.color,
      size: hl ? HL_SIZES[k.sizeIdx] : penSize(settings.penType, k.sizeIdx),
      smart: hl && settings.hl.mode === 'smart',
      hlPath: null, fast: false, t: Date.now(), press: e.pressure > 0,
    };
    addLivePoint(x, y, pressureOf(e));
    const p = new Path2D();
    startDot(p, live.pts, live.n, live);
    if (hl) { live.hlPath = p; liveDrawHL(); return; }
    if (ictx) { // כתיבה מהירה: השכבה המהירה מקבלת העתק של הדף ומוצגת מעליו
      if (!inkShown()) { // כבר מוצגת = זהה לקנבס הראשי (כל שינוי בו מעדכן או מסתיר אותה): אין צורך להעתיק את כל הדף בכל נגיעה
        ictx.setTransform(1, 0, 0, 1, 0, 0);
        ictx.globalAlpha = 1;
        ictx.drawImage(mainC, 0, 0);
        inkC.style.visibility = 'visible';
      }
      live.fast = true;
      fillWorld(ictx, p, live);
    }
    fillWorld(mctx, p, live);
    holdCheck(); // גם בלי שום תזוזה: לחיצה ארוכה בעט על צורה = עריכה
  }
  function inkShown() { return !!ictx && inkC.style.visibility === 'visible'; }
  // הקנבס הראשי מצויר מחדש: השכבה המהירה (שנשארה מוצגת אחרי הרמת העט) כבר לא מעודכנת → מוסתרת
  function inkStale() {
    if (!inkShown() || (live && live.fast)) return;
    inkC.style.visibility = 'hidden';
  }
  // ----- קצב העט: כמה נקודות בשנייה מגיעות מהעט. נרשם רק כשהקצב נופל (כתב איטי / מרובע), כדי לדעת אם
  // הטאבלט שולח פחות נקודות או שהאפליקציה עמוסה. מוצג בהגדרות ← אודות. נשמר רק במכשיר -----
  const pace = { last: [], best: 0, slow: 0, on: false, t0: Date.now() };
  const paceLog = () => { try { const a = JSON.parse(localStorage.getItem('machberet.pace')); return Array.isArray(a) ? a : []; } catch (e) { return []; } };
  function paceAdd(L, e, list, w0) {
    if (e.pointerType !== 'pen') return;
    const p = L.pace || (L.pace = { t: 0, ms: 0, n: 0, ev: 0, work: 0, lag: 0 });
    for (const ce of list) {
      const dt = ce.timeStamp - p.t;
      if (p.t && dt >= 0 && dt < 120) { p.ms += dt; p.n++; }
      p.t = ce.timeStamp;
    }
    p.ev++; p.work += performance.now() - w0; p.lag += Math.max(0, w0 - e.timeStamp);
  }
  function paceEnd(L) {
    const p = L.pace;
    if (!p || p.ms < 120 || p.n < 4 || L.arc[L.n - 1] * view.s < 40) return; // קו קצר או עט שנח: לא אומר כלום
    const hz = p.n * 1000 / p.ms;
    pace.last.push(hz); if (pace.last.length > 7) pace.last.shift();
    if (pace.last.length < 5) return;
    const med = pace.last.slice().sort((a, b) => a - b)[pace.last.length >> 1];
    pace.best = Math.max(pace.best, med);
    if (med > pace.best * 0.75) pace.on = false;
    if (pace.on || med > pace.best * 0.55) return;
    pace.on = true;
    const rec = { at: Date.now(), hz: Math.round(med), best: Math.round(pace.best), up: Math.round((Date.now() - pace.t0) / 60000),
      work: Math.round(p.work / p.ev * 10) / 10, lag: Math.round(p.lag / p.ev), rec: !!recorder };
    try { localStorage.setItem('machberet.pace', JSON.stringify([rec].concat(paceLog()).slice(0, 10))); } catch (e) { /* ignore */ }
  }
  function finishStroke() {
    const L = live;
    live = null;
    paceEnd(L);
    if (L.type === 'hl') {
      // שרבוט הלוך-חזור במדגש מוחק, כמו בעט (לפי התנועה עצמה, גם במצב חכם)
      const raw = makeStroke({ type: 'hl', size: L.size, pts: L.pts });
      if (isScribble(raw)) {
        const hits = scribbleHits(raw).filter((s) => s.type === 'hl'); // מדגש מוחק רק מדגש, לא כתב
        if (hits.length) { overlayDirty = true; clearOverlay(); commit({ add: [], remove: hits }); requestRender(); scribbleToast(); return; }
      }
      const st = makeStroke({ id: newId(), page: curPage, type: 'hl', color: L.color, size: L.size, t: L.t, pts: Float32Array.from(L.smart ? smartPts(L) : L.pts) });
      overlayDirty = true; clearOverlay();
      if (crossPages(st)) return;
      fillWorld(mctx, (st.path = buildPath(st)), st);
      if (inkShown()) fillWorld(ictx, st.path, st); // השכבה המהירה עוד מוצגת מהקו הקודם
      commit({ add: [st], remove: [] }, true);
      return;
    }
    clearTimeout(holdTimer);
    if (L.shaped) { // העט הוחזק בסוף צורה: הקו המקורי נשמר (ביטול אחד מחזיר אותו), ומעליו הצורה הנקייה
      const orig = makeStroke({ id: newId(), page: curPage, type: L.type, color: L.color, size: L.size, t: L.t, pts: Float32Array.from(L.pts) });
      overlayDirty = true; clearOverlay();
      const st = shapeStroke(L.shaped, L), join = L.shaped.join, joined = join && strokes.includes(join) ? [join] : []; // ראש חץ ליד קו: הקו הישן הופך לחץ
      renderHide = null;
      // שתי פעולות ביטול כמו קודם (הוספת הקו המקורי, ואז החלפתו בצורה), אבל הקו המקורי לא נכתב למאגר ולא לתמונת
      // העמוד: נשמרת רק הצורה (פעם אחת במקום שלוש, ובלי לצייר את כל העמוד מחדש)
      pushAction({ add: [orig], remove: [] });
      swapStrokes(joined, [st]);
      pushAction({ add: [st], remove: [orig].concat(joined) });
      maybeGrow([st]);

      shapeEdit = { st };
      render();
      return;
    }
    const st = makeStroke({ id: newId(), page: curPage, type: L.type, color: L.color, size: L.size, t: L.t, pts: Float32Array.from(L.pts) });
    let p;
    if (tapers(st.type) && st.total * 0.45 < brushTL(st.size, st.type)) p = st.path = buildPath(st); // קו קצר: ההתחדדות משתנה, מציירים מחדש (ונשמר, לא לבנות שוב)
    else {
      p = new Path2D();
      for (let i = L.next; i < L.n - 1; i++) emitSegment(p, st.pts, st.n, i, st);
    }
    fillWorld(mctx, p, st);
    // השכבה המהירה נשארת מוצגת אחרי הרמת העט (התוכן שלה זהה לקנבס הראשי): הסתרה ברגע ההרמה גרמה להבהוב.
    // היא מוסתרת בציור הבא של הדף (גלילה, ביטול, מחיקה...), שבו התמונה משתנה ממילא
    if (L.fast) fillWorld(ictx, p, st);
    clearOverlay();
    if (isScribble(st)) {
      const hits = scribbleHits(st);
      if (hits.length) { commit({ add: [], remove: hits }); requestRender(); scribbleToast(); return; }
    }
    if (crossPages(st)) return;
    commit({ add: [st], remove: [] }, true);
  }

  // ----- כתיבה בין עמודים (גלילה רציפה): קו שעובר לעמוד שכן נחתך בקצה הדף, וכל חלק נשמר בעמוד שלו -----
  // ביטול אחד מבטל את כל החלקים (a.other = חלקים שנשמרו בעמודים אחרים)
  function crossPages(st) {
    if (!contOn() || !settings.cross || (st.bbox[1] >= -1 && st.bbox[3] <= PAGE_H + 1)) return false;
    const sp = stackPages(), p = st.pts, n = st.n;
    const which = (y) => { // העמוד של הנקודה; ברווח שבין עמודים: הקרוב
      let best = null, bd = Infinity;
      for (const o of sp) {
        const d = y < o.rel ? o.rel - y : y > o.rel + o.h ? y - o.rel - o.h : 0;
        if (d < bd) { bd = d; best = o; }
      }
      return best;
    };
    const runs = [];
    let cur = null;
    for (let i = 0; i < n; i++) {
      const x = p[i * 3], y = p[i * 3 + 1], pr = p[i * 3 + 2], o = which(y);
      if (!cur || cur.o !== o) {
        if (cur && i > 0) { // נקודת חיתוך בקצה של כל אחד מהעמודים
          const x0 = p[i * 3 - 3], y0 = p[i * 3 - 2], pa = cur.o, down = o.rel > pa.rel;
          const ea = down ? pa.rel + pa.h : pa.rel, eb = down ? o.rel : o.rel + o.h;
          const at = (ey) => (y === y0 ? x : x0 + (x - x0) * Math.max(0, Math.min(1, (ey - y0) / (y - y0))));
          cur.pts.push(at(ea), ea - pa.rel, pr);
          runs.push(cur);
          cur = { o, pts: [at(eb), eb - o.rel, pr] };
        } else cur = { o, pts: [] };
      }
      cur.pts.push(x, y - o.rel, pr);
    }
    if (cur) runs.push(cur);
    if (runs.length < 2 && runs[0] && runs[0].o.pg.id === curPage) return false;
    const mine = [], other = [];
    for (const r of runs) {
      if (r.pts.length < 6) continue;
      const s2 = makeStroke({ id: newId(), page: r.o.pg.id, type: st.type, color: st.color, size: st.size, t: st.t, pts: Float32Array.from(r.pts) });
      (r.o.pg.id === curPage ? mine : other).push(s2);
    }
    if (!other.length) return false;
    otherAdd(other);
    commit({ add: mine, remove: [], other });
    render();
    return true;
  }
  // קווים שנשמרים בעמוד אחר (לא הפעיל): במאגר, ובזיכרון של העמוד אם הוא טעון
  function otherAdd(list) {
    persist(() => DB.put(list));
    for (const s2 of list) {
      const info = others.get(s2.page);
      if (info && info.strokes) { info.strokes.push(s2); info.strokes.sort((a, b) => a.id - b.id); freeOther(info); }
      else if (info) others.delete(s2.page); // עוד נטען: טוענים שוב, אחרי השמירה (אחרת הקו לא מוצג עד הכניסה הבאה)
    }
    staleThumbs(list);
    if (curNb) { curNb.updated = Date.now(); saveRec('notebooks', curNb); }
    requestRender();
  }
  function otherDel(list) {
    persist(() => DB.del(list));
    const ids = new Set(list.map((s) => s.id));
    for (const s2 of list) {
      const info = others.get(s2.page);
      if (info && info.strokes) { info.strokes = info.strokes.filter((s) => !ids.has(s.id)); freeOther(info); }
      else if (info) others.delete(s2.page);
    }
    staleThumbs(list);
    requestRender();
  }
  // התמונה המוקטנת של עמוד שהשתנה בלי שנפתח: נמחקת, ונבנית מחדש כשמציגים אותה
  function staleThumbs(list) {
    const pages = [...new Set(list.map((s) => s.page))];
    for (const p of pages) setThumbUrl(p, null);
    persist(() => DB.delThumbs(pages));
  }

  // ===================== צורות (כלי צורות + החזקת העט בסוף צורה) =====================
  // צורה = { k: line|arrow|rect|ellipse|tri|quad, p: נקודות שליטה }. rect/ellipse: p = [x0,y0,x1,y1] (מלבן חוסם).
  // הצורה נשמרת כקו רגיל (נקודות בלחץ אחיד), כך שמחק, לאסו, גיבוי ו-PDF עובדים כרגיל. st.shape רק בזיכרון (לידיות).
  const HOLD_MS = 550;
  let holdTimer = 0;
  const sq = (v) => String(Math.round(v / gsOf(curPg()) * 10) / 10); // יחידות דף → משבצות (של העמוד הזה)
  function shapePoly(sh, size) {
    const p = sh.p;
    switch (sh.k) {
      case 'line': return p.slice(0, 4);
      case 'pl': return p.slice(); // קו שבור פתוח
      case 'arrow': {
        const dx = p[2] - p[0], dy = p[3] - p[1], d = Math.hypot(dx, dy) || 1, a = Math.atan2(dy, dx);
        const L = Math.min(d * 0.45, Math.max(14, size * 4.5)), w = 0.47;
        return [p[0], p[1], p[2], p[3], p[2] - L * Math.cos(a - w), p[3] - L * Math.sin(a - w), p[2], p[3], p[2] - L * Math.cos(a + w), p[3] - L * Math.sin(a + w)];
      }
      case 'rect': { const [x0, y0, x1, y1] = p; return [x0, y0, x1, y0, x1, y1, x0, y1, x0, y0]; }
      case 'ellipse': {
        const cx = (p[0] + p[2]) / 2, cy = (p[1] + p[3]) / 2, rx = Math.abs(p[2] - p[0]) / 2, ry = Math.abs(p[3] - p[1]) / 2;
        const n = Math.max(24, Math.min(180, Math.ceil(Math.PI * (rx + ry) / 3))), out = [];
        for (let i = 0; i <= n; i++) { const t = i / n * Math.PI * 2 - Math.PI / 2; out.push(cx + rx * Math.cos(t), cy + ry * Math.sin(t)); }
        return out;
      }
      default: return p.concat([p[0], p[1]]); // tri / quad: מצולע סגור
    }
  }
  function shapeStroke(sh, base) {
    const poly = shapePoly(sh, base.size), pts = [];
    for (let i = 0; i < poly.length; i += 2) {
      if (i) { // נקודות ביניים כל 3 יחידות (מחק שטח וחיתוך בלאסו מדויקים, הפינות נשארות חדות)
        const x0 = poly[i - 2], y0 = poly[i - 1], d = Math.hypot(poly[i] - x0, poly[i + 1] - y0), k = Math.ceil(d / 3);
        for (let j = 1; j < k; j++) pts.push(x0 + (poly[i] - x0) * j / k, y0 + (poly[i + 1] - y0) * j / k, 0.5);
      }
      pts.push(poly[i], poly[i + 1], 0.5);
    }
    if (pts.length < 6) pts.push(pts[0] + 0.01, pts[1], 0.5);
    // צורה תמיד בעובי אחיד (כדורי), כמו קו של תוכנה, ולא בסגנון העט (נובע / מכחול / עיפרון). העובי = העובי של העט בלחץ רגיל
    const hl = base.type === 'hl' || base.type === 'tape', type = hl ? base.type : 'felt';
    const size = hl ? base.size : baseRadius({ type: base.type, size: base.size }, 0.5) / 0.45;
    const st = makeStroke({ id: newId(), page: curPage, type, color: base.color, size, t: base.t || Date.now(), pts: Float32Array.from(pts) });
    st.shape = { k: sh.k, p: sh.p.slice() };
    return st;
  }
  // יישור: קו/חץ נצמד לזווית של 45° (אופקי, אנכי, אלכסון) כשהוא קרוב אליה
  function snapEnd(x0, y0, x, y) {
    if (!settings.shape.snap) return [x, y];
    const d = Math.hypot(x - x0, y - y0), a = Math.atan2(y - y0, x - x0), st = Math.PI / 4, k = Math.round(a / st) * st;
    return Math.abs(a - k) < 12 * Math.PI / 180 ? [x0 + d * Math.cos(k), y0 + d * Math.sin(k)] : [x, y];
  }
  // יישור מצולע: הצלע הכי קרובה לאופקי/אנכי נעשית אופקית/אנכית בדיוק — סיבוב קטן של כל הצורה (זוויות ואורכים נשמרים)
  function levelPoly(V) {
    if (!settings.shape.snap) return V;
    let best = Infinity;
    for (let j = 0; j < V.length; j++) {
      const u = V[(j + 1) % V.length], a = Math.atan2(u[1] - V[j][1], u[0] - V[j][0]);
      const r = a - Math.round(a / (Math.PI / 2)) * (Math.PI / 2);
      if (Math.abs(r) < Math.abs(best)) best = r;
    }
    if (Math.abs(best) > 15 * Math.PI / 180 || Math.abs(best) < 1e-4) return V;
    const cx = V.reduce((t, v) => t + v[0], 0) / V.length, cy = V.reduce((t, v) => t + v[1], 0) / V.length;
    const c = Math.cos(-best), sn = Math.sin(-best);
    return V.map(([x, y]) => [cx + (x - cx) * c - (y - cy) * sn, cy + (x - cx) * sn + (y - cy) * c]);
  }
  function snapBox(x0, y0, x, y) { // מלבן/עיגול כמעט ריבועי → ריבוע/עיגול מדויק
    if (!settings.shape.snap) return [x, y];
    const w = Math.abs(x - x0), h = Math.abs(y - y0), m = Math.max(w, h);
    return Math.abs(w - h) < m * 0.12 ? [x0 + Math.sign(x - x0 || 1) * m, y0 + Math.sign(y - y0 || 1) * m] : [x, y];
  }
  function buildShape(k, x0, y0, x, y) {
    if (k === 'tape') return { k: 'rect', p: [x0, y0, x, y] };
    if (k === 'line' || k === 'arrow') { [x, y] = snapEnd(x0, y0, x, y); return { k, p: [x0, y0, x, y] }; }
    if (k === 'rect' || k === 'ellipse') { [x, y] = snapBox(x0, y0, x, y); return { k, p: [x0, y0, x, y] }; }
    if (k === 'rtri') return { k: 'tri', p: [x0, y0, x0, y, x, y] }; // ישר זווית: הזווית הישרה מתחת לנקודת ההתחלה
    const w = x - x0, h = y - y0, sx = Math.sign(w) || 1, sy = Math.sign(h) || 1;
    if (k === 'etri') { // שווה צלעות: הרוחב קובע, הגובה בהתאם
      const s = Math.abs(w), hh = s * Math.sqrt(3) / 2 * sy;
      return { k: 'tri', p: [x0 + w / 2, y0, x0 + w, y0 + hh, x0, y0 + hh] };
    }
    if (k === 'r45') { // ישר זווית שווה שוקיים (45°-45°-90°)
      const d = Math.max(Math.abs(w), Math.abs(h));
      return { k: 'tri', p: [x0, y0, x0, y0 + sy * d, x0 + sx * d, y0 + sy * d] };
    }
    if (k === 'r30') { // 30°-60°-90°: ניצבים ביחס 1 : √3
      let a = Math.abs(w), b = Math.abs(h);
      if (a >= b) b = a / Math.sqrt(3); else a = b / Math.sqrt(3);
      return { k: 'tri', p: [x0, y0, x0, y0 + sy * b, x0 + sx * a, y0 + sy * b] };
    }
    return { k: 'tri', p: [(x0 + x) / 2, y0, x, y, x0, y] };
  }
  // משולש: זווית קרובה ל-90° בקודקוד J נעשית ישרה בדיוק (מזיזים את הקודקוד m)
  function snapTri(p, m) {
    if (!settings.shape.snap) return p;
    const P = [[p[0], p[1]], [p[2], p[3]], [p[4], p[5]]];
    for (let j = 0; j < 3; j++) {
      if (j === m) continue;
      const o = 3 - j - m, J = P[j], O = P[o], M = P[m];
      const a1 = Math.atan2(O[1] - J[1], O[0] - J[0]), a2 = Math.atan2(M[1] - J[1], M[0] - J[0]);
      let d = Math.abs(a1 - a2); d = Math.min(d, Math.PI * 2 - d);
      if (Math.abs(d - Math.PI / 2) < 12 * Math.PI / 180) {
        const ol = Math.hypot(O[0] - J[0], O[1] - J[1]) || 1, nx = -(O[1] - J[1]) / ol, ny = (O[0] - J[0]) / ol;
        const t = (M[0] - J[0]) * nx + (M[1] - J[1]) * ny;
        const q = p.slice(); q[m * 2] = J[0] + nx * t; q[m * 2 + 1] = J[1] + ny * t;
        return q;
      }
    }
    return p;
  }
  function shapeLabel(sh) {
    const p = sh.p;
    if (sh.k === 'line' || sh.k === 'arrow') {
      let deg = Math.round(-Math.atan2(p[3] - p[1], p[2] - p[0]) * 180 / Math.PI);
      if (deg < 0) deg += 180; if (deg === 180) deg = 0;
      return sq(Math.hypot(p[2] - p[0], p[3] - p[1])) + ' משבצות · ' + deg + '°';
    }
    const b = polyBox(p);
    let t = sq(b[2] - b[0]) + ' × ' + sq(b[3] - b[1]) + ' משבצות';
    if (sh.k === 'tri') { // הזוויות של המשולש
      const ang = (j) => {
        const J = [p[j * 2], p[j * 2 + 1]], A = [p[((j + 1) % 3) * 2], p[((j + 1) % 3) * 2 + 1]], B = [p[((j + 2) % 3) * 2], p[((j + 2) % 3) * 2 + 1]];
        let d = Math.abs(Math.atan2(A[1] - J[1], A[0] - J[0]) - Math.atan2(B[1] - J[1], B[0] - J[0]));
        return Math.round(Math.min(d, Math.PI * 2 - d) * 180 / Math.PI);
      };
      t += ' · ' + ang(0) + '° ' + ang(1) + '° ' + ang(2) + '°';
    }
    return t;
  }
  // ידיות: פינות המלבן החוסם (מלבן/עיגול), או נקודות השליטה (קו, חץ, משולש, מרובע)
  function shapeHandles(sh) {
    const p = sh.p;
    if (sh.k === 'rect' || sh.k === 'ellipse') return [[p[0], p[1]], [p[2], p[1]], [p[2], p[3]], [p[0], p[3]]];
    const out = [];
    for (let i = 0; i < p.length; i += 2) out.push([p[i], p[i + 1]]);
    return out;
  }
  function moveHandle(sh, i, x, y) {
    const p = sh.p.slice();
    if (sh.k === 'rect' || sh.k === 'ellipse') {
      const o = shapeHandles(sh)[(i + 2) % 4];
      [x, y] = snapBox(o[0], o[1], x, y);
      return { k: sh.k, p: [o[0], o[1], x, y] };
    }
    if ((sh.k === 'line' || sh.k === 'arrow')) { const j = i ? 0 : 2; [x, y] = snapEnd(p[j], p[j + 1], x, y); }
    p[i * 2] = x; p[i * 2 + 1] = y;
    return { k: sh.k, p: sh.k === 'tri' ? snapTri(p, i) : p };
  }
  function drawLabel(text, wxp, wyp) {
    const sx = wxp * rendered.s + rendered.ox, sy = wyp * rendered.s + rendered.oy - 34;
    octx.setTransform(dpr, 0, 0, dpr, 0, 0);
    octx.globalAlpha = 1;
    octx.font = '600 14px system-ui, sans-serif';
    octx.direction = 'rtl';
    octx.textAlign = 'center';
    octx.textBaseline = 'middle';
    const w = octx.measureText(text).width + 16, x = Math.max(w / 2 + 4, Math.min(W - w / 2 - 4, sx)), y = Math.max(16, sy);
    octx.fillStyle = 'rgba(30,30,30,0.85)';
    octx.beginPath();
    if (octx.roundRect) octx.roundRect(x - w / 2, y - 13, w, 26, 13); else octx.rect(x - w / 2, y - 13, w, 26);
    octx.fill();
    octx.fillStyle = '#fff';
    octx.fillText(text, x, y + 1);
  }
  function drawHandleDots(sh) {
    setWorld(octx, rendered);
    const r = 7 / rendered.s;
    for (const [x, y] of shapeHandles(sh)) {
      octx.beginPath(); octx.arc(x, y, r, 0, Math.PI * 2);
      octx.globalAlpha = 1; octx.fillStyle = '#fff'; octx.fill();
      octx.lineWidth = 2 / rendered.s; octx.strokeStyle = SEL_BLUE; octx.stroke();
    }
  }
  function drawShapePreview(st, label, lx, ly, handles) {
    overlayDirty = true; clearOverlay();
    fillWorld(octx, buildPath(st), st);
    if (handles) drawHandleDots(st.shape);
    if (label) drawLabel(label, lx, ly);
    overlayDirty = true;
  }
  function drawShapeHandles() {
    const E = shapeEdit;
    if (!E) return;
    if (!strokes.includes(E.st)) { shapeEdit = null; overlayDirty = true; clearOverlay(); return; } // בוטל / נמחק / עמוד אחר
    if (E.drag && E.drag.st2) { const h = shapeHandles(E.drag.st2.shape)[E.drag.i || 0]; drawShapePreview(E.drag.st2, shapeLabel(E.drag.st2.shape), h[0], h[1], true); return; }
    overlayDirty = true; clearOverlay();
    drawHandleDots(E.st.shape);
    overlayDirty = true;
  }
  function dropShapeEdit() {
    if (!shapeEdit) return;
    shapeEdit = null;
    overlayDirty = true; clearOverlay();
  }
  function shapeHandleHit(x, y) {
    if (!shapeEdit || !strokes.includes(shapeEdit.st)) return -1;
    const hs = shapeHandles(shapeEdit.st.shape), R = 22 / view.s;
    let best = -1, bd = R;
    hs.forEach(([hx, hy], i) => { const d = Math.hypot(hx - x, hy - y); if (d < bd) { bd = d; best = i; } });
    return best;
  }
  // הקשה על צורה קיימת (בכלי הצורות או בלאסו), או לחיצה ארוכה עליה (אצבע / עט): מופיעות הידיות שלה.
  // lineOnly: רק על הקו עצמו (לחיצה ארוכה בתוך מסגרת גדולה לא תתפוס אותה במקום תפריט ההדבקה)
  function editShapeAt(x, y, lineOnly) {
    const best = shapeAt(x, y, lineOnly);
    if (!best) return false;
    shapeEdit = { st: best }; drawShapeHandles();
    return true;
  }
  function shapeAt(x, y, lineOnly) {
    const R = (lineOnly ? 18 : 14) / view.s;
    let best = null, area = Infinity;
    for (let i = strokes.length - 1; i >= 0; i--) {
      const st = strokes[i];
      if (!st.shape) continue;
      if (hitStrokeSeg(st, x, y, x, y, R)) { best = st; break; } // על הקו
      if ((!lineOnly || st.type === 'tape') && st.shape.k !== 'line' && st.shape.k !== 'arrow' && st.shape.k !== 'pl') { // בתוך צורה סגורה: הקטנה ביותר
        const poly = shapePoly(st.shape, st.size);
        if (ptInPoly(x, y, poly)) { const b = polyBox(poly), a = (b[2] - b[0]) * (b[3] - b[1]); if (a < area) { area = a; best = st; } }
      }
    }
    return best;
  }
  const shapeHint = () => toast('נקודה = שינוי צורה וגודל · גרירת הקו = הזזה');
  function ptInPoly(x, y, P) {
    let inside = false;
    for (let i = 0, j = P.length - 2; i < P.length; j = i, i += 2) {
      if ((P[i + 1] > y) !== (P[j + 1] > y) && x < (P[j] - P[i]) * (y - P[i + 1]) / (P[j + 1] - P[i + 1]) + P[i]) inside = !inside;
    }
    return inside;
  }
  const baseOf = (st) => ({ type: st.type, color: st.color, size: st.size, t: st.t, g: st.g });
  function moveShapeHandle(x, y) {
    const E = shapeEdit, D = E.drag;
    if (D.move && !D.st2 && Math.hypot(x - D.x0, y - D.y0) * view.s < 4) return; // הזזה: רק אחרי תזוזה אמיתית
    if (!D.st2) { renderHide = new Set([E.st.id]); render(); }
    D.st2 = D.move ? transformStroke(E.st, { k: 1, tx: x - D.x0, ty: y - D.y0 }) // גרירת הקו עצמו = הזזת כל הצורה
      : shapeStroke(moveHandle(E.st.shape, D.i, x, y), baseOf(E.st));
    drawShapeHandles();
  }
  function endShapeHandle(cancel) {
    const E = shapeEdit, D = E.drag;
    E.drag = null;
    renderHide = null;
    if (!D.st2 && D.move && !cancel && E.st.type === 'tape') { shapeEdit = null; overlayDirty = true; clearOverlay(); flipTape(E.st); return; } // הקשה על סרט שהידיות שלו מוצגות
    if (D.st2) { commit({ add: [D.st2], remove: [E.st] }); E.st = D.st2; }
    render();
  }
  // כלי הצורות: גוררים מנקודה לנקודה
  function startShape(e, x, y) {
    const hl = inkTool() === 'hl', k = ink(hl ? 'hl' : 'pen');
    shapeLive = {
      pointerId: e.pointerId, x0: x, y0: y, kind: settings.shape.kind, st: null,
      base: settings.shape.kind === 'tape' ? { type: 'tape', color: settings.shape.tape, size: 2 } : { type: hl ? 'hl' : settings.penType, color: k.color, size: hl ? HL_SIZES[k.sizeIdx] : penSize(settings.penType, k.sizeIdx), t: Date.now() },
    };
  }
  function moveShape(x, y) {
    const S = shapeLive, sh = buildShape(S.kind, S.x0, S.y0, x, y);
    S.st = shapeStroke(sh, S.base);
    const end = shapeHandles(sh), h = end[S.kind === 'line' || S.kind === 'arrow' || S.kind === 'tri' ? 1 : 2];
    drawShapePreview(S.st, S.kind === 'tape' ? '' : shapeLabel(sh), h[0], h[1], false);
  }
  function endShape() {
    const S = shapeLive;
    shapeLive = null;
    overlayDirty = true; clearOverlay();
    const b = S.st ? polyBox(S.st.shape.p) : [0, 0, 0, 0];
    if (Math.max(b[2] - b[0], b[3] - b[1]) * view.s < 16) { if (S.kind !== 'tape' || !flipTape(tapeAt(strokes, S.x0, S.y0))) editShapeAt(S.x0, S.y0); return; } // הקשה בלי גרירה: עריכת צורה קיימת
    commit({ add: [S.st], remove: [] });
    shapeEdit = { st: S.st };
    render();
  }

  // ----- סרט הסתרה: הקשה באצבע (או בעט, כשהכלי הוא סרט הסתרה) מגלה / מסתירה -----
  function tapeAt(list, x, y) {
    for (let i = list.length - 1; i >= 0; i--) if (list[i].type === 'tape' && inBox(tapeBox(list[i]), x, y)) return list[i];
    return null;
  }
  function flipTape(st) {
    if (!st) return false;
    if (!tapeOpen.delete(st.id)) tapeOpen.add(st.id);
    if (st.page === curPage) invalidateCache(); else freeOther(others.get(st.page));
    requestRender();
    return true;
  }
  function tapeTap(cx, cy) {
    if (loading) return false;
    const x = wx(cx), y = wy(cy);
    if (contOn() && (y < 0 || y > PAGE_H)) { // גלילה רציפה: סרט בעמוד אחר שעל המסך
      const o = stackPages().find((q) => y >= q.rel && y <= q.rel + q.h), info = o && others.get(o.pg.id);
      return !!(info && info.strokes) && flipTape(tapeAt(info.strokes, x, y - o.rel));
    }
    return flipTape(tapeAt(strokes, x, y));
  }
  function tapesAll(open) {
    pops.shape.hidden = true;
    const list = strokes.filter((s) => s.type === 'tape');
    if (!list.length) { toast('אין סרטי הסתרה בעמוד הזה'); return; }
    for (const s of list) if (open) tapeOpen.add(s.id); else tapeOpen.delete(s.id);
    invalidateCache(); requestRender();
  }
  // הסתרה של מה שנבחר בלאסו
  function coverSelection() {
    if (!sel || busy()) return;
    const B = sel.items.map((s) => s.bbox), b = [Math.min(...B.map((q) => q[0])), Math.min(...B.map((q) => q[1])), Math.max(...B.map((q) => q[2])), Math.max(...B.map((q) => q[3]))];
    const p = [Math.max(0, b[0] - 4), Math.max(0, b[1] - 4), Math.min(PAGE_W, b[2] + 4), Math.min(PAGE_H, b[3] + 4)];
    clearSelection();
    commit({ add: [shapeStroke({ k: 'rect', p }, { type: 'tape', color: settings.shape.tape, size: 2 })], remove: [] });
    render();
    toast('הקשה באצבע על הסרט מגלה ומסתירה');
  }

  // ----- זיהוי צורה מכתב יד (רק אחרי החזקת העט, אחרת הקו נשאר בדיוק כמו שצויר) -----
  function holdCheck() {
    const L = live, j = (L.n - 1) * 3, x = L.pts[j], y = L.pts[j + 1];
    if (L.hold && Math.hypot(x - L.hold.x, y - L.hold.y) < 6 / view.s) return; // העט כמעט לא זז (רעד קטן של היד לא מאפס)
    L.hold = { x, y };
    clearTimeout(holdTimer);
    holdTimer = setTimeout(() => holdFire(L), HOLD_MS);
  }
  function holdFire(L) {
    if (live !== L || L.shaped) return;
    // העט נלחץ במקום אחד (בלי לכתוב) על קו של צורה: הנקודה לא נשמרת, ומופיעות הידיות של הצורה
    const b = polyBox(Array.from({ length: L.n * 2 }, (_, i) => L.pts[(i >> 1) * 3 + (i & 1)]));
    if (Math.max(b[2] - b[0], b[3] - b[1]) * view.s < 6) {
      const st = shapeAt(L.pts[0], L.pts[1], true);
      if (!st) return;
      clearTimeout(holdTimer);
      live = null;
      if (L.fast) inkC.style.visibility = 'hidden';
      overlayDirty = true; clearOverlay(); render();
      shapeEdit = { st }; drawShapeHandles(); shapeHint();
      return;
    }
    if (!settings.holdShape || L.n < 6) return;
    let sh = null;
    try { sh = arrowJoin(L.pts, L.n) || recognizeShape(L.pts, L.n); } catch (err) { console.error(err); }
    if (!sh) return;
    L.shaped = sh;
    if (L.fast) inkC.style.visibility = 'hidden';
    if (sh.join) renderHide = new Set([sh.join.id]); // ראש חץ ליד קו קיים: הקו נעלם, החץ המלא מוצג במקומו
    render(); // הקו החופשי נעלם (עדיין לא נשמר), הצורה מוצגת מעליו
    drawShapePreview(shapeStroke(sh, L), '', 0, 0, false);
  }
  function resample(P, N) {
    let len = 0;
    for (let i = 1; i < P.length; i++) len += Math.hypot(P[i][0] - P[i - 1][0], P[i][1] - P[i - 1][1]);
    const step = len / (N - 1), out = [P[0].slice()];
    let acc = 0, prev = P[0];
    for (let i = 1; i < P.length; i++) {
      let cur = P[i], d = Math.hypot(cur[0] - prev[0], cur[1] - prev[1]);
      while (acc + d >= step && d > 0 && out.length < N) {
        const t = (step - acc) / d, q = [prev[0] + (cur[0] - prev[0]) * t, prev[1] + (cur[1] - prev[1]) * t];
        out.push(q); prev = q; d = Math.hypot(cur[0] - prev[0], cur[1] - prev[1]); acc = 0;
      }
      acc += d; prev = cur;
    }
    if (out.length < N) out.push(P[P.length - 1].slice());
    return { pts: out, len };
  }
  function rdp(P, eps, a, b, keep) {
    let md = 0, mi = -1;
    for (let i = a + 1; i < b; i++) {
      const d = ptSegDist(P[i][0], P[i][1], P[a][0], P[a][1], P[b][0], P[b][1]);
      if (d > md) { md = d; mi = i; }
    }
    if (md > eps) { rdp(P, eps, a, mi, keep); keep.push(mi); rdp(P, eps, mi, b, keep); }
  }
  // קו ישר שעובר הכי קרוב לנקודות (מרכז + כיוון)
  function fitLine(Q) {
    let mx = 0, my = 0;
    for (const q of Q) { mx += q[0]; my += q[1]; }
    mx /= Q.length; my /= Q.length;
    let sxx = 0, sxy = 0, syy = 0;
    for (const q of Q) { const dx = q[0] - mx, dy = q[1] - my; sxx += dx * dx; sxy += dx * dy; syy += dy * dy; }
    const a = 0.5 * Math.atan2(2 * sxy, sxx - syy);
    return { x: mx, y: my, dx: Math.cos(a), dy: Math.sin(a), sxx, sxy, syy };
  }
  function lineX(L1, L2) { // נקודת החיתוך של שני קווים (null אם כמעט מקבילים)
    const den = L1.dx * L2.dy - L1.dy * L2.dx;
    if (Math.abs(den) < 0.17) return null;
    const t = ((L2.x - L1.x) * L2.dy - (L2.y - L1.y) * L2.dx) / den;
    return [L1.x + L1.dx * t, L1.y + L1.dy * t];
  }
  // פינות: נקודות שבהן הכיוון משתנה בחדות (לפחות minTurn), השיא המקומי בלבד. מחזיר [{i, t}]
  function findCorners(R, closed, minTurn, kk) { // kk: רוחב החלון (גדול = גם פינה מעוגלת נספרת)
    const N = R.length, k = kk || Math.max(2, Math.round(N / 24)), T = new Array(N).fill(0);
    for (let i = 0; i < N; i++) {
      if (!closed && (i < k || i >= N - k)) continue;
      const a = R[(i - k + N) % N], b = R[i], c = R[(i + k) % N];
      let d = Math.abs(Math.atan2(c[1] - b[1], c[0] - b[0]) - Math.atan2(b[1] - a[1], b[0] - a[0]));
      if (d > Math.PI) d = 2 * Math.PI - d;
      T[i] = d;
    }
    const out = [];
    for (let i = 0; i < N; i++) {
      if (T[i] < minTurn) continue;
      let peak = true;
      for (let j = 1; j <= k && peak; j++) {
        const l = closed ? T[(i - j + N) % N] : (T[i - j] || 0), r = closed ? T[(i + j) % N] : (T[i + j] || 0);
        if (l > T[i] || r >= T[i]) peak = false;
      }
      if (peak) out.push({ i, t: T[i] });
    }
    return out;
  }
  // מצולע מתוך הפינות: כל צלע מיושרת לקו הכי קרוב לנקודות שלה, והקודקוד = חיתוך הצלעות (פינה מעוגלת ביד נעשית חדה)
  function polyFrom(C, idx, s) {
    const N = C.length, m = idx.length, lines = [];
    for (let j = 0; j < m; j++) {
      const a = idx[j], b = idx[(j + 1) % m], cnt = ((b - a + N) % N) || N, cut = Math.floor(cnt * 0.2), Q = [];
      for (let q = cut; q <= cnt - cut; q++) Q.push(C[(a + q) % N]);
      lines.push(fitLine(Q.length >= 2 ? Q : [C[a], C[b]]));
    }
    const V = [];
    for (let j = 0; j < m; j++) {
      const p = lineX(lines[(j - 1 + m) % m], lines[j]), c = C[idx[j]];
      V.push(p && Math.hypot(p[0] - c[0], p[1] - c[1]) < s * 0.5 ? p : c.slice());
    }
    return V;
  }
  function polyDist(C, V) { // מרחק ממוצע של הקו שצויר מהמצולע
    let sum = 0;
    for (const q of C) {
      let d = Infinity;
      for (let j = 0; j < V.length; j++) { const a = V[j], b = V[(j + 1) % V.length]; d = Math.min(d, ptSegDist(q[0], q[1], a[0], a[1], b[0], b[1])); }
      sum += d;
    }
    return sum / C.length;
  }
  // קו כמעט ישר? מחזיר [התחלה, סוף] או null
  function straight(P, minLen, tol, minTol) {
    const s = P[0], e = P[P.length - 1], gap = Math.hypot(e[0] - s[0], e[1] - s[1]);
    if (gap < minLen) return null;
    let md = 0;
    for (const q of P) md = Math.max(md, ptSegDist(q[0], q[1], s[0], s[1], e[0], e[1]));
    return md <= Math.max(minTol === undefined ? 4 : minTol, gap * tol) ? [s, e] : null;
  }
  // חץ בקו אחד: גוף ארוך + ראש (שתי כנפיים ליד הקצה, אחת מכל צד, שחוזרות אחורה). גם כשהראש צויר קודם
  function arrowOne(P, big) {
    const keep = [0];
    rdp(P, Math.max(1.5, big * 0.05), 0, P.length - 1, keep); // מינימום 1.5: בחץ קטן רעד של היד לא נעשה פינה
    keep.push(P.length - 1);
    const V = keep.sort((a, b) => a - b).map((i) => P[i]);
    if (V.length < 4) return null;
    const seg = (i) => Math.hypot(V[i + 1][0] - V[i][0], V[i + 1][1] - V[i][1]);
    let tail, tip, head;
    if (seg(0) >= seg(V.length - 2)) { tail = V[0]; tip = V[1]; head = V.slice(2); } else { tail = V[V.length - 1]; tip = V[V.length - 2]; head = V.slice(0, -2); }
    const L = Math.hypot(tip[0] - tail[0], tip[1] - tail[1]);
    if (L < 9) return null; // גם חץ קטן (שליש משבצת ומעלה)
    const ux = (tip[0] - tail[0]) / L, uy = (tip[1] - tail[1]) / L;
    let left = 0, right = 0;
    for (const h of head) {
      const dx = h[0] - tip[0], dy = h[1] - tip[1], d = Math.hypot(dx, dy);
      if (d > L * 0.6) return null; // משהו רחוק מהקצה: לא ראש חץ
      if (d < L * 0.06) continue;
      if (dx * ux + dy * uy > d * 0.2) return null; // כנף צריכה לחזור אחורה (לא קדימה)
      const side = dx * uy - dy * ux;
      if (side > d * 0.2) left++; else if (side < -d * 0.2) right++;
    }
    if (!left || !right) return null;
    const [x, y] = snapEnd(tail[0], tail[1], tip[0], tip[1]);
    return { k: 'arrow', p: [tail[0], tail[1], x, y] };
  }
  // ראש חץ ("V") שצויר ליד הקצה של קו ישר קיים: הקו והראש הופכים לחץ אחד
  function arrowJoin(pts, n) {
    const P = [];
    for (let i = 0; i < n; i++) P.push([pts[i * 3], pts[i * 3 + 1]]);
    const b = polyBox(P.flat()), big = Math.max(b[2] - b[0], b[3] - b[1]);
    if (big < 8) return null;
    const keep = [0];
    rdp(P, Math.max(2, big * 0.12), 0, P.length - 1, keep);
    keep.push(P.length - 1);
    const V = keep.sort((a, c) => a - c).map((i) => P[i]);
    if (V.length !== 3) return null;
    const [w1, B, w2] = V, a1 = Math.hypot(w1[0] - B[0], w1[1] - B[1]), a2 = Math.hypot(w2[0] - B[0], w2[1] - B[1]);
    if (Math.min(a1, a2) < Math.max(a1, a2) * 0.3) return null;
    let ang = Math.abs(Math.atan2(w1[1] - B[1], w1[0] - B[0]) - Math.atan2(w2[1] - B[1], w2[0] - B[0]));
    if (ang > Math.PI) ang = 2 * Math.PI - ang;
    if (ang < 15 * Math.PI / 180 || ang > 135 * Math.PI / 180) return null;
    const arm = Math.max(a1, a2), tol = Math.max(14, arm * 0.9);
    const mx = (w1[0] + w2[0]) / 2 - B[0], my = (w1[1] + w2[1]) / 2 - B[1]; // הראש "פתוח" לכיוון הזה
    let best = null, bd = tol;
    for (let i = strokes.length - 1, seen = 0; i >= 0 && seen < 25; i--, seen++) {
      const st = strokes[i];
      if (!notHl(st)) continue;
      let ends = null;
      if (st.shape && st.shape.k === 'line') ends = [[st.shape.p[0], st.shape.p[1]], [st.shape.p[2], st.shape.p[3]]];
      else if (!st.shape && st.n >= 2) {
        const Q = [];
        for (let j = 0; j < st.n; j++) Q.push([st.pts[j * 3], st.pts[j * 3 + 1]]);
        ends = straight(Q, Math.max(8, arm * 1.2), 0.07, 2); // גם קו קצר
      }
      if (!ends) continue;
      for (let e = 0; e < 2; e++) {
        const E = ends[e], O = ends[1 - e], d = Math.hypot(E[0] - B[0], E[1] - B[1]);
        if (d >= bd) continue;
        if (mx * (O[0] - E[0]) + my * (O[1] - E[1]) <= 0) continue; // הראש צריך להיפתח לכיוון גוף הקו
        bd = d; best = { st, O };
      }
    }
    if (!best) return null;
    const [x, y] = snapEnd(best.O[0], best.O[1], B[0], B[1]);
    return { k: 'arrow', p: [best.O[0], best.O[1], x, y], join: best.st };
  }
  // קו שבור פתוח (למשל חצי מסגרת: שתי צלעות סביב משהו): כל קטע מיושר לקו ישר, הפינות חדות
  function polyOpen(P, big) {
    const R = resample(P, 96).pts, N = R.length;
    const cs = findCorners(R, false, 35 * Math.PI / 180).map((c) => c.i);
    if (!cs.length || cs.length > 4) return null; // עד 5 קטעים: יותר = כנראה כתב (ש, מילה)
    const idx = [0].concat(cs, [N - 1]), lines = [];
    for (let j = 0; j < idx.length - 1; j++) {
      const a = idx[j], b = idx[j + 1], cut = Math.floor((b - a) * 0.2);
      if (b - a < 4) return null;
      lines.push(fitLine(R.slice(a + cut, b - cut + 1)));
    }
    const proj = (q, L) => { const t = (q[0] - L.x) * L.dx + (q[1] - L.y) * L.dy; return [L.x + L.dx * t, L.y + L.dy * t]; };
    const V = [proj(R[0], lines[0])];
    for (let j = 1; j < lines.length; j++) {
      const x = lineX(lines[j - 1], lines[j]), c = R[idx[j]];
      V.push(x && Math.hypot(x[0] - c[0], x[1] - c[1]) < big * 0.3 ? x : c.slice());
    }
    V.push(proj(R[N - 1], lines[lines.length - 1]));
    for (let j = 1; j < V.length; j++) if (Math.hypot(V[j][0] - V[j - 1][0], V[j][1] - V[j - 1][1]) < Math.max(12, big * 0.1)) return null;
    // הקו שצויר צריך להיות קרוב מאוד לקו השבור (אחרת זה כתב, לא צורה)
    let sum = 0, mx = 0;
    for (const q of R) {
      let d = Infinity;
      for (let j = 1; j < V.length; j++) d = Math.min(d, ptSegDist(q[0], q[1], V[j - 1][0], V[j - 1][1], V[j][0], V[j][1]));
      sum += d; mx = Math.max(mx, d);
    }
    if (sum / N > big * 0.035 || mx > big * 0.09) return null;
    // יישור: אם כל הקטעים כמעט אופקיים/אנכיים, הם נעשים אופקיים/אנכיים בדיוק (האורכים נשמרים)
    const ax = (j) => { const a = Math.abs(Math.atan2(V[j][1] - V[j - 1][1], V[j][0] - V[j - 1][0])) % (Math.PI / 2); return Math.min(a, Math.PI / 2 - a) < 15 * Math.PI / 180; };
    if (settings.shape.snap && V.every((_, j) => !j || ax(j))) {
      for (let j = 1; j < V.length; j++) {
        const dx = V[j][0] - V[j - 1][0], dy = V[j][1] - V[j - 1][1], d = Math.hypot(dx, dy);
        V[j] = Math.abs(dx) >= Math.abs(dy) ? [V[j - 1][0] + Math.sign(dx) * d, V[j - 1][1]] : [V[j - 1][0], V[j - 1][1] + Math.sign(dy) * d];
      }
    }
    return { k: 'pl', p: V.flat() };
  }
  function recognizeShape(pts, n) {
    let P = [];
    for (let i = 0; i < n; i++) P.push([pts[i * 3], pts[i * 3 + 1]]);
    const b0 = polyBox(P.flat()), big = Math.max(b0[2] - b0[0], b0[3] - b0[1]);
    if (big < 8) return null; // גם צורות קטנות (מסגרת סביב מספר / תשובה)
    let len = 0;
    for (let i = 1; i < n; i++) len += Math.hypot(P[i][0] - P[i - 1][0], P[i][1] - P[i - 1][1]);
    const s0 = P[0], e0 = P[n - 1], gap = Math.hypot(e0[0] - s0[0], e0[1] - s0[1]);
    const ar1 = arrowOne(P, big); // חץ קודם: בחץ קטן קצה הכנף קרוב להתחלה, והוא נראה "סגור"
    if (ar1) return ar1;
    // כמעט סגור: הקצה האחרון (או הראשון) הולך לכיוון ההתחלה (הסוף) אבל לא הגיע. סוגרים בקו ישר.
    // (סוגר "⊐" או חצי מסגרת לא: הצלע האחרונה שלהם לא מכוונת להתחלה)
    const towards = (i0, i1, tx, ty) => {
      const dx = P[i1][0] - P[i0][0], dy = P[i1][1] - P[i0][1], ex = tx - P[i1][0], ey = ty - P[i1][1];
      const l1 = Math.hypot(dx, dy), l2 = Math.hypot(ex, ey);
      return l1 > 2 && l2 > 0 && (dx * ex + dy * ey) / (l1 * l2) > Math.cos(30 * Math.PI / 180);
    };
    const tail = (from, dir, f) => { let i = from, d = 0; while (d < len * f && i + dir >= 0 && i + dir < n) { d += Math.hypot(P[i + dir][0] - P[i][0], P[i + dir][1] - P[i][1]); i += dir; } return i; };
    const nearClosed = gap <= len * 0.3 && !straight(P, 8, 0.07, 2) && [0.025, 0.045, 0.07].some((f) => // כמה אורכים: גם "זנב" קצר
      towards(tail(n - 1, -1, f), n - 1, s0[0], s0[1]) || towards(tail(0, 1, f), 0, e0[0], e0[1]));
    if (!nearClosed && gap > Math.max(Math.min(16, len * 0.5), len * 0.18)) { // פתוח: קו ישר, חץ או קו שבור (קו קצר: הקצוות רחוקים ביחס לאורך)
      const ln = straight(P, 8, 0.07, 2); // גם קו קצר (שליש משבצת), אבל ישר באמת (עקומה קטנה לא נעשית קו)
      if (ln) { const [x, y] = snapEnd(ln[0][0], ln[0][1], ln[1][0], ln[1][1]); return { k: 'line', p: [ln[0][0], ln[0][1], x, y] }; }
      return polyOpen(P, big);
    }
    // סגור. אם הקו עבר את נקודת ההתחלה (סגירה עם "זנב"), חותכים את מה שאחרי נקודת הסגירה
    let cut = n - 1, cd = Infinity;
    for (let i = Math.floor(n * 0.7); i < n; i++) { const d = Math.hypot(P[i][0] - s0[0], P[i][1] - s0[1]); if (d < cd) { cd = d; cut = i; } }
    if (cut > 2) P = P.slice(0, cut + 1);
    if (Math.hypot(P[P.length - 1][0] - s0[0], P[P.length - 1][1] - s0[1]) > 2) P.push(s0.slice()); // סגירת רווח בקו ישר
    const C0 = resample(P, 97).pts.slice(0, 96);
    // החלקה קלה: רעד של היד (יחסית גדול בצורה קטנה) לא נספר כפינה
    const smooth = (r) => C0.map((_, i) => { let x = 0, y = 0; for (let d = -r; d <= r; d++) { const q = C0[(i + d + 96) % 96]; x += q[0]; y += q[1]; } return [x / (2 * r + 1), y / (2 * r + 1)]; });
    const C = smooth(2), CP = smooth(1); // C: מלבן / עיגול (החלקה חזקה). CP: פינות של מצולע (חלשה, כדי שפינות לא ייעלמו)
    const b = polyBox(C.flat()), w = b[2] - b[0], h = b[3] - b[1];
    if (Math.min(w, h) < 7) return null;
    const sz = (w + h) / 4; // "רדיוס" ממוצע, לנרמול מרחקים
    // עיגול / אליפסה: מרחק ממוצע מהאליפסה שבתוך המלבן החוסם
    const cx = (b[0] + b[2]) / 2, cy = (b[1] + b[3]) / 2, rx = w / 2, ry = h / 2;
    let ellErr = 0;
    for (const q of C) ellErr += Math.abs(Math.hypot((q[0] - cx) / rx, (q[1] - cy) / ry) - 1);
    ellErr /= C.length;
    // מלבן ישר: כמה הקו קרוב לצלעות של המלבן החוסם. מלבן מהיר עם פינות עגולות עדיין קרוב לצלעות, עיגול לא
    let rectD = 0;
    for (const q of C) rectD += Math.min(q[0] - b[0], b[2] - q[0], q[1] - b[1], b[3] - q[1]);
    rectD /= C.length;
    // מצולע: 3 או 4 הפינות החדות ביותר; משולש אם הוא מתאים כמעט כמו מרובע
    const cs = findCorners(CP, true, 50 * Math.PI / 180).sort((p, q) => q.t - p.t);
    const csW = findCorners(C, true, 40 * Math.PI / 180, 8).sort((p, q) => q.t - p.t); // פינות מעוגלות
    let poly = null;
    const cand = [];
    if (csW.length >= 3 && csW.length <= 4) for (const m of [3, 4]) {
      if (csW.length < m) continue;
      const idx = csW.slice(0, m).map((c) => c.i).sort((p, q) => p - q), V = polyFrom(C, idx, sz);
      cand.push({ V, d: polyDist(C, V) * (1 + 0.25 * (m - 3)) });
    }
    if (cs.length >= 3) {
      const ms = [3, 4];
      if (cs.length >= 5 && cs.length <= 8 && big >= 40) ms.push(cs.length); // מצולע חופשי (5-8 פינות; בצורה קטנה רעד נראה כמו פינות)
      for (const m of ms) {
        if (cs.length < m || (m === 4 && cs.length > 4 && cs[4].t > cs[3].t * 0.75)) continue; // יותר מ-4 פינות ברורות: לא מרובע
        const idx = cs.slice(0, m).map((c) => c.i).sort((p, q) => p - q), V = polyFrom(CP, idx, sz);
        cand.push({ V, d: polyDist(CP, V) * (1 + 0.25 * (m - 3)) }); // פחות פינות עדיף כשההתאמה דומה
      }
    }
    cand.sort((p, q) => p.d - q.d);
    if (cand[0]) poly = cand[0];
    const ellD = ellErr * sz;
    // מקבילית / טרפז: המצולע מתאים הרבה יותר מהמלבן החוסם, אז לא מלבן
    if (rectD < ellD * 0.8 && rectD < sz * 0.12 && !(poly && poly.d < rectD * 0.5)) { const [x, y] = snapBox(b[0], b[1], b[2], b[3]); return { k: 'rect', p: [b[0], b[1], x, y] }; }
    if (poly && poly.d < sz * 0.14 && (poly.d < ellD * 0.85 || ellErr > 0.12)) {
      const V = poly.V;
      if (V.length >= 5) return { k: 'pg', p: levelPoly(V).flat() };
      if (V.length === 3) {
        let p = V.flat();
        for (let m = 0; m < 3; m++) { const q = snapTri(p, m); if (q !== p) { p = q; break; } }
        return { k: 'tri', p: levelPoly([[p[0], p[1]], [p[2], p[3]], [p[4], p[5]]]).flat() };
      }
      const axis = V.every((v, i) => {
        const u = V[(i + 1) % 4], a = Math.abs(Math.atan2(u[1] - v[1], u[0] - v[0])) % (Math.PI / 2);
        return Math.min(a, Math.PI / 2 - a) < 20 * Math.PI / 180;
      });
      if (axis) {
        const xs = V.map((v) => v[0]).sort((p, q) => p - q), ys = V.map((v) => v[1]).sort((p, q) => p - q);
        const x0 = (xs[0] + xs[1]) / 2, x1 = (xs[2] + xs[3]) / 2, y0 = (ys[0] + ys[1]) / 2, y1 = (ys[2] + ys[3]) / 2;
        const [x, y] = snapBox(x0, y0, x1, y1);
        return { k: 'rect', p: [x0, y0, x, y] };
      }
      return { k: 'quad', p: levelPoly(V).flat() };
    }
    if (ellErr < 0.14) {
      const [x, y] = snapBox(b[0], b[1], b[2], b[3]);
      return { k: 'ellipse', p: [b[0], b[1], x, y] };
    }
    return null;
  }

  // ----- מצביע לייזר: כל הקווים נשארים כל עוד ממשיכים לצייר, ונעלמים יחד ~2 שנ' אחרי ההרמה האחרונה.
  // לא נשמר ולא נכנס לביטול. laserPts = רשימת קווים (כל נגיעה = קו נפרד, בלי חיבור ביניהם) -----
  const LASER_HOLD = 1300, LASER_FADE = 700; // נעלם 1.3 שנ' אחרי ההרמה האחרונה (+ דהייה); במצב "נשאר": עד החלפת כלי
  let laserEnd = 0;
  function laserStart(x, y) {
    laserPts.push([]);
    laserAdd(x, y);
  }
  function laserUp() { laserLive = null; laserEnd = performance.now(); }
  function laserAdd(x, y) {
    const cur = laserPts[laserPts.length - 1];
    if (cur) cur.push(x, y);
    if (!laserRaf) laserRaf = requestAnimationFrame(laserFrame);
  }
  function laserFrame() {
    laserRaf = 0;
    const now = performance.now();
    const keep = settings.laserKeep && !laserLive;
    const f = laserLive || keep ? 1 : Math.max(0, Math.min(1, 1 - (now - laserEnd - LASER_HOLD) / LASER_FADE));
    overlayDirty = true; clearOverlay();
    if (f <= 0) { laserPts = []; return; }
    setWorld(octx, rendered);
    octx.lineCap = octx.lineJoin = 'round';
    const s = rendered.s;
    octx.globalAlpha = f;
    for (const [lw, col] of [[14, 'rgba(255,60,60,0.22)'], [5, 'rgba(255,40,40,0.95)'], [2, 'rgba(255,235,235,1)']]) {
      octx.lineWidth = lw / s;
      octx.strokeStyle = col;
      octx.beginPath();
      for (const L of laserPts) {
        if (!L.length) continue;
        octx.moveTo(L[0], L[1]);
        for (let i = 2; i < L.length; i += 2) octx.lineTo(L[i], L[i + 1]);
        if (L.length === 2) octx.lineTo(L[0] + 0.01, L[1]);
      }
      octx.stroke();
    }
    octx.globalAlpha = 1;
    const cur = laserPts[laserPts.length - 1], last = cur && cur.length ? { x: cur[cur.length - 2], y: cur[cur.length - 1] } : null;
    if (laserLive && last) {
      octx.globalAlpha = 1;
      octx.fillStyle = 'rgba(255,40,40,0.35)'; octx.beginPath(); octx.arc(last.x, last.y, 11 / s, 0, Math.PI * 2); octx.fill();
      octx.fillStyle = '#ff2a2a'; octx.beginPath(); octx.arc(last.x, last.y, 5 / s, 0, Math.PI * 2); octx.fill();
    }
    overlayDirty = true;
    if (!keep) laserRaf = requestAnimationFrame(laserFrame); // נשאר: ציור אחד, בלי לולאה (מצויר שוב רק כשהתצוגה זזה)
  }
  function laserRedraw() { if (laserPts.length && !laserRaf) laserRaf = requestAnimationFrame(laserFrame); }
  function laserClear() {
    if (laserRaf) { cancelAnimationFrame(laserRaf); laserRaf = 0; }
    if (!laserPts.length) return;
    laserPts = []; laserLive = null;
    overlayDirty = true; clearOverlay();
  }

  // ===================== מחק =====================
  function ptSegDist(px, py, x1, y1, x2, y2) {
    const dx = x2 - x1, dy = y2 - y1, l2 = dx * dx + dy * dy;
    let t = l2 ? ((px - x1) * dx + (py - y1) * dy) / l2 : 0;
    t = Math.max(0, Math.min(1, t));
    return Math.hypot(px - x1 - t * dx, py - y1 - t * dy);
  }
  function cross(ax, ay, bx, by, cx, cy) { return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax); }
  function segSegDist(ax, ay, bx, by, cx, cy, dx, dy) {
    const d1 = cross(ax, ay, bx, by, cx, cy), d2 = cross(ax, ay, bx, by, dx, dy);
    const d3 = cross(cx, cy, dx, dy, ax, ay), d4 = cross(cx, cy, dx, dy, bx, by);
    if (((d1 > 0 && d2 < 0) || (d1 < 0 && d2 > 0)) && ((d3 > 0 && d4 < 0) || (d3 < 0 && d4 > 0))) return 0;
    return Math.min(ptSegDist(ax, ay, cx, cy, dx, dy), ptSegDist(bx, by, cx, cy, dx, dy),
      ptSegDist(cx, cy, ax, ay, bx, by), ptSegDist(dx, dy, ax, ay, bx, by));
  }
  function hitStrokeSeg(st, x1, y1, x2, y2, R) {
    const b = st.bbox;
    if (Math.max(x1, x2) + R < b[0] || Math.min(x1, x2) - R > b[2] || Math.max(y1, y2) + R < b[1] || Math.min(y1, y2) - R > b[3]) return false;
    const r = R + st.size * 0.65, p = st.pts;
    if (st.n === 1) return ptSegDist(p[0], p[1], x1, y1, x2, y2) < r;
    for (let i = 0; i < st.n - 1; i++) {
      const a = i * 3;
      if (segSegDist(p[a], p[a + 1], p[a + 3], p[a + 4], x1, y1, x2, y2) < r) return true;
    }
    return false;
  }
  // מעקב לביטול: קווים מקוריים שנמחקו, וחלקים חדשים שנוצרו מחיתוך (חלק שנמחק שוב פשוט נעלם)
  function eraseTrackRemoved(st) {
    if (eraseState.added.has(st.id)) eraseState.added.delete(st.id);
    else eraseState.removedOrig.set(st.id, st);
  }

  // מחיקת שטח: מחזיר את חלקי הקו שנשארים, או null אם לא נמחק ממנו כלום
  function cutStroke(st, x1, y1, x2, y2, R) {
    const p = st.pts, n = st.n, dense = [];
    const step = Math.max(0.5, R / 4);
    for (let i = 0; i < n; i++) {
      const a = i * 3;
      if (i > 0) {
        const b = a - 3, dx = p[a] - p[b], dy = p[a + 1] - p[b + 1], d = Math.hypot(dx, dy);
        // מוסיפים נקודות ביניים רק ליד המחק, כדי שהחיתוך יהיה מדויק
        if (d > step && segSegDist(p[b], p[b + 1], p[a], p[a + 1], x1, y1, x2, y2) < R + st.size * 2) {
          const k = Math.ceil(d / step);
          for (let j = 1; j < k; j++) {
            const t = j / k;
            dense.push(p[b] + dx * t, p[b + 1] + dy * t, p[b + 2] + (p[a + 2] - p[b + 2]) * t);
          }
        }
      }
      dense.push(p[a], p[a + 1], p[a + 2]);
    }
    const pieces = [];
    let cur = [], removedAny = false;
    for (let i = 0; i < dense.length; i += 3) {
      const r = baseRadius(st, dense[i + 2]);
      if (ptSegDist(dense[i], dense[i + 1], x1, y1, x2, y2) < R + r) {
        removedAny = true;
        if (cur.length) { pieces.push(cur); cur = []; }
      } else cur.push(dense[i], dense[i + 1], dense[i + 2]);
    }
    if (cur.length) pieces.push(cur);
    if (!removedAny) return null;
    return pieces.filter((pc) => pc.length >= 6).map((pc) =>
      makeStroke({ id: newId(), page: st.page, type: st.type, color: st.color, size: st.size, t: st.t, g: st.g, pts: Float32Array.from(pc) }));
  }

  function eraseSeg(x1, y1, x2, y2) {
    const R = eraseState.R / view.s, hits = [];
    // סרט הסתרה סגור: המחק מוחק רק את הסרט, ולא את הכתב שמוסתר מתחתיו (עד סוף התנועה הזו). סרט גלוי: המחק עובד על הכתב
    const done = eraseState.tapes || (eraseState.tapes = []);
    const onTape = (st) => inBox(tapeBox(st), x1, y1) || inBox(tapeBox(st), x2, y2) || hitStrokeSeg(st, x1, y1, x2, y2, R);
    const tapes = strokes.filter((st) => tapeShut(st) && onTape(st));
    if (tapes.length) { tapes.forEach(eraseTrackRemoved); done.push(...tapes); removeStrokes(tapes); }
    if (done.some(onTape)) return;
    // טקסט שהומר מכתב יד נמחק כולו כשהמחק עובר עליו (בשני המצבים). תמונות רגילות לא נמחקות במחק.
    const texts = images.filter((im) => im.ink && im.page === curPage && hitTextImg(im, x1, y1, x2, y2, R));
    if (texts.length) { texts.forEach(eraseTrackRemoved); removeStrokes(texts); } // (removeStrokes כבר מבקש ציור בפריים הבא)
    for (const st of strokes) if (st.type !== 'tape' && hitStrokeSeg(st, x1, y1, x2, y2, R)) hits.push(st);
    if (!hits.length) return;
    if (settings.eraserMode === 'stroke') {
      hits.forEach(eraseTrackRemoved);
      removeStrokes(hits);
      return;
    }
    const gone = [], pieces = [];
    for (const st of hits) {
      const res = cutStroke(st, x1, y1, x2, y2, R);
      if (res) { gone.push(st); pieces.push(...res); }
    }
    if (!gone.length) return;
    gone.forEach(eraseTrackRemoved);
    for (const pc of pieces) eraseState.added.set(pc.id, pc);
    swapStrokes(gone, pieces, true);
  }

  function hitTextImg(im, x1, y1, x2, y2, R) {
    const n = Math.max(1, Math.ceil(Math.hypot(x2 - x1, y2 - y1) / Math.max(1, R)));
    for (let i = 0; i <= n; i++) {
      const [lx, ly] = imgLocal(im, x1 + (x2 - x1) * i / n, y1 + (y2 - y1) * i / n);
      if (Math.abs(lx) <= im.iw / 2 + R && Math.abs(ly) <= im.ih / 2 + R) return true;
    }
    return false;
  }
  // מחק דינמי: בתנועה מהירה גדל, באיטית חוזר לגודל שנבחר
  function updateEraserRadius(e) {
    const E = eraseState, base = ERASER_SIZES[settings.eraserSize];
    const dt = e.timeStamp - E.lt;
    if (dt > 0) {
      const v = Math.hypot(e.clientX - E.lsx, e.clientY - E.lsy) / dt;
      E.v = E.v * 0.7 + v * 0.3;
    }
    E.lsx = e.clientX; E.lsy = e.clientY; E.lt = e.timeStamp;
    if (!settings.eraserDynamic) { E.R = base; return; }
    const max = Math.max(base * 1.6, ERASER_DYN_MAX);
    const k = Math.min(1, Math.max(0, (E.v - 0.3) / 1.0)); // 0 באיטי, 1 במהיר
    E.R = base + (max - base) * k;
  }

  function drawEraserCursor(cx, cy) {
    clearOverlay();
    octx.setTransform(dpr, 0, 0, dpr, 0, 0);
    octx.beginPath();
    octx.arc(cx - stageLeft, cy - stageTop, eraseState ? eraseState.R : ERASER_SIZES[settings.eraserSize], 0, Math.PI * 2);
    octx.lineWidth = 1.5;
    octx.strokeStyle = 'rgba(80,80,80,0.7)';
    octx.stroke();
    overlayDirty = true;
  }

  // ===================== שרבוט למחיקה =====================
  // כדי שמחיקה בשרבוט לא תיראה כמו "הקו נמחק לבד"
  function scribbleToast() { toast('נמחק בשרבוט · ביטול מחזיר'); }
  // שרבוט = הרבה תנועה בשטח קטן: הלוך-חזור (בכל כיוון, גם כשהיד זזה לאורך המילה) או עיגולים חוזרים.
  // כתב רגיל לא מגיע לזה: יש בו מעט חזרות חדות ביחס לגודל, והקו לא "ממלא" את השטח.
  function isScribble(st) {
    const n = st.n, p = st.pts;
    if (n < 10) return false;
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity, len = 0;
    for (let i = 0; i < n; i++) {
      const x = p[i * 3], y = p[i * 3 + 1];
      if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y;
      if (i) len += Math.hypot(x - p[i * 3 - 3], y - p[i * 3 - 2]);
    }
    const w = x1 - x0, h = y1 - y0, diag = Math.hypot(w, h);
    if (Math.max(w, h) < 8) return false;
    const ratio = len / diag; // כמה פעמים הקו "עובר" על השטח
    if (ratio < 1.8) return false;
    // דגימה במרחקים שווים (רעד קטן של היד לא נספר כשינוי כיוון)
    const step = Math.max(1.5, diag * 0.015), Q = [[p[0], p[1]]];
    let acc = 0;
    for (let i = 1; i < n; i++) {
      const a = Q[Q.length - 1], x = p[i * 3], y = p[i * 3 + 1], d = Math.hypot(x - a[0], y - a[1]);
      acc = d;
      if (acc >= step) Q.push([x, y]);
    }
    if (Q.length < 8) return false;
    // חזרות חדות (פנייה של יותר מ-100° בקטע קצר), כל "רגל" בין חזרות באורך של לפחות רבע מהצד הקצר
    const minLeg = Math.max(4, Math.min(w, h) * 0.25);
    let cusps = 0, turn = 0, lastCusp = 0;
    const cut = [0];
    for (let i = 2; i < Q.length - 2; i++) {
      const a = Q[i - 2], b = Q[i], c = Q[i + 2];
      let d = Math.abs(Math.atan2(c[1] - b[1], c[0] - b[0]) - Math.atan2(b[1] - a[1], b[0] - a[0]));
      if (d > Math.PI) d = 2 * Math.PI - d;
      if (d > 100 * Math.PI / 180) {
        let leg = 0;
        for (let j = lastCusp + 1; j <= i; j++) leg += Math.hypot(Q[j][0] - Q[j - 1][0], Q[j][1] - Q[j - 1][1]);
        if (leg >= minLeg) { cusps++; lastCusp = i; cut.push(i); }
      }
      const q = Q[i - 1];
      let t = Math.atan2(b[1] - q[1], b[0] - q[0]) - Math.atan2(q[1] - Q[i - 2][1], q[0] - Q[i - 2][0]);
      while (t > Math.PI) t -= 2 * Math.PI;
      while (t < -Math.PI) t += 2 * Math.PI;
      turn += t;
    }
    if (cusps >= 4) { // הלוך-חזור: כל "רגל" הפוכה לקודמת ומקבילה לזו שלפניה (בכתב רגיל הכיוונים מגוונים)
      cut.push(Q.length - 1);
      const dir = [];
      for (let j = 1; j < cut.length; j++) { const a = Q[cut[j - 1]], b = Q[cut[j]]; dir.push(Math.atan2(b[1] - a[1], b[0] - a[0])); }
      const diff = (u, v) => { let d = Math.abs(u - v) % (2 * Math.PI); return d > Math.PI ? 2 * Math.PI - d : d; };
      let good = 0;
      for (let j = 0; j < dir.length - 1; j++) {
        if (diff(dir[j], dir[j + 1]) > 100 * Math.PI / 180 && (j + 2 >= dir.length || diff(dir[j], dir[j + 2]) < 45 * Math.PI / 180)) good++;
      }
      if (good >= Math.max(4, (dir.length - 1) * 0.7)) return true;
    }
    return ratio >= 3.5 && Math.abs(turn) >= 6 * Math.PI; // עיגולים חוזרים (לפחות 3 סיבובים באותו כיוון)
  }
  function convexHull(p, n) {
    const pts = [];
    for (let i = 0; i < n; i++) pts.push([p[i * 3], p[i * 3 + 1]]);
    pts.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    const cr = (o, a, b) => (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]);
    const lower = [], upper = [];
    for (const q of pts) { while (lower.length >= 2 && cr(lower[lower.length - 2], lower[lower.length - 1], q) <= 0) lower.pop(); lower.push(q); }
    for (let i = pts.length - 1; i >= 0; i--) { const q = pts[i]; while (upper.length >= 2 && cr(upper[upper.length - 2], upper[upper.length - 1], q) <= 0) upper.pop(); upper.push(q); }
    upper.pop(); lower.pop();
    return lower.concat(upper);
  }
  function inConvex(hull, x, y) {
    if (hull.length < 3) return false;
    let sign = 0;
    for (let i = 0; i < hull.length; i++) {
      const a = hull[i], b = hull[(i + 1) % hull.length];
      const c = (b[0] - a[0]) * (y - a[1]) - (b[1] - a[1]) * (x - a[0]);
      if (c !== 0) { const sg = c > 0 ? 1 : -1; if (!sign) sign = sg; else if (sg !== sign) return false; }
    }
    return true;
  }
  function scribbleHits(sc) {
    const hull = convexHull(sc.pts, sc.n), sb = sc.bbox;
    const diag = Math.hypot(sb[2] - sb[0], sb[3] - sb[1]);
    const hits = [];
    // שרבוט על סרט הסתרה סגור מוחק רק אותו; כתב שמוסתר מתחת לסרט לא נמחק בלי שרואים
    const shut = strokes.filter(tapeShut), mx = (sb[0] + sb[2]) / 2, my = (sb[1] + sb[3]) / 2;
    const top = shut.filter((st) => inBox(tapeBox(st), mx, my));
    if (top.length) return top;
    for (const st of strokes) {
      const b = st.bbox;
      if (st.type === 'tape' || shut.some((t) => inBox(tapeBox(t), (b[0] + b[2]) / 2, (b[1] + b[3]) / 2))) continue;
      if (b[2] < sb[0] || b[0] > sb[2] || b[3] < sb[1] || b[1] > sb[3]) continue;
      let inside = 0;
      for (let i = 0; i < st.n; i++) if (inConvex(hull, st.pts[i * 3], st.pts[i * 3 + 1])) inside++;
      if (inside / st.n >= 0.4) { hits.push(st); continue; }
      if (Math.hypot(b[2] - b[0], b[3] - b[1]) > diag * 2) continue; // לא מוחקים קו גדול שרק נגענו בקצהו
      let crossed = false;
      const r = (sc.size + st.size) * 0.5;
      for (let i = 0; i < sc.n - 1 && !crossed; i++) {
        const a = i * 3;
        if (hitStrokeSeg(st, sc.pts[a], sc.pts[a + 1], sc.pts[a + 3], sc.pts[a + 4], r * 0.5)) crossed = true;
      }
      if (crossed) hits.push(st);
    }
    return hits;
  }

  // ===================== לאסו =====================
  // המסגרת נשארת בדיוק בצורה שצוירה. נבחר רק מה שבתוכה; קו שחוצה את הגבול נחתך בגבול.
  // החיתוך מתבצע בפועל רק כשמזיזים/משנים גודל (בחירה בלי פעולה לא משנה כלום).
  function inPoly(poly, x, y) {
    let c = false;
    for (let i = 0, j = poly.length - 2; i < poly.length; j = i, i += 2) {
      const xi = poly[i], yi = poly[i + 1], xj = poly[j], yj = poly[j + 1];
      if ((yi > y) !== (yj > y) && x < (xj - xi) * (y - yi) / (yj - yi) + xi) c = !c;
    }
    return c;
  }
  function polyBox(poly) {
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    for (let i = 0; i < poly.length; i += 2) {
      const x = poly[i], y = poly[i + 1];
      if (x < x0) x0 = x; if (x > x1) x1 = x;
      if (y < y0) y0 = y; if (y > y1) y1 = y;
    }
    return [x0, y0, x1, y1];
  }
  // קו שעובר דרך הלאסו בלי נקודה בפנים (למשל פס ישר של מדגש)
  function crossesPoly(st, poly) {
    const p = st.pts, m = poly.length;
    for (let i = 0; i < st.n - 1; i++) {
      const a = i * 3, ax = p[a], ay = p[a + 1], bx = p[a + 3], by = p[a + 4];
      for (let j = 0; j < m; j += 2) {
        const k = (j + 2) % m, cx = poly[j], cy = poly[j + 1], dx = poly[k], dy = poly[k + 1];
        const d1 = cross(ax, ay, bx, by, cx, cy), d2 = cross(ax, ay, bx, by, dx, dy);
        if ((d1 > 0) === (d2 > 0)) continue;
        const d3 = cross(cx, cy, dx, dy, ax, ay), d4 = cross(cx, cy, dx, dy, bx, by);
        if ((d3 > 0) !== (d4 > 0)) return true;
      }
    }
    return false;
  }
  function tPoly(poly, T) { return poly.map((v, i) => (i & 1 ? v * T.k + T.ty : v * T.k + T.tx)); }

  function computeSelection(poly) {
    const pb = polyBox(poly), items = [], whole = [], remove = [], keep = [], gs = groupsIn(poly, pb);
    for (const st of strokes) {
      if (st.g && gs.has(st.g)) { items.push(st); whole.push(st); continue; } // גזיר שנבחר: כולו
      const b = st.bbox;
      if (b[2] < pb[0] || b[0] > pb[2] || b[3] < pb[1] || b[1] > pb[3]) continue;
      if (st.type === 'tape') { // סרט הסתרה: תמיד שלם (לפי המרכז, או כל נגיעה במצב "קו שלם")
        const t = tapeBox(st);
        if (inPoly(poly, (t[0] + t[2]) / 2, (t[1] + t[3]) / 2) || (settings.lassoMode === 'whole' && crossesPoly(st, poly))) { items.push(st); whole.push(st); }
        continue;
      }
      const p = st.pts, n = st.n, ins = new Uint8Array(n);
      let cnt = 0;
      for (let i = 0; i < n; i++) if (inPoly(poly, p[i * 3], p[i * 3 + 1])) { ins[i] = 1; cnt++; }
      if (settings.lassoMode === 'whole') { // קו שלם: כל קו שהלאסו נוגע בו נבחר כולו
        if (cnt || crossesPoly(st, poly)) { items.push(st); whole.push(st); }
        continue;
      }
      if (!cnt) continue;
      if (cnt === n) { items.push(st); whole.push(st); continue; }
      // חיתוך בגבול: נקודת המעבר נמצאת בחיפוש בינארי על המקטע
      const inRuns = [], outRuns = [];
      let cur = [p[0], p[1], p[2]], curIn = ins[0];
      for (let i = 1; i < n; i++) {
        const a = (i - 1) * 3, c = i * 3;
        if (ins[i] !== curIn) {
          let lo = 0, hi = 1;
          for (let it = 0; it < 12; it++) {
            const m = (lo + hi) / 2;
            const isIn = inPoly(poly, p[a] + (p[c] - p[a]) * m, p[a + 1] + (p[c + 1] - p[a + 1]) * m) ? 1 : 0;
            if (isIn === curIn) lo = m; else hi = m;
          }
          const t = (lo + hi) / 2;
          const bx = p[a] + (p[c] - p[a]) * t, by = p[a + 1] + (p[c + 1] - p[a + 1]) * t, bp = p[a + 2] + (p[c + 2] - p[a + 2]) * t;
          cur.push(bx, by, bp);
          (curIn ? inRuns : outRuns).push(cur);
          cur = [bx, by, bp];
          curIn = ins[i];
        }
        cur.push(p[c], p[c + 1], p[c + 2]);
      }
      (curIn ? inRuns : outRuns).push(cur);
      const mk = (pc) => makeStroke({ id: newId(), page: st.page, type: st.type, color: st.color, size: st.size, t: st.t, g: st.g, pts: Float32Array.from(pc) });
      remove.push(st);
      for (const r of inRuns) items.push(mk(r));
      for (const r of outRuns) keep.push(mk(r));
    }
    // תמונה נבחרת שלמה (לא נחתכת) אם המרכז שלה בתוך הלאסו; במצב "קו שלם" גם אם פינה בפנים
    // טקסט מוקלד: נבחר אם יש אות בתוך הלאסו; האותיות שבפנים נזכרות (צבע רק להן)
    const part = new Map();
    for (const im of images) {
      const k = im.corners;
      if (im.g) {
        if (gs.has(im.g)) { items.push(im); whole.push(im); continue; }
        if (!isTyped(im) && groupOf(im.g).length > 1) continue; // לאסו קטן בתוך גזיר: רק הכתב שסומן
      }
      if (isTyped(im)) {
        const ib = polyBox(k);
        if (ib[2] < pb[0] || ib[0] > pb[2] || ib[3] < pb[1] || ib[1] > pb[3]) continue;
        let r = null;
        try { r = typedCharsIn(im, poly); } catch (err) { console.error(err); }
        if (r && r.inside.size) {
          items.push(im); whole.push(im);
          if (r.inside.size < r.total) part.set(im, r.inside);
          continue;
        }
        if (r && r.total) continue;
      }
      if (inPoly(poly, im.cx, im.cy) || (settings.lassoMode === 'whole' &&
        (inPoly(poly, k[0], k[1]) || inPoly(poly, k[2], k[3]) || inPoly(poly, k[4], k[5]) || inPoly(poly, k[6], k[7])))) {
        items.push(im); whole.push(im);
      }
    }
    return { poly: gs.size ? boxPoly(items) : poly, items, whole, remove, keep, part };
  }
  // ----- גזיר (העתקת אזור): תמונה + הכתב שעליה, עם אותו g -----
  const groupOf = (g) => images.concat(strokes).filter((k) => k.g === g);
  function boxPoly(items) {
    const B = items.map((k) => k.bbox), x0 = Math.min(...B.map((b) => b[0])), y0 = Math.min(...B.map((b) => b[1])), x1 = Math.max(...B.map((b) => b[2])), y1 = Math.max(...B.map((b) => b[3]));
    return [x0, y0, x1, y0, x1, y1, x0, y1];
  }
  // הגזירים שהלאסו בוחר: המרכז של התמונה בפנים, והלאסו מכסה לפחות חצי ממנה
  function groupsIn(poly, pb) {
    const out = new Set();
    for (const im of images) {
      if (!im.g || isTyped(im) || out.has(im.g) || !inPoly(poly, im.cx, im.cy) || groupOf(im.g).length < 2) continue;
      const b = im.bbox, w = Math.min(b[2], pb[2]) - Math.max(b[0], pb[0]), h = Math.min(b[3], pb[3]) - Math.max(b[1], pb[1]);
      if (w > 0 && h > 0 && w * h >= (b[2] - b[0]) * (b[3] - b[1]) / 2) out.add(im.g);
    }
    return out;
  }
  // עותק חדש של גזיר הוא גזיר נפרד (אחרת נגיעה באחד בוחרת את שניהם)
  function regroup(list) {
    const m = new Map();
    for (const k of list) if (k.g) { if (!m.has(k.g)) m.set(k.g, uid()); k.g = m.get(k.g); }
    return list;
  }
  // בחירה של פריטים שלמים; תמונה בודדת מקבלת מסגרת לפי הצורה שלה (גם מסובבת) וכפתורי חיתוך/סיבוב
  function makeSel(items, poly, crop) {
    const one = items.length === 1 && items[0].img ? items[0] : null;
    return { poly: one ? one.corners.slice() : poly, items, whole: items, remove: [], keep: [], img: one, crop: !!(one && crop) };
  }
  function imageAt(x, y) {
    for (let i = images.length - 1; i >= 0; i--) {
      const [lx, ly] = imgLocal(images[i], x, y);
      if (Math.abs(lx) <= images[i].iw / 2 && Math.abs(ly) <= images[i].ih / 2) return images[i];
    }
    return null;
  }
  function selectImage(im) {
    clearSelection();
    const grp = im.g ? groupOf(im.g) : [];
    sel = grp.length > 1 ? makeSel(grp, boxPoly(grp)) : makeSel([im]);
    updateUI();
    drawSelOverlay();
  }

  function startLasso(e, x, y) {
    lassoLive = { pointerId: e.pointerId, pts: [x, y] };
    drawLassoLive();
  }
  function addLassoPoint(x, y) {
    const P = lassoLive.pts, n = P.length;
    if (Math.hypot(x - P[n - 2], y - P[n - 1]) * view.s < 2) return;
    P.push(x, y);
  }
  function drawLassoLive() {
    overlayDirty = true;
    clearOverlay();
    const P = lassoLive.pts, s = rendered.s;
    setWorld(octx, rendered);
    octx.beginPath();
    octx.moveTo(P[0], P[1]);
    for (let i = 2; i < P.length; i += 2) octx.lineTo(P[i], P[i + 1]);
    octx.lineWidth = 1.5 / s;
    octx.setLineDash([6 / s, 5 / s]);
    octx.strokeStyle = SEL_BLUE;
    octx.stroke();
    octx.setLineDash([]);
    overlayDirty = true;
  }
  function finishLasso() {
    const P = lassoLive.pts;
    lassoLive = null;
    overlayDirty = true; clearOverlay();
    const b = polyBox(P);
    if (P.length < 6 || ((b[2] - b[0]) * view.s < 6 && (b[3] - b[1]) * view.s < 6)) {
      if (editShapeAt(P[0], P[1])) return; // הקשה על צורה: ידיות לעריכה
      const im = imageAt(P[0], P[1]); // הקשה בלאסו על תמונה: בוחרת אותה
      if (im) selectImage(im);
      return;
    }
    const S = computeSelection(P), area = areaParts(P, S.items);
    if (!S.items.length) { // אין כתב, אבל יש שם PDF / חלק מתמונה: אפשר להעתיק את האזור
      if (!area) return;
      sel = Object.assign(S, { area: P });
      updateUI(); drawSelOverlay();
      showSelMenu((b[0] + b[2]) / 2 * view.s + view.ox + stageLeft, b[1] * view.s + view.oy + stageTop);
      return;
    }
    // חלק מטקסט מוקלד: הבחירה נשארת בצורת הלאסו (ולא מסגרת סביב כל הטקסט), והצבע רק לאותיות שבפנים
    sel = S.items.length === 1 && S.items[0].img && !S.part.size ? makeSel(S.items) : S;
    if (area) sel.area = P;
    // צורה אחת שלמה בלאסו: הידיות שלה (שינוי גודל/צורה), וגרירה בפנים = הזזה
    if (S.items.length === 1 && S.items[0].shape && !S.remove.length && S.whole.includes(S.items[0])) sel.shapeSt = S.items[0];
    updateUI();
    drawSelOverlay();
  }

  function clearSelection() {
    if (!sel && !selDrag) return;
    const wasLifted = selDrag && selDrag.lifted;
    sel = null; selDrag = null;
    renderHide = renderExtra = null;
    overlayDirty = true; clearOverlay();
    if (wasLifted) render();
    updateUI();
  }

  // ידיות שינוי גודל בפינות (רק עיגולים קטנים, בלי מלבן סביב הבחירה)
  function selHandles(poly, s, img) {
    const b = polyBox(poly), pad = 12 / s;
    if (img && poly.length === 8) { // תמונה: הידיות בפינות שלה (גם כשהיא מסובבת), קצת החוצה
      const cx = (poly[0] + poly[2] + poly[4] + poly[6]) / 4, cy = (poly[1] + poly[3] + poly[5] + poly[7]) / 4, out = [];
      for (let i = 0; i < 8; i += 2) {
        const dx = poly[i] - cx, dy = poly[i + 1] - cy, d = Math.hypot(dx, dy) || 1;
        out.push([poly[i] + dx / d * pad, poly[i + 1] + dy / d * pad]);
      }
      return out;
    }
    return [[b[0] - pad, b[1] - pad], [b[2] + pad, b[1] - pad], [b[2] + pad, b[3] + pad], [b[0] - pad, b[3] + pad]];
  }
  function drawSelOverlay() {
    overlayDirty = true;
    clearOverlay();
    if (!sel) return;
    const T = selDrag ? selDrag.T : { k: 1, tx: 0, ty: 0 }, s = rendered.s;
    const cropping = selDrag && (selDrag.mode === 'crop' || selDrag.mode === 'rot') && selDrag.preview;
    setWorld(octx, rendered);
    if (selDrag && selDrag.lifted) {
      octx.save();
      octx.beginPath(); octx.rect(0, 0, PAGE_W, PAGE_H); octx.clip();
      octx.transform(T.k, 0, 0, T.k, T.tx, T.ty);
      const list = cropping ? [selDrag.preview] : sel.items;
      for (const it of list) if (it.img) drawImg(octx, it);
      for (const it of list) if (!it.img) drawInk(octx, it);
      octx.restore();
      octx.globalAlpha = 1;
    }
    const poly = cropping ? selDrag.preview.corners : tPoly(sel.poly, T);
    const shown = cropping ? selDrag.preview : sel.img; // התמונה כפי שהיא עכשיו (לידיות החיתוך והסיבוב)
    octx.beginPath();
    octx.moveTo(poly[0], poly[1]);
    for (let i = 2; i < poly.length; i += 2) octx.lineTo(poly[i], poly[i + 1]);
    octx.closePath();
    octx.fillStyle = 'rgba(30,79,216,0.05)';
    octx.fill();
    octx.lineWidth = 1.5 / s;
    octx.setLineDash([6 / s, 5 / s]);
    octx.strokeStyle = SEL_BLUE;
    octx.stroke();
    octx.setLineDash([]);
    if (!sel.items.length) return; // אזור בלבד: אין מה להזיז
    if (sel.shapeSt && strokes.includes(sel.shapeSt)) { // צורה: הידיות שלה במקום ארבע הפינות
      if (!(selDrag && selDrag.lifted)) drawHandleDots(sel.shapeSt.shape);
      overlayDirty = true;
      return;
    }
    for (const [hx, hy] of selHandles(poly, s, !!sel.img)) {
      octx.beginPath();
      octx.arc(hx, hy, 8 / s, 0, Math.PI * 2);
      octx.fillStyle = '#fff';
      octx.fill();
      octx.lineWidth = 2 / s;
      octx.stroke();
    }
    if (shown && !(selDrag && selDrag.lifted && !cropping)) {
      // ידית סיבוב: עיגול מעל התמונה, גוררים אותו לכל זווית
      const [tx, ty] = imgWorld(shown, 0, -shown.ih / 2), [rx, ry] = rotHandle(shown, s);
      octx.beginPath(); octx.moveTo(tx, ty); octx.lineTo(rx, ry);
      octx.lineWidth = 1.5 / s; octx.strokeStyle = SEL_BLUE; octx.stroke();
      octx.beginPath(); octx.arc(rx, ry, 11 / s, 0, Math.PI * 2);
      octx.fillStyle = SEL_BLUE; octx.fill();
      octx.beginPath(); octx.arc(rx, ry, 5 / s, -0.3, Math.PI * 1.4);
      octx.strokeStyle = '#fff'; octx.lineWidth = 1.8 / s; octx.stroke();
      if (selDrag && selDrag.mode === 'rot' && cropping) { // הזווית בזמן הסיבוב
        const deg = Math.round(shown.ang > 180 ? shown.ang - 360 : shown.ang) + '°';
        octx.font = (15 / s) + 'px system-ui, sans-serif';
        octx.textAlign = 'center'; octx.textBaseline = 'middle';
        const w = octx.measureText(deg).width + 16 / s;
        octx.fillStyle = 'rgba(30,30,30,0.8)';
        octx.fillRect(rx - w / 2, ry - 44 / s, w, 24 / s);
        octx.fillStyle = '#fff';
        octx.fillText(deg, rx, ry - 32 / s);
      }
    }
    if (sel.crop && shown) { // מצב חיתוך: פסים באמצע כל צלע, גוררים אותם פנימה
      octx.lineCap = 'round';
      octx.lineWidth = 6 / s;
      octx.strokeStyle = SEL_BLUE;
      const a = shown.ang * Math.PI / 180, c = Math.cos(a), sn = Math.sin(a);
      for (const [mx, my, e] of cropMids(shown)) {
        const L = Math.min(14 / s, (e % 2 ? shown.iw : shown.ih) / 4);
        const dx = e % 2 ? c : -sn, dy = e % 2 ? sn : c; // כיוון הצלע
        octx.beginPath(); octx.moveTo(mx - dx * L, my - dy * L); octx.lineTo(mx + dx * L, my + dy * L);
        octx.stroke();
      }
      octx.lineCap = 'butt';
    }
    overlayDirty = true;
  }
  function rotHandle(im, s) { return imgWorld(im, 0, -im.ih / 2 - 36 / s); }
  // אמצע הצלעות (בדף) לפי הסדר: שמאל, עליון, ימין, תחתון של התמונה (לפני סיבוב)
  function cropMids(im) {
    return [[-im.iw / 2, 0, 0], [0, -im.ih / 2, 1], [im.iw / 2, 0, 2], [0, im.ih / 2, 3]].map(([lx, ly, e]) => [...imgWorld(im, lx, ly), e]);
  }
  // חיתוך: הצלע i זזה פנימה לפי התנועה (dx,dy) בכיוון הצלע של התמונה, גם כשהיא מסובבת
  function cropImg(im, i, dx, dy) {
    const a = im.ang * Math.PI / 180, cs = Math.cos(a), sn = Math.sin(a);
    const d = i % 2 === 0 ? dx * cs + dy * sn : -dx * sn + dy * cs;
    const a0 = i < 2 ? d : -d;
    const c = im.crop.slice();
    const span = i % 2 === 0 ? c[2] - c[0] : c[3] - c[1];
    const disp = i % 2 === 0 ? im.iw : im.ih;
    const minSpan = Math.min(span, Math.max(0.02, span * 20 / disp));
    const room = i === 0 ? c[0] : i === 1 ? c[1] : i === 2 ? 1 - c[2] : 1 - c[3]; // כמה אפשר להחזיר החוצה
    const sd = Math.max(-room, Math.min(a0 / disp * span, span - minSpan));
    if (i === 0) c[0] += sd; else if (i === 1) c[1] += sd; else if (i === 2) c[2] -= sd; else c[3] -= sd;
    const m = sd / span * disp; // כמה הצלע זזה ביחידות דף
    let iw = im.iw, ih = im.ih, lx = 0, ly = 0;
    if (i % 2 === 0) { iw -= m; lx = i === 0 ? m / 2 : -m / 2; } else { ih -= m; ly = i === 1 ? m / 2 : -m / 2; }
    const [cx, cy] = imgWorld(im, lx, ly);
    return makeImg(Object.assign(imgRec(im), { cx, cy, iw, ih, crop: c }));
  }
  function rotateImg(im, x0, y0, x, y) {
    let ang = im.ang + (Math.atan2(y - im.cy, x - im.cx) - Math.atan2(y0 - im.cy, x0 - im.cx)) * 180 / Math.PI;
    ang = ((Math.round(ang) % 360) + 360) % 360;
    const near = Math.round(ang / 90) * 90;
    if (Math.abs(ang - near) <= 4) ang = near % 360; // קרוב לישר: נצמד לישר
    return makeImg(Object.assign(imgRec(im), { ang }));
  }

  function selHit(x, y, touch) {
    const near = touch ? 32 : 24;
    if (!sel.items.length) return inPoly(sel.poly, x, y) ? { mode: 'move' } : null;
    if (sel.img) {
      const [rx, ry] = rotHandle(sel.img, view.s);
      if (Math.hypot(x - rx, y - ry) * view.s < near) return { mode: 'rot' };
      if (sel.crop) for (const [mx, my, e] of cropMids(sel.img)) if (Math.hypot(x - mx, y - my) * view.s < near) return { mode: 'crop', edge: e };
    }
    if (sel.shapeSt && strokes.includes(sel.shapeSt)) {
      let bi = -1, bd = near;
      shapeHandles(sel.shapeSt.shape).forEach(([hx, hy], i) => { const d = Math.hypot(x - hx, y - hy) * view.s; if (d < bd) { bd = d; bi = i; } });
      if (bi >= 0) return { mode: 'shapeH', i: bi };
      return inPoly(sel.poly, x, y) || shapeAt(x, y, false) === sel.shapeSt ? { mode: 'move' } : null;
    }
    const hs = selHandles(sel.poly, view.s, !!sel.img);
    for (let i = 0; i < 4; i++) {
      if (Math.hypot(x - hs[i][0], y - hs[i][1]) * view.s < near) return { mode: 'scale', h: hs[i], anchor: hs[(i + 2) % 4] };
    }
    if (inPoly(sel.poly, x, y)) return { mode: 'move' };
    return null;
  }
  function startSelDrag(e, x, y, hit) {
    if (hit.mode === 'shapeH') { // ידית של צורה בלאסו: עוברים לעריכת הצורה (כמו ידיות אחרי ציור)
      const st = sel.shapeSt;
      clearSelection();
      shapeEdit = { st, drag: { pointerId: e.pointerId, i: hit.i, st2: null, touch: e.pointerType === 'touch' } };
      return;
    }
    selDrag = {
      pointerId: e.pointerId, touch: e.pointerType === 'touch', mode: hit.mode, h: hit.h, anchor: hit.anchor,
      x0: x, y0: y, sx: e.clientX, sy: e.clientY, lifted: false, T: { k: 1, tx: 0, ty: 0 },
      edge: hit.edge, orig: sel.img, preview: null,
    };
  }
  // גרירה באצבע שהופסקה (אצבע שנייה לזום / העט נגע): מחזירים את הבחירה למקומה בלי שינוי
  function cancelSelDrag() {
    const D = selDrag;
    selDrag = null;
    if (D && D.lifted) { renderHide = renderExtra = null; render(); }
    else if (sel) drawSelOverlay();
  }
  function moveSelDrag(e) {
    const D = selDrag;
    if (!D.lifted) {
      if (Math.hypot(e.clientX - D.sx, e.clientY - D.sy) < (D.touch ? TOUCH_SLOP : 3)) return;
      if (!sel.items.length) return;
      // "מרימים" את הבחירה: מסתירים אותה מהדף ומציירים אותה בשכבה העליונה
      D.lifted = true;
      renderHide = new Set(sel.whole.concat(sel.remove).map((s) => s.id));
      renderExtra = sel.keep;
      render();
    }
    const x = wx(e.clientX), y = wy(e.clientY);
    if (D.mode === 'crop') D.preview = cropImg(D.orig, D.edge, x - D.x0, y - D.y0);
    else if (D.mode === 'rot') D.preview = rotateImg(D.orig, D.x0, D.y0, x, y);
    else if (D.mode === 'move') D.T = { k: 1, tx: x - D.x0, ty: y - D.y0 };
    else {
      const [ax, ay] = D.anchor, vx = D.h[0] - ax, vy = D.h[1] - ay;
      const b = polyBox(sel.poly), big = Math.max(b[2] - b[0], b[3] - b[1], 1);
      let k = ((x - ax) * vx + (y - ay) * vy) / (vx * vx + vy * vy || 1);
      k = Math.max(4 / big, Math.min(8, k));
      D.T = { k, tx: ax * (1 - k), ty: ay * (1 - k) };
    }
    drawSelOverlay();
  }
  function transformStroke(st, T) {
    if (st.img) return makeImg(Object.assign(imgRec(st), { id: newId(), page: curPage, cx: st.cx * T.k + T.tx, cy: st.cy * T.k + T.ty, iw: st.iw * T.k, ih: st.ih * T.k }));
    const src = st.pts, pts = new Float32Array(src.length);
    for (let i = 0; i < src.length; i += 3) {
      pts[i] = src[i] * T.k + T.tx; pts[i + 1] = src[i + 1] * T.k + T.ty; pts[i + 2] = src[i + 2];
    }
    const shape = st.shape ? { k: st.shape.k, p: st.shape.p.map((v, i) => (i % 2 ? v * T.k + T.ty : v * T.k + T.tx)) } : undefined;
    return makeStroke({ id: newId(), page: curPage, type: st.type, color: st.color, size: st.size * T.k, t: st.t, g: st.g, pts, shape });
  }
  function endSelDrag() {
    const D = selDrag;
    selDrag = null;
    if (D.mode === 'crop' || D.mode === 'rot') {
      renderHide = renderExtra = null;
      const p = D.preview, o = D.orig;
      if (!D.lifted || !p || (p.cx === o.cx && p.cy === o.cy && p.iw === o.iw && p.ih === o.ih && p.ang === o.ang)) { if (D.lifted) render(); else drawSelOverlay(); return; }
      p.id = newId();
      sel = makeSel([p], null, sel.crop);
      commit({ add: [p], remove: [o] });
      render();
      return;
    }
    if (!sel.items.length) { clearSelection(); return; }
    if (!D.lifted || (D.T.k === 1 && D.T.tx === 0 && D.T.ty === 0)) {
      renderHide = renderExtra = null;
      if (D.lifted) render(); else drawSelOverlay();
      // כלי ההקלדה: הקשה (בלי גרירה) על טקסט מוקלד שנבחר = עריכה
      if (!D.lifted && !D.touch && settings.tool === 'text' && sel && isTyped(sel.img)) editTyped(sel.img);
      return;
    }
    const moved = sel.items.map((st) => transformStroke(st, D.T));
    const action = { add: sel.keep.concat(moved), remove: sel.whole.concat(sel.remove) };
    renderHide = renderExtra = null;
    const wasShape = !!sel.shapeSt;
    sel = makeSel(moved, tPoly(sel.poly, D.T), sel.crop);
    if (wasShape && moved.length === 1) sel.shapeSt = moved[0];
    commit(action);
    render();
  }
  // העתקה: עותק של הבחירה מוזז משבצת אחת, והבחירה עוברת לעותק (אפשר לגרור אותו)
  function copySelection() {
    if (!sel || busy()) return;
    const T = { k: 1, tx: GRID, ty: GRID };
    const copies = regroup(sel.items.map((st) => transformStroke(st, T)));
    sel = makeSel(copies, tPoly(sel.poly, T));
    commit({ add: copies, remove: [] });
    render();
    updateUI();
  }
  // מחיקת הבחירה (קו שנחתך בגבול הלאסו: נשאר החלק שמחוץ לבחירה)
  function deleteSelection() {
    if (!sel || busy()) return;
    const S = sel;
    clearSelection();
    commit({ add: S.keep, remove: S.whole.concat(S.remove) });
    render();
  }
  // סיבוב תמונה ברבע סיבוב (עם כיוון השעון), סביב המרכז
  function rotateSelImg() {
    if (!sel || !sel.img || busy()) return;
    const im = sel.img;
    const n = makeImg(Object.assign(imgRec(im), { id: newId(), ang: (Math.floor(im.ang / 90 + 1e-6) + 1) * 90 })); // לרבע הבא
    sel = makeSel([n], null, sel.crop);
    commit({ add: [n], remove: [im] });
    render();
    updateUI();
  }
  function toggleCrop() {
    if (!sel || !sel.img || busy()) return;
    sel.crop = !sel.crop;
    drawSelOverlay();
    updateUI();
  }

  // העתקה והדבקה בלחיצה ארוכה באצבע: מעתיקים מהבחירה, ומדביקים במקום שבו לוחצים לחיצה ארוכה
  let clipboard = null;
  function copyToClipboard() { if (sel) clipboard = selSnapshot(); }
  function selSnapshot() {
    const b = polyBox(sel.poly);
    return {
      items: sel.items.map((st) => (st.img ? makeImg(imgRec(st)) : { page: curPage, type: st.type, color: st.color, size: st.size, t: st.t, g: st.g, shape: st.shape, pts: Float32Array.from(st.pts) })),
      poly: sel.poly.slice(), cx: (b[0] + b[2]) / 2, cy: (b[1] + b[3]) / 2,
    };
  }
  // ----- העתקת אזור: כל מה שרואים בתוך הלאסו -----
  // מה שלא נכנס לבחירה רגילה: רקע ה-PDF, ותמונות שרק חלק מהן בפנים. null = אין כאלה (העתקה רגילה מספיקה)
  function areaParts(P, items) {
    const pg = curPg(), b = polyBox(P), pdf = !!(pg && pg.bg && b[2] > 0 && b[0] < PAGE_W && b[3] > 0 && b[1] < pg.bg.h);
    const has = new Set(items);
    const imgs = images.filter((im) => !has.has(im) && im.bbox[2] > b[0] && im.bbox[0] < b[2] && im.bbox[3] > b[1] && im.bbox[1] < b[3]);
    return pdf || imgs.length ? { pdf, imgs } : null;
  }
  let areaBusy = false;
  // הרקע נשמר כתמונה אחת חתוכה בצורת הלאסו, והכתב נשאר כתב. הכול עם אותו g
  async function copyArea() {
    if (!sel || !sel.area || busy() || areaBusy) return;
    const S = sel, P = S.area, pg = curPg(), A = areaParts(P, S.items);
    if (!A) { copyToClipboard(); return; }
    const snap = selSnapshot(), b = polyBox(P);
    let x0 = Math.max(0, b[0]), y0 = Math.max(0, b[1]), x1 = Math.min(PAGE_W, b[2]), y1 = Math.min(PAGE_H, b[3]);
    if (!A.imgs.length) y1 = Math.min(y1, pg.bg.h); // (עמוד PDF שהוארך למטה)
    const k = Math.min(4, 3000 / Math.max(x1 - x0, y1 - y0)), PW = PAGE_W;
    areaBusy = true;
    toast('מעתיק את האזור…');
    try {
      const c = document.createElement('canvas'), g = c.getContext('2d');
      c.width = Math.max(1, Math.round((x1 - x0) * k)); c.height = Math.max(1, Math.round((y1 - y0) * k));
      if (A.pdf) {
        const page = await (await getPdf(pg.bg.file)).getPage(pg.bg.n);
        const vp = page.getViewport({ scale: k * PW / page.getViewport({ scale: 1 }).width });
        g.fillStyle = '#fff'; g.fillRect(0, -y0 * k, c.width, pg.bg.h * k);
        await page.render({ canvasContext: g, viewport: vp, transform: [1, 0, 0, 1, -x0 * k, -y0 * k] }).promise;
      }
      const ok = await Promise.all(A.imgs.map(async (im) => { await decodeImg(im); return !!imgBitmap(im); }));
      if (ok.includes(false)) throw new Error('image');
      g.setTransform(k, 0, 0, k, -x0 * k, -y0 * k);
      for (const im of A.imgs) drawImg(g, im);
      g.globalAlpha = 1; g.globalCompositeOperation = 'destination-in'; g.fillStyle = '#000';
      g.beginPath();
      for (let i = 0; i < P.length; i += 2) (i ? g.lineTo : g.moveTo).call(g, P[i], P[i + 1]);
      g.closePath(); g.fill();
      const blob = await new Promise((res, rej) => c.toBlob((v) => (v ? res(v) : rej(new Error('blob'))), 'image/webp', 0.93));
      c.width = 0;
      const im = makeImg({ id: newId(), page: '', blob, mime: blob.type, cx: (x0 + x1) / 2, cy: (y0 + y1) / 2, iw: x1 - x0, ih: y1 - y0, ang: 0 });
      const items = [im].concat(snap.items);
      if (items.length > 1) for (const it of items) it.g = 'a';
      const box = boxPoly(items.map((it) => (it.bbox ? it : makeStroke(it))));
      clipboard = { items, poly: box, cx: (box[0] + box[2]) / 2, cy: (box[1] + box[5]) / 2, area: true };
      if (sel === S) clearSelection();
      toast('האזור הועתק ✓ לחיצה ארוכה באצבע במקום שרוצים ← הדבקה');
    } catch (err) {
      console.error(err);
      info('האזור לא הועתק. אפשר לנסות שוב.');
    } finally { areaBusy = false; }
  }
  function pasteAt(x, y, clip) {
    const C = clip || clipboard;
    if (!C || busy() || loading || viewOnly) return;
    clearSelection();
    // תמיד בגודל המקורי ביחס לדף (אותו מספר משבצות), בכל זום. גם מדבקות
    if (C.area) { // גזיר גדול: לא יוצא מהדף (אם יש לו מקום)
      const b = polyBox(C.poly), w = (b[2] - b[0]) / 2, h = (b[3] - b[1]) / 2;
      x = w * 2 > PAGE_W ? PAGE_W / 2 : Math.max(w, Math.min(PAGE_W - w, x));
      y = h * 2 > PAGE_H ? h : Math.max(h, Math.min(PAGE_H - h, y));
    }
    const T = { k: 1, tx: x - C.cx, ty: y - C.cy };
    const copies = regroup(C.items.map((st) => transformStroke(st, T)));
    sel = makeSel(copies, tPoly(C.poly, T));
    commit({ add: copies, remove: [] });
    render();
    updateUI();
  }

  // ----- מדבקות: בחירה מהלאסו שנשמרת עם שם, ומודבקת בכל מחברת -----
  // במאגר files: { id: 'stk:…', name, t, poly, cx, cy, items: קווים / תמונות }. נכנסות לגיבוי המלא.
  const stkDlg = $('#stkDlg'), stkList = $('#stkList');
  let stkPos = null, stkTok = 0;
  function stkChanged() { settings.stkAt = Date.now(); saveSettings(); }
  async function loadStk() {
    await saveChain;
    const out = [];
    for (const id of (await DB.fileIds()).map(String).filter((s) => s.startsWith('stk:'))) { const r = await DB.getFile(id); if (r) out.push(r); }
    return out.sort((a, b) => b.t - a.t);
  }
  async function saveSticker() {
    if (!sel || busy()) return;
    const S = selSnapshot(); // לפני החלון: הבחירה יכולה להתבטל בינתיים
    const name = await askName('שם המדבקה', 'מדבקה', 'שמירה');
    if (!name) return;
    // בלי זמן הכתיבה (t): הקשה על מדבקה לא תנגן הקלטה מהמחברת שממנה נלקחה
    const items = S.items.map((k) => (k.img ? Object.assign(imgRec(k), { img: true, page: '' }) : { id: 0, type: k.type, color: k.color, size: k.size, g: k.g, shape: k.shape, pts: k.pts }));
    try {
      await persist(() => DB.putFile({ id: 'stk:' + uid(), name, t: Date.now(), poly: S.poly, cx: S.cx, cy: S.cy, items }));
      stkChanged();
      toast('המדבקה נשמרה · להדבקה: ⋮ ← הוספת תמונה, PDF או מדבקה');
    } catch (err) { console.error(err); info('המדבקה לא נשמרה. נסה שוב.'); }
  }
  async function stkThumb(s) {
    const items = s.items.map((k) => (k.img ? makeImg(k) : makeStroke(k))), imgs = items.filter((k) => k.img), ink = items.filter((k) => !k.img);
    await Promise.all(imgs.map(decodeImg));
    const B = items.map((k) => k.bbox), x0 = Math.min(...B.map((q) => q[0])), y0 = Math.min(...B.map((q) => q[1]));
    const w = Math.max(1, Math.max(...B.map((q) => q[2])) - x0), h = Math.max(1, Math.max(...B.map((q) => q[3])) - y0);
    const c = document.createElement('canvas');
    c.width = 260; c.height = 180;
    const g = c.getContext('2d'), k = Math.min(240 / w, 160 / h, 3), wasDark = inkDark;
    g.fillStyle = '#fff'; g.fillRect(0, 0, c.width, c.height);
    g.setTransform(k, 0, 0, k, (c.width - w * k) / 2 - x0 * k, (c.height - h * k) / 2 - y0 * k);
    inkDark = false;
    try { for (const im of imgs) drawImg(g, im); for (const st of ink) drawInk(g, st); } finally { inkDark = wasDark; }
    return c;
  }
  // pos: איפה להדביק (לחיצה ארוכה בדף); בלי = באמצע מה שרואים
  async function openStickers(pos) {
    if (!curPage || viewOnly) return;
    stkPos = pos || null;
    stkDlg.hidden = false;
    await renderStickers();
  }
  async function renderStickers() {
    const tok = ++stkTok;
    let list = [];
    try { list = await loadStk(); } catch (err) { console.error(err); toast('לא הצלחתי לטעון את המדבקות. נסה שוב.'); }
    if (tok !== stkTok) return;
    stkList.textContent = '';
    if (!list.length) { stkList.textContent = 'אין מדבקות עדיין. מסמנים משהו בלאסו, לחיצה ארוכה באצבע על הבחירה ← "שמירה כמדבקה".'; return; }
    for (const s of list) {
      const el = document.createElement('div'), b = document.createElement('button'), nm = document.createElement('span'), kb = document.createElement('button');
      el.className = 'stk'; b.className = 'stk-pic'; nm.textContent = s.name;
      kb.className = 'kebab'; kb.innerHTML = KEBAB; kb.setAttribute('aria-label', 'אפשרויות למדבקה');
      b.setAttribute('aria-label', 'הדבקת ' + s.name);
      b.addEventListener('click', () => {
        stkDlg.hidden = true;
        const mid = (lo, hi, v) => Math.max(lo, Math.min(hi, v));
        const x = stkPos ? stkPos.x : mid(0, PAGE_W, (W / 2 - view.ox) / view.s), y = stkPos ? stkPos.y : mid(0, PAGE_H, (H / 2 - view.oy) / view.s);
        pasteAt(x, y, s);
      });
      kb.addEventListener('click', () => stickerMenu(s));
      el.append(b, nm, kb);
      stkList.appendChild(el);
      stkThumb(s).then((c) => b.appendChild(c)).catch((err) => console.error(err));
    }
  }
  async function stickerMenu(s) {
    const a = await dialog({ title: s.name, list: [{ label: 'שינוי שם', value: 'ren' }, { label: 'מחיקת המדבקה', value: 'del', danger: true }] });
    if (a === 'ren') {
      const n = await askName('שם המדבקה', s.name, 'שמירה');
      if (!n) return;
      s.name = n;
      await persist(() => DB.putFile(s));
    } else if (a === 'del') {
      if (!await dialog({ title: 'למחוק את המדבקה "' + s.name + '"?\nמה שכבר הודבק במחברות נשאר. אי אפשר לשחזר את המדבקה.', ok: 'מחיקה', danger: true })) return;
      await persist(() => DB.delFiles([s.id]));
    } else return;
    stkChanged();
    renderStickers();
  }
  $('#stkClose').addEventListener('click', () => { stkDlg.hidden = true; });
  stkDlg.addEventListener('pointerdown', (e) => { if (e.target === stkDlg) stkDlg.hidden = true; });

  const ctxMenu = $('#ctxMenu');
  // items: [[תווית, פעולה], ...]
  function showCtx(cx, cy, items) {
    ctxMenu.textContent = '';
    for (const [label, fn, color] of items) {
      const b = document.createElement('button');
      b.textContent = label;
      if (color) { b.className = 'ctx-color'; b.style.background = color; b.setAttribute('aria-label', 'צבע'); }
      b.addEventListener('click', () => { ctxMenu.hidden = true; fn(); });
      ctxMenu.appendChild(b);
    }
    ctxMenu.className = '';
    placeCtx(cx, cy);
  }
  function placeCtx(cx, cy) {
    ctxMenu.hidden = false;
    const w = ctxMenu.offsetWidth, h = ctxMenu.offsetHeight;
    let top = cy - h - 40;
    if (top < 64) top = Math.max(8, Math.min(cy + 40, window.innerHeight - h - 8));
    ctxMenu.style.left = Math.max(8, Math.min(window.innerWidth - w - 8, cx - w / 2)) + 'px';
    ctxMenu.style.top = top + 'px';
  }

  const LONG_MS = 550;
  let lp = null;
  function armLongPress(e, kind) {
    clearLongPress();
    lp = { id: e.pointerId, kind, cx: e.clientX, cy: e.clientY, timer: setTimeout(fireLongPress, LONG_MS) };
  }
  function clearLongPress() { if (lp) { clearTimeout(lp.timer); lp = null; } }
  function fireLongPress() {
    const L = lp;
    lp = null;
    const t = touches.get(L.id);
    if (!t || t.ignored || activeIds().length !== 1) return;
    if (Math.hypot(t.x - t.sx, t.y - t.sy) > TAP_SLOP) return;
    if (L.kind === 'sel') {
      if (!selDrag || selDrag.pointerId !== L.id || selDrag.lifted) return;
      selDrag = null;
      t.ignored = true; // הרמת האצבע לא תעשה כלום
      showSelMenu(L.cx, L.cy);
    } else {
      if (busy() || viewOnly || loading || (gesture && (gesture.moved || gesture.pinched))) return;
      const x = wx(L.cx), y = wy(L.cy), im = imageAt(x, y);
      if (!im && (x < 0 || x > PAGE_W || y < 0 || y > PAGE_H)) return; // מחוץ לדף
      gesture = null; tap = null;
      requestRender(); // אם הלחיצה עצרה תנופה: הדף חוזר להיות חד
      t.ignored = true;
      if (shapeAt(x, y, true)) { clearSelection(); editShapeAt(x, y, true); shapeHint(); return; } // לחיצה ארוכה על צורה: ידיות
      if (im) { // לחיצה ארוכה על תמונה: בוחרת רק את התמונה (בלי הכתב שעליה), ותפריט
        selectImage(im);
        showSelMenu(L.cx, L.cy, clipboard ? () => pasteAt(x, y) : null);
      } else { // מקום ריק: הדבקה (אם יש משהו מועתק) והוספת תמונה בדיוק כאן
        const items = clipboard ? [['הדבקה', () => pasteAt(x, y)]] : [];
        items.push(['תמונה מהגלריה', () => { imgAt = { x, y }; galFile.click(); }],
          ['מצלמה', () => { imgAt = { x, y }; camFile.click(); }],
          ['תמונה מהלוח', () => { imgAt = { x, y }; pasteImage(); }], ['מדבקה', () => openStickers({ x, y })]);
        showCtx(L.cx, L.cy, items);
      }
    }
  }
  // שינוי סוג העט / הצבע של הכתב שנבחר (תמונות לא משתנות; מדגש נשאר מדגש בשינוי סוג)
  async function restyleSelection(patch) {
    if (!sel || busy()) return;
    const S = sel;
    // טקסט מוקלד: צבע חדש לכל הטקסט, או רק לאותיות שבתוך הלאסו (מצויר מחדש באותו מקום)
    const typed = patch.color ? S.items.filter((st) => isTyped(st)) : [];
    const recolor = (im) => {
      const ty = im.ink.typed, ins = S.part && S.part.get(im);
      if (!ins) return Object.assign({}, ty, { color: patch.color, runs: [] });
      const cols = runsToCols(ty.runs, im.ink.text.length);
      for (const k of ins) cols[k] = patch.color === ty.color ? '' : patch.color;
      return Object.assign({}, ty, { runs: colRuns(cols) });
    };
    let repl = [];
    try { repl = await Promise.all(typed.map((im) => relayTyped(im, im.ink.text, recolor(im)))); }
    catch (err) { console.error(err); info('הצבע לא השתנה. נסה שוב.'); return; }
    if (sel !== S) return;
    const ink = S.items.filter((st) => !st.img), imgs = S.items.filter((st) => st.img && !typed.includes(st));
    const changed = ink.map((st) => makeStroke({ id: newId(), page: curPage, type: patch.type && notHl(st) ? patch.type : st.type, color: patch.color || st.color, size: st.size, t: st.t, g: st.g, shape: st.shape, pts: st.pts.slice() }));
    const action = { add: S.keep.concat(changed, repl), remove: S.whole.filter((st) => !st.img).concat(S.remove, typed) };
    sel = makeSel(changed.concat(imgs, repl), S.poly);
    if (S.part && S.part.size) { sel.part = new Map(); typed.forEach((im, i) => { if (S.part.has(im)) sel.part.set(repl[i], S.part.get(im)); }); }
    commit(action);
    render();
    updateUI();
  }
  const PEN_KINDS = [['כדורי', 'felt'], ['נובע', 'fountain'], ['נובע דק', 'fine'], ['מכחול', 'brush'], ['עיפרון', 'pencil']];
  function selStyleMenu(cx, cy) {
    { // בחירה של סרטי הסתרה בלבד: הצבעים של הסרט
      const cols = sel && sel.items.every((st) => st.type === 'tape') ? TAPE_COLORS.map((c) => c[0]) : settings.penColors;
      showCtx(cx, cy, cols.map((c) => ['', () => restyleSelection({ color: c }), c]));
    }
  }
  // התפריט של מה שנבחר: שורת סמלים (הנפוצות), פעולות של תמונה / טקסט, וקבוצות שנפתחות בהקשה (אחת בכל פעם)
  function showSelMenu(cx, cy, paste) {
    if (!sel) return;
    const text = sel.items.some((st) => !st.img && notHl(st)), im = sel.img, gem = !!scriptCfg();
    const btn = (label, fn, cls, icon) => {
      const b = document.createElement('button');
      if (icon) b.innerHTML = '<svg viewBox="0 0 24 24"><path d="' + ICONS[icon] + '"/></svg>';
      b.appendChild(Object.assign(document.createElement('span'), { textContent: label }));
      if (cls) b.className = cls;
      b.addEventListener('click', fn);
      return b;
    };
    const run = (fn) => () => { ctxMenu.hidden = true; fn(); };
    ctxMenu.textContent = '';
    if (!sel.items.length) { // אזור בלי כתב (רק PDF / חלק מתמונה)
      ctxMenu.appendChild(btn('העתקת אזור', run(copyArea)));
      if (gem) ctxMenu.appendChild(btn('הסבר', run(explainSelection)));
      ctxMenu.className = 'cm';
      placeCtx(cx, cy);
      return;
    }
    const top = document.createElement('div');
    top.className = 'cm-top';
    top.appendChild(btn('העתקה', run(copyToClipboard), '', 'clip'));
    top.appendChild(btn('שכפול', run(copySelection), '', 'copy'));
    if (sel.items.some((st) => !st.img || isTyped(st))) top.appendChild(btn('צבע', run(() => selStyleMenu(cx, cy)), '', 'cover'));
    top.appendChild(btn('מחיקה', run(deleteSelection), 'danger', 'del'));
    ctxMenu.appendChild(top);
    const add = (label, fn) => ctxMenu.appendChild(btn(label, run(fn)));
    const group = (label, items) => {
      if (items.length < 2) { items.forEach(([l, fn]) => add(l, fn)); return; }
      const box = document.createElement('div');
      box.className = 'cm-sub'; box.hidden = true;
      for (const [l, fn] of items) box.appendChild(btn(l, run(fn)));
      const h = btn(label, () => {
        const open = box.hidden;
        ctxMenu.querySelectorAll('.cm-sub').forEach((x) => { x.hidden = true; });
        ctxMenu.querySelectorAll('.cm-head').forEach((x) => x.classList.remove('open'));
        box.hidden = !open; h.classList.toggle('open', open);
        placeCtx(cx, cy);
      }, 'cm-head');
      ctxMenu.append(h, box);
    };
    if (sel.area) add(areaParts(sel.area, sel.items).pdf ? 'העתקת אזור (עם ה-PDF)' : 'העתקת אזור (עם התמונה)', copyArea);
    if (paste) add('הדבקה', paste);
    if (isTyped(im)) add('עריכת טקסט', () => editTyped(im));
    if (im) { add('סיבוב', rotateSelImg); add('חיתוך', () => { if (sel && !sel.crop) toggleCrop(); }); }
    if (text) group('סוג עט', PEN_KINDS.map(([label, t]) => [label, () => restyleSelection({ type: t })]));
    const tx = [];
    if (inkRec() && text) tx.push(['המרה לטקסט', () => convertMenu(cx, cy)]);
    if (im && im.ink && im.ink.lines) tx.push(['הצעות אחרות', () => altMenu(cx, cy)], ['עריכת טקסט', () => editTextMenu(cx, cy)]);
    if (im && im.ink && !isTyped(im)) tx.push(['חזרה לכתב', unconvertSelection]);
    if (gem && text) tx.push(['מתמטיקה לטקסט', mathSelection]);
    if (gem) tx.push(['הסבר', explainSelection]);
    group(gem ? 'טקסט ו-Gemini' : 'טקסט', tx);
    group('שמירה והסתרה', [['שמירה כמדבקה', saveSticker], ['סרט הסתרה', coverSelection]]);
    ctxMenu.className = 'cm';
    placeCtx(cx, cy);
  }

  // ===================== Gemini (דרך הסקריפט הקבוע; המפתח שמור רק בסקריפט) =====================
  // gemini-3.8-flash לא ענה בכלל בבדיקה (29.11), 3.6 ענה תוך ~12 שנ'
  const GEMINI_MODEL = 'gemini-3.6-flash';
  // המודל: ההגדרה הידנית גוברת; אחרת המודל שנבחר בבדיקה השבועית (aiAutoCheck); אחרת הקבוע
  const aiModel = () => settings.ai.model.trim() || settings.ai.auto.main || GEMINI_MODEL;
  function aiErr(code, msg) { const e = new Error(msg || code); e.ai = code; return e; }
  // req = גוף בקשת generateContent. מחזיר את הטקסט של התשובה
  // נגמרה המכסה החינמית של המודל: מנסים פעם אחת מודל קל עם מכסה משלו (מהיר, קצת פחות חכם)
  const GEMINI_LITE = 'gemini-3.5-flash-lite';
  const liteModel = () => settings.ai.auto.lite || GEMINI_LITE;
  let aiUsed = ''; // המודל שענה בפועל בקריאה האחרונה
  // quiet: קריאה ברקע (תמלול בתור): בלי הודעות "עמוס / עובר ל-…" על המסך; המצב מוצג ברשימת ההקלטות
  async function gemini(req, ms, quiet) {
    const main = aiModel(), lite = liteModel();
    try { const t = await gemini2(req, ms, main, quiet); aiUsed = main; return t; } catch (e) {
      // מודל אוטומטי שנעלם (404): חוזרים למודל הקודם שעבד, ומנסים שוב
      if (e && e.ai === 'model' && !settings.ai.model.trim() && settings.ai.auto.main === main) {
        settings.ai.auto.main = settings.ai.auto.prevMain || ''; settings.ai.auto.at = 0; saveSettings();
        if (aiModel() !== main) return gemini(req, ms, quiet);
      }
      if (!(e && (e.ai === 'quota' || e.ai === 'busy' || e.ai === 'slow')) || main === lite) throw e;
      if (!quiet) toast(e.ai === 'quota' ? 'המכסה של ' + main + ' נגמרה להיום, עובר ל-' + lite
        : main + (e.ai === 'slow' ? ' איטי מדי' : ' עמוס') + ', עובר ל-' + lite);
      try { const t = await gemini2(req, ms, lite, quiet); aiUsed = lite; return t; } catch (e2) {
        if (e2 && e2.ai === 'model' && settings.ai.auto.lite === lite) {
          settings.ai.auto.lite = settings.ai.auto.prevLite || ''; settings.ai.auto.at = 0; saveSettings();
          if (liteModel() !== lite) { const t = await gemini2(req, ms, liteModel(), quiet); aiUsed = liteModel(); return t; }
        }
        throw e2;
      }
    }
  }
  // ----- עדכון מודל אוטומטי: פעם בשבוע בודקים ב-Google אם יצא מודל Flash / Flash-Lite חדש יותר -----
  // מודל חדש נבחר רק אם ענה מהר על בקשת בדיקה קצרה. המודל הקודם נשמר (prev) לגיבוי. ההגדרה הידנית גוברת.
  const verOf = (name, kind) => { const m = String(name).match(kind === 'lite' ? /^gemini-(\d+(?:\.\d+)?)-flash-lite$/ : /^gemini-(\d+(?:\.\d+)?)-flash$/); if (!m) return 0; const [a, b] = m[1].split('.'); return +a * 1000 + (+b || 0); }; // 3.10 → 3010 > 3.6 → 3006 (כעשרוני 3.10 = 3.1)
  let aiAutoBusy = false;
  async function aiAutoCheck(force) {
    const a = settings.ai.auto, s = scriptCfg();
    if (aiAutoBusy || !s || !navigator.onLine || (!force && Date.now() - a.at < 7 * 864e5)) return;
    aiAutoBusy = true;
    try {
      let j = null;
      try {
        const r = await fetch(s.url, { method: 'POST', headers: { 'Content-Type': 'text/plain;charset=utf-8' }, body: JSON.stringify({ key: s.key, op: 'models' }), cache: 'no-store', redirect: 'follow' });
        if (r.ok) j = await r.json().catch(() => null);
      } catch (e) { /* רשת */ }
      if (!j || !Array.isArray(j.result)) return; // סקריפט ישן / תקלה: ננסה בפעם הבאה
      let busy = false; // מודל חדש שהיה רק עמוס (503): בודקים שוב מחר, לא בעוד שבוע
      for (const kind of ['main', 'lite']) {
        const cur = kind === 'main' ? (a.main || GEMINI_MODEL) : (a.lite || GEMINI_LITE);
        const cands = j.result.filter((n) => verOf(n, kind) > verOf(cur, kind)).sort((x, y) => verOf(y, kind) - verOf(x, kind));
        for (const n of cands.slice(0, 3)) {
          const t0 = Date.now();
          let ok = false;
          try { ok = /\S/.test(await gemini1({ contents: [{ role: 'user', parts: [{ text: 'ענה במילה אחת בלבד: מה בירת צרפת?' }] }] }, 25000, n)) && Date.now() - t0 < 20000; } catch (e) { ok = false; if (e && (e.ai === 'busy' || e.ai === 'quota')) busy = true; }
          if (!ok) continue;
          if (kind === 'main') { a.prevMain = cur; a.main = n; } else { a.prevLite = cur; a.lite = n; }
          console.log('ai auto', kind, n, Date.now() - t0);
          break;
        }
      }
      a.at = busy ? Date.now() - 6 * 864e5 : Date.now();
      saveSettings();
    } finally { aiAutoBusy = false; }
  }
  setTimeout(() => aiAutoCheck(false), 90e3); // לא בזמן פתיחת האפליקציה
  // עומס זמני אצל Google (500/503/504): מנסים שוב עוד פעמיים (אחרי 4 ו-10 שנ'), ואז המודל הקל
  async function gemini2(req, ms, model, quiet) {
    for (let i = 0; ; i++) {
      try { return await gemini1(req, ms, model); } catch (e) {
        if (!(e && e.ai === 'busy') || i >= 2) throw e;
        if (!quiet) toast('Gemini עמוס, מנסה שוב…');
        await new Promise((r) => setTimeout(r, i ? 10000 : 4000));
      }
    }
  }
  async function gemini1(req, ms, model) {
    const j = await scriptPost({ op: 'gemini', model, req }, ms);
    if (j.error) {
      console.error('gemini', j);
      const st = +j.status || 0;
      const e = aiErr(j.error === 'gemini' ? (st === 429 ? 'quota' : st === 404 ? 'model' : st >= 500 ? 'busy' : st === 400 || st === 413 ? 'bad' : 'gemini') : j.error === 'nokey' ? 'nokey' : j.error === 'key' ? 'script' : 'net', j.message);
      e.status = st || j.error;
      throw e;
    }
    if (!j.result) throw aiErr(j.token ? 'oldscript' : 'gemini'); // סקריפט ישן מחזיר טוקן במקום תשובה
    const c = j.result.candidates && j.result.candidates[0];
    const text = c && c.content && (c.content.parts || []).filter((p) => p.text && !p.thought).map((p) => p.text).join('').trim();
    if (!text) throw aiErr(c && c.finishReason === 'SAFETY' ? 'safety' : 'empty');
    return text;
  }
  function aiErrText(e) {
    return (({
      noscript: 'צריך קודם חיבור קבוע (הגדרות ← Google Drive ← הדבקת קוד).',
      offline: 'אין אינטרנט כרגע. Gemini עובד רק עם אינטרנט.',
      net: 'לא הצלחתי לדבר עם Google.',
      slow: 'Gemini לא ענה בזמן. אפשר לנסות שוב, או מודל אחר (הגדרות ← Gemini).',
      big: 'החלק הזה של ההקלטה גדול מדי לשליחה ל-Gemini.',
      script: 'הסקריפט ב-Google לא מאושר או שהקוד שגוי.',
      oldscript: 'הסקריפט ב-Google עוד לא עודכן ל-Gemini.',
      nokey: 'המפתח של Gemini עוד לא נשמר בסקריפט.',
      quota: 'הגעת למגבלת השימוש החינמית של Gemini (גם במודל הגיבוי). המגבלה היומית מתאפסת בסביבות 10:00 בבוקר. אפשר לנסות שוב אז.',
      model: 'שם המודל בהגדרות לא קיים (הגדרות ← Gemini).',
      safety: 'Gemini סירב לענות על זה.',
      empty: 'Gemini לא החזיר תשובה.',
      busy: 'Gemini עמוס כרגע. אפשר לנסות שוב בעוד דקה.',
      bad: 'Gemini לא קיבל את הבקשה (אולי גדולה מדי).',
      gemini: 'Gemini החזיר שגיאה.',
      wquota: 'נגמרה המכסה החינמית גם ב-Gemini וגם ב-Whisper. ההקלטה נשארת בתור ותתומלל לבד אחר כך.',
      groq: 'Whisper (Groq) החזיר שגיאה.',
    })[e && e.ai] || 'משהו השתבש מול Gemini.') + (e && e.status ? ' (קוד ' + e.status + ')' : '');
  }
  // תמונה של מה שבתוך הלאסו (רקע PDF, תמונות וכתב), על רקע לבן, בצורה המדויקת של הלאסו
  async function selectionJpeg(maxPx, quality) {
    const pg = curPg(), poly = sel.poly;
    let [x0, y0, x1, y1] = polyBox(poly);
    const pad = 8; x0 -= pad; y0 -= pad; x1 += pad; y1 += pad;
    const k = Math.min(3, (maxPx || 1600) / Math.max(1, x1 - x0, y1 - y0));
    await assetsReady(pg, images, PAGE_W * k);
    const c = document.createElement('canvas');
    c.width = Math.max(1, Math.round((x1 - x0) * k)); c.height = Math.max(1, Math.round((y1 - y0) * k));
    const g = c.getContext('2d');
    g.fillStyle = '#fff'; g.fillRect(0, 0, c.width, c.height);
    g.setTransform(k, 0, 0, k, -x0 * k, -y0 * k);
    g.beginPath();
    for (let i = 0; i < poly.length; i += 2) (i ? g.lineTo : g.moveTo).call(g, poly[i], poly[i + 1]);
    g.closePath(); g.clip();
    const wasDark = inkDark;
    inkDark = false;
    try {
      withH(baseH(pg), () => drawBg(g, pg));
      for (const im of images) drawImg(g, im);
      for (const st of strokes) if (st.type !== 'tape') drawInk(g, st); // Gemini רואה גם את מה שמוסתר
    } finally { inkDark = wasDark; }
    const blob = await new Promise((res, rej) => c.toBlob((b) => (b ? res(b) : rej(new Error('blob'))), 'image/jpeg', quality || 0.9));
    return blobB64(blob);
  }
  const EXPLAIN_PROMPT = 'זו תמונה מתוך מחברת של סטודנט: כתב יד שלו ו/או שקופית מהרצאה. ' +
    'הסבר בעברית, בצורה ברורה וקצרה, מה מופיע כאן ומה המשמעות שלו. ' +
    'אם זו שאלה או תרגיל: פתור והסבר צעד אחר צעד. אם משהו לא קריא, אמור מה לא הצלחת לקרוא. ' +
    'בלי LaTeX: כתוב נוסחאות בטקסט רגיל עם סימנים כמו ², √, ×, ÷, π. אפשר כותרות קצרות ורשימות.\n' +
    'חשוב: השורה הראשונה בתשובה תהיה רק "נושא: " ואחריו המשוואה או הנושא שבתמונה, בקצרה (עד 50 תווים). אחריה ההסבר.';
  // "נושא: ..." מהשורה הראשונה → כותרת בהיסטוריה (ולא מוצג בתוך ההסבר)
  function splitTopic(text) {
    const m = text.match(/^\s*\**\s*נושא\s*:\s*\**\s*(.+?)\s*\**\s*(?:\n|$)/);
    if (!m) return { a: text, label: '' };
    return { a: text.slice(m[0].length).trim() || text, label: m[1].replace(/\*+/g, '').slice(0, 60) };
  }
  let explaining = false;
  async function explainSelection() {
    if (!sel || !sel.poly || (explaining && !aiDlg.hidden)) return; // חלון נסגר = אפשר לשאול מחדש (התשובה הישנה לא תוצג)
    explaining = true;
    aiNb = curNb;
    aiShow('הסבר', null);
    const token = aiToken;
    try {
      const nb = curNb, data = await selectionJpeg();
      let thumb = '';
      try { thumb = 'data:image/jpeg;base64,' + await selectionJpeg(360, 0.6); } catch (e) { /* בלי תמונה קטנה */ }
      const text = await gemini({ contents: [{ role: 'user', parts: [{ inlineData: { mimeType: 'image/jpeg', data } }, { text: EXPLAIN_PROMPT }] }] });
      const tp = splitTopic(text);
      const ent = logAi(nb, { kind: 'explain', a: tp.a, label: tp.label, img: thumb });
      if (token === aiToken) aiShowLog(nb, ent);
    } catch (e) {
      console.error(e);
      if (token === aiToken) aiShow('הסבר', null, aiErrText(e), explainSelection);
    } finally { explaining = false; }
  }
  // ----- מתמטיקה: Gemini קורא את הכתב (שברים, חזקות, "?") והוא הופך לטקסט במקום, כמו "המרה לטקסט" (עם "חזרה לכתב") -----
  const MATH_PROMPT = 'זו תמונה של כתב יד ממחברת (מתמטיקה, ואולי גם מילים בעברית או באנגלית). ' +
    'העתק בדיוק את מה שכתוב, שורה אחרי שורה, בלי לפתור, בלי לתקן ובלי להסביר. ' +
    'כתוב בטקסט רגיל עם סימני יוניקוד: חזקות ² ³ ⁿ (או ^ לחזקה מורכבת, למשל e^(2x)), אינדקסים ₁ ₂, √, ×, ÷, ·, ±, ≤, ≥, ≠, ≈, π, ∞, ∫, ∑, →, ⇒. ' +
    'שבר: (מונה)/(מכנה), ובלי סוגריים אם זה מספר או אות אחת (למשל 3/4). בלי LaTeX. ' +
    'מחזיר JSON: רשימה של שורות (מחרוזות), שורה לכל שורה בכתב.';
  let mathBusy = false;
  async function mathSelection() {
    if (!sel || !sel.poly || mathBusy || converting || busy()) return;
    const S = sel, ink = S.items.filter((st) => !st.img && notHl(st));
    if (!ink.length) return;
    mathBusy = true;
    toast('Gemini קורא את הכתב…');
    try {
      const data = await selectionJpeg();
      const raw = await gemini({
        contents: [{ role: 'user', parts: [{ inlineData: { mimeType: 'image/jpeg', data } }, { text: MATH_PROMPT }] }],
        generationConfig: { responseMimeType: 'application/json', responseSchema: { type: 'ARRAY', items: { type: 'STRING' } } },
      });
      let lines = null;
      try { lines = JSON.parse(raw.replace(/^```(?:json)?\s*|\s*```$/g, '')); } catch (e) { lines = raw.split('\n'); }
      lines = (Array.isArray(lines) ? lines : []).map((t) => String(t).replace(/\s+/g, ' ').trim()).filter(Boolean).slice(0, 40);
      if (!lines.length) { info('Gemini לא זיהה כתב בבחירה.'); return; }
      if (sel !== S) return; // הבחירה השתנתה בינתיים
      const ls = inkLines(ink), hs = ls.map((l) => l.y1 - l.y0).sort((a, b) => a - b), h = hs[hs.length >> 1] || 30;
      const he = lines.some((t) => /[֐-׿]/.test(t)) && !lines.some((t) => /[=+\d]/.test(t));
      const im = await textImage(lines.map((t, i) => ({ t, h: ls[i] ? ls[i].y1 - ls[i].y0 : h, c: [t] })), ink, he ? 'he' : 'en');
      commit({ add: S.keep.filter(notHl).concat([im]), remove: S.whole.filter((st) => !st.img && notHl(st)).concat(S.remove.filter(notHl)) });
      selectImage(im);
      render();
      updateUI();
      toast('הומר ✓ לחיצה ארוכה: עריכת טקסט / חזרה לכתב');
    } catch (e) {
      console.error(e);
      info(aiErrText(e));
    } finally { mathBusy = false; }
  }

  // ----- שאלה על המחברת: העמודים (כתמונות) + תמלולים וסיכומים, ותשובה בחלון -----
  async function pageJpeg(pg, sharp) { // sharp: עמוד אחד בלבד, ברזולוציה גבוהה יותר
    const d = await pageData(pg.id), H = pg.id === curPage ? PAGE_H : pageH(pg), PW = pg.id === curPage ? PAGE_W : pageW(pg);
    const k = sharp ? Math.min(1500 / PW, 3600 / H) : Math.min(900 / PW, 2200 / H);
    await assetsReady(pg, d.images, PW * k);
    const c = document.createElement('canvas');
    c.width = Math.round(PW * k); c.height = Math.round(H * k);
    const g = c.getContext('2d');
    g.fillStyle = '#fff'; g.fillRect(0, 0, c.width, c.height);
    g.setTransform(k, 0, 0, k, 0, 0);
    const wasDark = inkDark;
    inkDark = false;
    try {
      withH(baseH(pg), () => drawBg(g, pg));
      for (const im of d.images) drawImg(g, im);
      for (const st of d.strokes) if (st.type !== 'tape') drawInk(g, st);
    } finally { inkDark = wasDark; }
    const blob = await new Promise((res, rej) => c.toBlob((b) => (b ? res(b) : rej(new Error('blob'))), 'image/jpeg', 0.7));
    return blobB64(blob);
  }
  const ASK_PROMPT = 'למעלה: עמודים ממחברת של סטודנט (כתב יד, שקופיות), ולפעמים גם תמלולים וסיכומים של הקלטות מהשיעור. ' +
    'אל תתאר ואל תסכם את המחברת. ענה ישירות ובקצרה על השאלה שלו בלבד (היא חוזרת למטה). ' +
    'אם השאלה כללית ("מה זה", "תסביר את זה"), כנראה הוא מתכוון לעמוד הפתוח. ענה בעברית, קודם כול לפי מה שיש במחברת, וציין איפה זה מופיע (למשל "עמוד 3" או "הקלטה 1, 12:30"). ' +
    'אם אתה מוסיף ידע משלך שלא מופיע במחברת, התחל את החלק הזה ב-"➕ תוספת:". אם התשובה לא במחברת, אמור את זה. ' +
    'בלי LaTeX: נוסחאות בטקסט רגיל עם ², √, ×, ÷. אפשר כותרות קצרות ורשימות.';
  let asking = false;
  let askScope = 'page';
  async function askNotebook(q0, scope0) {
    const nb = curNb;
    if (!nb || (asking && !aiDlg.hidden)) return;
    if (!scriptCfg()) { info(aiErrText(aiErr('noscript'))); return; }
    let q = q0, scope = scope0;
    if (!q) {
      const r = await dialog({ title: 'שאלה על המחברת "' + nb.name + '"', input: '', placeholder: 'למשל: מה ההגדרה של גבול?', ok: 'שאלה',
        seg: [['page', 'העמוד הזה'], ['nb', 'כל המחברת']], segVal: askScope });
      if (!r || !r.text || !r.text.trim()) return;
      q = r.text; scope = askScope = r.seg === 'nb' ? 'nb' : 'page';
    }
    if (!q || !q.trim()) return;
    const onePage = scope !== 'nb';
    asking = true;
    aiNb = nb;
    const title = 'שאלה: ' + q.trim().slice(0, 60);
    aiShow(title, null);
    const token = aiToken;
    try {
      flushLive();
      // עד 10 עמודים: כולם, או הקרובים לעמוד הפתוח. Gemini דחה בקשה (400) = מנסים שוב עם פחות עמודים וטקסט
      const ci = Math.max(0, nb.pages.findIndex((p) => p.id === curPage));
      const near = nb.pages.map((pg, i) => ({ pg, i })).sort((a, b) => Math.abs(a.i - ci) - Math.abs(b.i - ci));
      const jpg = new Map();
      const txt = [];
      for (const g of recGroups(nb)) {
        if (g.some((m) => m.tr)) txt.push('=== תמלול ' + grpTitle(nb, g) + ' ===\n' + trText(g));
        const s = g[0].sum;
        if (s && s.a) txt.push('=== סיכום ' + grpTitle(nb, g) + ' ===\n' + s.a);
      }
      const all = txt.join('\n\n');
      let text = null;
      for (const [maxP, maxT] of onePage ? [[1, 30000], [1, 0]] : [[6, 100000], [3, 40000], [2, 15000]]) {
        const pages = near.slice(0, maxP).sort((a, b) => a.i - b.i);
        const parts = [{ text: 'השאלה של הסטודנט (עליה בלבד צריך לענות): ' + q.trim() + '\nהעמוד הפתוח אצלו עכשיו: עמוד ' + (ci + 1) + '. החומר מהמחברת:' }];
        for (const { pg, i } of pages) {
          if (!jpg.has(pg.id)) jpg.set(pg.id, await pageJpeg(pg, onePage));
          parts.push({ text: 'עמוד ' + (i + 1) + ':' });
          parts.push({ inlineData: { mimeType: 'image/jpeg', data: jpg.get(pg.id) } });
        }
        const ctx = all.slice(0, maxT);
        if (ctx) parts.push({ text: ctx });
        parts.push({ text: ASK_PROMPT + (near.length > pages.length ? '\n(נשלחו רק ' + pages.length + ' עמודים מתוך ' + near.length + ', הקרובים לעמוד הפתוח.)' : '') + '\n\nהשאלה: ' + q.trim() });
        try { text = await gemini({ contents: [{ role: 'user', parts }] }, 180000); break; } catch (e) {
          if (!(e && e.ai === 'bad') || maxP === 2 || maxT === 0) throw e;
          if (token === aiToken) toast('הבקשה גדולה מדי, שולח פחות עמודים…');
        }
      }
      const ent = logAi(nb, { kind: 'ask', q: q.trim(), a: text });
      if (token === aiToken) aiShowLog(nb, ent, () => askNotebook(q, scope), 'שאלה שוב');
    } catch (e) {
      console.error(e);
      if (token === aiToken) aiShow(title, null, aiErrText(e), () => askNotebook(q, scope));
    } finally { asking = false; }
  }

  // ----- חלון התשובה (#aiDlg) -----
  const aiDlg = $('#aiDlg'), aiBody = $('#aiBody');
  let aiToken = 0, aiText = '', aiTitleNow = '', aiNb = null; // aiNb: המחברת שהתשובה שייכת לה (ל"פתיחה ליד הדף")
  function aiMd(text) { // markdown פשוט: כותרות, מודגש, רשימות
    const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
    const inl = (s) => esc(s).replace(/\*\*(.+?)\*\*/g, '<b>$1</b>').replace(/`([^`]+)`/g, '<code>$1</code>');
    let html = '', list = '';
    const close = () => { if (list) { html += '</' + list + '>'; list = ''; } };
    for (const raw of text.split('\n')) {
      const ln = raw.trim();
      let m;
      if (!ln) { close(); continue; }
      if ((m = ln.match(/^#\s+(.*)$/))) { close(); html += '<h3>' + inl(m[1]) + '</h3>'; } // כותרת ראשית (בראש סיכום)
      else if ((m = ln.match(/^#{1,6}\s+(.*)$/))) { close(); html += '<h4>' + inl(m[1]) + '</h4>'; }
      else if ((m = ln.match(/^[-*•]\s+(.*)$/))) { if (list !== 'ul') { close(); html += '<ul>'; list = 'ul'; } html += '<li>' + inl(m[1]) + '</li>'; }
      else if ((m = ln.match(/^\d+[.)]\s+(.*)$/))) { if (list !== 'ol') { close(); html += '<ol>'; list = 'ol'; } html += '<li>' + inl(m[1]) + '</li>'; }
      else { close(); html += '<p>' + inl(ln) + '</p>'; }
    }
    close();
    return html;
  }
  // text: התשובה; null בלי שגיאה = "חושב…"; err + retry = הודעה עם "נסה שוב"
  function aiShow(title, text, err, retry, retryLabel) {
    $('#aiTitle').textContent = title;
    aiText = text || '';
    if (text) aiBody.innerHTML = aiMd(text);
    else aiBody.innerHTML = err ? '<p class="ai-err"></p>' : '<p class="ai-wait">חושב…</p>';
    if (err) aiBody.firstChild.textContent = err;
    $('#aiCopy').hidden = !text;
    $('#aiPin').hidden = !text;
    aiTitleNow = title;
    const again = $('#aiRetry');
    again.hidden = !retry;
    again.textContent = retryLabel || 'נסה שוב';
    again.onclick = retry ? () => retry() : null;
    $('#aiDel').hidden = true;
    aiDlg.hidden = false;
  }
  // ----- היסטוריית Gemini: nb.aiLog = [{id, t, kind 'ask'|'explain', q?, a, img? (תמונה קטנה של הבחירה)}], החדש ראשון -----
  const AI_LOG_MAX = 80;
  function logAi(nb, ent) {
    ent = Object.assign({ id: 'ai:' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6), t: Date.now() }, ent);
    if (!ent.img) delete ent.img;
    if (!ent.label) delete ent.label;
    if (nb && lib.notebooks.has(nb.id)) {
      nb.aiLog = [ent].concat(nb.aiLog || []).slice(0, AI_LOG_MAX);
      saveRec('notebooks', nb);
    }
    return ent;
  }
  const aiLogTitle = (ent) => ent.kind === 'ask' ? 'שאלה: ' + (ent.q || '').slice(0, 60) : 'הסבר' + (ent.label ? ': ' + ent.label : '');
  function aiShowLog(nb, ent, retry, retryLabel) {
    aiNb = nb;
    aiShow(aiLogTitle(ent), ent.a, null, retry, retryLabel);
    if (ent.kind === 'ask' && ent.q && ent.q.length > 60) { // השאלה המלאה מעל התשובה
      const p = document.createElement('p'); p.className = 'ai-q'; p.textContent = ent.q;
      aiBody.insertBefore(p, aiBody.firstChild);
    }
    if (ent.img) {
      const im = document.createElement('img'); im.className = 'ai-thumb'; im.src = ent.img; im.alt = '';
      aiBody.insertBefore(im, aiBody.firstChild);
    }
    const del = $('#aiDel');
    del.hidden = !(nb && (nb.aiLog || []).includes(ent));
    del.onclick = async () => {
      if (!await dialog({ title: 'למחוק מההיסטוריה?\n' + aiLogTitle(ent) + ' · ' + stampText(ent.t), ok: 'מחיקה', danger: true })) return;
      nb.aiLog = (nb.aiLog || []).filter((x) => x !== ent);
      saveRec('notebooks', nb);
      aiToken++; aiDlg.hidden = true;
      toast('נמחק מההיסטוריה');
    };
  }
  // "..." ← "היסטוריית Gemini": הסברים ושאלות שנשאלו במחברת הזו
  async function aiHistMenu() {
    const nb = curNb;
    if (!nb) return;
    const list = nb.aiLog || [];
    if (!list.length) { info('אין עדיין היסטוריה במחברת הזו.\nכאן יופיעו הסברים (לאסו ← לחיצה ארוכה ← "הסבר") ושאלות ("..." ← "שאלה על המחברת").'); return; }
    const i = await dialog({ title: 'היסטוריית Gemini\nהקשה = פתיחת התשובה', list: list.map((x, k) => ({ label: (x.kind === 'ask' ? '❓ ' : '💡 ') + aiLogTitle(x) + ' · ' + stampText(x.t), value: String(k) })) });
    if (i === null || i === undefined || i === false || !list[+i]) return;
    aiShowLog(nb, list[+i]);
  }
  $('#aiClose').addEventListener('click', () => { aiToken++; aiDlg.hidden = true; });
  aiDlg.addEventListener('pointerdown', (e) => { if (e.target === aiDlg) { aiToken++; aiDlg.hidden = true; } }); // הקשה מחוץ לחלון = סגירה
  $('#aiCopy').addEventListener('click', async () => {
    try { await navigator.clipboard.writeText(aiText); toast('הועתק'); } catch (e) { toast('לא הצלחתי להעתיק'); }
  });

  // ===================== המרת כתב יד לטקסט (רק באפליקציה לאנדרואיד, ML Kit) =====================
  // הטקסט נשמר כתמונה (אפשר להזיז, לשנות גודל, לייצא), והכתב המקורי שמור בתוכה (im.ink) לחזרה.
  let inkPlugin;
  function inkRec() {
    if (inkPlugin === undefined) {
      const C = window.Capacitor;
      // הגשר של Capacitor (בטעינה מ-GitHub Pages) נותן nativePromise ולא registerPlugin
      const ok = C && C.isNativePlatform && C.isNativePlatform() && C.nativePromise;
      inkPlugin = ok ? {
        prepare: (o) => C.nativePromise('InkRecognizer', 'prepare', o),
        recognize: (o) => C.nativePromise('InkRecognizer', 'recognize', o),
      } : null;
    }
    return inkPlugin;
  }
  const inkReady = new Set();
  let converting = false;
  // מחלק את הקווים לשורות לפי חפיפה אנכית (כתב בשורה אחת מזוהה הכי טוב)
  // בתוך כל שורה הקווים נשארים בסדר שבו נכתבו (הזיהוי תלוי בסדר הזה)
  function inkLines(list) {
    const L = [], order = new Map(list.map((st, i) => [st, i]));
    for (const st of list.slice().sort((a, b) => a.bbox[1] - b.bbox[1])) {
      const y0 = st.bbox[1], y1 = st.bbox[3], h = Math.max(1, y1 - y0);
      const line = L.find((l) => Math.min(l.y1, y1) - Math.max(l.y0, y0) > Math.min(h, l.y1 - l.y0) * 0.4);
      if (line) { line.items.push(st); line.y0 = Math.min(line.y0, y0); line.y1 = Math.max(line.y1, y1); }
      else L.push({ items: [st], y0, y1 });
    }
    for (const l of L) l.items.sort((a, b) => order.get(a) - order.get(b));
    return L.sort((a, b) => a.y0 - b.y0);
  }
  function convertMenu(cx, cy) {
    showCtx(cx, cy, [['עברית', () => convertSelection('he')], ['English', () => convertSelection('en')]]);
  }
  // המרה (כתב / נוסחה) לא כוללת מדגש: המדגש נשאר בדף כמו שהוא (קודם נמחק ולא חזר גם ב"חזרה לכתב")
  const notHl = (st) => st.type !== 'hl' && st.type !== 'tape'; // (גם סרט הסתרה הוא לא כתב)
  async function convertSelection(lang) {
    if (!sel || busy() || converting) return;
    const P = inkRec(); if (!P) return;
    const S = sel, ink = S.items.filter((st) => !st.img && notHl(st));
    if (!ink.length) return;
    converting = true;
    try {
      if (!inkReady.has(lang)) {
        toast('מכין זיהוי כתב יד…');
        try { await P.prepare({ lang }); inkReady.add(lang); } catch (err) {
          console.error(err);
          info(navigator.onLine ? 'לא הצלחתי להכין את זיהוי כתב היד. נסה שוב.' : 'בפעם הראשונה בכל שפה צריך אינטרנט כדי להוריד את הזיהוי. התחבר ונסה שוב.');
          return;
        }
      }
      const lines = inkLines(ink), texts = [];
      for (const l of lines) {
        const strokes = l.items.map((st) => { const a = []; for (let i = 0; i < st.pts.length; i += 3) a.push(+st.pts[i].toFixed(2), +st.pts[i + 1].toFixed(2)); return a; });
        const x0 = Math.min(...l.items.map((s) => s.bbox[0])), x1 = Math.max(...l.items.map((s) => s.bbox[2]));
        const r = await P.recognize({ lang, strokes, w: x1 - x0, h: l.y1 - l.y0 });
        // x או * בין שני מספרים = כפל (×)
        const times = (s) => s.replace(/(\d)\s*[xX*×]\s*(?=\d)/g, '$1 × ');
        const c = [...new Set(((r && r.candidates) || []).filter(Boolean).map(times))].slice(0, 6);
        if (c.length) texts.push({ t: c[0], h: l.y1 - l.y0, c });
      }
      if (!texts.length) { info('לא זיהיתי טקסט בבחירה. אפשר לנסות שוב.'); return; }
      if (sel !== S) return; // הבחירה השתנתה בינתיים
      const im = await textImage(texts, ink, lang);
      const action = { add: S.keep.filter(notHl).concat([im]), remove: S.whole.filter((st) => !st.img && notHl(st)).concat(S.remove.filter(notHl)) };
      commit(action);
      selectImage(im);
      render();
      updateUI();
    } catch (err) {
      console.error(err);
      info('ההמרה לא הצליחה. נסה שוב.');
    } finally { converting = false; }
  }
  // מצייר את הטקסט לתמונה שקופה במקום הכתב (עברית צמודה לימין, אנגלית לשמאל)
  async function textImage(texts, ink, lang) {
    const rtl = lang !== 'en';
    const hs = texts.map((x) => x.h).sort((a, b) => a - b), lineH = Math.max(14, Math.min(80, hs[hs.length >> 1]));
    const fs = lineH * 0.8, gap = lineH * 1.3, K = 4; // K: פיקסלים ליחידה, כדי שיהיה חד בזום
    const counts = new Map();
    for (const st of ink) counts.set(st.color, (counts.get(st.color) || 0) + 1);
    const color = [...counts].sort((a, b) => b[1] - a[1])[0][0];
    const font = (px) => px + 'px system-ui, "Segoe UI", Roboto, Arial, sans-serif';
    const m = document.createElement('canvas').getContext('2d');
    m.font = font(fs);
    const wmax = Math.max(...texts.map((x) => m.measureText(x.t).width));
    const pad = fs * 0.15, W = wmax + pad * 2, H = gap * (texts.length - 1) + fs * 1.35 + pad * 2;
    const c = document.createElement('canvas');
    c.width = Math.ceil(W * K); c.height = Math.ceil(H * K);
    const g = c.getContext('2d');
    g.scale(K, K);
    g.font = font(fs); g.fillStyle = color; g.direction = rtl ? 'rtl' : 'ltr'; g.textAlign = rtl ? 'right' : 'left'; g.textBaseline = 'top';
    texts.forEach((x, i) => g.fillText(x.t, rtl ? W - pad : pad, pad + i * gap + fs * 0.1));
    const blob = await new Promise((res, rej) => c.toBlob((b) => (b ? res(b) : rej(new Error('blob'))), 'image/png'));
    const x0 = Math.min(...ink.map((s) => s.bbox[0])), x1 = Math.max(...ink.map((s) => s.bbox[2])), y0 = Math.min(...ink.map((s) => s.bbox[1]));
    const box = { cx: rtl ? x1 - W / 2 : x0 + W / 2, cy: y0 + H / 2, iw: W, ih: H };
    return makeImg({
      id: newId(), page: curPage, blob, mime: 'image/png', ...box, ang: 0,
      ink: { text: texts.map((x) => x.t).join('\n'), lang, lines: texts.map((x) => ({ t: x.t, h: x.h, c: x.c || [x.t] })), box, strokes: ink.map((st) => ({ type: st.type, color: st.color, size: st.size, t: st.t, pts: Array.from(st.pts) })) },
    });
  }
  // הצעות אחרות מהזיהוי: בוחרים שורה (אם יש כמה) ואז נוסח; הטקסט מתחלף באותו מקום, גודל וזווית
  function altMenu(cx, cy) {
    const im = sel && sel.img, L = im && im.ink && im.ink.lines;
    if (!L) return;
    const alts = (i) => {
      const list = L[i].c.filter((t) => t !== L[i].t);
      if (!list.length) { info('אין הצעות אחרות לשורה הזאת.'); return; }
      showCtx(cx, cy, list.map((t) => [t, () => pickAlt(im, i, t)]));
    };
    if (L.length === 1) alts(0);
    else showCtx(cx, cy, L.map((l, i) => [l.t, () => alts(i)]));
  }
  // עריכת הטקסט בהקלדה (למשל להוסיף "?" או לתקן אות); בכמה שורות בוחרים קודם שורה
  function editTextMenu(cx, cy) {
    const im = sel && sel.img, L = im && im.ink && im.ink.lines;
    if (!L) return;
    const edit = async (i) => {
      const r = await dialog({ title: 'עריכת טקסט', input: L[i].t, ok: 'שמירה' });
      const t = r && r.text.replace(/\s+/g, ' ').trim();
      if (t && t !== L[i].t) pickAlt(im, i, t);
    };
    if (L.length === 1) edit(0);
    else showCtx(cx, cy, L.map((l, i) => [l.t, () => edit(i)]));
  }
  async function pickAlt(im, i, t) {
    if (busy() || !images.includes(im)) return; // הטקסט כבר לא בעמוד (בוטל / נמחק בינתיים)
    try {
      const k = im.ink, b = k.box;
      const strokes = k.strokes.map((r) => makeStroke({ id: newId(), page: curPage, type: r.type, color: r.color, size: r.size, t: r.t, pts: r.pts }));
      const lines = k.lines.map((l, j) => ({ t: j === i ? t : l.t, h: l.h, c: l.c }));
      const n = await textImage(lines, strokes, k.lang || 'he'), nb = n.ink.box;
      const sx = im.iw / b.iw, sy = im.ih / b.ih, a = im.ang * Math.PI / 180, cs = Math.cos(a), sn = Math.sin(a);
      const lx = (nb.cx - b.cx) * sx, ly = (nb.cy - b.cy) * sy;
      const m = makeImg(Object.assign(imgRec(n), { cx: im.cx + lx * cs - ly * sn, cy: im.cy + lx * sn + ly * cs, iw: nb.iw * sx, ih: nb.ih * sy, ang: im.ang }));
      clearSelection();
      commit({ add: [m], remove: [im] });
      selectImage(m);
      render();
      updateUI();
    } catch (err) { console.error(err); info('ההחלפה לא הצליחה. נסה שוב.'); }
  }
  // חזרה לכתב המקורי, במקום ובגודל שבו הטקסט נמצא עכשיו
  function unconvertSelection() {
    if (!sel || !sel.img || !sel.img.ink || busy()) return;
    const im = sel.img, k = im.ink, b = k.box, sx = im.iw / b.iw, sy = im.ih / b.ih;
    const a = im.ang * Math.PI / 180, cs = Math.cos(a), sn = Math.sin(a);
    const back = k.strokes.map((r) => {
      const p = r.pts.slice();
      for (let i = 0; i < p.length; i += 3) {
        const lx = (p[i] - b.cx) * sx, ly = (p[i + 1] - b.cy) * sy;
        p[i] = im.cx + lx * cs - ly * sn; p[i + 1] = im.cy + lx * sn + ly * cs;
      }
      return makeStroke({ id: newId(), page: curPage, type: r.type, color: r.color, size: r.size * Math.sqrt(sx * sy), t: r.t, pts: p });
    });
    clearSelection();
    commit({ add: back, remove: [im] });
    render();
    updateUI();
  }

  // ===================== הקלדה =====================
  // הטקסט נשמר כמו טקסט שהומר (תמונה, im.ink), עם im.ink.typed = {fs, color, ax, top}: גודל, צבע ונקודת העיגון.
  // כך הזזה, שינוי גודל, מחק, לאסו, גיבוי ו-PDF עובדים כמו בתמונה. הקשה בכלי ההקלדה על טקסט מוקלד = עריכה.
  const textDlg = $('#textDlg'), textArea = $('#textArea');
  let textResolve = null;
  function closeTextDlg(v) {
    textDlg.hidden = true;
    textArea.blur();
    const r = textResolve; textResolve = null;
    if (r) r(v);
  }
  // צבעים: צבע בסיס לכל הטקסט + קטעים צבועים (runs = [[מתחילת, עד, צבע]] באינדקסים של הטקסט)
  // בחלון: מערך צבע לכל תו ('' = בסיס), מתעדכן כשמקלידים/מוחקים כדי שהצבע יישאר על אותן אותיות
  let tCols = [], tBase = '#000', tPrevVal = '';
  const tPrevEl = $('#textPrev'), tColsEl = $('#textColors');
  function colRuns(cols) {
    const r = [];
    for (let i = 0; i < cols.length; i++) {
      if (!cols[i]) continue;
      const L = r[r.length - 1];
      if (L && L[1] === i && L[2] === cols[i]) L[1] = i + 1; else r.push([i, i + 1, cols[i]]);
    }
    return r;
  }
  function runsToCols(runs, n) {
    const c = new Array(n).fill('');
    for (const x of Array.isArray(runs) ? runs : []) {
      if (!Array.isArray(x) || typeof x[2] !== 'string') continue;
      for (let i = Math.max(0, x[0] | 0); i < Math.min(n, x[1] | 0); i++) c[i] = x[2];
    }
    return c;
  }
  function textPreview() {
    tPrevEl.textContent = '';
    const s = textArea.value;
    if (!s || !tCols.some(Boolean)) return; // תצוגה רק כשיש קטעים צבועים
    tPrevEl.style.color = tBase;
    let i = 0;
    while (i < s.length) {
      let j = i + 1;
      while (j < s.length && tCols[j] === tCols[i]) j++;
      const sp = document.createElement('span');
      sp.textContent = s.slice(i, j);
      if (tCols[i]) sp.style.color = tCols[i];
      tPrevEl.appendChild(sp);
      i = j;
    }
  }
  textArea.addEventListener('input', () => {
    const o = tPrevVal, n = textArea.value;
    let p = 0;
    while (p < o.length && p < n.length && o[p] === n[p]) p++;
    let s = 0;
    while (s < o.length - p && s < n.length - p && o[o.length - 1 - s] === n[n.length - 1 - s]) s++;
    const inh = p > 0 ? tCols[p - 1] || '' : ''; // אותיות חדשות מקבלות את הצבע של האות שלפניהן
    tCols = tCols.slice(0, p).concat(new Array(n.length - p - s).fill(inh), tCols.slice(o.length - s));
    tPrevVal = n;
    textPreview();
  });
  function paintTextCols() {
    const any = tCols.some(Boolean);
    [...tColsEl.children].forEach((b) => b.classList.toggle('active', !any && b.dataset.color === tBase));
  }
  function pickTextColor(c) {
    const a = textArea.selectionStart, b = textArea.selectionEnd;
    if (a !== b) { for (let i = Math.min(a, b); i < Math.max(a, b); i++) tCols[i] = c === tBase ? '' : c; }
    else { tBase = c; tCols = new Array(textArea.value.length).fill(''); } // בלי סימון: כל הטקסט
    paintTextCols(); textPreview();
  }
  function askText(initial, title, color, runs) {
    if (textResolve) closeTextDlg(null);
    $('#textTitle').textContent = title;
    textArea.value = tPrevVal = initial || '';
    tBase = color; tCols = runsToCols(runs, textArea.value.length);
    tColsEl.textContent = '';
    for (const c of settings.penColors) {
      const b = document.createElement('button');
      b.style.background = c; b.dataset.color = c; b.setAttribute('aria-label', 'צבע');
      b.addEventListener('pointerdown', (e) => e.preventDefault()); // הסימון בטקסט והמקלדת נשארים
      b.addEventListener('click', () => pickTextColor(c));
      tColsEl.appendChild(b);
    }
    paintTextCols(); textPreview();
    textDlg.hidden = false;
    setTimeout(() => { textArea.focus(); const n = textArea.value.length; textArea.setSelectionRange(n, n); }, 60);
    return new Promise((res) => { textResolve = res; });
  }
  const textResult = () => ({ text: textArea.value, color: tBase, runs: colRuns(tCols) });
  $('#textOk').addEventListener('click', () => closeTextDlg(textResult()));
  $('#textCancel').addEventListener('click', () => closeTextDlg(null));
  textDlg.addEventListener('pointerdown', (e) => { if (e.target === textDlg) closeTextDlg(null); });
  textArea.addEventListener('keydown', (e) => {
    if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); closeTextDlg(textResult()); }
    else if (e.key === 'Escape') { e.preventDefault(); closeTextDlg(null); }
  });
  const isRtl = (s) => /[֐-׿]/.test(s) || !/[A-Za-z]/.test(s);
  // מצייר את הטקסט: עברית צמודה לימין של נקודת העיגון, אנגלית לשמאל; גלישת שורות עד קצה הדף
  // פריסת השורות של טקסט מוקלד (אותה פריסה לציור ולמציאת מקום כל תו)
  function typedLayout(text, ty) {
    const fs = ty.fs, gap = Math.ceil(fs * 1.4 / (GRID / 2)) * (GRID / 2), pad = Math.max(2, fs * 0.15);
    const first = text.split('\n').find((p) => p.trim()) || '', rtl = isRtl(first);
    const maxW = Math.max(150, rtl ? ty.ax - 10 : PAGE_W - ty.ax - 10);
    const font = fs + 'px system-ui, "Segoe UI", Roboto, Arial, sans-serif';
    const m = document.createElement('canvas').getContext('2d');
    m.font = font;
    // גלישת שורות; לכל תו בשורה נשמר האינדקס שלו בטקסט המקורי (map), בשביל הצבעים
    const out = [];
    let pos = 0;
    const range = (tk) => Array.from({ length: tk.w.length }, (_, k) => tk.i + k);
    for (const para of text.split('\n')) {
      const r = isRtl(para), base = pos;
      pos += para.length + 1;
      const toks = [...para.matchAll(/\S+/g)].map((x) => ({ w: x[0], i: base + x.index }));
      if (!toks.length) { out.push({ t: '', rtl: r, map: [] }); continue; }
      let line = null;
      for (const tk of toks) {
        if (!line) { line = { t: tk.w, map: range(tk) }; continue; }
        const t2 = line.t + ' ' + tk.w;
        if (m.measureText(t2).width > maxW - pad * 2) { out.push({ t: line.t, map: line.map, rtl: r }); line = { t: tk.w, map: range(tk) }; }
        else { line.t = t2; line.map = line.map.concat([tk.i - 1], range(tk)); }
      }
      out.push({ t: line.t, map: line.map, rtl: r });
    }
    while (out.length && !out[out.length - 1].t) out.pop();
    const cw = Math.min(PAGE_W, Math.max(fs, ...out.map((l) => m.measureText(l.t).width)) + pad * 2), chh = out.length * gap;
    return { fs, gap, pad, rtl, font, m, out, cw, chh };
  }
  // מרכז כל תו (אינדקס בטקסט → [x, y] בתוך התמונה, לפני הגדלה/סיבוב). נמדד במסמך, נכון גם בעברית+מספרים
  function typedCharPos(im) {
    if (im._cpos) return im._cpos;
    const L = typedLayout(im.ink.text, im.ink.typed), res = new Map();
    const meas = document.createElement('div');
    meas.style.cssText = 'position:fixed;left:-100000px;top:0;white-space:pre;line-height:normal;visibility:hidden;font:' + L.font;
    document.body.appendChild(meas);
    try {
      L.out.forEach((l, i) => {
        if (!l.t) return;
        meas.textContent = ''; meas.dir = l.rtl ? 'rtl' : 'ltr';
        const sp = document.createElement('span'); sp.textContent = l.t; meas.appendChild(sp);
        const node = sp.firstChild, wr = sp.getBoundingClientRect(), w = L.m.measureText(l.t).width;
        const left = l.rtl ? L.cw - L.pad - w : L.pad, rg = document.createRange();
        for (let k = 0; k < l.t.length; k++) {
          if (!l.t[k].trim()) continue;
          rg.setStart(node, k); rg.setEnd(node, k + 1);
          const r = rg.getBoundingClientRect();
          if (r.width) res.set(l.map[k], [left + r.left - wr.left + r.width / 2, i * L.gap + L.gap * 0.55]);
        }
      });
    } finally { meas.remove(); }
    im._cpos = res;
    return res;
  }
  // אילו תווים של טקסט מוקלד בתוך הלאסו (מקום על הדף לפי המקום/הגודל/הזווית של התמונה)
  function typedCharsIn(im, poly) {
    const b = im.ink.box, sx = im.iw / b.iw, sy = im.ih / b.ih, a = im.ang * Math.PI / 180, c = Math.cos(a), s = Math.sin(a);
    const inside = new Set();
    let total = 0;
    for (const [k, [x, y]] of typedCharPos(im)) {
      total++;
      const lx = (x - b.iw / 2) * sx, ly = (y - b.ih / 2) * sy;
      if (inPoly(poly, im.cx + lx * c - ly * s, im.cy + lx * s + ly * c)) inside.add(k);
    }
    return { inside, total };
  }
  async function typedImage(text, ty) {
    const { fs, gap, pad, rtl, font, m, out, cw, chh } = typedLayout(text, ty);
    const K =Math.max(1, Math.min(4, Math.sqrt(14e6 / (cw * chh))));
    const c = document.createElement('canvas');
    c.width = Math.ceil(cw * K); c.height = Math.ceil(chh * K);
    const g = c.getContext('2d');
    g.scale(K, K);
    g.font = font; g.fillStyle = ty.color; g.textBaseline = 'alphabetic';
    const cols = runsToCols(ty.runs, text.length);
    // מדידה במסמך (אותו גופן ואותו כיוון), כדי לדעת איפה כל קטע צבוע נמצא בשורה גם כשעברית ומספרים מעורבבים
    let meas = null;
    out.forEach((l, i) => {
      g.direction = l.rtl ? 'rtl' : 'ltr'; g.textAlign = l.rtl ? 'right' : 'left';
      const X = l.rtl ? cw - pad : pad, Y = (i + 1) * gap - gap * 0.28;
      const lc = l.map.map((k) => cols[k] || '');
      if (!lc.some(Boolean)) { g.fillStyle = ty.color; g.fillText(l.t, X, Y); return; }
      if (!meas) {
        meas = document.createElement('div');
        meas.style.cssText = 'position:fixed;left:-100000px;top:0;white-space:pre;line-height:normal;visibility:hidden;font:' + font;
        document.body.appendChild(meas);
      }
      meas.textContent = ''; meas.dir = l.rtl ? 'rtl' : 'ltr';
      const wrap = document.createElement('span'), parts = [];
      for (let a = 0; a < l.t.length;) {
        let b = a + 1;
        while (b < l.t.length && lc[b] === lc[a]) b++;
        const sp = document.createElement('span');
        sp.textContent = l.t.slice(a, b);
        wrap.appendChild(sp); parts.push([sp, lc[a] || ty.color]);
        a = b;
      }
      meas.appendChild(wrap);
      const wr = wrap.getBoundingClientRect(), left = l.rtl ? X - m.measureText(l.t).width : X;
      for (const [sp, col] of parts) for (const rr of sp.getClientRects()) {
        g.save();
        g.beginPath(); g.rect(left + rr.left - wr.left, i * gap, rr.width, gap); g.clip();
        g.fillStyle = col; g.fillText(l.t, X, Y);
        g.restore();
      }
    });
    if (meas) meas.remove();
    const blob = await new Promise((res, rej) => c.toBlob((b) => (b ? res(b) : rej(new Error('blob'))), 'image/png'));
    const x0 = Math.max(0, Math.min(PAGE_W - cw, rtl ? ty.ax - cw : ty.ax));
    const box = { cx: x0 + cw / 2, cy: ty.top + chh / 2, iw: cw, ih: chh };
    return makeImg({
      id: newId(), page: curPage, blob, mime: 'image/png', ...box, ang: 0,
      ink: { text, lang: rtl ? 'he' : 'en', typed: { fs, color: ty.color, ax: ty.ax, top: ty.top, runs: Array.isArray(ty.runs) ? ty.runs : [] }, box, strokes: [] },
    });
  }
  const isTyped = (im) => !!(im && im.ink && im.ink.typed);
  async function textTap(x, y) {
    if (x < 0 || y < 0 || x > PAGE_W || y > PAGE_H || viewOnly || loading) return;
    flushLive();
    const hit = imageAt(x, y);
    if (isTyped(hit)) { editTyped(hit); return; }
    const pg = curPage;
    const it = settings.text;
    const r = await askText('', 'הקלדה', it.color, []);
    if (!r || !r.text.trim() || curPage !== pg) return;
    try {
      const im = await typedImage(r.text.replace(/\s+$/, ''), { fs: TEXT_FS[it.sizeIdx], color: r.color, runs: r.runs, ax: x, top: Math.max(0, Math.floor(y / GRID) * GRID) });
      if (curPage !== pg) return;
      clearSelection();
      commit({ add: [im], remove: [] });
      selectImage(im);
      render(); updateUI();
    } catch (err) { console.error(err); info('הטקסט לא נוסף. נסה שוב.'); }
  }
  // טקסט מוקלד מחדש באותו מקום, גודל (גם אם הוגדל/הוקטן ביד) וזווית
  async function relayTyped(im, text, ty) {
    const b = im.ink.box, n = await typedImage(text, ty), nb = n.ink.box;
    const sx = im.iw / b.iw, sy = im.ih / b.ih, a = im.ang * Math.PI / 180, cs = Math.cos(a), sn = Math.sin(a);
    const lx = (nb.cx - b.cx) * sx, ly = (nb.cy - b.cy) * sy;
    return makeImg(Object.assign(imgRec(n), { cx: im.cx + lx * cs - ly * sn, cy: im.cy + lx * sn + ly * cs, iw: nb.iw * sx, ih: nb.ih * sy, ang: im.ang }));
  }
  // עריכה: אותו מקום, גודל, זווית וגופן; אפשר לשנות צבע לכל הטקסט או לחלק
  async function editTyped(im) {
    const pg = curPage;
    const ty = im.ink.typed;
    const r = await askText(im.ink.text, 'עריכת טקסט', ty.color, ty.runs);
    if (!r || curPage !== pg || !images.includes(im)) return;
    if (!r.text.trim()) { // טקסט ריק = מחיקה
      clearSelection(); commit({ add: [], remove: [im] }); render(); updateUI(); return;
    }
    if (r.text === im.ink.text && r.color === ty.color && JSON.stringify(r.runs) === JSON.stringify(ty.runs || [])) return;
    try {
      const m = await relayTyped(im, r.text.replace(/\s+$/, ''), Object.assign({}, ty, { color: r.color, runs: r.runs }));
      clearSelection();
      commit({ add: [m], remove: [im] });
      selectImage(m);
      render(); updateUI();
    } catch (err) { console.error(err); info('העריכה לא נשמרה. נסה שוב.'); }
  }

  // ===================== אצבעות: גלילה, זום, והקשות =====================
  const touches = new Map();
  let gesture = null, inertia = 0, tap = null;

  function activeIds() { const a = []; for (const [id, t] of touches) if (!t.ignored) a.push(id); return a; }
  function newGesture(now) { return { startView: { s: view.s, ox: view.ox, oy: view.oy }, startAt: now, pinched: false, moved: false, frozen: false, ids: [], samples: [] }; }
  function rebase() {
    const ids = activeIds().slice(0, 2);
    gesture.ids = ids;
    gesture.base = { s: view.s, ox: view.ox, oy: view.oy, pts: ids.map((id) => ({ x: touches.get(id).x, y: touches.get(id).y })) };
    if (ids.length > 1) gesture.pinched = true;
    gesture.pinchGo = false; // זום מתחיל רק אחרי תזוזה אמיתית (כף יד שנחה ברעד קטן לא מקפיצה את הדף)
    gesture.samples = [];
  }
  function stopInertia() { if (inertia) { cancelAnimationFrame(inertia); inertia = 0; } }
  function restoreStartView(g) { view.s = g.startView.s; view.ox = g.startView.ox; view.oy = g.startView.oy; }

  function touchDown(e) {
    const now = performance.now();
    if (fingerPid !== null && !(Math.max(e.width || 0, e.height || 0) > PALM_SIZE)) fingerToTouch();
    const penBusy = live || eraseState || lassoLive || (selDrag && !selDrag.touch);
    if (penIsDown && !busy() && now - lastPenAt > 2000) penIsDown = false; // הרמת העט הלכה לאיבוד: לא לחסום את הגלילה
    const palm = penIsDown || penBusy || now - lastPenAt < PALM_MS ||
      Math.max(e.width || 0, e.height || 0) > PALM_SIZE;
    touches.set(e.pointerId, { x: e.clientX, y: e.clientY, sx: e.clientX, sy: e.clientY, ignored: !!palm });
    if (palm) { if (tap) tap.invalid = true; return; }
    clearLongPress();
    ctxMenu.hidden = true;
    if (selDrag && selDrag.touch) cancelSelDrag(); // אצבע שנייה: עוברים לזום/גלילה
    if (shapeEdit && shapeEdit.drag && shapeEdit.drag.touch) endShapeHandle(true); // אצבע שנייה בזמן גרירת ידית: הגרירה נגמרת
    const n = activeIds().length;
    if (n === 1 && shapeEdit && !shapeEdit.drag && !viewOnly) { // אצבע על ידית של צורה: גרירה משנה אותה
      const hi = shapeHandleHit(wx(e.clientX), wy(e.clientY));
      if (hi >= 0) { stopInertia(); tap = null; shapeEdit.drag = { pointerId: e.pointerId, i: hi, st2: null, touch: true }; return; }
      const wx0 = wx(e.clientX), wy0 = wy(e.clientY);
      if (shapeAt(wx0, wy0, true) === shapeEdit.st) { stopInertia(); tap = null; shapeEdit.drag = { pointerId: e.pointerId, move: true, x0: wx0, y0: wy0, st2: null, touch: true }; return; }
    }
    if (n === 1 && sel) { // אצבע על הבחירה: מזיזה / משנה גודל, ולחיצה ארוכה = העתקה
      const x = wx(e.clientX), y = wy(e.clientY), hit = selHit(x, y, true);
      if (hit) {
        stopInertia();
        tap = { start: now, max: 1, moved: false, invalid: false };
        startSelDrag(e, x, y, hit);
        if (hit.mode === 'move') armLongPress(e, 'sel');
        return;
      }
    }
    if (n === 1) { tap = { start: now, max: 1, moved: false, invalid: false }; armLongPress(e, 'page'); }
    else if (tap) {
      tap.max = Math.max(tap.max, n);
      // הקשה אמיתית בשתי אצבעות: שתיהן נוגעות כמעט יחד. מגע שני שמגיע מאוחר = כף יד / יד שנשענת, לא ביטול
      if (n === 2 && now - tap.start > 200) tap.invalid = true;
    }
    if (n >= 4 && tap) tap.invalid = true; // יותר מדי נקודות מגע = כף יד
    stopInertia();
    if (!gesture) gesture = newGesture(now);
    if (n >= 3) { // שלוש אצבעות לא גוללות ולא מזיזות
      if (!gesture.frozen) { restoreStartView(gesture); gesture.frozen = true; render(); }
      return;
    }
    if (gesture.frozen) return;
    rebase();
  }
  function touchMove(e) {
    const t = touches.get(e.pointerId);
    if (!t) return;
    t.x = e.clientX; t.y = e.clientY;
    if (t.ignored) return;
    const far = Math.hypot(t.x - t.sx, t.y - t.sy) > TAP_SLOP;
    if (far && lp && lp.id === e.pointerId) clearLongPress();
    if (tap && !tap.moved && far) tap.moved = true;
    if (shapeEdit && shapeEdit.drag && shapeEdit.drag.pointerId === e.pointerId) { moveShapeHandle(wx(e.clientX), wy(e.clientY)); return; }
    if (selDrag && selDrag.touch && e.pointerId === selDrag.pointerId) {
      if (Math.hypot(t.x - t.sx, t.y - t.sy) > TOUCH_SLOP) clearLongPress();
      moveSelDrag(e);
      return;
    }
    if (!gesture || gesture.frozen || !gesture.ids.includes(e.pointerId)) return;
    const b = gesture.base, t0 = touches.get(gesture.ids[0]);
    if (gesture.ids.length === 1) {
      if (!gesture.moved) {
        if (Math.hypot(t0.x - b.pts[0].x, t0.y - b.pts[0].y) < TOUCH_SLOP) return;
        gesture.moved = true;
        b.pts[0] = { x: t0.x, y: t0.y };
      }
      view.ox = b.ox + (t0.x - b.pts[0].x);
      view.oy = b.oy + (t0.y - b.pts[0].y);
      const now = performance.now();
      gesture.samples.push({ t: now, x: t0.x, y: t0.y });
      while (gesture.samples.length > 2 && now - gesture.samples[0].t > 100) gesture.samples.shift();
    } else {
      const t1 = touches.get(gesture.ids[1]);
      const d0 = Math.hypot(b.pts[1].x - b.pts[0].x, b.pts[1].y - b.pts[0].y) || 1;
      const d = Math.hypot(t1.x - t0.x, t1.y - t0.y);
      if (!gesture.pinchGo) { // עד שהאצבעות באמת זזות: הדף לא זז (בלי ריצוד)
        const mm = Math.hypot((t0.x + t1.x - b.pts[0].x - b.pts[1].x) / 2, (t0.y + t1.y - b.pts[0].y - b.pts[1].y) / 2);
        if (Math.abs(d - d0) < TOUCH_SLOP && mm < TOUCH_SLOP) return;
        rebase(); gesture.pinchGo = true; return;
      }
      const m0x = (b.pts[0].x + b.pts[1].x) / 2 - stageLeft, m0y = (b.pts[0].y + b.pts[1].y) / 2 - stageTop;
      const mx = (t0.x + t1.x) / 2 - stageLeft, my = (t0.y + t1.y) / 2 - stageTop;
      const s = clampScale(b.s * d / d0);
      const wmx = (m0x - b.ox) / b.s, wmy = (m0y - b.oy) / b.s;
      view.s = s; view.ox = mx - s * wmx; view.oy = my - s * wmy;
    }
    const wantOy = view.oy;
    clampView();
    viewChanged();
    // משיכה מעבר לסוף הדף (באצבע אחת): עמוד הבא / חדש, ומעבר לראש הדף: עמוד קודם
    if (gesture.ids.length === 1 && gesture.moved && !gesture.pinched) {
      const pull = view.oy - wantOy;
      const was = Math.abs(gesture.pull || 0) >= PULL_PX;
      gesture.pull = pull;
      if (Math.abs(pull) >= PULL_PX && !was && navigator.vibrate) navigator.vibrate(12);
      drawPullHint(pull);
    }
  }

  const PULL_PX = 150;
  function pullTarget(dir) {
    if (!curNb || loading) return null;
    const i = curNb.pages.findIndex((p) => p.id === curPage), n = curNb.pages.length, pg = curPg();
    if (contOn()) { // גלילה רציפה: משיכה רק בסוף העמוד האחרון
      if (dir < 0 || i < n - 1 || viewOnly) return null;
      return pg && (pg.grow || pg.inf) ? 'grow' : 'new';
    }
    if (dir > 0) return pg && (pg.grow || pg.inf) && !viewOnly ? 'grow' : i < n - 1 ? 'next' : viewOnly ? null : 'new';
    return i > 0 ? 'prev' : null;
  }
  // מנקים את שכבת הסימונים רק כשההודעה מוצגת / נעלמת (קודם: בכל תזוזת אצבע, וסימוני מצביע וידיות צורה הבהבו בגלילה)
  let pullHintOn = false;
  function drawPullHint(pull) {
    if (sel) return;
    const dir = Math.sign(pull), tgt = Math.abs(pull) < 30 ? null : pullTarget(dir);
    if (!tgt && !pullHintOn) return;
    overlayDirty = true; clearOverlay();
    if (!tgt) { pullHintOn = false; if (shapeEdit) drawShapeHandles(); laserRedraw(); return; }
    pullHintOn = true;
    const ready = Math.abs(pull) >= PULL_PX;
    const text = ready
      ? (tgt === 'grow' ? 'שחרר: הארכת הדף' : tgt === 'new' ? 'שחרר: עמוד חדש' : tgt === 'next' ? 'שחרר: לעמוד הבא' : 'שחרר: לעמוד הקודם')
      : (tgt === 'grow' ? 'המשך למשוך להארכת הדף' : tgt === 'prev' ? 'המשך למשוך לעמוד הקודם' : tgt === 'new' ? 'המשך למשוך להוספת עמוד' : 'המשך למשוך לעמוד הבא');
    octx.setTransform(dpr, 0, 0, dpr, 0, 0);
    octx.globalAlpha = Math.min(1, (Math.abs(pull) - 30) / 60);
    octx.font = '600 16px system-ui, sans-serif';
    octx.direction = 'rtl';
    const w = octx.measureText(text).width + 36, h = 40, x = W / 2 - w / 2, y = dir > 0 ? H - h - 20 : 20;
    octx.fillStyle = ready ? '#1e4fd8' : 'rgba(60,60,60,0.85)';
    octx.beginPath();
    if (octx.roundRect) octx.roundRect(x, y, w, h, 20); else octx.rect(x, y, w, h);
    octx.fill();
    octx.fillStyle = '#fff';
    octx.textAlign = 'center'; octx.textBaseline = 'middle';
    octx.fillText(text, W / 2, y + h / 2 + 1);
    octx.globalAlpha = 1;
    overlayDirty = true;
  }
  function doPull(dir) {
    const tgt = pullTarget(dir);
    if (!tgt) return false;
    const i = curNb.pages.findIndex((p) => p.id === curPage);
    if (tgt === 'new') { addPage(curNb.pages.length); return true; }
    if (tgt === 'grow') { growPage(); return true; }
    openPage(curNb.id, curNb.pages[tgt === 'next' ? i + 1 : i - 1].id);
    if (tgt === 'prev') { view.oy = -1e9; clampView(); render(); } // לעמוד הקודם: מגיעים לסוף שלו
    return true;
  }
  function touchUp(e) {
    const t = touches.get(e.pointerId);
    touches.delete(e.pointerId);
    // מגע שהמערכת "לקחה" (למשל מחווה של שלוש אצבעות בטאבלט): לא מבטלים/משחזרים בטעות
    if (e.type === 'pointercancel' && tap) tap.invalid = true;
    if (lp && lp.id === e.pointerId) clearLongPress();
    if (shapeEdit && shapeEdit.drag && shapeEdit.drag.pointerId === e.pointerId) { endShapeHandle(); return; }
    if (selDrag && selDrag.touch && e.pointerId === selDrag.pointerId) {
      if (e.type === 'pointercancel') cancelSelDrag(); else endSelDrag();
      return;
    }
    if (!t || t.ignored || !gesture) return;
    if (activeIds().length) { if (!gesture.frozen) rebase(); return; }
    const g = gesture, T = tap;
    gesture = null; tap = null;
    // הקשה קצרה בלי תזוזה בשתיים/שלוש אצבעות: לא עושה כלום (רק מחזירה את התצוגה). ביטול בשתי אצבעות הוסר ב-7.43:
    // כף יד / אצבעות שנגעו בטעות מחקו כתב
    if (T && !T.invalid && !T.moved && (T.max === 2 || T.max === 3) && performance.now() - T.start < TAP_MS) {
      restoreStartView(g);
      render();
      return;
    }
    // הקשה באצבע אחת על כתב שנכתב בזמן הקלטה: ניגון מהרגע שבו נכתב
    if (T && !T.invalid && !T.moved && T.max === 1 && !g.pinched && !sel && performance.now() - T.start < TAP_MS && !tapeTap(t.x, t.y)) audioTap(t.x, t.y);
    if (g.frozen) { followScroll(); requestRender(); return; }
    if (g.pull) {
      if (!sel && pullHintOn) { pullHintOn = false; overlayDirty = true; clearOverlay(); if (shapeEdit) drawShapeHandles(); laserRedraw(); }
      if (Math.abs(g.pull) >= PULL_PX && doPull(Math.sign(g.pull))) return; // אין לאן (למשל מעל העמוד הראשון): ממשיכים לציור החד
    }
    const sm = g.samples || [];
    if (!g.pinched && sm.length >= 2) {
      const a = sm[0], z = sm[sm.length - 1], dt = z.t - a.t;
      if (dt > 0 && performance.now() - z.t < 80) {
        const vx = (z.x - a.x) / dt, vy = (z.y - a.y) / dt;
        if (Math.hypot(vx, vy) > 0.25) { startInertia(vx, vy); return; }
      }
    }
    followScroll();
    requestRender();
  }
  function startInertia(vx, vy) {
    let last = performance.now();
    const step = (now) => {
      const dt = Math.max(0, Math.min(32, now - last)); last = now; // (הזמן של הפריים הראשון יכול להיות לפני ההרמה: לא אחורה)
      const bx = view.ox + vx * dt, by = view.oy + vy * dt;
      view.ox = bx; view.oy = by;
      clampView();
      if (view.ox !== bx) vx = 0;
      if (view.oy !== by) vy = 0;
      const f = Math.pow(0.995, dt); vx *= f; vy *= f;
      if (Math.hypot(vx, vy) < 0.03) { inertia = 0; followScroll(); requestRender(); return; }
      viewChanged();
      inertia = requestAnimationFrame(step);
    };
    inertia = requestAnimationFrame(step);
  }
  // העט נגע במסך: כף יד שהתחילה רגע לפני כן לא תזיז את הדף
  function cancelTouchGesture() {
    stopInertia();
    if (gesture) {
      // מגע שעדיין על המסך כשהעט נוגע = כף יד: מחזירים את הדף למקום שהיה לפניו
      restoreStartView(gesture);
      gesture = null;
    }
    if (pullHintOn) { pullHintOn = false; overlayDirty = true; clearOverlay(); } // הודעת "המשך למשוך" לא נשארת על המסך
    tap = null;
    clearLongPress();
    if (selDrag && selDrag.touch) cancelSelDrag();
    for (const t of touches.values()) t.ignored = true;
  }

  // ===================== חיבור אירועים =====================
  const RAW = 'onpointerrawupdate' in window;

  // צפייה בלבד: העט (והעכבר) גוללים כמו אצבע ולא כותבים
  // ציור באצבע: אצבע ראשונה (כשאין מגע אחר) מתנהגת כמו עט; אצבע שנייה מבטלת אותה ועוברים לגלילה/זום
  const FINGER_NAMES = { auto: 'אוטומטי', on: 'תמיד', off: 'כבוי' };
  let fingerPid = null, fingerAt = null;
  const fingerDraws = () => !viewOnly && (settings.finger === 'on' || (settings.finger === 'auto' && !settings.penSeen));
  function asTouch(e) {
    if (viewOnly) return true;
    if (e.pointerType !== 'touch') return false;
    if (fingerPid !== null && e.pointerId === fingerPid) { fingerAt.x = e.clientX; fingerAt.y = e.clientY; return false; }
    if (e.type === 'pointerdown' && fingerPid === null && !touches.size && !gesture && !inertia && !busy() && !penIsDown &&
      performance.now() - lastPenAt > PALM_MS && fingerDraws()) {
      fingerPid = e.pointerId; fingerAt = { x: e.clientX, y: e.clientY, sx: e.clientX, sy: e.clientY, t: performance.now() };
      return false;
    }
    return true;
  }
  // אצבע שנייה הגיעה: מה שהאצבע הראשונה התחילה מתבטל (קו לא נשמר), והיא נכנסת לגלילה/זום
  function fingerToTouch() {
    const id = fingerPid, F = fingerAt;
    fingerPid = null; fingerAt = null;
    clearTimeout(holdTimer);
    if (live && live.pointerId === id) { if (live.shaped && live.shaped.join) renderHide = null; live = null; if (ictx) inkC.style.visibility = 'hidden'; overlayDirty = true; clearOverlay(); render(); }
    else if (lassoLive && lassoLive.pointerId === id) { lassoLive = null; overlayDirty = true; clearOverlay(); }
    else if (laserLive && laserLive.pointerId === id) laserUp();
    else onPenUp({ pointerId: id, pointerType: 'touch' }); // מחק/צורה/הזזה: נגמר כרגיל
    touches.set(id, { x: F.x, y: F.y, sx: F.sx, sy: F.sy, ignored: false });
    tap = { start: F.t, max: 1, moved: Math.hypot(F.x - F.sx, F.y - F.sy) > 12, invalid: false };
  }

  function onDown(e) {
    if (e.target.closest && e.target.closest('#showBar')) return;
    if (e.pointerType === 'mouse' && e.button !== 0) return;
    if (asTouch(e)) { touchDown(e); return; }
    if (selDrag && selDrag.touch) cancelSelDrag(); // העט קודם לאצבע
    // העט נגע שוב והקו הקודם עדיין "פתוח" (הרמת העט לא הגיעה): סוגרים אותו, ולא ממשיכים אותו לנקודה החדשה
    if (e.pointerType === 'pen' && busy() && fingerPid === null) flushLive();
    if (busy() || loading || !curPage) return;
    if (e.pointerType === 'pen') {
      penIsDown = true; lastPenAt = performance.now();
      if (!settings.penSeen) { settings.penSeen = true; saveSettings(); updateUI(); } // יש עט: במצב אוטומטי האצבע חוזרת לגלילה
    }
    closePops();
    cancelTouchGesture();
    // גלילה רציפה: העט נגע בעמוד אחר שעל המסך, והוא הופך לפעיל
    if (contOn()) {
      const ly = wy(e.clientY);
      if (ly < 0 || ly > PAGE_H) {
        const o = stackPages().find((q) => ly >= q.rel && ly <= q.rel + q.h);
        if (o) setActive(o.pg.id);
      }
    }
    ensureRendered();
    try { stage.setPointerCapture(e.pointerId); } catch (err) { /* ignore */ }
    const x = wx(e.clientX), y = wy(e.clientY);
    const erase = settings.tool === 'eraser' || (e.buttons & 32) || (e.pointerType === 'pen' && (e.buttons & 2));
    if (shapeEdit) { // ידית של הצורה האחרונה: גרירה משנה אותה; נגיעה במקום אחר = הידיות נעלמות
      const hi = erase ? -1 : shapeHandleHit(x, y);
      if (hi >= 0) { shapeEdit.drag = { pointerId: e.pointerId, i: hi, st2: null }; return; }
      // על הקו של הצורה (לא בתוכה, כדי שכתיבה בתוך מסגרת לא תזיז אותה): גרירה = הזזה
      if (!erase && shapeAt(x, y, true) === shapeEdit.st) { shapeEdit.drag = { pointerId: e.pointerId, move: true, x0: x, y0: y, st2: null }; return; }
      dropShapeEdit();
    }
    if (settings.tool === 'laser' && !erase) { clearSelection(); laserLive = { pointerId: e.pointerId }; laserStart(x, y); return; }
    if (sel) {
      const hit = erase ? null : selHit(x, y);
      if (hit) { startSelDrag(e, x, y, hit); return; }
      clearSelection();
      if (settings.tool === 'text' && !erase) { render(); return; } // הקשה ראשונה מחוץ לטקסט רק מבטלת את הבחירה
    }
    if (settings.tool === 'text' && !erase) { textTap(x, y); return; }
    if (erase) {
      eraseState = {
        pointerId: e.pointerId, lx: x, ly: y, removedOrig: new Map(), added: new Map(),
        lsx: e.clientX, lsy: e.clientY, lt: e.timeStamp, v: 0, R: ERASER_SIZES[settings.eraserSize],
      };
      eraseSeg(x, y, x, y);
      drawEraserCursor(e.clientX, e.clientY);
      return;
    }
    if (settings.tool === 'lasso') { startLasso(e, x, y); return; }
    if (x < 0 || y < 0 || x > PAGE_W || y > PAGE_H) return; // מחוץ לדף
    if (settings.tool === 'shape') { startShape(e, x, y); return; }
    startStroke(e, x, y);
  }

  // עט שלא נוגע במסך (ריחוף): אין לחיצה של הקצה (1) או של קצה המחק (32)
  // (גם לחץ 0, ליתר ביטחון: מכשיר שלא מדווח buttons נכון לא יפסיק לכתוב)
  const penHover = (ev) => ev.pointerType === 'pen' && !(ev.buttons & 33) && !(ev.pressure > 0);
  function onPenMove(e) {
    if (e.pointerType === 'pen') lastPenAt = Math.max(lastPenAt, performance.now() - (PALM_MS - HOVER_MS));
    // העט כבר באוויר אבל הרמת העט לא הגיעה (קורה לפעמים): מסיימים את הקו עכשיו.
    // אחרת הריחוף המשיך את הקו בלחץ האחרון (קו שנמשך לבד / נמרח)
    if (penHover(e)) { if (busy()) onPenUp(e); else penIsDown = false; return; }
    const evs = e.getCoalescedEvents ? e.getCoalescedEvents() : [];
    let list = (evs.length ? evs : [e]).filter((ce) => !penHover(ce));
    // עט שכבר לחץ ועכשיו מדווח "נוגע" בלי לחץ = בדרך למעלה: לא מושכים את הקו לכיוון האות הבאה (מריחה)
    if (live && live.press && e.pointerId === live.pointerId) list = list.filter((ce) => ce.pointerType !== 'pen' || ce.pressure > 0);
    if (!list.length) return;
    if (live && e.pointerId === live.pointerId) {
      if (live.shaped) return; // כבר הפך לצורה (החזקה): שאר התנועה לא משנה
      const w0 = performance.now();
      for (const ce of list) { addLivePoint(wx(ce.clientX), wy(ce.clientY), pressureOf(ce)); if (ce.pressure > 0) live.press = true; }
      liveDraw(); // בלי חיזוי: הוא גרם לקפיצות בדיו
      paceAdd(live, e, list, w0);
      if (live.type !== 'hl') holdCheck(); // החזקה: צורה נקייה (אם דולק בהגדרות), או לחיצה ארוכה על צורה = עריכה
    } else if (shapeLive && e.pointerId === shapeLive.pointerId) {
      moveShape(wx(e.clientX), wy(e.clientY));
    } else if (laserLive && e.pointerId === laserLive.pointerId) {
      for (const ce of list) laserAdd(wx(ce.clientX), wy(ce.clientY));
    } else if (shapeEdit && shapeEdit.drag && e.pointerId === shapeEdit.drag.pointerId) {
      moveShapeHandle(wx(e.clientX), wy(e.clientY));
    } else if (eraseState && e.pointerId === eraseState.pointerId) {
      for (const ce of list) {
        updateEraserRadius(ce);
        const x = wx(ce.clientX), y = wy(ce.clientY);
        eraseSeg(eraseState.lx, eraseState.ly, x, y);
        eraseState.lx = x; eraseState.ly = y;
      }
      drawEraserCursor(e.clientX, e.clientY);
    } else if (lassoLive && e.pointerId === lassoLive.pointerId) {
      for (const ce of list) addLassoPoint(wx(ce.clientX), wy(ce.clientY));
      drawLassoLive();
    } else if (selDrag && e.pointerId === selDrag.pointerId) {
      moveSelDrag(e);
    }
  }

  function onPenUp(e) {
    if (e.pointerType === 'pen') { penIsDown = false; lastPenAt = performance.now(); }
    if (live && e.pointerId === live.pointerId) finishStroke();
    else if (shapeLive && e.pointerId === shapeLive.pointerId) endShape();
    else if (laserLive && e.pointerId === laserLive.pointerId) laserUp(); // נעלם לבד אחרי הפסקה
    else if (shapeEdit && shapeEdit.drag && e.pointerId === shapeEdit.drag.pointerId) endShapeHandle();
    else if (eraseState && e.pointerId === eraseState.pointerId) {
      const E = eraseState;
      eraseState = null;
      clearOverlay();
      if (E.removedOrig.size || E.added.size) pushAction({ add: [...E.added.values()], remove: [...E.removedOrig.values()] });
    } else if (lassoLive && e.pointerId === lassoLive.pointerId) finishLasso();
    else if (selDrag && e.pointerId === selDrag.pointerId) endSelDrag();
  }

  stage.addEventListener('pointerdown', onDown);
  stage.addEventListener('pointermove', (e) => {
    if (asTouch(e)) { touchMove(e); return; }
    if (RAW && busy()) return;
    if (e.pointerType === 'mouse' && !busy()) return;
    onPenMove(e);
  });
  if (RAW) stage.addEventListener('pointerrawupdate', (e) => { if (!asTouch(e)) onPenMove(e); });
  for (const ev of ['pointerup', 'pointercancel']) {
    stage.addEventListener(ev, (e) => {
      if (touches.has(e.pointerId)) touchUp(e);
      else if (e.pointerType !== 'touch') onPenUp(e);
      else if (e.pointerId === fingerPid) { fingerPid = null; fingerAt = null; onPenUp(e); }
    });
  }
  stage.addEventListener('contextmenu', (e) => e.preventDefault());

  stage.addEventListener('wheel', (e) => {
    e.preventDefault();
    if (busy()) return;
    if (e.ctrlKey) {
      const mx = e.clientX - stageLeft, my = e.clientY - stageTop;
      const wmx = (mx - view.ox) / view.s, wmy = (my - view.oy) / view.s;
      view.s = clampScale(view.s * Math.exp(-e.deltaY * 0.01));
      view.ox = mx - view.s * wmx; view.oy = my - view.s * wmy;
    } else {
      view.ox -= e.deltaX; view.oy -= e.deltaY;
    }
    clampView();
    viewChanged();
    clearTimeout(stage._wt);
    stage._wt = setTimeout(() => { followScroll(); requestRender(); }, 150);
  }, { passive: false });

  // שמירה של קו פתוח אם האפליקציה נסגרת באמצע
  function flushLive() {
    if (live) finishStroke();
    if (eraseState) onPenUp({ pointerId: eraseState.pointerId, pointerType: 'mouse' });
    if (lassoLive) { lassoLive = null; overlayDirty = true; clearOverlay(); }
    if (selDrag) endSelDrag();
    if (shapeLive) endShape();
    if (shapeEdit && shapeEdit.drag) endShapeHandle();
    if (laserLive) laserUp();
  }
  window.addEventListener('pagehide', flushLive);
  document.addEventListener('visibilitychange', () => {
    sideT.clear();
    if (!document.hidden) { requestRender(); scheduleSide(); return; } // חזרה: ציור מיד (גם השכבה המהירה), ולא רק בנגיעה הבאה
    flushLive();
    // הרמה של עט / אצבע בזמן שהאפליקציה ברקע לא תמיד מגיעה: מתחילים נקי (אחרת הגלילה חסומה, או זום מ"אצבע" שכבר לא שם)
    penIsDown = false; fingerPid = fingerAt = null;
    touches.clear(); gesture = tap = null; stopInertia(); clearLongPress();
    inkStale(); // אם תוכן הקנבס הולך לאיבוד ברקע, לא תוצג שכבה ריקה / שחורה
    saveCurThumb(); if (undoPid) saveUndoNow();
  });

  document.addEventListener('keydown', (e) => {
    if (!$('#textDlg').hidden || !$('#triDlg').hidden) return; // הקלדה בחלון
    if (!$('#pgDlg').hidden) { if (e.key === 'Escape') { $('#pgDlg').hidden = true; } return; }
    if (!dlg.hidden || !library.hidden) {
      if (e.key === 'Escape') { if (!dlg.hidden) closeDialog(null); else closeLibrary(); }
      return;
    }
    if (e.key === 'Escape') { clearSelection(); pagesPanel.hidden = true; if (settings.barHidden) setBarHidden(false); return; }
    if (!(e.ctrlKey || e.metaKey)) return;
    const k = e.key.toLowerCase();
    // ביטול/שחזור ממקלדת. גם כפתור בעט (בהגדרות העט של Lenovo) יכול לשלוח את זה: הודעה, כדי שיהיה ברור מאיפה הגיע
    const n0 = undoStack.length, r0 = redoStack.length;
    if (k === 'z' && !e.shiftKey) { e.preventDefault(); undo(); if (undoStack.length < n0) toast('בוטל (Ctrl+Z / כפתור בעט) · ↷ מחזיר'); }
    else if (k === 'y' || (k === 'z' && e.shiftKey)) { e.preventDefault(); redo(); if (redoStack.length < r0) toast('שוחזר (Ctrl+Y / כפתור בעט)'); }
  });

  // ===================== סרגל =====================
  const colorsEl = $('#colors'), palette = $('#palette'), menu = $('#menu');
  const tapeCols = $('#tapeCols');
  const pops = { pen: $('#penMenu'), hl: $('#hlMenu'), eraser: $('#eraserMenu'), lasso: $('#lassoMenu'), shape: $('#shapeMenu'), text: $('#textMenu'), laser: $('#laserMenu') };
  // הגדלים בתוך התפריט של כל כלי (הקשה על כלי שכבר נבחר), לא בסרגל: כך הסרגל נכנס במסך (7.28, בקשת המשתמש)
  const sizeEls = { pen: $('#penSizes'), hl: $('#hlSizes'), text: $('#textSizes'), shape: $('#shapeSizes') };
  const pickSize = (kind) => (i) => { ink(kind).sizeIdx = i; saveSettings(); updateUI(); tryRender(); };
  function fillAllSizes() {
    fillSizes(sizeEls.pen, 'pen', pickSize('pen'));
    fillSizes(sizeEls.hl, 'hl', pickSize('hl'));
    fillSizes(sizeEls.text, 'text', pickSize('text'));
  }
  // בכלי הצורות: הגדלים של העט או של המדגש (מה שהיה אחרון)
  function shapeSizeKind() {
    const k = settings.lastInk === 'hl' ? 'hl' : 'pen', el = sizeEls.shape;
    if (el.dataset.kind !== k) { el.dataset.kind = k; fillSizes(el, k, (i) => pickSize(shapeSizeKind())(i)); }
    return k;
  }

  function setTool(t) {
    if (t !== 'lasso') clearSelection();
    if (t !== 'laser') laserClear(); // מעבר לכלי אחר: סימוני המצביע נעלמים
    const prev = inkTool();
    settings.tool = t;
    if (t === 'pen' || t === 'hl') settings.lastInk = t;
    saveSettings();
    if (inkTool() !== prev) buildColors();
    updateUI();
  }
  // לחיצה על גודל/צבע כשהכלי הוא מחק או לאסו: חוזרים לעט/מדגש האחרון
  function useInk() { if (viewOnly) setViewOnly(false); const k = inkTool(); if (settings.tool !== k && settings.tool !== 'shape') setTool(k); return k; } // בכלי הצורות: הגודל/הצבע של הצורה

  function fillSizes(el, kind, onPick) {
    el.textContent = '';
    (kind === 'hl' ? HL_DOTS : kind === 'text' ? TEXT_DOTS : PEN_DOTS).forEach((px, i) => {
      const b = document.createElement('button');
      b.className = 'size';
      b.setAttribute('aria-label', 'גודל ' + (i + 1));
      const d = document.createElement('span');
      d.className = 'dot';
      if (kind === 'text') { d.className = 'tdot'; d.textContent = 'א'; d.style.fontSize = px + 'px'; } // הקלדה: אות בגודל הגופן
      else d.style.width = d.style.height = px + 'px';
      if (kind === 'hl') d.style.borderRadius = '3px';
      b.appendChild(d);
      b.addEventListener('click', () => onPick(i));
      el.appendChild(b);
    });
  }
  function paintSizes(el, k, showActive) {
    const it = ink(k);
    [...el.children].forEach((b, i) => {
      b.classList.toggle('active', showActive && i === it.sizeIdx);
      if (k === 'text') b.firstChild.style.color = it.color;
      else b.firstChild.style.background = it.color;
      b.firstChild.style.opacity = k === 'hl' ? 0.65 : 1;
    });
  }


  function setInkColor(c) {
    const k = useInk();
    ink(k).color = c;
    saveSettings(); updateUI(); tryRender();
  }
  function addCustom(c) {
    const list = colorList();
    if (!list.includes(c)) { list.push(c); if (list.length > 20) list.shift(); }
  }

  // לכל כלי (עט / מדגש) רשימת צבעים משלו. לחיצה ארוכה על צבע: הזזה ימינה/שמאלה או מחיקה
  const colorEdit = $('#colorEdit');
  let colorEditFor = null;
  function openColorEdit(c) {
    closePops();
    colorEditFor = c;
    colorEdit.hidden = false;
    const b = [...colorsEl.children].find((x) => x.dataset.color === c);
    if (b) placePop(colorEdit, b);
  }
  colorEdit.querySelectorAll('[data-cedit]').forEach((btn) => btn.addEventListener('click', () => {
    const list = colorList(), c = colorEditFor, i = list.indexOf(c);
    if (i < 0) { colorEdit.hidden = true; return; }
    if (list.length <= 1) return;
    list.splice(i, 1);
    // כל מי שהשתמש בצבע שנמחק עובר לצבע הראשון: כל סוגי העט + ההקלדה (רשימת העט), או המדגש
    const users = list === settings.hlColors ? [settings.hl] : Object.values(settings.pens).concat([settings.text]);
    for (const it of users) if (it.color === c) it.color = list[0];
    colorEdit.hidden = true;
    saveSettings(); buildColors(); updateUI(); tryRender();
  }));

  // גרירת צבע: לחיצה ארוכה "מרימה" אותו, ואז גוררים ימינה/שמאלה. שחרור בלי גרירה = תפריט מחיקה
  let colorDrag = null;
  function colorDragMove(e) {
    const D = colorDrag, list = colorList();
    const btns = [...colorsEl.querySelectorAll('.swatch:not(.add)')];
    let j = -1;
    btns.forEach((b, k) => { const r = b.getBoundingClientRect(); if (e.clientX >= r.left && e.clientX <= r.right) j = k; });
    let i = list.indexOf(D.c);
    if (j < 0 || i < 0 || j === i) return;
    D.moved = true;
    // מזיזים את השכנים (לא את הכפתור הנגרר, כדי שלא יאבד את המגע)
    while (i < j) { const n = btns[i + 1]; colorsEl.insertBefore(n, D.btn); list[i] = list[i + 1]; btns[i] = n; i++; }
    while (i > j) { const n = btns[i - 1]; colorsEl.insertBefore(n, D.btn.nextSibling); list[i] = list[i - 1]; btns[i] = n; i--; }
    list[i] = D.c; btns[i] = D.btn;
  }
  function colorDragEnd() {
    const D = colorDrag;
    colorDrag = null;
    D.btn.classList.remove('lifted');
    if (D.moved) { saveSettings(); buildColors(); updateUI(); }
    else openColorEdit(D.c);
  }

  function buildColors() {
    colorsEl.textContent = '';
    colorList().forEach((c) => {
      const b = document.createElement('button');
      b.className = 'swatch';
      b.dataset.color = c;
      b.setAttribute('aria-label', 'צבע');
      b.title = 'לחיצה ארוכה: גרירה, או שחרור למחיקה';
      const s = document.createElement('span');
      s.style.background = c;
      b.appendChild(s);
      let timer = 0, fired = false, sx = 0, sy = 0;
      const lift = (pid) => {
        if (fired) return;
        fired = true; clearTimeout(timer);
        closePops();
        try { b.setPointerCapture(pid); } catch (err) { /* ignore */ }
        b.classList.add('lifted');
        colorDrag = { c, btn: b, moved: false };
      };
      b.addEventListener('pointerdown', (e) => {
        fired = false; sx = e.clientX; sy = e.clientY;
        clearTimeout(timer);
        timer = setTimeout(() => lift(e.pointerId), 450);
      });
      b.addEventListener('pointermove', (e) => {
        if (colorDrag && colorDrag.btn === b) colorDragMove(e);
        else if (Math.hypot(e.clientX - sx, e.clientY - sy) > 10) clearTimeout(timer);
      });
      for (const ev of ['pointerup', 'pointercancel']) b.addEventListener(ev, () => {
        clearTimeout(timer);
        if (colorDrag && colorDrag.btn === b) colorDragEnd();
      });
      b.addEventListener('contextmenu', (e) => e.preventDefault());
      b.addEventListener('click', () => { if (fired) { fired = false; return; } setInkColor(c); });
      colorsEl.appendChild(b);
    });
    const add = document.createElement('button');
    add.className = 'swatch add';
    add.title = 'הוספת צבע';
    add.setAttribute('aria-label', 'הוספת צבע');
    const s = document.createElement('span');
    s.textContent = '+';
    add.appendChild(s);
    add.addEventListener('click', (e) => {
      e.stopPropagation();
      if (!palette.hidden) { closePalette(); return; }
      closePops();
      openPalette(add);
    });
    colorsEl.appendChild(add);
  }

  // לוח צבעים: הקשה על צבע מוסיפה אותו לסרגל ובוחרת בו
  PALETTE.forEach((c) => {
    const b = document.createElement('button');
    b.style.background = c;
    b.dataset.color = c;
    b.setAttribute('aria-label', 'צבע');
    b.addEventListener('click', () => {
      addCustom(c);
      buildColors(); setInkColor(c); closePalette();
    });
    palette.appendChild(b);
  });

  // צבע חופשי: גוון + בהירות, תצוגה מקדימה וכפתור הוספה
  const custom = document.createElement('div');
  custom.className = 'custom';
  custom.innerHTML =
    '<div class="custom-title">צבע אחר</div>' +
    '<input type="range" class="hue" min="0" max="359" value="210" aria-label="גוון">' +
    '<input type="range" class="light" min="5" max="90" value="45" aria-label="בהירות">' +
    '<div class="custom-row"><span class="preview"></span><button class="custom-add">הוספה</button></div>';
  palette.appendChild(custom);
  const hueIn = custom.querySelector('.hue'), lightIn = custom.querySelector('.light');
  const preview = custom.querySelector('.preview');
  function hslHex(h, s, l) {
    s /= 100; l /= 100;
    const f = (n) => {
      const k = (n + h / 30) % 12;
      const c = l - s * Math.min(l, 1 - l) * Math.max(-1, Math.min(k - 3, 9 - k, 1));
      return Math.round(c * 255).toString(16).padStart(2, '0');
    };
    return '#' + f(0) + f(8) + f(4);
  }
  function customColor() { return hslHex(+hueIn.value, 85, +lightIn.value); }
  function updateCustom() {
    const h = +hueIn.value;
    preview.style.background = customColor();
    lightIn.style.background = `linear-gradient(to left, ${hslHex(h, 85, 5)}, ${hslHex(h, 85, 47)}, ${hslHex(h, 85, 90)})`;
  }
  hueIn.addEventListener('input', updateCustom);
  lightIn.addEventListener('input', updateCustom);
  updateCustom();
  custom.querySelector('.custom-add').addEventListener('click', () => {
    const c = customColor();
    addCustom(c);
    buildColors(); setInkColor(c); closePalette();
  });

  function placePop(el, anchor) {
    const r = anchor.getBoundingClientRect(), w = el.offsetWidth;
    el.style.left = Math.max(8, Math.min(window.innerWidth - w - 8, r.left + r.width / 2 - w / 2)) + 'px';
  }
  function openPalette(anchor) {
    const have = new Set(colorList());
    [...palette.children].forEach((b) => b.classList.toggle('have', have.has(b.dataset.color)));
    palette.hidden = false;
    placePop(palette, anchor);
  }
  function closePalette() { palette.hidden = true; }
  function closeMenu() { menu.hidden = true; }
  function closePops() {
    closeMenu(); closePalette();
    for (const el of Object.values(pops)) el.hidden = true;
    colorEdit.hidden = true;
    ctxMenu.hidden = true;
    $('#pagesPanel').hidden = true;
  }

  function updateUI() {
    const k = inkTool(), it = ink(k);
    document.querySelectorAll('.tool').forEach((b) => b.classList.toggle('active', b.dataset.tool === settings.tool));
    pops.lasso.querySelectorAll('[data-lmode]').forEach((b) => b.classList.toggle('active', b.dataset.lmode === settings.lassoMode));
    pops.laser.querySelectorAll('[data-laser]').forEach((b) => b.classList.toggle('active', (b.dataset.laser === 'keep') === settings.laserKeep));
    [...colorsEl.children].forEach((b) => b.classList.toggle('active', b.dataset.color === it.color));
    $('#selGroup').hidden = !sel || !sel.items.length;
    // בזמן בחירה: גדלים וצבעים מוסתרים, כדי שכפתורי הבחירה ייכנסו בסרגל גם במסך צר
    colorsEl.hidden = !!sel && !!sel.items.length;
    $('#imgCrop').hidden = $('#imgRot').hidden = !(sel && sel.img);
    $('#imgCrop').classList.toggle('active', !!(sel && sel.crop));
    // תפריט העט
    pops.pen.querySelectorAll('[data-ptype]').forEach((b) => b.classList.toggle('active', b.dataset.ptype === settings.penType));
    paintSizes(sizeEls.pen, 'pen', true);
    paintSizes(sizeEls.hl, 'hl', true);
    paintSizes(sizeEls.text, 'text', true);
    paintSizes(sizeEls.shape, shapeSizeKind(), true);
    // תפריט המדגש
    pops.hl.querySelectorAll('[data-hmode]').forEach((b) => b.classList.toggle('active', b.dataset.hmode === settings.hl.mode));
    $('#hlBand').style.stroke = settings.hl.color; // סמל המדגש בסרגל: פס בצבע המדגש הנוכחי
    // תפריט הצורות
    pops.shape.querySelectorAll('[data-shape]').forEach((b) => b.classList.toggle('active', b.dataset.shape === settings.shape.kind));
    triHead.classList.toggle('active', TRI_KINDS.some(([k]) => k === settings.shape.kind));
    tapeCols.querySelectorAll('button').forEach((b) => b.classList.toggle('active', b.dataset.c === settings.shape.tape));
    $('#shapeSnap').checked = settings.shape.snap;
    $('#holdShape').checked = settings.holdShape;
  }
  pops.shape.querySelectorAll('[data-shape]').forEach((b) => b.addEventListener('click', () => {
    settings.shape.kind = b.dataset.shape;
    saveSettings(); updateUI();
    pops.shape.hidden = true;
  }));
  // צבע סרט ההסתרה: הקשה על צבע בוחרת גם את הכלי
  for (const [c, name] of TAPE_COLORS) {
    const b = document.createElement('button');
    b.dataset.c = c; b.style.background = c;
    b.setAttribute('aria-label', 'סרט הסתרה ' + name);
    b.addEventListener('click', () => {
      settings.shape.tape = c; settings.shape.kind = 'tape';
      saveSettings(); updateUI();
      pops.shape.hidden = true;
    });
    tapeCols.appendChild(b);
  }
  // משולש בגודל מדויק (במשבצות): נוצר באמצע המסך, עם ידיות
  const TRI_KINDS = [['tri', 'שווה שוקיים'], ['etri', 'שווה צלעות'], ['rtri', 'ישר זווית'], ['r45', '45°'], ['r30', '30°-60°']];
  // חלון משלו עם תצוגה מקדימה חיה (מתעדכנת בכל שינוי סוג/מספר), כולל המידות והזוויות
  const TRI_LABELS = { tri: ['בסיס', 'גובה'], etri: ['צלע'], rtri: ['ניצב אופקי', 'ניצב אנכי'], r45: ['ניצב'], r30: ['ניצב קצר'] };
  const triDlg = $('#triDlg'), triA = $('#triA'), triB = $('#triB'), triC = $('#triC');
  let triKind = 'etri', triResolve = null;
  const triNum = (el) => { const v = parseFloat(String(el.value).replace(',', '.')); return v > 0 && v <= 60 ? v : 0; };
  const triDims = (kind, a, b) => kind === 'etri' ? [a, a * Math.sqrt(3) / 2] : kind === 'r45' ? [a, a] : kind === 'r30' ? [a * Math.sqrt(3), a] : [a, b];
  function triPts(kind, a, b) { // נקודות במשבצות (בלי הצמדה)
    const [bw, bh] = triDims(kind, a, b);
    const snap = settings.shape.snap; settings.shape.snap = false;
    const sh = buildShape(kind, 0, 0, bw, bh);
    settings.shape.snap = snap;
    return sh.p;
  }
  TRI_KINDS.forEach(([k, label]) => {
    const btn = document.createElement('button');
    btn.textContent = label; btn.dataset.k = k;
    btn.addEventListener('click', () => { triKind = k; triUpdate(); });
    $('#triKinds').appendChild(btn);
  });
  function triUpdate() {
    $('#triKinds').querySelectorAll('button').forEach((x) => x.classList.toggle('active', x.dataset.k === triKind));
    const L = TRI_LABELS[triKind];
    $('#triLa').textContent = L[0];
    $('#triBL').hidden = L.length < 2;
    if (L[1]) $('#triLb').textContent = L[1];
    const a = triNum(triA), b = L.length > 1 ? triNum(triB) : a;
    $('#triOk').disabled = !(a && b);
    // ציור
    const r = triC.getBoundingClientRect(), w = Math.round(r.width * dpr), h = Math.round(r.height * dpr);
    if (triC.width !== w || triC.height !== h) { triC.width = w; triC.height = h; }
    const c = triC.getContext('2d');
    c.setTransform(1, 0, 0, 1, 0, 0);
    c.fillStyle = '#fff'; c.fillRect(0, 0, w, h);
    if (!(a && b) || !w || !h) { $('#triInfo').textContent = 'כותבים מספר (במשבצות)'; return; }
    const p = triPts(triKind, a, b), [bw, bh] = triDims(triKind, a, b);
    const M = 34, sc = Math.min((r.width - M * 2) / bw, (r.height - M * 2) / bh); // פיקסלים למשבצת
    const ox = (r.width - bw * sc) / 2, oy = (r.height - bh * sc) / 2;
    c.setTransform(dpr, 0, 0, dpr, 0, 0);
    if (sc >= 6) { // משבצות
      c.strokeStyle = '#e3e6ea'; c.lineWidth = 1; c.beginPath();
      for (let gx = ox % sc; gx < r.width; gx += sc) { c.moveTo(gx, 0); c.lineTo(gx, r.height); }
      for (let gy = oy % sc; gy < r.height; gy += sc) { c.moveTo(0, gy); c.lineTo(r.width, gy); }
      c.stroke();
    }
    const P = [0, 1, 2].map((j) => [ox + p[j * 2] * sc, oy + p[j * 2 + 1] * sc]);
    const col = ink(inkTool() === 'hl' ? 'hl' : 'pen').color;
    c.strokeStyle = col; c.lineWidth = 2.2; c.lineJoin = 'round';
    c.beginPath(); c.moveTo(P[0][0], P[0][1]); c.lineTo(P[1][0], P[1][1]); c.lineTo(P[2][0], P[2][1]); c.closePath(); c.stroke();
    const cx = (P[0][0] + P[1][0] + P[2][0]) / 3, cy = (P[0][1] + P[1][1] + P[2][1]) / 3;
    const fmt = (v) => String(Math.round(v * 10) / 10);
    c.font = '13px system-ui, sans-serif'; c.textAlign = 'center'; c.textBaseline = 'middle'; c.direction = 'ltr';
    const tag = (t, x, y, color) => { // תווית עם רקע לבן
      const tw = c.measureText(t).width + 8;
      c.fillStyle = 'rgba(255,255,255,.9)'; c.fillRect(x - tw / 2, y - 9, tw, 18);
      c.fillStyle = color; c.fillText(t, x, y);
    };
    const angs = [];
    for (let j = 0; j < 3; j++) { // צלעות: אורך באמצע, מחוץ למשולש
      const A = P[j], B = P[(j + 1) % 3], mx = (A[0] + B[0]) / 2, my = (A[1] + B[1]) / 2;
      const len = Math.hypot(p[((j + 1) % 3) * 2] - p[j * 2], p[((j + 1) % 3) * 2 + 1] - p[j * 2 + 1]);
      const dx = mx - cx, dy = my - cy, dl = Math.hypot(dx, dy) || 1;
      tag(fmt(len), mx + dx / dl * 16, my + dy / dl * 16, '#333');
    }
    for (let j = 0; j < 3; j++) { // זוויות: ליד כל קודקוד, בפנים
      const J = P[j], A = P[(j + 1) % 3], B = P[(j + 2) % 3];
      let d = Math.abs(Math.atan2(A[1] - J[1], A[0] - J[0]) - Math.atan2(B[1] - J[1], B[0] - J[0]));
      d = Math.round(Math.min(d, Math.PI * 2 - d) * 180 / Math.PI); angs.push(d);
      const dx = cx - J[0], dy = cy - J[1], dl = Math.hypot(dx, dy) || 1, k = Math.min(26, dl * 0.45);
      tag(d + '°', J[0] + dx / dl * k, J[1] + dy / dl * k, '#2f6fde');
    }
    $('#triInfo').textContent = fmt(bw) + ' × ' + fmt(bh) + ' משבצות · זוויות ' + angs.join('° ') + '°';
  }
  triA.addEventListener('input', triUpdate);
  triB.addEventListener('input', triUpdate);
  const closeTri = (v) => { triDlg.hidden = true; triA.blur(); triB.blur(); const r = triResolve; triResolve = null; if (r) r(v); };
  $('#triOk').addEventListener('click', () => { const a = triNum(triA), b = TRI_LABELS[triKind].length > 1 ? triNum(triB) : a; if (a && b) closeTri({ kind: triKind, a, b }); });
  $('#triCancel').addEventListener('click', () => closeTri(null));
  triDlg.addEventListener('pointerdown', (e) => { if (e.target === triDlg) closeTri(null); });
  for (const el of [triA, triB]) el.addEventListener('keydown', (e) => { if (e.key === 'Enter') { e.preventDefault(); $('#triOk').click(); } else if (e.key === 'Escape') closeTri(null); });
  function askTri(k0) {
    triKind = k0;
    if (!triNum(triA)) triA.value = '4';
    if (!triNum(triB)) triB.value = '3';
    triDlg.hidden = false;
    requestAnimationFrame(triUpdate);
    return new Promise((res) => { triResolve = res; });
  }
  const triBox = $('#triBox'), triHead = $('#triHead');
  const triOpen = (on) => { triBox.hidden = !on; triHead.classList.toggle('open', on); };
  triHead.addEventListener('click', () => triOpen(triBox.hidden));
  $('#triExact').addEventListener('click', async () => {
    pops.shape.hidden = true;
    if (!curPage || viewOnly) return;
    const k0 = TRI_KINDS.some(([k]) => k === settings.shape.kind) ? settings.shape.kind : 'etri';
    const r = await askTri(k0);
    if (!r) return;
    const kind = r.kind, G = gsOf(curPg()), a = r.a * G, b = r.b * G;
    const [bw, bh] = triDims(kind, a, b);
    const cx = Math.max(bw / 2, Math.min(PAGE_W - bw / 2, (W / 2 - view.ox) / view.s));
    const cy = Math.max(bh / 2, Math.min(PAGE_H - bh / 2, (H / 2 - view.oy) / view.s));
    settings.shape.kind = kind; saveSettings();
    if (settings.tool !== 'shape') setTool('shape');
    const snap = settings.shape.snap; settings.shape.snap = false; // המידות כמו שנכתבו, בלי הצמדה
    const sh = buildShape(kind, cx - bw / 2, cy - bh / 2, cx + bw / 2, cy + bh / 2);
    settings.shape.snap = snap;
    const hl = inkTool() === 'hl', k = ink(hl ? 'hl' : 'pen');
    const st = shapeStroke(sh, { type: hl ? 'hl' : settings.penType, color: k.color, size: hl ? HL_SIZES[k.sizeIdx] : penSize(settings.penType, k.sizeIdx), t: Date.now() });
    clearSelection();
    commit({ add: [st], remove: [] });
    shapeEdit = { st };
    render(); updateUI();
    toast(shapeLabel(sh));
  });
  $('#tapeHide').addEventListener('click', () => tapesAll(false));
  $('#tapeShow').addEventListener('click', () => tapesAll(true));
  $('#shapeSnap').addEventListener('change', (e) => { settings.shape.snap = e.target.checked; saveSettings(); });
  $('#holdShape').addEventListener('change', (e) => { settings.holdShape = e.target.checked; saveSettings(); });

  // תפריט העט: סוג, 6 גדלים, וריבוע "נסה כאן"
  pops.pen.querySelectorAll('[data-ptype]').forEach((b) => b.addEventListener('click', () => {
    settings.penType = b.dataset.ptype; // כל סוג זוכר גודל וצבע משלו
    if (settings.tool !== 'pen') setTool('pen');
    saveSettings(); updateUI(); tryRender();
  }));

  const tryC = $('#tryC'), tryHint = $('#tryHint');
  let tryStrokes = [], tryLive = null;
  function tryRender() {
    if (pops.pen.hidden) return;
    const r = tryC.getBoundingClientRect();
    const w = Math.round(r.width * dpr), h = Math.round(r.height * dpr);
    if (tryC.width !== w || tryC.height !== h) { tryC.width = w; tryC.height = h; }
    const c = tryC.getContext('2d'), s = Math.max(0.6, Math.min(2.5, view.s));
    c.setTransform(1, 0, 0, 1, 0, 0);
    c.globalAlpha = 1;
    c.fillStyle = '#fff';
    c.fillRect(0, 0, w, h);
    c.setTransform(dpr * s, 0, 0, dpr * s, 0, 0);
    const pen = settings.pens[settings.penType];
    const list = tryLive ? tryStrokes.concat([tryLive.pts]) : tryStrokes;
    for (const pts of list) {
      const st = makeStroke({ type: settings.penType, color: pen.color, size: penSize(settings.penType, pen.sizeIdx), pts });
      c.save(); drawInk(c, st); c.restore();
    }
    tryHint.hidden = list.length > 0;
  }
  function tryPoint(e) {
    const r = tryC.getBoundingClientRect(), s = Math.max(0.6, Math.min(2.5, view.s));
    const p = e.pointerType === 'mouse' ? 0.5 : (e.pressure > 0 ? Math.min(1, e.pressure) : 0.5);
    const P = tryLive.pts, x = (e.clientX - r.left) / s, y = (e.clientY - r.top) / s;
    if (P.length && Math.hypot(x - P[P.length - 3], y - P[P.length - 2]) < MIN_DIST) return;
    P.push(x, y, p);
  }
  tryC.addEventListener('pointerdown', (e) => {
    if (e.pointerType === 'touch') return; // אצבע לא כותבת
    if (e.pointerType === 'pen') lastPenAt = performance.now();
    try { tryC.setPointerCapture(e.pointerId); } catch (err) { /* ignore */ }
    tryLive = { id: e.pointerId, pts: [] };
    tryPoint(e); tryRender();
  });
  tryC.addEventListener('pointermove', (e) => {
    if (!tryLive || e.pointerId !== tryLive.id) return;
    if (e.pointerType === 'pen') lastPenAt = performance.now();
    const evs = e.getCoalescedEvents ? e.getCoalescedEvents() : [];
    for (const ce of (evs.length ? evs : [e])) tryPoint(ce);
    tryRender();
  });
  for (const ev of ['pointerup', 'pointercancel']) {
    tryC.addEventListener(ev, (e) => {
      if (!tryLive || e.pointerId !== tryLive.id) return;
      if (tryLive.pts.length) tryStrokes.push(tryLive.pts);
      if (tryStrokes.length > 30) tryStrokes.shift();
      tryLive = null;
      tryRender();
    });
  }
  $('#tryClear').addEventListener('click', () => { tryStrokes = []; tryRender(); });

  // תפריט המדגש: חופשי / חכם, 6 גדלים
  pops.hl.querySelectorAll('[data-hmode]').forEach((b) => b.addEventListener('click', () => {
    settings.hl.mode = b.dataset.hmode; saveSettings(); updateUI();
  }));

  // תפריט המצביע: נעלם לבד / נשאר עד החלפת כלי, וניקוי
  pops.laser.querySelectorAll('[data-laser]').forEach((b) => b.addEventListener('click', () => {
    settings.laserKeep = b.dataset.laser === 'keep'; saveSettings(); updateUI();
    if (!settings.laserKeep && laserPts.length) { laserEnd = performance.now(); laserRedraw(); } // מה שכבר מסומן נעלם לבד
  }));
  $('#laserClear').addEventListener('click', () => { laserClear(); pops.laser.hidden = true; });

  // תפריט הלאסו: חיתוך בגבול / קו שלם
  pops.lasso.querySelectorAll('[data-lmode]').forEach((b) => b.addEventListener('click', () => {
    settings.lassoMode = b.dataset.lmode; saveSettings(); updateUI();
  }));

  // תפריט המחק
  const esizes = $('#esizes'), edyn = $('#edyn');
  ERASER_SIZES.forEach((_, i) => {
    const b = document.createElement('button');
    b.setAttribute('aria-label', 'גודל מחק ' + (i + 1));
    const d = document.createElement('span');
    d.className = 'dot';
    d.style.width = d.style.height = ERASER_DOTS[i] + 'px';
    b.appendChild(d);
    b.addEventListener('click', () => { settings.eraserSize = i; saveSettings(); updateEraserMenu(); });
    esizes.appendChild(b);
  });
  pops.eraser.querySelectorAll('[data-emode]').forEach((b) => b.addEventListener('click', () => {
    settings.eraserMode = b.dataset.emode; saveSettings(); updateEraserMenu();
  }));
  edyn.addEventListener('change', () => { settings.eraserDynamic = edyn.checked; saveSettings(); });
  function updateEraserMenu() {
    pops.eraser.querySelectorAll('[data-emode]').forEach((b) => b.classList.toggle('active', b.dataset.emode === settings.eraserMode));
    [...esizes.children].forEach((b, i) => b.classList.toggle('active', i === settings.eraserSize));
    edyn.checked = settings.eraserDynamic;
  }

  // כפתורי הכלים: הקשה על כלי שכבר נבחר פותחת את התפריט שלו
  document.querySelectorAll('.tool').forEach((b) => b.addEventListener('click', (e) => {
    const t = b.dataset.tool, el = pops[t];
    if (viewOnly) { setViewOnly(false); closePops(); setTool(t); return; } // יציאה מצפייה בלבד
    if (el && t === settings.tool) {
      e.stopPropagation();
      if (el.hidden) {
        closePops();
        if (t === 'eraser') updateEraserMenu();
        if (t === 'shape') triOpen(TRI_KINDS.some(([k]) => k === settings.shape.kind));
        updateUI();
        el.hidden = false;
        placePop(el, b);
        if (t === 'pen') tryRender();
      } else el.hidden = true;
      return;
    }
    closePops();
    setTool(t);
  }));
  $('#undo').addEventListener('click', undo);
  $('#redo').addEventListener('click', redo);
  $('#selCopy').addEventListener('click', copySelection);
  $('#selDel').addEventListener('click', deleteSelection);
  $('#imgCrop').addEventListener('click', toggleCrop);
  $('#imgRot').addEventListener('click', rotateSelImg);

  // ===================== חלון שאלה (שם, אישור, רשימת פעולות) =====================
  const dlg = $('#dlg'), dlgTitle = dlg.querySelector('.dlg-title'), dlgInput = dlg.querySelector('.dlg-input');
  const dlgSeg = dlg.querySelector('.dlg-seg'), dlgList = dlg.querySelector('.dlg-list'), dlgBtns = dlg.querySelector('.dlg-btns');
  let dlgResolve = null, dlgOk = null;
  function closeDialog(v) {
    dlg.hidden = true;
    dlgInput.blur();
    const r = dlgResolve;
    dlgResolve = null; dlgOk = null;
    if (r) r(v);
  }
  // o: { title, input (טקסט התחלתי), placeholder, seg: [[ערך, תווית]], segVal, list: [{label, value, danger}], ok, danger, noCancel }
  // מחזיר: null בביטול; ערך מהרשימה; {text, seg} כשיש שדה; אחרת true
  function dialog(o) {
    if (dlgResolve) closeDialog(null);
    const mk = (label, cls) => { const b = document.createElement('button'); b.textContent = label; if (cls) b.className = cls; return b; };
    dlgTitle.textContent = o.title || '';
    dlgInput.hidden = o.input === undefined;
    dlgInput.value = o.input || '';
    dlgInput.placeholder = o.placeholder || '';
    dlgSeg.hidden = !o.seg; dlgSeg.textContent = '';
    let segVal = o.segVal;
    if (o.seg) o.seg.forEach(([v, label]) => {
      const b = mk(label, v === segVal ? 'active' : '');
      b.addEventListener('click', () => { segVal = v; [...dlgSeg.children].forEach((x) => x.classList.toggle('active', x === b)); });
      dlgSeg.appendChild(b);
    });
    let coverVal = o.coverVal, paperVal = o.paperVal;
    const covers = dlg.querySelector('.dlg-covers'), paper = dlg.querySelector('.dlg-paper');
    covers.hidden = !o.covers; covers.textContent = '';
    dlg.querySelector('[data-for=covers]').hidden = !o.covers;
    if (o.covers) o.covers.forEach((c) => {
      const b = mk('', c === coverVal ? 'active' : '');
      b.style.background = c;
      b.setAttribute('aria-label', 'צבע כריכה');
      b.addEventListener('click', () => { coverVal = c; [...covers.children].forEach((x) => x.classList.toggle('active', x === b)); });
      covers.appendChild(b);
    });
    paper.hidden = !o.paper; paper.textContent = '';
    dlg.querySelector('[data-for=paper]').hidden = !o.paper;
    if (o.paper) buildPaperTiles(paper, () => paperVal, (t) => { paperVal = t; });
    dlgList.hidden = !o.list && !o.fill; dlgList.textContent = '';
    if (o.fill) o.fill(dlgList);
    if (o.list) o.list.forEach((it) => {
      const b = mk(it.label, it.danger ? 'danger' : '');
      b.addEventListener('click', () => closeDialog(it.value));
      dlgList.appendChild(b);
    });
    dlgBtns.textContent = '';
    if (!o.list && !o.fill) {
      const ok = mk(o.ok || 'אישור', 'ok' + (o.danger ? ' danger' : ''));
      dlgOk = () => closeDialog(o.input !== undefined || o.seg || o.covers || o.paper ? { text: dlgInput.value, seg: segVal, cover: coverVal, paper: paperVal } : true);
      ok.addEventListener('click', dlgOk);
      dlgBtns.appendChild(ok);
    }
    if (!o.noCancel) {
      const c = mk(o.cancel || (o.list ? 'סגירה' : 'ביטול'));
      c.addEventListener('click', () => closeDialog(null));
      dlgBtns.appendChild(c);
    }
    dlg.hidden = false;
    if (o.input !== undefined) setTimeout(() => { dlgInput.focus(); dlgInput.select(); }, 60);
    return new Promise((res) => { dlgResolve = res; });
  }
  dlg.addEventListener('pointerdown', (e) => { if (e.target === dlg) closeDialog(null); });
  dlgInput.addEventListener('keydown', (e) => { if (e.key === 'Enter' && dlgOk) { e.preventDefault(); dlgOk(); } });
  const info = (title) => dialog({ title, ok: 'סגירה', noCancel: true });
  // בחירת מחברת, לפי תיקיות: קודם התיקייה הראשית של המחברת from (והתת-תיקיות שלה), ואז השאר. כל תיקייה נפתחת / נסגרת
  // בהקשה; בהתחלה פתוח רק המסלול אל from. skip = מחברות שלא מוצגות. מחזיר מחברת או null
  async function pickNotebook(title, from, skip) {
    const cand = aliveNbs().filter((n) => !skip.has(n)).sort(byUpdated);
    if (!cand.length) { toast('אין עוד מחברות'); return null; }
    const folders = aliveFolders(), ids = new Set(folders.map((f) => f.id)), home = (n) => (ids.has(n.parent) ? n.parent : '');
    const path = folderPath(home(from)), open = new Set(path.length ? path.map((f) => f.id) : ['']);
    const count = (id) => { const s = new Set([id, ...descFolders(id)]); return cand.filter((n) => s.has(home(n))).length; };
    const roots = sortItems(folders.filter((f) => !ids.has(f.parent)), true);
    if (path.length) roots.sort((a, b) => (b === path[0]) - (a === path[0]));
    const fill = (el) => {
      const top = el.scrollTop;
      el.textContent = '';
      const head = (id, name, color, n, depth) => {
        const b = document.createElement('button'), dot = document.createElement('span'), nm = document.createElement('span'), c = document.createElement('span'), ar = document.createElement('span');
        b.className = 'pk pk-f' + (open.has(id) ? '' : ' shut'); b.style.paddingInlineStart = (12 + depth * 20) + 'px';
        b.setAttribute('aria-expanded', String(open.has(id)));
        dot.className = 'dot'; if (color) dot.style.background = color;
        nm.className = 'nm'; nm.textContent = name; c.className = 'n'; c.textContent = n; ar.className = 'ar';
        ar.innerHTML = '<svg viewBox="0 0 24 24"><path d="M6 9l6 6 6-6"/></svg>';
        b.append(dot, nm, c, ar);
        b.addEventListener('click', () => { if (!open.delete(id)) open.add(id); fill(el); });
        el.appendChild(b);
      };
      const books = (id, depth) => {
        for (const n of cand) {
          if (home(n) !== id) continue;
          const b = document.createElement('button'), nm = document.createElement('span');
          b.className = 'pk pk-n'; b.style.marginInlineStart = (18 + depth * 20) + 'px'; b.style.setProperty('--nc', coverOf(n));
          nm.className = 'nm'; nm.textContent = n.name;
          b.appendChild(nm);
          b.addEventListener('click', () => closeDialog(n.id));
          el.appendChild(b);
        }
      };
      const walk = (f, depth) => {
        const n = count(f.id);
        if (!n) return;
        head(f.id, f.name, fcolorOf(f), n, depth);
        if (!open.has(f.id)) return;
        books(f.id, depth);
        for (const k of sortItems(folders.filter((x) => x.parent === f.id), true)) walk(k, depth + 1);
      };
      const loose = () => { const n = cand.filter((x) => !home(x)).length; if (n) { head('', 'בלי תיקייה', '', n, 0); if (open.has('')) books('', 0); } };
      if (!path.length) loose();
      for (const f of roots) walk(f, 0);
      if (path.length) loose();
      el.scrollTop = top;
    };
    const id = await dialog({ title, fill });
    return (typeof id === 'string' && lib.notebooks.get(id)) || null;
  }

  // ----- תפריט קטן ליד הכפתור (כמו ב-GoodNotes) -----
  const ICONS = {
    rename: 'M4 20l1.2-4.2L16 5l3 3L8.2 18.8z M14 7l3 3',
    move: 'M3 7a2 2 0 0 1 2-2h4l2 2h8a2 2 0 0 1 2 2v8a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2z M10 13h6 M13 10l3 3-3 3',
    del: 'M4 7h16 M9 7V5h6v2 M6 7l1 13h10l1-13 M10 11v6 M14 11v6',
    backup: 'M12 4v11 M7 10l5 5 5-5 M5 20h14',
    restore: 'M12 15V4 M7 9l5-5 5 5 M5 20h14',
    book: 'M5 4h11a2 2 0 0 1 2 2v14H7a2 2 0 0 1-2-2z M5 18a2 2 0 0 1 2-2h11 M9 8h5',
    folder: 'M3 7a2 2 0 0 1 2-2h4l2 2h8a2 2 0 0 1 2 2v8a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2z M12 10v6 M9 13h6',
    cover: 'M12 3a9 9 0 1 0 0 18c1 0 1.5-.8 1.5-1.6 0-1.1-.9-1.4-.9-2.4 0-.9.7-1.5 1.6-1.5H17a4 4 0 0 0 4-4c0-4.7-4-8.5-9-8.5z M7.5 11.5h.01 M10 7.5h.01 M14.5 7.5h.01',
    add: 'M12 5v14 M5 12h14',
    up: 'M12 19V5 M6 11l6-6 6 6',
    star: 'M12 4l2.4 5 5.4.7-4 3.8 1 5.4-4.8-2.6-4.8 2.6 1-5.4-4-3.8 5.4-.7z',
    copy: 'M9 9h10v10H9z M15 9V5H5v10h4',
    clip: 'M9 4h6v3H9z M9 5.5H5.5V20h13V5.5H15 M9 12h6 M9 16h4',
    sort: 'M7 5v14 M4 16l3 3 3-3 M17 19V5 M14 8l3-3 3 3',
    down: 'M12 5v14 M6 13l6 6 6-6',
    pdf: 'M6 3h8l4 4v14H6z M14 3v4h4 M9 13h6 M9 17h4',
    play: 'M8 5.5v13l10.5-6.5z',
    check: 'M4 4h16v16H4z M8 12l3 3 5-6',
    split: 'M3.5 5h17v14h-17z M12 5v14',
    link: 'M10 8H7a4 4 0 0 0 0 8h3 M14 8h3a4 4 0 0 1 0 8h-3 M8.5 12h7',
    unlink: 'M10 8H7a4 4 0 0 0 0 8h3 M14 8h3a4 4 0 0 1 0 8h-3 M5 4l14 16',
  };
  const popMenuEl = $('#popMenu');
  let popResolve = null;
  function closePopMenu(v) {
    popMenuEl.hidden = true;
    const r = popResolve;
    popResolve = null;
    if (r) r(v);
  }
  // items: [{label, icon, value, danger} | '-'] ; מחזיר את הערך שנבחר או null
  function popMenu(anchor, items, title) {
    if (popResolve) closePopMenu(null);
    popMenuEl.textContent = '';
    if (title) { const t = document.createElement('div'); t.className = 'pm-title'; t.textContent = title; popMenuEl.appendChild(t); }
    for (const it of items) {
      if (it === '-') { const s = document.createElement('div'); s.className = 'pm-sep'; popMenuEl.appendChild(s); continue; }
      const b = document.createElement('button');
      if (it.danger) b.className = 'danger';
      b.innerHTML = '<svg viewBox="0 0 24 24"><path d="' + (ICONS[it.icon] || '') + '"/></svg>';
      const sp = document.createElement('span');
      sp.textContent = it.label;
      b.appendChild(sp);
      b.addEventListener('click', () => closePopMenu(it.value));
      if (!it.side) { popMenuEl.appendChild(b); continue; }
      const row = document.createElement('div'), sb = document.createElement('button'); // כפתור שני באותה שורה
      row.className = 'pm-row'; sb.className = 'pm-side';
      sb.title = it.side.label; sb.setAttribute('aria-label', it.side.label + ': ' + it.label);
      sb.innerHTML = '<svg viewBox="0 0 24 24"><path d="' + ICONS[it.side.icon] + '"/></svg>';
      sb.addEventListener('click', () => closePopMenu(it.side.value));
      row.append(b, sb);
      popMenuEl.appendChild(row);
    }
    popMenuEl.hidden = false;
    const r = anchor.getBoundingClientRect(), w = popMenuEl.offsetWidth, h = popMenuEl.offsetHeight;
    let left = r.left + r.width / 2 - w / 2, top = r.bottom + 6;
    if (top + h > window.innerHeight - 8) top = Math.max(8, r.top - h - 6);
    left = Math.max(8, Math.min(window.innerWidth - w - 8, left));
    popMenuEl.style.left = left + 'px';
    popMenuEl.style.top = top + 'px';
    return new Promise((res) => { popResolve = res; });
  }
  document.addEventListener('pointerdown', (e) => {
    if (!popMenuEl.hidden && !popMenuEl.contains(e.target)) {
      closePopMenu(null);
      if (e.target.closest && e.target.closest('#work')) e.stopPropagation(); // הקשה על הדף רק סוגרת את התפריט (לא מציירת נקודה)
    }
  }, true);

  // ----- בחירת סוג דף עם תצוגה מקדימה -----
  const PAPER_NAMES = { blank: 'ריק', lines: 'שורות', grid: 'משבצות', eng: 'הנדסאי', cornell: 'קורנל' };
  function paperPreview(type) {
    return withH(PAGE_H0, () => paperPreview0(type));
  }
  function paperPreview0(type) {
    const c = document.createElement('canvas'), w = 88, k = w / PAGE_W;
    c.width = w; c.height = Math.round(PAGE_H * k);
    const g = c.getContext('2d');
    g.setTransform(k, 0, 0, k, 0, 0);
    drawPaper(g, type, false, 1 / k, 0, 0, PAGE_W, PAGE_H);
    return c;
  }
  function buildPaperTiles(el, get, pick) {
    el.textContent = '';
    for (const t of PAPER_TYPES) {
      const b = document.createElement('button');
      b.dataset.paper = t;
      b.append(paperPreview(t), PAPER_NAMES[t]);
      b.classList.toggle('active', get() === t);
      b.addEventListener('click', () => {
        pick(t);
        [...el.children].forEach((x) => x.classList.toggle('active', x === b));
      });
      el.appendChild(b);
    }
  }

  // ===================== מחברות ועמודים =====================
  const pagesPanel = $('#pagesPanel'), ppList = $('#ppList'), library = $('#library');
  const KEBAB = '<svg viewBox="0 0 24 24"><circle cx="12" cy="5" r="1.8"/><circle cx="12" cy="12" r="1.8"/><circle cx="12" cy="19" r="1.8"/></svg>';
  let loadToken = 0;

  function uid() { return Date.now().toString(36) + Math.random().toString(36).slice(2, 8); }
  function saveRec(store, r) { persist(() => DB.putRec(store, r)); }
  function curPg() { return curNb ? curNb.pages.find((p) => p.id === curPage) : null; }
  const byName = (a, b) => a.name.localeCompare(b.name, 'he');
  const byUpdated = (a, b) => (b.updated || 0) - (a.updated || 0);

  async function openPage(nbId, pageId) {
    const nb = lib.notebooks.get(nbId);
    if (!nb) return;
    if (split && split.nb === nb && !swapSides()) closeSplit(); // פתוחה בצד השני: עוברים אליו (אותה מחברת לא נפתחת פעמיים)
    const pg = nb.pages.find((p) => p.id === pageId) || nb.pages.find((p) => p.id === nb.last) || nb.pages[0];
    flushLive();
    clearSelection();
    laserClear(); // סימוני המצביע שייכים לעמוד הקודם
    saveCurThumb();
    if (saveFail && saveFail.pages.has(curPage) && !saveFail.pages.get(curPage) && !loading) saveFail.pages.set(curPage, strokes.concat(images)); // הכתב שלא נשמר לא הולך לאיבוד במעבר עמוד
    recOnOpen(nbId);
    const tok = ++loadToken;
    loading = true;
    clearOthers();
    curNb = nb; curPage = pg.id; curType = pg.type; PAGE_H = pageH(pg); PAGE_W = pageW(pg);
    settings.nb = nb.id; settings.page = pg.id;
    if (settings.recentNbs[0] !== nb.id) settings.recentNbs = [nb.id].concat(settings.recentNbs.filter((x) => x !== nb.id)).slice(0, 8);
    saveSettings();
    if (nb.last !== pg.id) { nb.last = pg.id; saveRec('notebooks', nb); }
    const h = historyFor(pg.id);
    undoStack = h.u; redoStack = h.r;
    updateUndoUI();
    strokes = []; images = []; pageDirty = false;
    view.s = clampScale(view.s); view.oy = MARGIN; clampView();
    // דף ריק מוצג רק אם הטעינה איטית (קודם: תמיד, והיה הבזק של דף ריק בכל מעבר עמוד)
    const blankT = setTimeout(() => { if (tok === loadToken && loading) { invalidateCache(); render(); } }, 150);
    updatePageUI();
    if (!pagesPanel.hidden) renderPagesPanel();
    try {
      await saveChain;
      const [recs, ims] = await Promise.all([DB.load(pg.id), DB.loadImgs(pg.id)]);
      if (tok !== loadToken) return;
      images = ims.map(makeImg).sort((a, b) => a.id - b.id);
      if (images.length) lastId = Math.max(lastId, images[images.length - 1].id);
      strokes = recs.map(makeStroke).sort((a, b) => a.id - b.id);
      if (strokes.length) lastId = Math.max(lastId, strokes[strokes.length - 1].id);
      clearTimeout(blankT);
    } catch (err) {
      console.error(err);
      if (tok === loadToken) setStatus('⚠ אין גישה לאחסון');
      return; // נשאר "בטעינה": אי אפשר לכתוב על עמוד שלא נטען
    }
    loading = false;
    invalidateCache(); render();
  }

  // קווים ותמונות של עמוד (מהזיכרון אם הוא הפתוח, אחרת מהאחסון)
  async function pageData(pid) {
    if (pid === curPage && !loading) return { strokes: strokes.slice(), images: images.slice() };
    await saveChain;
    const [s, i] = await Promise.all([DB.load(pid), DB.loadImgs(pid)]);
    return { strokes: s.map(makeStroke).sort((a, b) => a.id - b.id), images: i.map(makeImg).sort((a, b) => a.id - b.id) };
  }

  function updatePageUI() {
    if (!curNb) return;
    const i = curNb.pages.findIndex((p) => p.id === curPage);
    $('#pageNum').textContent = (i + 1) + '/' + curNb.pages.length;
    $('#pagesBtn').title = curNb.name;
  }

  function newNotebook(name, parent, type) {
    const now = Date.now();
    const nb = { id: uid(), name, parent, created: now, updated: now, pages: [{ id: uid(), type }] };
    lib.notebooks.set(nb.id, nb);
    saveRec('notebooks', nb);
    return nb;
  }
  async function openLatest() {
    if (!aliveNbs().length) newNotebook('מחברת חדשה', '', curType || 'grid');
    const nb = aliveNbs().sort(byUpdated)[0];
    await openPage(nb.id, nb.last);
  }

  // ----- תמונות מוקטנות -----
  const TH_W = 240, thumbUrls = new Map();
  // תמונה מוקטנת: החלק העליון של הדף (בגובה רגיל, או בגובה השקופית בעמוד PDF)
  // דף אינסופי: כל הדף מוקטן לתוך מסגרת בגודל של דף רגיל
  function thumbCanvas(pg, list, imgs, tw = TH_W) {
    if (pageW(pg) > PAGE_W0) {
      const w = pg.id === curPage ? PAGE_W : pageW(pg), h = pg.id === curPage ? PAGE_H : pageH(pg);
      return withH(h, () => thumbCanvas0(pg, list, imgs, tw, Math.min(tw / w, tw * PAGE_H0 / PAGE_W0 / h)), w);
    }
    return withH(baseH(pg), () => thumbCanvas0(pg, list, imgs, tw));
  }
  function thumbCanvas0(pg, list, imgs, tw, kInf) {
    const k = kInf || tw / PAGE_W, c = document.createElement('canvas');
    c.width = tw; c.height = Math.round(kInf ? tw * PAGE_H0 / PAGE_W0 : PAGE_H * k);
    const g = c.getContext('2d');
    if (kInf) { g.fillStyle = '#e9e7e2'; g.fillRect(0, 0, c.width, c.height); }
    g.setTransform(k, 0, 0, k, kInf ? (tw - PAGE_W * k) / 2 : 0, 0);
    const wasDark = inkDark;
    inkDark = false; // תמונה מוקטנת תמיד בהירה
    try {
      drawPaper(g, pg.type, false, 0.8 / k, 0, 0, PAGE_W, PAGE_H, gsOf(pg));
      drawBg(g, pg);
      g.save();
      g.beginPath(); g.rect(0, 0, PAGE_W, PAGE_H); g.clip();
      for (const im of imgs) drawImg(g, im);
      for (const st of list) drawInk(g, st);
      g.restore();
    } finally { inkDark = wasDark; }
    return c;
  }
  function setThumbUrl(page, blob) {
    const old = thumbUrls.get(page);
    if (old) URL.revokeObjectURL(old);
    if (blob) thumbUrls.set(page, URL.createObjectURL(blob)); else thumbUrls.delete(page);
  }
  // מחכים שהרקע והתמונות מוכנים (עד 8 שניות), ואז מציירים
  async function assetsReady(pg, imgs, px) {
    const jobs = imgs.map(decodeImg);
    if (pg.bg) jobs.push(bgReady(pg, px));
    if (jobs.length) await Promise.race([Promise.all(jobs), new Promise((r) => setTimeout(r, 8000))]);
  }
  async function saveThumb(pg, list, imgs) {
    await assetsReady(pg, imgs, TH_W * 2);
    const c = thumbCanvas(pg, list, imgs);
    return new Promise((res) => c.toBlob((b) => {
      if (b) { setThumbUrl(pg.id, b); persist(() => DB.putThumb(pg.id, b)); }
      res(b);
    }, 'image/webp', 0.85));
  }
  // העמוד הנוכחי השתנה: מעדכנים את התמונה המוקטנת ואת תאריך העדכון של המחברת
  function saveCurThumb() {
    const pg = curPg();
    if (!pageDirty || !curNb || !pg || loading) return Promise.resolve();
    pageDirty = false;
    curNb.updated = Date.now();
    saveRec('notebooks', curNb);
    return saveThumb(Object.assign({}, pg), strokes.slice(), images.slice());
  }
  async function thumbUrl(pg) {
    if (pg.id === curPage) await saveCurThumb();
    const u = thumbUrls.get(pg.id);
    if (u) return u;
    const blob = await DB.getThumb(pg.id);
    if (blob) { setThumbUrl(pg.id, blob); return thumbUrls.get(pg.id); }
    const d = await pageData(pg.id);
    await saveThumb(pg, d.strokes, d.images);
    return thumbUrls.get(pg.id);
  }
  // טוען תמונות אחת-אחת (כדי לא להעמיס), ועוצר אם התצוגה התחלפה
  async function fillThumbs(jobs, alive) {
    for (const [pg, img] of jobs) {
      if (!alive()) return;
      try { const u = await thumbUrl(pg); if (u && alive()) img.src = u; } catch (err) { console.error(err); }
    }
  }

  // ----- מחברות מחוברות: nb.link = מזהה משותף. רק קישור: שום עמוד לא זז, וכל מחברת נשארת במקומה -----
  const LINK_MAX = 5;
  function linkedNbs(nb) { // כולל המחברת עצמה; ריק אם אין חיבור
    if (!nb || !nb.link) return [];
    const l = aliveNbs().filter((n) => n.link === nb.link).sort(byName);
    return l.length > 1 && l.includes(nb) ? l : [];
  }
  async function linkNotebook(nb) {
    const to = await pickNotebook('לאיזו מחברת לחבר את "' + nb.name + '"?\nהמחברות נשארות נפרדות, ועוברים ביניהן ברשימת העמודים.', nb, new Set(linkedNbs(nb).concat(nb)));
    if (!to || !nbAlive(nb) || !nbAlive(to)) return;
    if (new Set(linkedNbs(nb).concat(nb, linkedNbs(to), to)).size > LINK_MAX) { info('אפשר לחבר יחד עד ' + LINK_MAX + ' מחברות.\nכדי להוסיף, צריך קודם לנתק אחת (⋮ של המחברת בספרייה).'); return; }
    // אם אחת מהן כבר מחוברת לאחרות, כולן יחד
    const key = nb.link || to.link || uid(), old = to.link, ch = [];
    for (const n of lib.notebooks.values()) if ((n === nb || n === to || (old && n.link === old)) && n.link !== key) { n.link = key; ch.push(n); }
    persist(() => DB.putRecs('notebooks', ch));
    if (!pagesPanel.hidden) renderPagesPanel();
    toast('המחברות מחוברות · הלשוניות ברשימת העמודים');
  }
  function unlinkNotebook(nb) {
    const rest = [...lib.notebooks.values()].filter((n) => n !== nb && n.link === nb.link), ch = rest.length === 1 ? [nb, rest[0]] : [nb];
    for (const n of ch) delete n.link;
    persist(() => DB.putRecs('notebooks', ch));
    if (!pagesPanel.hidden) renderPagesPanel();
    toast('"' + nb.name + '" נותקה. שום עמוד לא השתנה');
  }

  // ----- רשימת העמודים (נפתחת מהסרגל) -----
  let ppNb = null; // מחברת מחוברת שמציצים בעמודים שלה (null = המחברת הפתוחה)
  let ppToken = 0, ppSel = null; // ppSel = מזהי העמודים שנבחרו (מצב בחירת כמה עמודים), או null
  const ppPicked = () => curNb.pages.filter((p) => ppSel && ppSel.has(p.id));
  function ppSelUI() { // רק הסימונים והכפתורים (בלי לבנות את הרשימה מחדש: הגלילה לא קופצת)
    $('#ppBar').hidden = !ppSel;
    $('#ppTitles').hidden = !!ppSel;
    $('#ppAdd').hidden = !!ppSel || !!ppNb;
    if (ppSel) $('#ppMode').hidden = true;
    pagesPanel.classList.toggle('picking', !!ppSel);
    ppList.querySelectorAll('.pp-item').forEach((el) => el.classList.toggle('picked', !!ppSel && ppSel.has(el.dataset.pid)));
    if (!ppSel) return;
    const n = ppPicked().length;
    $('#ppTitle').textContent = n === 1 ? 'עמוד אחד נבחר' : n + ' נבחרו';
    $('#ppSelPdf').disabled = $('#ppSelDel').disabled = !n;
    $('#ppSelAll').textContent = n === curNb.pages.length ? 'ניקוי' : 'הכול';
  }
  function setPicking(on) { ppSel = on; renderPagesPanel(); }
  $('#ppSelEnd').addEventListener('click', () => setPicking(null));
  $('#ppSelAll').addEventListener('click', () => { ppSel = new Set(ppPicked().length === curNb.pages.length ? [] : curNb.pages.map((p) => p.id)); ppSelUI(); });
  $('#ppSelPdf').addEventListener('click', () => { const l = ppPicked(); if (l.length) exportPdf(l, curNb.name + '-' + l.length + '_עמודים'); });
  $('#ppSelDel').addEventListener('click', async () => {
    const l = ppPicked(), nb = curNb;
    if (!l.length || !await dialog({ title: 'להעביר ' + (l.length === 1 ? 'עמוד אחד' : l.length + ' עמודים') + ' לסל המחזור?\nאפשר לשחזר מהסל.', ok: 'העברה לסל', danger: true })) return;
    if (nb !== curNb) return;
    ppSel = null;
    trashPages(l);
  });
  // רוחב החלונית: הרגיל, או מה שנבחר בגרירה של הקצה. לעמודות יש רוחב משלהן
  const PP_COL = 150;
  function ppWidth(cols, wide) {
    const w = (cols ? settings.ppWC : settings.ppW) || (cols || wide ? 360 : 210);
    return Math.round(Math.max(150, Math.min(window.innerWidth - 60, w)));
  }
  let ppVis = []; // המחברות שמוצגות זו ליד זו (נשמר, כדי שהעמודות לא יקפצו כשעוברים ביניהן)
  function ppColumns(links, n) {
    const vis = ppVis.filter((x) => links.includes(x)).slice(0, n);
    for (const x of links) if (vis.length < n && !vis.includes(x)) vis.push(x);
    for (const x of [ppNb, curNb]) if (x && !vis.includes(x)) { const i = vis.findIndex((y) => y !== curNb && y !== ppNb); vis[i < 0 ? vis.length - 1 : i] = x; }
    ppVis = vis;
    return links.filter((x) => vis.includes(x));
  }
  function renderPagesPanel() {
    if (!curNb) return;
    const links = ppSel ? [] : linkedNbs(curNb);
    if (ppNb === curNb || !links.includes(ppNb)) ppNb = null;
    const tok = ++ppToken, jobs = [], titles = settings.ppTitles, wantCols = settings.ppCols && links.length > 1;
    // רחב (טקסט ליד התמונה) רק כשיש הרבה כיתוב; אחרת צר כמו פעם, והכותרת מתחת לתמונה
    const nb = ppNb || curNb, longTxt = titles && nb.pages.some((p) => (p.title || '').length + (p.note || '').length > 70);
    const w = ppWidth(wantCols, longTxt), fit = wantCols ? Math.min(links.length, Math.floor((w - 16) / PP_COL)) : 1;
    const cols = fit > 1 ? ppColumns(links, fit) : null, wide = !cols && longTxt && w >= 300;
    if (cols) ppNb = null;
    pagesPanel.style.width = w + 'px';
    const mode = $('#ppMode');
    mode.hidden = links.length < 2;
    mode.classList.toggle('on', wantCols);
    mode.title = wantCols ? 'מחברת אחת בכל פעם (לשוניות)' : 'המחברות זו ליד זו';
    mode.setAttribute('aria-label', mode.title); mode.setAttribute('aria-pressed', String(wantCols));
    // לשוניות: כשרואים מחברת אחת, או כשלא כל המחברות נכנסות בעמודות
    const tabs = $('#ppTabs'), shown = cols || [nb];
    tabs.hidden = !links.length || (!!cols && cols.length === links.length);
    tabs.textContent = '';
    if (!tabs.hidden) for (const n of links) {
      if (cols && cols.includes(n)) continue;
      const on = shown.includes(n), b = document.createElement('button'), s = document.createElement('span');
      b.setAttribute('role', 'tab'); b.setAttribute('aria-selected', String(on));
      b.className = on ? 'on' : '';
      b.style.setProperty('--nc', coverOf(n));
      s.textContent = n.name;
      b.appendChild(s);
      b.addEventListener('click', () => { if (on) return; ppNb = n === curNb ? null : n; ppList.scrollTop = 0; renderPagesPanel(); });
      tabs.appendChild(b);
    }
    $('#ppTitle').textContent = links.length ? '' : nb.name; // בלשוניות השם כבר כתוב
    pagesPanel.classList.toggle('titles', wide);
    $('#ppTitles').textContent = titles ? 'הסתרת כותרות' : 'כותרות';
    ppList.textContent = '';
    ppList.classList.toggle('cols', !!cols);
    for (const n of shown) {
      let box = ppList;
      if (cols) {
        const col = document.createElement('div'), h = document.createElement('div');
        col.className = 'pp-col'; h.className = 'pp-colh' + (n === curNb ? ' on' : ''); h.style.setProperty('--nc', coverOf(n)); h.textContent = n.name;
        box = document.createElement('div'); box.className = 'pp-colb';
        box.addEventListener('scroll', sharpSoon, { passive: true });
        col.append(h, box); ppList.appendChild(col);
      }
      const curEl = ppFill(box, n, titles, wide, jobs);
      if (curEl && !ppSel) curEl.scrollIntoView({ block: 'nearest' });
    }
    ppSelUI();
    fillThumbs(jobs, () => tok === ppToken && !pagesPanel.hidden).then(() => { if (tok === ppToken) sharpSoon(); });
  }
  // העמודים של מחברת אחת. מחברת אחרת מהפתוחה: רק הצצה והקשה על עמוד (⋮, כוכב ועריכה רק במחברת הפתוחה)
  function ppFill(box, nb, titles, wide, jobs) {
    const other = nb !== curNb, curId = other ? (nb.pages.find((p) => p.id === nb.last) || nb.pages[0]).id : curPage;
    let curEl = null;
    nb.pages.forEach((pg, i) => {
      const it = document.createElement('div');
      it.className = 'pp-item' + (pg.id === curId ? other ? ' cur last' : ' cur' : '');
      it.dataset.pid = pg.id;
      const th = document.createElement('div');
      th.className = 'pp-thumb';
      const img = document.createElement('img');
      img.alt = ''; img._pg = pg;
      const u = thumbUrls.get(pg.id);
      if (u && !(pg.id === curPage && pageDirty)) img.src = u; else jobs.push([pg, img]);
      const num = document.createElement('div');
      num.className = 'pp-num';
      num.textContent = i + 1;
      th.append(img);
      if (!other) {
        const kb = document.createElement('button');
        kb.className = 'kebab';
        kb.setAttribute('aria-label', 'אפשרויות לעמוד');
        kb.innerHTML = KEBAB;
        kb.addEventListener('click', (e) => { e.stopPropagation(); pageActions(pg, kb); });
        const star = document.createElement('button');
        star.className = 'pp-star' + (pg.fav ? ' on' : '');
        star.textContent = pg.fav ? '★' : '☆';
        star.setAttribute('aria-label', 'עמוד מועדף');
        star.addEventListener('click', (e) => { e.stopPropagation(); pg.fav = !pg.fav; saveRec('notebooks', curNb); renderPagesPanel(); toast(pg.fav ? 'נוסף למועדפים ★' : 'הוסר מהמועדפים'); });
        th.append(kb, star);
      }
      if (!titles || wide) th.appendChild(num);
      it.appendChild(th);
      if (titles) { // כותרת + תקציר. הקשה = עריכה
        const tx = document.createElement(other ? 'div' : 'button');
        tx.className = 'pp-text' + (wide ? '' : ' compact');
        const t1 = document.createElement('span');
        t1.className = 'pp-t' + (pg.title ? '' : ' empty');
        t1.textContent = wide ? pg.title || (other ? '' : '+ כותרת') : (i + 1) + (pg.title ? ' · ' + pg.title : other ? '' : '  + כותרת');
        tx.appendChild(t1);
        if (pg.note) { const t2 = document.createElement('span'); t2.className = 'pp-n'; t2.textContent = pg.note; tx.appendChild(t2); }
        if (!other) tx.addEventListener('click', (e) => { if (ppSel) return; e.stopPropagation(); editPageTitle(pg); });
        it.appendChild(tx);
      }
      it.addEventListener('click', () => {
        if (ppSel) { if (!ppSel.delete(pg.id)) ppSel.add(pg.id); ppSelUI(); return; }
        if (pg.id !== curPage) openPage(nb.id, pg.id);
      });
      box.appendChild(it);
      if (pg.id === curId) curEl = it;
    });
    return curEl;
  }
  // חלונית רחבה: התמונה השמורה (240 פיקסלים) מטושטשת, אז העמודים שרואים עכשיו מצוירים חד, אחד בכל פעם. לא נשמר במכשיר
  let sharpTimer = 0, sharpBusy = false;
  const sharpUrls = [];
  function sharpFree() { while (sharpUrls.length) URL.revokeObjectURL(sharpUrls.pop()); }
  function sharpSoon() { clearTimeout(sharpTimer); sharpTimer = setTimeout(sharpRun, 250); }
  async function sharpRun() {
    if (pagesPanel.hidden) { sharpFree(); return; }
    if (sharpBusy) { sharpSoon(); return; }
    sharpBusy = true;
    try {
      for (;;) {
        if (pagesPanel.hidden || live || penIsDown) return;
        const box = ppList.getBoundingClientRect();
        const img = [...ppList.querySelectorAll('img')].find((m) => {
          const r = m.getBoundingClientRect(), px = r.width * dpr;
          return r.bottom > box.top && r.top < box.bottom && px > TH_W * 1.3 && (m._px || 0) < Math.min(1000, px) * 0.85 && (m._px || m.src);
        });
        if (!img) return;
        const pg = img._pg, px = Math.round(Math.min(1000, img.getBoundingClientRect().width * dpr));
        img._px = px;
        const d = await pageData(pg.id);
        await assetsReady(pg, d.images, px);
        if (!img.isConnected) continue;
        const c = thumbCanvas(pg, d.strokes, d.images, px), b = await new Promise((res) => c.toBlob(res, 'image/webp', 0.9));
        c.width = 0;
        if (!b || !img.isConnected) continue;
        const u = URL.createObjectURL(b);
        sharpUrls.push(u); img.src = u;
        if (sharpUrls.length > 60) URL.revokeObjectURL(sharpUrls.shift());
        await new Promise((r) => setTimeout(r, 30));
      }
    } catch (err) { console.error(err); } finally { sharpBusy = false; }
  }
  ppList.addEventListener('scroll', sharpSoon, { passive: true });
  $('#ppMode').addEventListener('click', () => {
    settings.ppCols = !settings.ppCols; ppNb = null;
    if (settings.ppCols && ppWidth(true) < 2 * PP_COL + 16) settings.ppWC = 0; // שתי מחברות לפחות ייכנסו
    saveSettings(); renderPagesPanel();
  });
  // גרירת הקצה: הרוחב משתנה מיד, והרשימה מסתדרת מחדש (כמה עמודות) בשחרור
  (() => {
    const grip = $('#ppGrip');
    let d = null;
    grip.addEventListener('pointerdown', (e) => {
      if (e.button > 0) return;
      e.preventDefault();
      d = { id: e.pointerId, x: e.clientX, w: pagesPanel.offsetWidth, moved: false };
      try { grip.setPointerCapture(e.pointerId); } catch (err) { /* ignore */ }
      pagesPanel.classList.add('sizing');
    });
    grip.addEventListener('pointermove', (e) => {
      if (!d || e.pointerId !== d.id) return;
      if (Math.abs(e.clientX - d.x) > 4) d.moved = true;
      if (d.moved) pagesPanel.style.width = Math.max(150, Math.min(window.innerWidth - 60, d.w + e.clientX - d.x)) + 'px';
    });
    const up = (e) => {
      if (!d || e.pointerId !== d.id) return;
      const moved = d.moved;
      d = null;
      pagesPanel.classList.remove('sizing');
      if (!moved) return;
      const w = pagesPanel.offsetWidth, cols = settings.ppCols && !ppSel && linkedNbs(curNb).length > 1;
      if (cols) settings.ppWC = w; else settings.ppW = w;
      saveSettings();
      const top = ppList.scrollTop;
      if (ppSel) { sharpSoon(); return; }
      renderPagesPanel();
      if (!cols) ppList.scrollTop = top;
    };
    grip.addEventListener('pointerup', up);
    grip.addEventListener('pointercancel', up);
  })();
  $('#pagesBtn').addEventListener('click', (e) => {
    e.stopPropagation();
    const wasHidden = pagesPanel.hidden;
    closePops();
    if (wasHidden && curNb) { ppSel = null; ppNb = null; pagesPanel.hidden = false; renderPagesPanel(); }
  });
  $('#ppClose').addEventListener('click', () => { pagesPanel.hidden = true; });
  $('#ppTitles').addEventListener('click', () => { settings.ppTitles = !settings.ppTitles; saveSettings(); renderPagesPanel(); });
  // כותרת ותקציר לעמוד (pg.title, pg.note): נשמרים במחברת, בגיבוי ובשכפול
  const pgDlg = $('#pgDlg'), pgTitleIn = $('#pgTitleIn'), pgNoteIn = $('#pgNoteIn');
  let pgEdit = null;
  function editPageTitle(pg) {
    if (!curNb) return;
    pgEdit = { nb: curNb, pg };
    $('#pgDlgTitle').textContent = 'עמוד ' + (curNb.pages.indexOf(pg) + 1);
    pgTitleIn.value = pg.title || '';
    pgNoteIn.value = pg.note || '';
    pgDlg.hidden = false;
    setTimeout(() => pgTitleIn.focus(), 50);
  }
  function closePgDlg() { pgDlg.hidden = true; pgEdit = null; }
  function savePgDlg() {
    if (!pgEdit) return;
    const { nb, pg } = pgEdit, t = pgTitleIn.value.trim().slice(0, 80), n = pgNoteIn.value.trim().slice(0, 400);
    if (t) pg.title = t; else delete pg.title;
    if (n) pg.note = n; else delete pg.note;
    nb.updated = Date.now();
    saveRec('notebooks', nb);
    closePgDlg();
    if (!pagesPanel.hidden) renderPagesPanel();
  }
  $('#pgOk').addEventListener('click', savePgDlg);
  $('#pgCancel').addEventListener('click', closePgDlg);
  pgDlg.addEventListener('pointerdown', (e) => { if (e.target === pgDlg) closePgDlg(); });
  pgTitleIn.addEventListener('keydown', (e) => { if (e.key === 'Enter') { e.preventDefault(); pgNoteIn.focus(); } });
  pgNoteIn.addEventListener('keydown', (e) => { if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); savePgDlg(); } });
  $('#ppAdd').addEventListener('click', () => addPage(curNb.pages.length));

  function addPage(at) {
    if (!curNb) return;
    const pg = { id: uid(), type: curType };
    const cp = curPg(); if (cp && cp.gs) pg.gs = cp.gs; // גודל המשבצת עובר לעמוד החדש
    curNb.pages.splice(at, 0, pg);
    saveRec('notebooks', curNb);
    openPage(curNb.id, pg.id).then(() => { if (!pagesPanel.hidden) renderPagesPanel(); });
  }
  async function pageActions(pg, anchor) {
    const arr = curNb.pages, i = arr.indexOf(pg);
    if (i < 0) return;
    const list = [{ label: 'הוספת עמוד אחרי זה', icon: 'add', value: 'add' }];
    if (i > 0) list.push({ label: 'הזזה למעלה', icon: 'up', value: 'up' });
    if (i < arr.length - 1) list.push({ label: 'הזזה למטה', icon: 'down', value: 'down' });
    list.push({ label: pg.fav ? 'הסרה מהמועדפים' : 'הוספה למועדפים', icon: 'star', value: 'fav' });
    list.push({ label: 'שכפול העמוד', icon: 'copy', value: 'dup' }, { label: 'העברה למחברת אחרת', icon: 'move', value: 'move' }, { label: 'העתקה למחברת אחרת', icon: 'book', value: 'copyTo' });
    if (arr.length > 1) list.push({ label: 'בחירת כמה עמודים', icon: 'check', value: 'pick' });
    list.push('-', { label: 'מחיקת העמוד', icon: 'del', value: 'del', danger: true });
    const a = await popMenu(anchor, list, 'עמוד ' + (i + 1));
    if (a === 'add') addPage(i + 1);
    else if (a === 'fav') { pg.fav = !pg.fav; saveRec('notebooks', curNb); renderPagesPanel(); toast(pg.fav ? 'נוסף למועדפים' : 'הוסר מהמועדפים'); }
    else if (a === 'up' || a === 'down') {
      const j = a === 'up' ? i - 1 : i + 1;
      [arr[i], arr[j]] = [arr[j], arr[i]];
      saveRec('notebooks', curNb);
      updatePageUI(); renderPagesPanel();
    } else if (a === 'dup') duplicatePage(pg);
    else if (a === 'move' || a === 'copyTo') sendPage(pg, a === 'move');
    else if (a === 'pick') { const top = ppList.scrollTop; setPicking(new Set([pg.id])); ppList.scrollTop = top; }
    else if (a === 'del') trashPages([pg]);
  }
  // עמודים שנמחקו: nb.ptrash (בתוך המחברת שלהם, עם del = מתי, at = מאיזה מקום). הכתב נשאר במאגר עד מחיקה סופית מהסל
  const allPages = (nb) => (nb.ptrash && nb.ptrash.length ? nb.pages.concat(nb.ptrash) : nb.pages);
  // מוציא עמודים מהמחברת הפתוחה: לסל, או למחברת dest. שתי המחברות נשמרות בפעולה אחת, כך שעמוד לא יכול ללכת לאיבוד באמצע
  async function takePages(list, dest) {
    const nb = curNb, ids = new Set(list.map((p) => p.id)), isCur = ids.has(curPage);
    if (isCur) { flushLive(); clearSelection(); saveCurThumb(); if (undoPid) saveUndoNow(); }
    const first = nb.pages.findIndex((p) => ids.has(p.id)), now = Date.now();
    if (first < 0) return;
    if (dest) dest.pages.push(...list);
    else {
      for (const p of list) { p.del = now; p.at = nb.pages.indexOf(p); }
      nb.ptrash = (nb.ptrash || []).concat(list);
    }
    for (let i = nb.pages.length - 1; i >= 0; i--) if (ids.has(nb.pages[i].id)) nb.pages.splice(i, 1);
    if (!nb.pages.length) nb.pages.push({ id: uid(), type: list[0].type });
    nb.updated = now;
    if (dest) dest.updated = now;
    persist(() => DB.putRecs('notebooks', dest ? [nb, dest] : [nb]));
    for (const id of ids) dropOther(id);
    if (isCur) { curPage = null; await openPage(nb.id, nb.pages[Math.min(first, nb.pages.length - 1)].id); }
    else requestRender();
    updatePageUI();
    if (!pagesPanel.hidden) renderPagesPanel();
  }
  async function trashPages(list) {
    await takePages(list);
    toast(list.length === 1 ? 'העמוד הועבר לסל המחזור (בספרייה)' : list.length + ' עמודים הועברו לסל המחזור (בספרייה)');
  }
  async function duplicatePage(pg) {
    const nb = curNb;
    try {
      flushLive();
      const np = await copyPage(pg);
      nb.pages.splice(nb.pages.indexOf(pg) + 1, 0, np);
      nb.updated = Date.now();
      await persist(() => DB.putRec('notebooks', nb));
      toast('העמוד שוכפל');
    } catch (err) { console.error(err); info('השכפול לא הצליח. אפשר לנסות שוב.'); return; }
    if (nb !== curNb) return;
    updatePageUI(); requestRender();
    if (!pagesPanel.hidden) renderPagesPanel();
  }
  async function sendPage(pg, move) {
    const nb = curNb, dest = await pickNotebook((move ? 'העברת' : 'העתקת') + ' עמוד ' + (nb.pages.indexOf(pg) + 1) + ' אל', nb, new Set([nb]));
    if (!dest || nb !== curNb || !nb.pages.includes(pg)) return;
    if (move) await takePages([pg], dest);
    else {
      try {
        flushLive();
        dest.pages.push(await copyPage(pg));
        dest.updated = Date.now();
        await persist(() => DB.putRec('notebooks', dest));
      } catch (err) { console.error(err); info('ההעתקה לא הצליחה. אפשר לנסות שוב.'); return; }
    }
    if (split && split.nb === dest) scheduleSide();
    toast((move ? 'העמוד הועבר לסוף "' : 'העמוד הועתק לסוף "') + dest.name + '"' + (move && nb.recs && nb.recs.length ? ' (ההקלטות נשארו כאן)' : ''));
  }

  // ----- סוג דף, דף כהה, מסך מלא, צפייה בלבד, הסתרת הסרגל -----
  function setPaper(t) {
    const pg = curPg();
    if (!pg || !PAPER_TYPES.includes(t) || pg.type === t) return;
    pg.type = curType = t;
    saveRec('notebooks', curNb);
    if (!loading) pageDirty = true;
    invalidateCache(); render();
  }
  function applyDark() {
    inkDark = settings.dark;
    document.body.classList.toggle('dark', settings.dark);
    for (const o of others.values()) freeOther(o);
    invalidateCache(); render();
    if (split) { withSide(() => { for (const o of others.values()) freeOther(o); cacheValid = false; }); drawSide(); }
  }
  function setViewOnly(on) {
    if (on) { flushLive(); clearSelection(); closePops(); }
    viewOnly = on;
    touches.clear(); gesture = null; tap = null; clearLongPress();
    document.body.classList.toggle('viewonly', on);
  }
  const showBar = $('#showBar');
  function setBarHidden(h) {
    settings.barHidden = h; saveSettings();
    closePops();
    document.body.classList.toggle('nobar', h);
    showBar.hidden = !h;
    resize(true); // הדף נשאר באותו מקום במסך (בלי true: זז בחצי גובה הסרגל)
  }
  showBar.addEventListener('click', () => setBarHidden(false));
  function toggleFullscreen() {
    const d = document;
    if (d.fullscreenElement) d.exitFullscreen().catch(() => {});
    else d.documentElement.requestFullscreen().catch(() => {});
  }
  // באפליקציה לאנדרואיד המסך כבר מלא תמיד
  if (!document.documentElement.requestFullscreen || (window.Capacitor && window.Capacitor.isNativePlatform && window.Capacitor.isNativePlatform())) $('#fullBtn').hidden = true;

  // ----- ספרייה: תיקיות, מחברות, מועדפים, סל מחזור, הגדרות -----
  const COVERS = ['#3a56d4', '#1f8a70', '#d64545', '#e98b2a', '#8e4fd1', '#2c3e50', '#d4a017', '#e0558f', '#16a0a0', '#7f8c8d'];
  const FCOLORS = ['#4f74e8', '#25a98f', '#f0a13a', '#e75d68', '#9466dc', '#55637d', '#df73ae', '#38a9d4'];
  const hashOf = (s) => Math.abs([...s].reduce((h, ch) => (h * 31 + ch.charCodeAt(0)) | 0, 7));
  const coverOf = (nb) => nb.cover || COVERS[hashOf(nb.id) % COVERS.length];
  const fcolorOf = (f) => f.color || FCOLORS[hashOf(f.id) % FCOLORS.length];
  const SORTS = { updated: 'עריכה אחרונה', name: 'שם', created: 'תאריך יצירה' };
  const FOLDER_PATH = 'M3 7a2 2 0 0 1 2-2h4l2 2h8a2 2 0 0 1 2 2v8a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2z';
  const libBody = $('#libBody'), libSearch = $('#libSearch');
  let libView = 'root', libFolder = '', libQuery = '', libToken = 0;

  // פריט "חי" = לא בסל, וגם אף תיקייה מעליו לא בסל
  function folderAlive(id) {
    let n = 0;
    while (id && n++ < 60) {
      const f = lib.folders.get(id);
      if (!f) return true;
      if (f.trashed) return false;
      id = f.parent;
    }
    return true;
  }
  const nbAlive = (nb) => !nb.trashed && folderAlive(nb.parent);
  const aliveNbs = () => [...lib.notebooks.values()].filter(nbAlive);
  const aliveFolders = () => [...lib.folders.values()].filter((f) => folderAlive(f.id));
  function folderPath(id) {
    const out = [];
    let f = lib.folders.get(id);
    while (f && out.length < 50) { out.unshift(f); f = lib.folders.get(f.parent); }
    return out;
  }
  function descFolders(id) { // כל התיקיות שבתוך (גם אלה שבסל)
    const out = [];
    const walk = (p) => { for (const f of lib.folders.values()) if (f.parent === p && !out.includes(f.id)) { out.push(f.id); walk(f.id); } };
    walk(id);
    return out;
  }
  function nbsUnder(id) { // מחברות חיות בתיקייה ובכל מה שבתוכה
    const set = new Set([id, ...descFolders(id)]);
    return aliveNbs().filter((n) => set.has(n.parent));
  }
  const nbCountText = (n) => (n === 0 ? 'אין מחברות' : n === 1 ? 'מחברת אחת' : n + ' מחברות');
  function sortItems(list, isFolder) {
    const k = settings.libSort;
    if (isFolder) { // תיקיות: קודם הסדר שנקבע בגרירה, ומה שלא סודר לפי המיון הרגיל
      list.sort(k === 'created' ? (a, b) => (b.created || 0) - (a.created || 0) : byName);
      const ord = (f) => (Number.isFinite(f.order) ? f.order : 1e9);
      return list.sort((a, b) => ord(a) - ord(b));
    }
    if (k === 'name') return list.sort(byName);
    if (k === 'created') return list.sort((a, b) => (b.created || 0) - (a.created || 0));
    return list.sort(byUpdated);
  }
  function favPages() {
    const out = [];
    for (const nb of aliveNbs()) nb.pages.forEach((pg, i) => { if (pg.fav) out.push({ nb, pg, i }); });
    return out;
  }
  // מתי נוצר המזהה (uid מתחיל בזמן), או 0 אם זה לא מזהה כזה
  function idTime(id) { const t = parseInt(String(id).slice(0, 8), 36); return String(id).length === 14 && t > 1.6e12 && t < Date.now() + 864e5 ? t : 0; }
  // קובצי PDF שנוספו למחברות: קובץ → המחברת והעמוד הראשון שלו (גם מה שנוסף לפני שהמסך הזה היה קיים)
  function pdfAdded() {
    const m = new Map();
    for (const nb of aliveNbs()) nb.pages.forEach((pg, i) => {
      if (!pg.bg) return;
      const k = nb.id + '|' + pg.bg.file, o = m.get(k);
      if (o) { o.n++; o.j = i; } else m.set(k, { file: pg.bg.file, nb, pg, i, j: i, n: 1, at: idTime(pg.id) || nb.created || 0 });
    });
    return [...m.values()];
  }
  function trashItems() {
    const fs = [...lib.folders.values()].filter((f) => f.trashed && folderAlive(f.parent));
    const ns = [...lib.notebooks.values()].filter((n) => n.trashed && folderAlive(n.parent));
    const ps = []; // עמודים שנמחקו ממחברות שלא בסל
    for (const nb of aliveNbs()) for (const pg of nb.ptrash || []) ps.push({ nb, pg });
    ps.sort((a, b) => b.pg.del - a.pg.del);
    return { fs, ns, ps, n: fs.length + ns.length + ps.length };
  }
  function dayText(t) {
    if (!t) return '';
    const d = new Date(t), now = new Date();
    const day = (x) => new Date(x.getFullYear(), x.getMonth(), x.getDate()).getTime();
    const diff = Math.round((day(now) - day(d)) / 864e5);
    if (diff === 0) return 'היום';
    if (diff === 1) return 'אתמול';
    return d.getDate() + '.' + (d.getMonth() + 1) + '.' + d.getFullYear();
  }

  // "היום 14:32" / "אתמול 09:05" / "3.12.2026 14:32"
  function stampText(t) {
    if (!t) return '';
    const d = new Date(t), p = (n) => String(n).padStart(2, '0');
    return dayText(t) + ' ' + p(d.getHours()) + ':' + p(d.getMinutes());
  }
  let toastTimer = 0;
  function toast(t) {
    const el = $('#toast');
    el.textContent = t; el.hidden = false;
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => { el.hidden = true; }, 2800);
  }

  function openLibrary() {
    flushLive(); clearSelection(); closePops();
    saveCurThumb();
    if (curNb && curNb.parent && folderAlive(curNb.parent) && lib.folders.has(curNb.parent)) { libView = 'folder'; libFolder = curNb.parent; }
    else { libView = 'root'; libFolder = ''; }
    libQuery = ''; libSearch.value = '';
    library.hidden = false;
    renderLibrary();
    driveOnLibrary();
  }
  function closeLibrary() { library.hidden = true; library.classList.remove('side-open'); libToken++; closePopMenu(null); }
  function go(view, folder) {
    libView = view; libFolder = folder || '';
    libQuery = ''; libSearch.value = '';
    library.classList.remove('side-open');
    renderLibrary();
    libBody.scrollTop = 0;
  }

  // ----- סרגל הצד -----
  function backupState() {
    const last = settings.lastBackup || 0;
    const changed = aliveNbs().some((n) => (n.updated || 0) > last);
    const days = last ? Math.floor((Date.now() - last) / 864e5) : Infinity;
    return { last, days, warn: changed && days >= 5 };
  }
  function renderSide() {
    const on = libQuery && libView !== 'recs' ? '' : libView;
    library.querySelectorAll('.lib-side .nav[data-view]').forEach((b) => b.classList.toggle('on', b.dataset.view === on));
    const tr = trashItems();
    $('#cntAll').textContent = aliveNbs().length;
    $('#cntFav').textContent = favPages().length || '';
    $('#cntRecs').textContent = allRecItems().length || '';
    $('#cntPdfs').textContent = pdfAdded().length + settings.pdfs.length || '';
    $('#cntTrash').textContent = tr.n || '';
    $('#cntRoot').textContent = '';
    $('#sideFiles').hidden = settings.filesShut;
    $('#sideFilesBtn').classList.toggle('shut', settings.filesShut);
    $('#sideFilesBtn').setAttribute('aria-expanded', String(!settings.filesShut));
    const tree = $('#sideTree');
    tree.textContent = '';
    const shut = new Set(settings.sideShut);
    const walk = (parent, depth) => {
      for (const f of sortItems(aliveFolders().filter((x) => x.parent === parent), true)) {
        const b = document.createElement('button');
        b.className = 'nav' + (libView === 'folder' && libFolder === f.id && !libQuery ? ' on' : '');
        b.style.paddingInlineStart = (14 + depth * 16) + 'px';
        const dot = document.createElement('span'), nm = document.createElement('span'), c = document.createElement('span');
        dot.className = 'dot'; dot.style.background = fcolorOf(f);
        nm.textContent = f.name; nm.style.overflow = 'hidden'; nm.style.textOverflow = 'ellipsis'; nm.style.whiteSpace = 'nowrap';
        c.className = 'cnt';
        c.textContent = aliveFolders().filter((x) => x.parent === f.id).length + aliveNbs().filter((x) => x.parent === f.id).length;
        b.append(dot, nm, c);
        const kids = depth < 6 && aliveFolders().some((x) => x.parent === f.id);
        if (kids) { // חץ: הסתרה / הצגה של התיקיות שבפנים (נשמר)
          const ar = document.createElement('span');
          ar.className = 'tw' + (shut.has(f.id) ? ' shut' : '');
          ar.setAttribute('role', 'button');
          ar.setAttribute('aria-label', shut.has(f.id) ? 'הצגת התיקיות שבפנים' : 'הסתרת התיקיות שבפנים');
          ar.innerHTML = '<svg viewBox="0 0 24 24"><path d="M6 9l6 6 6-6"/></svg>';
          ar.addEventListener('pointerdown', (e) => e.stopPropagation()); // לא מתחיל גרירה של התיקייה
          ar.addEventListener('click', (e) => {
            e.stopPropagation();
            const s = new Set(settings.sideShut);
            if (!s.delete(f.id)) s.add(f.id);
            settings.sideShut = [...s].filter((id) => lib.folders.has(id));
            saveSettings(); renderSide();
          });
          b.appendChild(ar);
        }
        // לחיצה ארוכה ושחרור = תפריט (מחיקה, שינוי שם ועוד); לחיצה ארוכה וגרירה = שינוי סדר
        b.dataset.fid = f.id;
        attachSideDrag(b, f);
        tree.appendChild(b);
        if (kids && !shut.has(f.id)) walk(f.id, depth + 1);
      }
    };
    walk('', 0);
    const note = $('#backupNote'), bs = backupState();
    note.className = 'backup-note' + (bs.warn ? ' warn' : '');
    if (bs.warn) note.textContent = bs.last ? 'עברו ' + bs.days + ' ימים מהגיבוי האחרון. הקשה כאן לגיבוי.' : 'עוד לא גיבית. הקשה כאן לגיבוי.';
    else note.textContent = bs.last ? 'גובה לאחרונה: ' + stampText(bs.last) : '';
    note.onclick = bs.warn ? () => exportBackup({}) : null;
    if (settings.drive.on && DRIVE_CLIENT_ID) { // מחובר ל-Drive: מצב הגיבוי שם
      const bad = drv.state === 'auth' || drv.state === 'retry';
      if (bad || drv.state === 'up' || drv.state === 'offline' || !bs.warn) {
        note.className = 'backup-note' + (bad ? ' warn' : '');
        note.textContent = driveStatusText();
        note.onclick = bad ? driveTapNote : drv.state !== 'up' && drv.state !== 'offline' && unbacked() ? () => driveNow() : null;
      } else note.onclick = () => driveNow();
    }
  }
  $('#sideFilesBtn').addEventListener('click', () => { settings.filesShut = !settings.filesShut; saveSettings(); renderSide(); });
  library.querySelectorAll('.nav[data-view]').forEach((b) => b.addEventListener('click', () => go(b.dataset.view)));

  // סרגל הצד: הקשה = פתיחת התיקייה; לחיצה ארוכה = מצב גרירה. גרירה ושחרור = סדר חדש (בין תיקיות באותה רמה);
  // שחרור בלי גרירה = התפריט של התיקייה.
  function attachSideDrag(el, f) {
    let timer = 0, drag = false, fired = false, sx = 0, sy = 0, moved = false, pid = -1;
    const sibs = () => sortItems(aliveFolders().filter((x) => x.parent === f.parent), true);
    const sibEls = () => sibs().map((x) => $('#sideTree').querySelector('[data-fid="' + x.id + '"]')).filter(Boolean);
    const clearMarks = () => { for (const s of sibEls()) s.style.boxShadow = ''; };
    const targetIndex = (y) => { // לאיזה מקום ייכנס (בין האחים, בלי התיקייה עצמה)
      let i = 0;
      for (const s of sibEls()) { if (s === el) continue; const r = s.getBoundingClientRect(); if (y > r.top + r.height / 2) i++; }
      return i;
    };
    const stop = () => {
      clearTimeout(timer);
      el.classList.remove('pressed');
      el.style.transform = ''; el.style.position = ''; el.style.zIndex = ''; el.style.background = '';
      clearMarks();
    };
    el.addEventListener('touchmove', (e) => { if (drag) e.preventDefault(); }, { passive: false }); // בזמן גרירה הסרגל לא נגלל
    el.addEventListener('pointerdown', (e) => {
      if (e.button > 0) return;
      fired = false; drag = false; moved = false; sx = e.clientX; sy = e.clientY; pid = e.pointerId;
      el.classList.add('pressed');
      clearTimeout(timer);
      timer = setTimeout(() => {
        fired = true; drag = true;
        el.classList.remove('pressed');
        if (navigator.vibrate) navigator.vibrate(15);
        try { el.setPointerCapture(pid); } catch (err) { /* ignore */ }
        el.style.position = 'relative'; el.style.zIndex = '2'; el.style.background = 'var(--accent-soft)';
      }, 480);
    });
    el.addEventListener('pointermove', (e) => {
      if (!drag) { if (Math.hypot(e.clientX - sx, e.clientY - sy) > 10) stop(); return; }
      const dy = e.clientY - sy;
      if (Math.abs(dy) > 8) moved = true;
      el.style.transform = 'translateY(' + dy + 'px)';
      // קו שמראה לאן היא תיכנס
      clearMarks();
      const others = sibEls().filter((s) => s !== el), i = targetIndex(e.clientY);
      if (moved && others.length) {
        if (i < others.length) others[i].style.boxShadow = 'inset 0 3px 0 var(--accent)';
        else others[others.length - 1].style.boxShadow = 'inset 0 -3px 0 var(--accent)';
      }
    });
    const up = (e, cancel) => {
      const wasDrag = drag;
      drag = false;
      const i = wasDrag && moved && !cancel ? targetIndex(e.clientY) : -1;
      stop();
      if (!wasDrag) return;
      if (i < 0) { if (!cancel) folderMenu(f, el); return; } // שחרור בלי גרירה: תפריט
      const list = sibs().filter((x) => x !== f);
      list.splice(i, 0, f);
      list.forEach((x, n) => { if (x.order !== n) { x.order = n; saveRec('folders', x); } });
      renderLibrary();
    };
    el.addEventListener('pointerup', (e) => up(e, false));
    el.addEventListener('pointercancel', (e) => up(e, true));
    el.addEventListener('click', () => { if (fired) { fired = false; return; } go('folder', f.id); });
    el.addEventListener('contextmenu', (e) => { e.preventDefault(); if (!fired) { stop(); fired = true; folderMenu(f, el); } });
  }

  // ----- כותרת, חיפוש, מיון -----
  function renderHead() {
    const cr = $('#libCrumbs');
    cr.textContent = '';
    let title = 'ספרייה', sub = '', nbs = null;
    const crumb = (label, fn) => {
      if (cr.childNodes.length) { const s = document.createElement('span'); s.className = 'sep'; s.textContent = '›'; cr.appendChild(s); }
      const b = document.createElement('button'); b.textContent = label; b.addEventListener('click', fn); cr.appendChild(b);
    };
    if (libView === 'recs') {
      title = 'הקלטות';
      const its = allRecItems(), tn = its.filter((x) => x.g.every((m) => m.tr)).length;
      sub = (its.length === 1 ? 'הקלטה אחת' : its.length + ' הקלטות') + (tn ? ' · ' + tn + ' מתומללות' : '') + (libQuery ? ' · חיפוש "' + libQuery + '"' : '');
    } else if (libQuery) { title = 'חיפוש'; sub = '"' + libQuery + '"'; }
    else if (libView === 'folder') {
      const f = lib.folders.get(libFolder);
      crumb('ספרייה', () => go('root'));
      for (const x of folderPath(libFolder).slice(0, -1)) crumb(x.name, () => go('folder', x.id));
      title = f ? f.name : 'תיקייה';
      nbs = nbsUnder(libFolder);
    } else if (libView === 'all') { title = 'כל המחברות'; nbs = aliveNbs(); }
    else if (libView === 'fav') { title = 'עמודים מועדפים'; const n = favPages().length; sub = n === 1 ? 'עמוד אחד' : n + ' עמודים'; }
    else if (libView === 'trash') { title = 'סל מחזור'; sub = 'מה שנמחק נשאר כאן עד שמוחקים אותו סופית'; }
    else if (libView === 'pdfs') { title = 'קובצי PDF'; sub = 'מה שהוספת למחברות ומה שייצאת'; }
    else if (libView === 'settings') { title = 'הגדרות'; }
    else nbs = aliveNbs();
    if (nbs) {
      const last = nbs.reduce((m, n) => Math.max(m, n.updated || 0), 0);
      sub = nbCountText(nbs.length) + (last ? ' · עודכן ' + dayText(last) : '');
    }
    $('#libTitle').textContent = title;
    $('#libSub').textContent = sub;
    $('#libTools').hidden = ['fav', 'trash', 'settings', 'pdfs'].includes(libView) && !libQuery;
    const rv = libView === 'recs';
    $('#libSort').style.display = rv ? 'none' : ''; $('#libAdd').style.display = rv ? 'none' : '';
    libSearch.placeholder = rv ? 'חיפוש בתמלולים' : 'חיפוש מחברות ותיקיות';
    $('#sortLabel').textContent = SORTS[settings.libSort];
  }
  libSearch.addEventListener('input', () => { libQuery = libSearch.value.trim(); renderLibrary(); });
  $('#libSort').addEventListener('click', async (e) => {
    e.stopPropagation();
    const a = await popMenu(e.currentTarget, Object.keys(SORTS).map((k) => ({ label: (settings.libSort === k ? '✓ ' : '') + SORTS[k], icon: 'sort', value: k })), 'מיון לפי');
    if (a) { settings.libSort = a; saveSettings(); renderLibrary(); }
  });
  $('#libAdd').addEventListener('click', async (e) => {
    e.stopPropagation();
    const a = await popMenu(e.currentTarget, [
      { label: 'מחברת חדשה', icon: 'book', value: 'nb' }, { label: 'תיקייה חדשה', icon: 'folder', value: 'folder' },
      { label: 'ייבוא PDF (מחברת חדשה)', icon: 'pdf', value: 'pdf' }]);
    if (a === 'nb') newNotebookDialog();
    else if (a === 'folder') newFolderDialog();
    else if (a === 'pdf') pickPdf('new');
  });
  $('#libClose').addEventListener('click', closeLibrary);
  // מסך צר (מפוצל): תפריט הצד נפתח בכפתור, ונסגר בהקשה מחוץ לו
  $('#libMenu').addEventListener('click', (e) => { e.stopPropagation(); library.classList.add('side-open'); });
  library.addEventListener('click', (e) => {
    if (!library.classList.contains('side-open') || e.target.closest('.lib-side, #libMenu')) return;
    e.stopPropagation(); e.preventDefault();
    library.classList.remove('side-open');
  }, true);
  $('#libBtn').addEventListener('click', openLibrary);
  // כפתור "מחברות אחרונות" בסרגל: מעבר בנגיעה אחת (בלי לעבור דרך הספרייה)
  $('#recentBtn').addEventListener('click', async (e) => {
    const el = e.currentTarget;
    if (busy() || !curNb) return;
    const seen = new Set([curNb.id]), list = [];
    const add = (nb) => { if (nb && !seen.has(nb.id) && nbAlive(nb) && list.length < 4) { seen.add(nb.id); list.push(nb); } };
    for (const id of settings.recentNbs) add(lib.notebooks.get(id));
    for (const nb of aliveNbs().sort(byUpdated)) add(nb); // עד שיש היסטוריה: לפי עדכון אחרון
    if (!list.length) { toast('אין עוד מחברות'); return; }
    // סמל הפיצול בכל שורה: המחברת נפתחת ליד הנוכחית
    const id = await popMenu(el, list.map((nb) => ({ label: nb.name, icon: 'book', value: nb.id, side: { icon: 'split', label: 'פתיחה במסך מפוצל', value: { split: nb } } }))
      .concat(['-', { label: 'מסך מפוצל עם מחברת אחרת', icon: 'split', value: { split: null } }]), 'מחברות אחרונות');
    if (id && typeof id === 'object') {
      openSplit(id.split || await pickNotebook('איזו מחברת לפתוח ליד "' + curNb.name + '"?', curNb, new Set([curNb, split && split.nb])));
      return;
    }
    const nb = id && lib.notebooks.get(id);
    if (nb && nbAlive(nb) && !busy()) openPage(nb.id, nb.last);
  });

  // ----- כרטיסים -----
  // הקשה = פתיחה; לחיצה ארוכה (או לחיצה ימנית) = תפריט
  function attachPress(el, onTap, onMenu) {
    let timer = 0, fired = false, sx = 0, sy = 0;
    const end = () => { clearTimeout(timer); el.classList.remove('pressed'); };
    el.addEventListener('pointerdown', (e) => {
      if (e.button > 0) return;
      fired = false; sx = e.clientX; sy = e.clientY;
      el.classList.add('pressed');
      clearTimeout(timer);
      timer = setTimeout(() => {
        fired = true; el.classList.remove('pressed');
        if (navigator.vibrate) navigator.vibrate(15);
        onMenu(el);
      }, 480);
    });
    el.addEventListener('pointermove', (e) => { if (Math.hypot(e.clientX - sx, e.clientY - sy) > 10) end(); });
    el.addEventListener('pointerup', end);
    el.addEventListener('pointercancel', end);
    el.addEventListener('pointerleave', end);
    el.addEventListener('click', () => { if (fired) { fired = false; return; } onTap(el); });
    el.addEventListener('contextmenu', (e) => { e.preventDefault(); if (!fired) { end(); fired = true; onMenu(el); } });
  }
  function grid(cls) {
    const g = document.createElement('div');
    g.className = 'grid ' + cls;
    libBody.appendChild(g);
    return g;
  }
  function secTitle(t) {
    const h = document.createElement('div');
    h.className = 'sec-title'; h.textContent = t;
    libBody.appendChild(h);
  }
  function emptyMsg(t) {
    const e = document.createElement('div');
    e.className = 'lib-empty'; e.textContent = t;
    libBody.appendChild(e);
  }
  function folderCard(g, f, onTap, onMenu) {
    const el = document.createElement('div');
    el.className = 'fcard';
    el.style.background = fcolorOf(f);
    el.innerHTML = '<svg class="fic" viewBox="0 0 24 24"><path d="' + FOLDER_PATH + '"/></svg>';
    const nm = document.createElement('div'), mt = document.createElement('div');
    nm.className = 'fname'; nm.textContent = f.name;
    mt.className = 'fmeta'; mt.textContent = nbCountText(f.trashed ? [...lib.notebooks.values()].filter((n) => new Set([f.id, ...descFolders(f.id)]).has(n.parent)).length : nbsUnder(f.id).length);
    el.append(nm, mt);
    attachPress(el, onTap, onMenu);
    g.appendChild(el);
  }
  function addFolderCard(g) {
    const el = document.createElement('button');
    el.className = 'fcard add';
    el.innerHTML = '<svg viewBox="0 0 24 24"><path d="M12 5v14 M5 12h14"/></svg><span>תיקייה חדשה</span>';
    el.addEventListener('click', newFolderDialog);
    g.appendChild(el);
  }
  function pageCard(g, nb, pg, name, meta, jobs, onTap, onMenu) {
    const el = document.createElement('div');
    el.className = 'ncard' + (nb === curNb && !nb.trashed && !pg.del ? ' cur' : '');
    const prev = document.createElement('div'), img = document.createElement('img'), bar = document.createElement('div');
    prev.className = 'prev'; bar.className = 'bar'; bar.style.background = coverOf(nb);
    img.alt = '';
    prev.append(img, bar);
    const nm = document.createElement('div'), mt = document.createElement('div');
    nm.className = 'nname'; nm.textContent = name;
    mt.className = 'nmeta'; mt.textContent = meta;
    el.append(prev, nm, mt);
    attachPress(el, onTap, onMenu);
    g.appendChild(el);
    jobs.push([pg, img]);
  }
  function nbCard(g, nb, jobs, onTap, onMenu) {
    const pg = nb.pages.find((p) => p.id === nb.last) || nb.pages[0];
    pageCard(g, nb, pg, nb.name, 'נערך ' + dayText(nb.updated), jobs, onTap, onMenu);
  }
  const openNb = (nb) => () => { closeLibrary(); if (nb !== curNb) openPage(nb.id, nb.last); };

  function renderLibrary() {
    const tok = ++libToken, jobs = [];
    if (libView === 'folder' && (!lib.folders.has(libFolder) || !folderAlive(libFolder))) { libView = 'root'; libFolder = ''; }
    renderSide();
    renderHead();
    libBody.textContent = '';
    if (libView === 'recs') renderRecsView(libQuery);
    else if (libQuery) {
      const q = libQuery.toLowerCase();
      const fs = sortItems(aliveFolders().filter((f) => f.name.toLowerCase().includes(q)), true);
      const ns = sortItems(aliveNbs().filter((n) => n.name.toLowerCase().includes(q)), false);
      if (!fs.length && !ns.length) emptyMsg('לא נמצא שום דבר בשם הזה');
      if (fs.length) { secTitle('תיקיות'); const g = grid('folders'); for (const f of fs) folderCard(g, f, () => go('folder', f.id), (a) => folderMenu(f, a)); }
      if (ns.length) { secTitle('מחברות'); const g = grid('nbs'); for (const n of ns) nbCard(g, n, jobs, openNb(n), (a) => notebookMenu(n, a)); }
    } else if (libView === 'root' || libView === 'folder') {
      const parent = libView === 'folder' ? libFolder : '';
      const fs = sortItems(aliveFolders().filter((f) => f.parent === parent), true);
      const ns = sortItems(aliveNbs().filter((n) => n.parent === parent), false);
      secTitle('תיקיות');
      const g = grid('folders');
      for (const f of fs) folderCard(g, f, () => go('folder', f.id), (a) => folderMenu(f, a));
      addFolderCard(g);
      secTitle('מחברות');
      if (!ns.length) emptyMsg('אין כאן מחברות עדיין.\nאפשר ליצור בכפתור + למעלה.');
      else { const g2 = grid('nbs'); for (const n of ns) nbCard(g2, n, jobs, openNb(n), (a) => notebookMenu(n, a)); }
    } else if (libView === 'all') {
      const ns = sortItems(aliveNbs(), false);
      if (!ns.length) emptyMsg('אין מחברות עדיין.');
      const g = grid('nbs');
      for (const n of ns) nbCard(g, n, jobs, openNb(n), (a) => notebookMenu(n, a));
    } else if (libView === 'pdfs') renderPdfs(tok);
    else if (libView === 'fav') {
      const fp = favPages();
      if (!fp.length) emptyMsg('אין עמודים מועדפים עדיין.\nמוסיפים מרשימת העמודים במחברת (כפתור ⋮ של עמוד).');
      const g = grid('nbs');
      for (const { nb, pg, i } of fp) {
        pageCard(g, nb, pg, nb.name, 'עמוד ' + (i + 1), jobs,
          () => { closeLibrary(); openPage(nb.id, pg.id); },
          async (a) => {
            const r = await popMenu(a, [{ label: 'הסרה מהמועדפים', icon: 'star', value: 'x' }], nb.name + ' · עמוד ' + (i + 1));
            if (r === 'x') { pg.fav = false; saveRec('notebooks', nb); renderLibrary(); }
          });
      }
    } else if (libView === 'trash') {
      const tr = trashItems();
      if (!tr.n) emptyMsg('סל המחזור ריק.');
      else {
        const head = document.createElement('div');
        head.className = 'trash-head';
        const t = document.createElement('span');
        t.textContent = 'הקשה על פריט: שחזור או מחיקה סופית';
        const b = document.createElement('button');
        b.className = 'tbtn'; b.textContent = 'ריקון הסל';
        b.style.color = '#c62828';
        b.addEventListener('click', emptyTrash);
        head.append(t, b);
        libBody.appendChild(head);
      }
      if (tr.fs.length) { secTitle('תיקיות'); const g = grid('folders'); for (const f of tr.fs) folderCard(g, f, (a) => trashMenu(f, 'folders', a), (a) => trashMenu(f, 'folders', a)); }
      if (tr.ns.length) {
        secTitle('מחברות');
        const g = grid('nbs');
        for (const n of tr.ns) {
          const pg = n.pages.find((p) => p.id === n.last) || n.pages[0];
          pageCard(g, n, pg, n.name, 'נמחק ' + dayText(n.trashed), jobs, (a) => trashMenu(n, 'notebooks', a), (a) => trashMenu(n, 'notebooks', a));
        }
      }
      if (tr.ps.length) {
        secTitle('עמודים');
        const g = grid('nbs');
        for (const { nb, pg } of tr.ps) {
          const m = (a) => pageTrashMenu(nb, pg, a);
          pageCard(g, nb, pg, pg.title || 'עמוד ' + (pg.at + 1), nb.name + ' · נמחק ' + dayText(pg.del), jobs, m, m);
        }
      }
    } else if (libView === 'settings') renderSettings();
    fillThumbs(jobs, () => tok === libToken && !library.hidden);
  }

  // קובצי PDF: לשוניות (הוספתי / ייצאתי), מקובץ לפי תיקייה, החדש למעלה.
  // נוספו: הקשה = פתיחת המחברת בעמוד הראשון של הקובץ. יוצאו: הקשה = פתיחת הקובץ מההורדות
  let pdfTab = 'in';
  // המחברת של PDF שיוצא: לפי המזהה, ובקבצים ישנים (בלי מזהה) לפי השם, רק אם יש מחברת אחת כזאת
  function pdfOutNb(p, nbs) {
    if (p.nb) return nbs.find((n) => n.id === p.nb) || null;
    const name = String(p.name || ''), l = nbs.filter((n) => name === n.name || (name.startsWith(n.name) && /^-(עמוד\d+|\d+_עמודים)$/.test(name.slice(n.name.length))));
    return l.length === 1 ? l[0] : null;
  }
  function renderPdfs(tok) {
    const added = pdfAdded(), nbs = aliveNbs(), jobs = [];
    const seg = document.createElement('div');
    seg.className = 'seg pdf-seg';
    for (const [k, label] of [['in', 'הוספתי (' + added.length + ')'], ['out', 'ייצאתי (' + settings.pdfs.length + ')']]) {
      const b = document.createElement('button');
      b.textContent = label;
      b.classList.toggle('active', k === pdfTab);
      b.addEventListener('click', () => { if (pdfTab === k) return; pdfTab = k; renderLibrary(); libBody.scrollTop = 0; });
      seg.appendChild(b);
    }
    libBody.appendChild(seg);
    const items = pdfTab === 'in' ? added.map((o) => ({
      file: o.file, name: o.nb.name, at: o.at, nb: o.nb, pg: o.pg,
      sub: [o.nb.name, o.n === 1 ? 'עמוד ' + (o.i + 1) : 'עמודים ' + (o.i + 1) + '–' + (o.j + 1), dayText(o.at)],
      tap: () => { closeLibrary(); openPage(o.nb.id, o.pg.id); },
    })) : settings.pdfs.map((p) => {
      const nb = pdfOutNb(p, nbs), m = /-עמוד(\d+)$/.exec(String(p.name || ''));
      return {
        name: String(p.name || 'PDF'), at: +p.at || 0, nb, pg: nb && (nb.pages.find((g) => g.id === p.pg) || (!p.pg && m && nb.pages[m[1] - 1]) || nb.pages[0]),
        sub: [stampText(p.at), 'בתיקיית ההורדות'],
        tap: () => openSaved({ uri: p.uri, mime: 'application/pdf' }, 'view'),
      };
    });
    if (!items.length) { emptyMsg(pdfTab === 'in' ? 'עוד לא הוספת PDF.\nמוסיפים במחברת: ⋮ ← הוספת תמונה, PDF או מדבקה.' : 'עוד אין.\nכל PDF שתייצא באפליקציה בטאבלט יופיע כאן (30 האחרונים).'); return; }
    items.sort((a, b) => b.at - a.at);
    const groups = new Map(); // התיקייה עם הקובץ החדש ביותר ראשונה
    for (const x of items) {
      const f = x.nb && lib.folders.get(x.nb.parent), k = !x.nb ? '?' : f ? f.id : '';
      if (!groups.has(k)) groups.set(k, { f, title: f ? folderPath(f.id).map((q) => q.name).join(' › ') : x.nb ? 'בלי תיקייה' : 'אחר', list: [] });
      groups.get(k).list.push(x);
    }
    for (const { f, title, list } of groups.values()) {
      const h = document.createElement('div'), dot = document.createElement('span'), nm = document.createElement('span'), c = document.createElement('span');
      h.className = 'pdf-head'; dot.className = 'dot'; c.className = 'n';
      if (f) h.style.setProperty('--fc', fcolorOf(f));
      nm.textContent = title; c.textContent = list.length;
      h.append(dot, nm, c);
      const g = document.createElement('div');
      g.className = 'pdf-grid';
      for (const x of list) {
        const b = document.createElement('button'), th = document.createElement('span'), tx = document.createElement('span'), t = document.createElement('span'), s = document.createElement('span');
        b.className = 'pdf-row'; th.className = 'th'; tx.className = 'tx'; t.className = 't'; s.className = 'sub';
        if (x.pg) { const img = document.createElement('img'); img.alt = ''; th.appendChild(img); jobs.push([x.pg, img]); }
        else th.innerHTML = '<svg viewBox="0 0 24 24"><path d="' + ICONS.pdf + '"/></svg>';
        const show = (n) => { t.textContent = n.replace(/\.pdf$/i, '') || 'PDF'; };
        show(x.name); s.textContent = x.sub.filter(Boolean).join(' · ');
        tx.append(t, s); b.append(th, tx);
        b.addEventListener('click', x.tap);
        if (x.file) DB.getFile(x.file).then((r) => { if (tok === libToken && r && r.name) show(r.name); }).catch((err) => console.error(err));
        g.appendChild(b);
      }
      libBody.append(h, g);
    }
    fillThumbs(jobs, () => tok === libToken && !library.hidden);
  }

  function renderSettings() {
    const card = (rows) => {
      const c = document.createElement('div');
      c.className = 'set-card';
      for (const r of rows) c.appendChild(r);
      libBody.appendChild(c);
    };
    const row = (label, sub, right) => {
      const r = document.createElement('div');
      r.className = 'set-row';
      const l = document.createElement('div');
      l.textContent = label;
      if (sub) { const s = document.createElement('div'); s.className = 'sub'; s.textContent = sub; l.appendChild(s); }
      r.append(l, right);
      return r;
    };
    const pill = (t, fn) => { const b = document.createElement('button'); b.className = 'pill'; b.textContent = t; b.addEventListener('click', fn); return b; };
    const sw = document.createElement('button');
    sw.className = 'switch' + (settings.dark ? ' on' : '');
    sw.setAttribute('aria-label', 'מצב כהה');
    sw.addEventListener('click', () => { settings.dark = !settings.dark; saveSettings(); applyDark(); renderLibrary(); });
    secTitle('מראה');
    card([row('מצב כהה', 'גם הדף וגם הספרייה כהים', sw)]);
    secTitle('גיבוי');
    const bs = backupState();
    card([
      row('גיבוי כל המחברות לקובץ', bs.last ? 'גובה לאחרונה: ' + stampText(bs.last) : 'עוד לא גיבית', pill('גיבוי עכשיו', () => exportBackup({}))),
      row('שחזור מקובץ גיבוי', 'מוסיף מהקובץ, לא מוחק את מה שכבר כאן', pill('בחירת קובץ', () => restoreFile.click())),
    ]);
    const note = document.createElement('div');
    note.className = 'lib-empty';
    note.style.padding = '18px 4px'; note.style.textAlign = 'right'; note.style.fontSize = '14px';
    note.textContent = 'קובץ הגיבוי נשמר בתיקיית ההורדות של הטאבלט. לגיבוי אוטומטי: Google Drive למטה.';
    libBody.appendChild(note);
    secTitle('Google Drive');
    const d = settings.drive;
    if (!DRIVE_CLIENT_ID) {
      card([row('גיבוי ל-Google Drive', 'עוד לא הוגדר באפליקציה', document.createElement('span'))]);
    } else if (!d.on) {
      card([ // באפליקציה לאנדרואיד Google חוסמת התחברות במייל (דף לבן), לכן שם רק הדבקת קוד
        ...(inkRec() ? [] : [row('גיבוי אוטומטי ל-Google Drive', 'הגיבויים נשמרים בתיקייה "' + DRIVE_FOLDER + '". האפליקציה רואה רק את הקבצים שלה.', pill('חיבור', driveConnect))]),
        row('חיבור קבוע (בלי להתחבר שוב)', 'הדבקת קוד החיבור מהסקריפט שלי ב-Google', pill('הדבקת קוד', drivePasteLink)),
        row('שחזור מגיבוי ב-Drive', 'מוסיף מהגיבוי, לא מוחק את מה שכבר כאן', pill('בחירה', driveRestore)),
      ]);
    } else {
      const st = row('מחובר' + (d.email ? ': ' + d.email : '') + (scriptCfg() ? ' · חיבור קבוע' : ''), driveStatusText(), pill('גיבוי עכשיו', () => driveNow()));
      if (drv.state === 'auth' || drv.state === 'retry') { st.querySelector('.sub').style.color = '#c62828'; st.firstChild.onclick = driveTapNote; }
      const asw = document.createElement('button');
      asw.className = 'switch' + (d.manual ? '' : ' on');
      asw.setAttribute('aria-label', 'גיבוי אוטומטי');
      asw.addEventListener('click', () => { d.manual = !d.manual; saveSettings(); renderLibrary(); if (!d.manual) driveAuto(true); });
      card([
        st,
        row('גיבוי אוטומטי', d.manual ? 'כבוי: מגבים רק בלחיצה על "גיבוי עכשיו"' : 'כשיש שינויים, ובכל פתיחה של הספרייה', asw),
        row('הקלטות ב-Drive', (() => {
          let all = 0, up = 0;
          // לפי הקלטות (כמו ברשימה), לא לפי חלקים: הקלטה ארוכה/עם השהיה = כמה חלקים
          for (const nb of lib.notebooks.values()) { if (nb.trashed || !(nb.recs || []).length) continue; for (const g of recGroups(nb)) { all++; if (g.every((m) => d.aud[m.id])) up++; } }
          return all ? up + ' מתוך ' + all + ' עלו (כל הקלטה עולה פעם אחת, הגיבויים רק מפנים אליה)' : 'אין הקלטות';
        })(), document.createElement('span')),
        row('שחזור מגיבוי ב-Drive', 'מוסיף מהגיבוי, לא מוחק את מה שכבר כאן', pill('בחירה', driveRestore)),
        ...(scriptCfg() ? [] : [row('חיבור קבוע (בלי להתחבר שוב)', 'הדבקת קוד החיבור מהסקריפט שלי ב-Google', pill('הדבקת קוד', drivePasteLink))]),
        row('ניתוק מ-Google Drive', 'הגיבוי האוטומטי ייפסק', pill('ניתוק', driveDisconnect)),
      ]);
      const n2 = document.createElement('div');
      n2.className = 'lib-empty';
      n2.style.padding = '18px 4px'; n2.style.textAlign = 'right'; n2.style.fontSize = '14px';
      n2.textContent = d.manual ? 'הגיבוי האוטומטי כבוי. בלי אינטרנט, גיבוי שנעשה בלחיצה נשמר בטאבלט ועולה כשהאינטרנט חוזר. ב-Drive נשמרים 15 הגיבויים האחרונים.' : 'גיבוי אוטומטי כשיש שינויים (עד פעם ב-10 דקות, רק כשלא כותבים), ובכל פתיחה של הספרייה. בלי אינטרנט הגיבוי נשמר בטאבלט ועולה כשהאינטרנט חוזר. ב-Drive נשמרים 15 הגיבויים האחרונים.';
      libBody.appendChild(n2);
    }
    secTitle('Gemini');
    const au = settings.ai.auto;
    card([row('מודל ראשי', aiModel() + (settings.ai.model.trim() ? ' (ידני)' : ' (אוטומטי)') +
      (au.at ? ' · מודל חדש נבדק ' + stampText(au.at) : ''), pill('שינוי', async () => {
      const r = await dialog({ title: 'שם המודל של Gemini\n(ריק = אוטומטי: המודל המהיר החדש ביותר, נבדק פעם בשבוע)', input: settings.ai.model, placeholder: au.main || GEMINI_MODEL, ok: 'שמירה' });
      if (!r) return;
      settings.ai.model = r.text.replace(/[^\w.\-]/g, '').slice(0, 60);
      saveSettings(); renderLibrary();
    })), row('כשנגמרת המכסה', 'מודל קל: ' + liteModel() + ' · תמלול: Whisper (Groq)', document.createElement('span')),
    row('בדיקת מודל חדש עכשיו', 'בודק ב-Google אם יצא מודל חדש יותר שעונה מהר', pill('בדיקה', async () => {
      if (!scriptCfg()) { info(aiErrText(aiErr('noscript'))); return; }
      const before = aiModel() + '|' + liteModel();
      toast('בודק…');
      await aiAutoCheck(true);
      if (!library.hidden && libView === 'settings') renderLibrary();
      toast(aiModel() + '|' + liteModel() === before ? 'אין מודל חדש יותר שעובד' : 'עודכן ל-' + aiModel() + ' / ' + liteModel());
    }))]);
    secTitle('אודות');
    card([row('המחברת שלי', '', Object.assign(document.createElement('span'), { textContent: ($('#verLabel') || {}).textContent || '' })),
      row('קצב העט', paceText(), document.createElement('span'))]);
  }

  // שורה לכל נפילה בקצב: מתי, כמה נקודות בשנייה (מתוך הרגיל), דקות מאז הפתיחה, זמן ציור ועיכוב במילישניות
  function paceText() {
    const cur = pace.last.length >= 5 ? 'רגיל בפתיחה הזו: ' + Math.round(pace.best) + ' נקודות בשנייה. ' : '';
    const log = paceLog();
    if (!log.length) return cur + 'לא נרשמו האטות.';
    return cur + 'האטות: ' + log.slice(0, 4).map((r) => stampText(r.at) + ' (' + r.hz + ' מתוך ' + r.best + ', אחרי ' + r.up + ' דק\', ציור ' + r.work + ', עיכוב ' + r.lag + (r.rec ? ', בהקלטה' : '') + ')').join(' · ');
  }

  // ----- פעולות -----
  async function askName(title, def, ok) {
    const r = await dialog({ title, input: def, ok });
    return r && r.text.trim() ? r.text.trim().slice(0, 80) : null;
  }
  async function moveItem(item, store) {
    const banned = store === 'folders' ? new Set([item.id, ...descFolders(item.id)]) : new Set();
    const list = [{ label: 'ספרייה (ראשי)', value: '' }];
    for (const f of aliveFolders().sort(byName)) {
      if (!banned.has(f.id)) list.push({ label: folderPath(f.id).map((x) => x.name).join(' › '), value: f.id });
    }
    const to = await dialog({ title: 'העברה אל', list });
    if (to === null || to === undefined || to === item.parent) return;
    item.parent = to;
    saveRec(store, item);
    renderLibrary();
    toast('הועבר');
  }
  async function folderMenu(f, anchor) {
    const a = await popMenu(anchor, [
      { label: 'שינוי שם', icon: 'rename', value: 'ren' }, { label: 'שינוי צבע', icon: 'cover', value: 'color' },
      { label: 'העברה לתיקייה אחרת', icon: 'move', value: 'move' }, { label: 'שכפול', icon: 'copy', value: 'dup' },
      { label: 'גיבוי התיקייה לקובץ', icon: 'backup', value: 'backup' }, '-',
      { label: 'מחיקה', icon: 'del', value: 'del', danger: true }], f.name);
    if (a === 'ren') {
      const n = await askName('שם התיקייה', f.name, 'שמירה');
      if (n) { f.name = n; saveRec('folders', f); renderLibrary(); }
    } else if (a === 'color') {
      const r = await dialog({ title: 'צבע התיקייה', covers: FCOLORS, coverVal: fcolorOf(f), ok: 'שמירה' });
      if (r && r.cover) { f.color = r.cover; saveRec('folders', f); renderLibrary(); }
    } else if (a === 'move') moveItem(f, 'folders');
    else if (a === 'dup') { await duplicateFolder(f); }
    else if (a === 'backup') exportBackup({ folder: f.id });
    else if (a === 'del') {
      const n = nbsUnder(f.id).length;
      const msg = 'להעביר את התיקייה "' + f.name + '" לסל המחזור?\n' + (n ? 'יש בה ' + nbCountText(n) + '. ' : 'התיקייה ריקה. ') + 'אפשר לשחזר מהסל.';
      if (!await dialog({ title: msg, ok: 'העברה לסל', danger: true })) return;
      f.trashed = Date.now();
      saveRec('folders', f);
      afterTrash();
      toast('התיקייה הועברה לסל המחזור');
    }
  }
  async function notebookMenu(nb, anchor) {
    const lk = linkedNbs(nb).length > 0;
    const a = await popMenu(anchor, [
      { label: 'שינוי שם', icon: 'rename', value: 'ren' }, { label: 'שינוי צבע', icon: 'cover', value: 'color' },
      { label: 'העברה לתיקייה אחרת', icon: 'move', value: 'move' }, { label: 'שכפול', icon: 'copy', value: 'dup' },
      { label: lk ? 'חיבור לעוד מחברת' : 'חיבור למחברת אחרת', icon: 'link', value: 'link' }, ...(lk ? [{ label: 'ניתוק מהמחברות המחוברות', icon: 'unlink', value: 'unlink' }] : []),
      { label: 'גיבוי המחברת לקובץ', icon: 'backup', value: 'backup' }, { label: 'ייצוא ל-PDF', icon: 'pdf', value: 'pdf' }, '-',
      { label: 'מחיקה', icon: 'del', value: 'del', danger: true }], nb.name);
    if (a === 'pdf') { exportPdf(nb.pages.slice(), nb.name); return; }
    if (a === 'link') { linkNotebook(nb); return; }
    if (a === 'unlink') { unlinkNotebook(nb); return; }
    if (a === 'ren') {
      const n = await askName('שם המחברת', nb.name, 'שמירה');
      if (n) { nb.name = n; saveRec('notebooks', nb); renderLibrary(); updatePageUI(); }
    } else if (a === 'color') {
      const r = await dialog({ title: 'צבע המחברת', covers: COVERS, coverVal: coverOf(nb), ok: 'שמירה' });
      if (r && r.cover) { nb.cover = r.cover; saveRec('notebooks', nb); renderLibrary(); }
    } else if (a === 'move') moveItem(nb, 'notebooks');
    else if (a === 'dup') {
      try { await copyNotebook(nb, nb.parent, ' (עותק)'); toast('המחברת שוכפלה'); } catch (err) { console.error(err); info('השכפול לא הצליח. אפשר לנסות שוב.'); }
      renderLibrary();
    } else if (a === 'backup') exportBackup({ nb: nb.id });
    else if (a === 'del') {
      nb.trashed = Date.now();
      saveRec('notebooks', nb);
      afterTrash();
      toast('המחברת הועברה לסל המחזור');
    }
  }
  // אם המחברת הפתוחה עברה לסל: פותחים מחברת אחרת
  function afterTrash() {
    if (split && !nbAlive(split.nb)) closeSplit();
    if (curNb && !nbAlive(curNb)) {
      flushLive(); clearSelection(); saveCurThumb();
      curNb = null; curPage = null;
      openLatest();
    }
    renderLibrary();
  }
  async function trashMenu(item, store, anchor) {
    const a = await popMenu(anchor || libBody, [
      { label: 'שחזור', icon: 'restore', value: 'r' }, '-',
      { label: 'מחיקה סופית', icon: 'del', value: 'd', danger: true }], item.name);
    if (a === 'r') {
      item.trashed = 0;
      if (item.parent && !(lib.folders.has(item.parent) && folderAlive(item.parent))) item.parent = '';
      saveRec(store, item);
      renderLibrary();
      toast('שוחזר');
    } else if (a === 'd') {
      if (store === 'folders') {
        const set = new Set([item.id, ...descFolders(item.id)]);
        const n = [...lib.notebooks.values()].filter((x) => set.has(x.parent)).length;
        if (!await dialog({ title: 'למחוק לצמיתות את התיקייה "' + item.name + '"' + (n ? ' ואת ' + nbCountText(n) + ' שבתוכה' : '') + '?\nאי אפשר לשחזר אחרי זה.', ok: 'מחיקה סופית', danger: true })) return;
        await purgeFolder(item);
      } else {
        if (!await dialog({ title: 'למחוק לצמיתות את המחברת "' + item.name + '"?\nאי אפשר לשחזר אחרי זה.', ok: 'מחיקה סופית', danger: true })) return;
        await purgeNotebooks([item]);
      }
      renderLibrary();
    }
  }
  async function pageTrashMenu(nb, pg, anchor) {
    const a = await popMenu(anchor, [
      { label: 'שחזור', icon: 'restore', value: 'r' }, '-',
      { label: 'מחיקה סופית', icon: 'del', value: 'd', danger: true }], pg.title || nb.name + ' · עמוד ' + (pg.at + 1));
    if (!a || !(nb.ptrash || []).includes(pg)) return;
    if (a === 'r') {
      nb.ptrash = nb.ptrash.filter((p) => p !== pg);
      nb.pages.splice(Math.min(pg.at, nb.pages.length), 0, pg);
      delete pg.del; delete pg.at;
      nb.updated = Date.now();
      saveRec('notebooks', nb);
      if (nb === curNb) { updatePageUI(); requestRender(); }
      toast('העמוד חזר ל"' + nb.name + '"');
    } else {
      if (!await dialog({ title: 'למחוק את העמוד לצמיתות?\nאי אפשר לשחזר אחרי זה.', ok: 'מחיקה סופית', danger: true })) return;
      await purgePages([{ nb, pg }]);
    }
    renderLibrary();
  }
  async function purgePages(list) {
    if (!list.length) return;
    const nbs = [...new Set(list.map((x) => x.nb))], ids = new Set(list.map((x) => x.pg.id));
    for (const nb of nbs) { nb.ptrash = nb.ptrash.filter((p) => !ids.has(p.id)); nb.updated = Date.now(); }
    await persist(() => DB.putRecs('notebooks', nbs));
    persist(() => DB.delPages([...ids]));
    for (const id of ids) { histories.delete(id); setThumbUrl(id, null); }
    gcFiles();
  }
  async function emptyTrash() {
    const tr = trashItems();
    if (!tr.n) return;
    if (!await dialog({ title: 'לרוקן את סל המחזור?\n' + (tr.n === 1 ? 'פריט אחד יימחק' : tr.n + ' פריטים יימחקו') + ' לצמיתות.', ok: 'ריקון הסל', danger: true })) return;
    for (const f of tr.fs) await purgeFolder(f);
    await purgeNotebooks(tr.ns.filter((n) => lib.notebooks.has(n.id)));
    await purgePages(tr.ps);
    renderLibrary();
  }
  async function purgeFolder(f) {
    const fids = [f.id, ...descFolders(f.id)], set = new Set(fids);
    const nbs = [...lib.notebooks.values()].filter((n) => set.has(n.parent));
    for (const id of fids) { lib.folders.delete(id); persist(() => DB.delRec('folders', id)); }
    await purgeNotebooks(nbs);
  }
  async function purgeNotebooks(list) {
    if (!list.length) return;
    const hasCur = list.includes(curNb);
    if (hasCur) { flushLive(); clearSelection(); pageDirty = false; }
    const pages = [];
    for (const nb of list) {
      lib.notebooks.delete(nb.id);
      persist(() => DB.delRec('notebooks', nb.id));
      for (const p of allPages(nb)) pages.push(p.id);
    }
    persist(() => DB.delPages(pages));
    for (const p of pages) { histories.delete(p); setThumbUrl(p, null); }
    gcFiles();
    if (hasCur) { curNb = null; curPage = null; await openLatest(); }
  }
  // קובצי PDF שאף עמוד (גם בסל) כבר לא משתמש בהם נמחקים
  // הרשימה נבנית רק כשמגיע התור (ולא לפניו); pdfPin = קובץ באמצע ייבוא / שכפול, שעוד אין מחברת שמפנה אליו
  function gcFiles() {
    persist(async () => {
      const all = await DB.fileIds(), used = new Set(pdfPin), pids = new Set(), recIds = new Set(pdfPin);
      for (const nb of lib.notebooks.values()) {
        for (const p of allPages(nb)) { pids.add(p.id); if (p.bg) used.add(p.bg.file); }
        for (const m of nb.recs || []) recIds.add(m.id);
      }
      const ids = all.filter((id) => {
        const s = String(id);
        if (s.startsWith('outbox:') || s.startsWith('stk:')) return false; // תיבת יציאה, מדבקות
        if (s.startsWith('undo:')) return !pids.has(s.slice(5)); // היסטוריית ביטול של עמוד שנמחק סופית
        if (s.startsWith('recpart:')) return false; // הקלטה באמצע (או שלא אוחדה): מטופל ב-recRecover
        if (s.startsWith('rec:')) return !recIds.has(s); // הקלטה של מחברת שנמחקה סופית
        return !used.has(id);
      });
      if (ids.length) await DB.delFiles(ids);
      for (const id of ids) dropPdf(id);
    });
  }

  // ----- שכפול -----
  async function copyPage(pg) { // עותק של עמוד עם כל התוכן (העמוד עצמו עוד לא שייך לאף מחברת)
    const np = { id: uid(), type: pg.type };
    if (pg.gs) np.gs = pg.gs;
    if (pg.title) np.title = pg.title;
    if (pg.note) np.note = pg.note;
    if (pg.grow) np.grow = true;
    if (pg.inf) np.inf = true;
    if (pg.w) np.w = pg.w;
    if (pg.h) np.h = pg.h;
    if (pg.bg) np.bg = Object.assign({}, pg.bg); // אותו קובץ PDF, משותף
    const src = await pageData(pg.id);
    const recs = src.strokes.map((s) => ({ id: newId(), page: np.id, type: s.type, color: s.color, size: s.size, t: s.t, g: s.g, shape: s.shape, pts: Float32Array.from(s.pts) }));
    if (recs.length) await persist(() => DB.putStrokeRecs(recs));
    const irecs = src.images.map((im) => Object.assign(imgRec(im), { id: newId(), page: np.id }));
    if (irecs.length) await persist(() => DB.putImgRecs(irecs));
    return np;
  }
  async function copyNotebook(nb, parent, suffix) {
    flushLive();
    await saveChain;
    const now = Date.now(), pages = [];
    for (const pg of nb.pages) pages.push(await copyPage(pg));
    const copy = { id: uid(), name: (nb.name + suffix).slice(0, 90), parent, cover: nb.cover, created: now, updated: now, pages, last: pages[0].id };
    const recs = [];
    for (const m of nb.recs || []) { // הקלטות: עותק של הקול, אותם זמנים (כדי שהקשה על הכתב תנגן גם בעותק)
      const blob = await recBlob(m.id);
      if (!blob) continue;
      const nm = Object.assign({}, m, { id: 'rec:' + uid() });
      delete nm.trq; // התמלול עצמו (אם יש) מועתק; תור לא
      pdfPin.add(nm.id);
      await persist(() => DB.putFile({ id: nm.id, blob }));
      recs.push(nm);
    }
    if (recs.length) copy.recs = recs;
    await persist(() => DB.putRec('notebooks', copy));
    lib.notebooks.set(copy.id, copy);
    for (const m of recs) pdfPin.delete(m.id);
    return copy;
  }
  async function copyFolderTree(f, parent, suffix) {
    const nf = { id: uid(), name: (f.name + suffix).slice(0, 90), parent, color: f.color, created: Date.now() };
    await persist(() => DB.putRec('folders', nf));
    lib.folders.set(nf.id, nf);
    for (const c of [...lib.folders.values()].filter((x) => x.parent === f.id && !x.trashed)) await copyFolderTree(c, nf.id, '');
    for (const n of [...lib.notebooks.values()].filter((x) => x.parent === f.id && !x.trashed)) await copyNotebook(n, nf.id, '');
    return nf;
  }
  async function duplicateFolder(f) {
    toast('משכפל…');
    try { await copyFolderTree(f, f.parent, ' (עותק)'); toast('התיקייה שוכפלה'); }
    catch (err) { console.error(err); info('השכפול לא הצליח. אפשר לנסות שוב.'); }
    renderLibrary();
  }

  async function newFolderDialog() {
    const r = await dialog({ title: 'תיקייה חדשה', input: '', placeholder: 'שם התיקייה', covers: FCOLORS, coverVal: FCOLORS[Math.floor(Math.random() * FCOLORS.length)], ok: 'יצירה' });
    if (!r) return;
    const f = { id: uid(), name: r.text.trim().slice(0, 80) || 'תיקייה חדשה', parent: libView === 'folder' ? libFolder : '', color: r.cover, created: Date.now() };
    lib.folders.set(f.id, f);
    saveRec('folders', f);
    if (libQuery) go(libView, libFolder); else renderLibrary();
  }
  async function newNotebookDialog() {
    const r = await dialog({
      title: 'מחברת חדשה', input: '', placeholder: 'שם המחברת', ok: 'יצירה',
      covers: COVERS, coverVal: COVERS[Math.floor(Math.random() * COVERS.length)],
      paper: true, paperVal: curType || 'grid',
    });
    if (!r) return;
    const nb = newNotebook(r.text.trim().slice(0, 80) || 'מחברת ללא שם', libView === 'folder' ? libFolder : '', r.paper || 'grid');
    nb.cover = r.cover;
    saveRec('notebooks', nb);
    closeLibrary();
    openPage(nb.id, nb.pages[0].id);
  }

  // ----- גיבוי לקובץ (עם בדיקה שהקובץ שלם) -----
  function fileStamp() {
    const d = new Date(), p = (n) => String(n).padStart(2, '0');
    return d.getFullYear() + '-' + p(d.getMonth() + 1) + '-' + p(d.getDate()) + '_' + p(d.getHours()) + p(d.getMinutes());
  }
  // שם קובץ בטוח: בלי מירכאות, גרש, לוכסנים וסימנים שמערכת הקבצים לא אוהבת
  const safeName = (s) => (String(s).replace(/["'׳״`\\/:*?<>|\s]+/g, '_').replace(/^_+|_+$/g, '').slice(0, 40) || 'מחברת');
  let backupBusy = false;
  // scope: {} = הכול, { nb } = מחברת אחת, { folder } = תיקייה עם כל מה שבתוכה
  async function exportBackup(scope) {
    if (backupBusy) { toast('גיבוי אחר בהכנה עכשיו. אפשר לנסות שוב בעוד כמה שניות'); return; }
    backupBusy = true;
    let failed = false, saved = null, old = false;
    try {
      toast('מכין גיבוי…');
      const { blob, name } = await buildBackup(scope);
      saved = await saveOut(blob, 'machberet-' + safeName(name) + '-' + fileStamp() + '.json');
      if (!scope.nb && !scope.folder) { settings.lastBackup = Date.now(); saveSettings(); }
      toast('הגיבוי נבדק ונשמר בתיקיית ההורדות ✓');
      if (!library.hidden) renderLibrary();
    } catch (err) {
      console.error(err);
      failed = true; old = !!err.old;
    } finally { backupBusy = false; }
    if (old) { info(OLD_APK); return; }
    if (saved) savedDialog(saved, 'הגיבוי נבדק ונשמר בתיקיית ההורדות ✓');
    if (failed && await dialog({ title: 'הגיבוי לא הצליח.\nשום דבר לא נמחק או השתנה.', ok: 'נסה שוב' })) exportBackup(scope);
  }
  // בונה קובץ גיבוי ובודק אותו (קורא אותו בחזרה). זורק שגיאה אם משהו לא שלם.
  // audRef (רק לגיבוי ל-Drive): הקול של הקלטה שהסתיימה לא נכנס לקובץ, רק הפניה (id + גודל). הקול עצמו עולה
  // ל-Drive פעם אחת כקובץ נפרד (driveAudios). בלי זה כל גיבוי היה מעלה את כל ההקלטות מחדש (~19MB לשעה × 15 גיבויים).
  // stop (רק בגיבוי האוטומטי): חזרו לכתוב → עוצרים (PAUSED) ומנסים שוב בהפסקה הבאה, במקום לתקוע את הכתיבה
  const PAUSED = new Error('paused');
  async function buildBackup(scope, audRef, stop) {
    const chk = () => { if (stop && stop()) throw PAUSED; };
    {
      chk();
      flushLive();
      await saveCurThumb();
      await saveChain;
      let folders = [...lib.folders.values()], nbs = [...lib.notebooks.values()], name = 'הכול';
      if (scope.nb) {
        nbs = nbs.filter((n) => n.id === scope.nb); folders = [];
        name = nbs.length ? nbs[0].name : 'מחברת';
      } else if (scope.folder) {
        const set = new Set([scope.folder, ...descFolders(scope.folder)]);
        folders = folders.filter((f) => set.has(f.id));
        nbs = nbs.filter((n) => set.has(n.parent));
        const f = lib.folders.get(scope.folder);
        name = f ? f.name : 'תיקייה';
      }
      const r2 = (v) => Math.round(v * 100) / 100;
      const parts = ['{"app":"machberet","version":2,"exported":' + JSON.stringify(new Date().toISOString()) +
        ',"folders":' + JSON.stringify(folders) + ',"notebooks":' + JSON.stringify(nbs) + ',"strokes":['];
      let count = 0, icount = 0, fcount = 0;
      const fileIds = new Set();
      for (const nb of nbs) {
        for (const pg of allPages(nb)) { // (גם עמודים שבסל)
          chk();
          if (pg.bg) fileIds.add(pg.bg.file);
          for (const s of await DB.load(pg.id)) {
            parts.push((count ? ',' : '') + JSON.stringify({ id: s.id, page: s.page, type: s.type, color: s.color, size: s.size, t: s.t, g: s.g, shape: s.shape, pts: Array.from(s.pts, r2) }));
            count++;
          }
        }
      }
      // תמונות וקובצי PDF: התוכן עצמו בתוך הקובץ (base64), כדי שהגיבוי יהיה שלם
      parts.push('],"images":[');
      for (const nb of nbs) {
        for (const pg of allPages(nb)) {
          for (const r of await DB.loadImgs(pg.id)) {
            chk();
            const o = imgRec(makeImg(r));
            delete o.blob;
            o.data = await blobB64(r.blob);
            parts.push((icount ? ',' : '') + JSON.stringify(o));
            icount++;
          }
        }
      }
      parts.push('],"files":[');
      for (const id of fileIds) {
        chk();
        const r = await DB.getFile(id);
        if (!r || !r.blob) continue;
        parts.push((fcount ? ',' : '') + JSON.stringify({ id, name: r.name || '', mime: r.blob.type || 'application/pdf', data: await blobB64(r.blob) }));
        fcount++;
      }
      // הקלטות (גם הקלטה שעדיין פעילה: מה שנשמר עד עכשיו)
      parts.push('],"audio":[');
      let acount = 0;
      const refs = [];
      for (const nb of nbs) {
        for (const m of nb.recs || []) {
          const b = await recBlob(m.id);
          if (!b) continue;
          const mime = b.type || m.mime || 'audio/webm';
          if (audRef && !isLive(m)) {
            refs.push({ id: m.id, size: b.size, mime });
            parts.push((acount ? ',' : '') + JSON.stringify({ id: m.id, mime, ref: 1, size: b.size }));
          } else parts.push((acount ? ',' : '') + JSON.stringify({ id: m.id, mime, data: await blobB64(b) }));
          acount++;
        }
      }
      // מדבקות: רק בגיבוי של הכול
      parts.push('],"stickers":[');
      let scount = 0;
      for (const s of scope.nb || scope.folder ? [] : await loadStk()) {
        const items = [];
        for (const k of s.items) {
          if (k.img) { const o = Object.assign({}, k, { data: await blobB64(k.blob) }); delete o.blob; items.push(o); }
          else items.push(Object.assign({}, k, { pts: Array.from(k.pts, r2) }));
        }
        parts.push((scount ? ',' : '') + JSON.stringify(Object.assign({}, s, { items })));
        scount++;
      }
      parts.push(']}');
      chk();
      const blob = new Blob(parts, { type: 'application/json' });
      // בדיקה: קוראים את הקובץ בחזרה ומוודאים שהכול שם
      const back = validateBackup(await parseBackupOffThread(blob));
      if (!back || back.nbs.length !== nbs.length || back.folders.length !== folders.length || back.recs.length !== count ||
        back.imgs.length !== icount || back.files.length !== fcount || back.auds.length !== acount || back.stks.length !== scount ||
        back.nbs.some((n, i) => n.name !== nbs[i].name || n.pages.length !== nbs[i].pages.length || (n.ptrash || []).length !== (nbs[i].ptrash || []).length)) throw new Error('verify');
      return { blob, name, refs };
    }
  }

  // ----- שחזור: קודם בודקים את כל הקובץ, ורק אז כותבים (בפעולה אחת) -----
  const STROKE_TYPES = ['felt', 'fountain', 'fine', 'brush', 'pencil', 'hl', 'tape'];
  const str = (v, def) => (v === undefined || v === null ? def : String(v)).slice(0, 200);
  // בדיקת הגיבוי ב-Worker (ברקע): קריאת ה-JSON ופענוח כל ה-base64 של PDF ותמונות כבדים, ובמסך הראשי זה תוקע.
  // ה-Worker בודק שה-base64 תקין ומחזיר את הגיבוי בלי התוכן הכבד, וכאן רצה אותה בדיקת מבנה כמו קודם.
  const PARSE_SRC = 'onmessage=async(e)=>{try{const d=JSON.parse(await e.data.text());' +
    'for(const x of [].concat(d.images||[],d.files||[],d.audio||[])){if(x&&typeof x.data==="string"){atob(x.data);x.data="";}}' +
    'postMessage({d});}catch(err){postMessage({bad:1});}};';
  async function parseBackupOffThread(blob) {
    let w = null, url = '';
    try {
      url = URL.createObjectURL(new Blob([PARSE_SRC], { type: 'text/javascript' }));
      w = new Worker(url);
    } catch (e) { if (url) URL.revokeObjectURL(url); return JSON.parse(await blob.text()); } // אין Worker: כמו קודם
    try {
      return await new Promise((res, rej) => {
        w.onmessage = (e) => res(e.data.bad ? null : e.data.d);
        w.onerror = (e) => rej(e);
        w.postMessage(blob);
      });
    } catch (e) {
      return JSON.parse(await blob.text());
    } finally { w.terminate(); URL.revokeObjectURL(url); }
  }
  function blobB64(b) {
    return new Promise((res, rej) => {
      const r = new FileReader();
      r.onload = () => res(String(r.result).split(',')[1] || '');
      r.onerror = () => rej(r.error);
      r.readAsDataURL(b);
    });
  }
  function b64Blob(s, type) {
    const bin = atob(s), u = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) u[i] = bin.charCodeAt(i);
    return new Blob([u], { type });
  }
  const fin = (v) => typeof v === 'number' && isFinite(v);
  // קריאת פריט אחד מהגיבוי: מחזיר רשומה נקייה, או null אם הוא פגום
  function readImg(m) { // (base64 פגום: זורק שגיאה)
    if (!m || !fin(m.id) || typeof m.page !== 'string' || typeof m.data !== 'string') return null;
    const isNew = fin(m.cx); // חדש: מרכז + גודל + זווית; ישן: מלבן + סיבוב ברבעים
    const nums = isNew ? [m.cx, m.cy, m.iw, m.ih] : [m.x, m.y, m.w, m.h];
    if (!nums.every(fin) || !(nums[2] > 0 && nums[3] > 0)) return null;
    const crop = Array.isArray(m.crop) && m.crop.length === 4 && m.crop.every(fin) ? m.crop : [0, 0, 1, 1];
    const mime = typeof m.mime === 'string' ? m.mime : 'image/png';
    const r = { id: m.id, page: m.page, blob: b64Blob(m.data, mime), mime, crop };
    if (typeof m.g === 'string') r.g = m.g;
    // טקסט מוקלד / כתב שהומר: הפרטים לעריכה ול"חזרה לכתב" (בלי זה, אחרי שחזור זו רק תמונה)
    const k = m.ink;
    if (k && typeof k === 'object' && typeof k.text === 'string' && Array.isArray(k.strokes) && k.box && typeof k.box === 'object' &&
      (k.typed === undefined || (k.typed && typeof k.typed === 'object'))) r.ink = k;
    if (isNew) Object.assign(r, { cx: m.cx, cy: m.cy, iw: m.iw, ih: m.ih, ang: fin(m.ang) ? m.ang : 0 });
    else Object.assign(r, { x: m.x, y: m.y, w: m.w, h: m.h, rot: [0, 90, 180, 270].includes(m.rot) ? m.rot : 0 });
    return imgRec(makeImg(r));
  }
  function readStroke(s) {
    if (!s || typeof s.id !== 'number' || !isFinite(s.id) || typeof s.page !== 'string' || !Array.isArray(s.pts) ||
      s.pts.length < 3 || s.pts.length % 3) return null;
    for (const v of s.pts) if (typeof v !== 'number' || !isFinite(v)) return null;
    const r = { id: s.id, page: s.page, type: STROKE_TYPES.includes(s.type) ? s.type : 'fountain', color: typeof s.color === 'string' ? s.color : '#000000', size: +s.size || 2.5, pts: Float32Array.from(s.pts) };
    if (fin(s.t)) r.t = s.t;
    if (typeof s.g === 'string') r.g = s.g;
    if (validShape(s.shape)) r.shape = { k: s.shape.k, p: s.shape.p.slice() };
    return r;
  }
  function readPage(p) {
    if (!p || typeof p.id !== 'string' || !p.id) return null;
    const np = { id: p.id, type: PAPER_TYPES.includes(p.type) ? p.type : 'grid' };
    if (p.fav) np.fav = true;
    if (typeof p.title === 'string' && p.title.trim()) np.title = p.title.trim().slice(0, 80);
    if (typeof p.note === 'string' && p.note.trim()) np.note = p.note.trim().slice(0, 400);
    if (p.grow) np.grow = true;
    if (validGs(p.gs)) np.gs = +p.gs;
    // עמוד PDF: הפניה לקובץ (שנמצא בגיבוי, או כבר כאן)
    if (p.bg) {
      const b = p.bg;
      if (typeof b.file !== 'string' || !Number.isInteger(b.n) || b.n < 1 || !(b.h > 0) || !fin(b.h)) return null;
      np.bg = { file: b.file, n: b.n, h: b.h };
    }
    if (+p.h > baseH(np)) np.h = +p.h;
    if (!np.bg && p.inf) np.inf = true;
    if (!np.bg && fin(+p.w) && +p.w > PAGE_W0 && +p.w < 1e6) np.w = +p.w;
    if (fin(+p.sx) && +p.sx) np.sx = +p.sx;
    if (fin(+p.sy) && +p.sy) np.sy = +p.sy;
    return np;
  }
  function validateBackup(data) {
    if (!data || data.app !== 'machberet' || !Array.isArray(data.notebooks) || !Array.isArray(data.strokes)) return null;
    if (data.folders !== undefined && !Array.isArray(data.folders)) return null;
    if ((data.images !== undefined && !Array.isArray(data.images)) || (data.files !== undefined && !Array.isArray(data.files))) return null;
    if (data.audio !== undefined && !Array.isArray(data.audio)) return null;
    const folders = [], nbs = [], recs = [], pages = [], imgs = [], files = [], auds = [], stks = [];
    try {
      for (const s of Array.isArray(data.stickers) ? data.stickers : []) {
        if (!s || typeof s.id !== 'string' || !s.id.startsWith('stk:') || !Array.isArray(s.items) || !s.items.length ||
          !Array.isArray(s.poly) || s.poly.length < 6 || s.poly.length % 2 || !s.poly.every(fin) || !fin(s.cx) || !fin(s.cy)) return null;
        const items = s.items.map((k) => {
          const r = k && (k.img ? readImg(k) : readStroke(Object.assign({ page: '' }, k)));
          return r && k.img ? Object.assign(r, { img: true }) : r;
        });
        if (!items.every(Boolean)) return null;
        stks.push({ id: s.id, name: str(s.name, 'מדבקה'), t: +s.t || 0, poly: s.poly, cx: s.cx, cy: s.cy, items });
      }
      for (const a of data.audio || []) {
        if (!a || typeof a.id !== 'string' || !a.id.startsWith('rec:')) return null;
        const mime = typeof a.mime === 'string' ? a.mime : 'audio/webm';
        if (a.ref) { // הקול שמור ב-Drive כקובץ נפרד; יורד בשחזור (fetchRefAudio)
          if (!(fin(a.size) && a.size >= 0)) return null; // (הקלטה ריקה לא מפילה את כל הגיבוי)
          auds.push({ id: a.id, name: '', ref: true, size: a.size, mime });
          continue;
        }
        if (typeof a.data !== 'string') return null;
        auds.push({ id: a.id, name: '', blob: b64Blob(a.data, mime) });
      }
      for (const f of data.files || []) {
        if (!f || typeof f.id !== 'string' || !f.id || typeof f.data !== 'string') return null;
        files.push({ id: f.id, name: str(f.name, ''), blob: b64Blob(f.data, typeof f.mime === 'string' ? f.mime : 'application/pdf') });
      }
      for (const m of data.images || []) {
        const r = readImg(m);
        if (!r) return null;
        imgs.push(r);
      }
    } catch (e) { return null; } // base64 פגום
    for (const f of data.folders || []) {
      if (!f || typeof f.id !== 'string' || !f.id) return null;
      const r = { id: f.id, name: str(f.name, 'תיקייה'), parent: typeof f.parent === 'string' ? f.parent : '', created: +f.created || Date.now() };
      if (typeof f.color === 'string') r.color = f.color;
      if (fin(f.order)) r.order = f.order; // סדר ידני (גרירה בסרגל הצד)
      r.trashed = +f.trashed || 0;
      folders.push(r);
    }
    for (const nb of data.notebooks) {
      if (!nb || typeof nb.id !== 'string' || !nb.id || !Array.isArray(nb.pages) || !nb.pages.length) return null;
      const ps = [];
      for (const p of nb.pages) {
        const np = readPage(p);
        if (!np) return null;
        ps.push(np);
        pages.push(p.id);
      }
      const pt = []; // עמודים שבסל
      for (const p of Array.isArray(nb.ptrash) ? nb.ptrash : []) {
        const np = readPage(p);
        if (!np) return null;
        np.del = +p.del || Date.now(); np.at = Math.max(0, +p.at || 0);
        pt.push(np);
        pages.push(p.id);
      }
      const r = {
        id: nb.id, name: str(nb.name, 'מחברת'), parent: typeof nb.parent === 'string' ? nb.parent : '',
        created: +nb.created || Date.now(), updated: +nb.updated || Date.now(), pages: ps,
        last: typeof nb.last === 'string' ? nb.last : ps[0].id,
      };
      if (pt.length) r.ptrash = pt;
      if (typeof nb.cover === 'string') r.cover = nb.cover;
      if (typeof nb.link === 'string' && nb.link) r.link = nb.link; // מחברות מחוברות
      if (Array.isArray(nb.recs)) { // הקלטות: רק הפרטים (הקול עצמו ב-audio)
        const rs = nb.recs.filter((m) => m && typeof m.id === 'string' && m.id.startsWith('rec:') && fin(m.start) && fin(m.dur))
          .map((m) => {
            const o = { id: m.id, start: m.start, dur: Math.max(0, m.dur), mime: str(m.mime, 'audio/webm') };
            if (typeof m.grp === 'string' && m.grp) o.grp = m.grp; // הקלטה ארוכה: החלקים שלה
            if (Number.isInteger(m.part) && m.part > 0) o.part = m.part;
            if (m.tr && Array.isArray(m.tr.segs)) { // תמלול
              const segs = m.tr.segs.filter((s) => Array.isArray(s) && fin(s[0]) && typeof s[1] === 'string').map((s) => [s[0], s[1]]);
              if (segs.length) o.tr = { segs, model: str(m.tr.model, ''), at: +m.tr.at || 0 };
              if (o.tr && typeof m.tr.title === 'string' && m.tr.title.trim()) o.tr.title = m.tr.title.trim().slice(0, 120);
            }
            if (typeof m.title === 'string' && m.title.trim()) o.title = m.title.trim().slice(0, 120); // כותרת ההקלטה (מהסיכום)
            if (m.sum && typeof m.sum === 'object') { // סיכומים
              const sm = {};
              if (typeof m.sum.a === 'string' && m.sum.a) sm.a = m.sum.a;
              if (typeof m.sum.b === 'string' && m.sum.b) sm.b = m.sum.b;
              if (sm.a || sm.b) o.sum = sm;
            }
            return o;
          });
        if (rs.length) r.recs = rs;
      }
      if (Array.isArray(nb.msum)) { // סיכומים משותפים של כמה הקלטות
        const ms = nb.msum.filter((x) => x && Array.isArray(x.ids) && x.ids.every((id) => typeof id === 'string') && (typeof x.a === 'string' || typeof x.b === 'string'))
          .map((x) => Object.assign({ ids: x.ids.slice() }, typeof x.a === 'string' ? { a: x.a } : {}, typeof x.b === 'string' ? { b: x.b } : {}));
        if (ms.length) r.msum = ms;
      }
      if (Array.isArray(nb.aiLog)) { // היסטוריית Gemini
        const al = nb.aiLog.filter((x) => x && (x.kind === 'ask' || x.kind === 'explain') && typeof x.a === 'string' && x.a && fin(x.t))
          .slice(0, 80).map((x) => {
            const o = { id: str(x.id, 'ai:' + x.t), t: x.t, kind: x.kind, a: x.a };
            if (typeof x.q === 'string') o.q = x.q;
            if (typeof x.label === 'string' && x.label) o.label = x.label.slice(0, 60);
            if (typeof x.img === 'string' && /^data:image\/(jpeg|png);base64,[A-Za-z0-9+/=]+$/.test(x.img)) o.img = x.img;
            return o;
          });
        if (al.length) r.aiLog = al;
      }
      r.trashed = +nb.trashed || 0; // תמיד נקבע: מחברת שנמצאת כאן בסל חוזרת מהסל לפי הגיבוי
      nbs.push(r);
    }
    for (const s of data.strokes) {
      const r = readStroke(s);
      if (!r) return null;
      recs.push(r);
    }
    return { folders, nbs, recs, pages, imgs, files, auds, stks };
  }
  const restoreFile = $('#restoreFile');
  restoreFile.addEventListener('change', async () => {
    const f = restoreFile.files[0];
    restoreFile.value = '';
    if (!f) return;
    let text = null;
    try { text = await f.text(); } catch (e) { text = null; }
    restoreFromText(text, 'בחירת קובץ אחר', () => restoreFile.click());
  });
  // שחזור מתוכן של קובץ גיבוי (מהמכשיר או מ-Drive): קודם בדיקה מלאה, ורק אז כתיבה
  async function restoreFromText(text, againLabel, again) {
    let v = null;
    try { v = validateBackup(JSON.parse(text)); } catch (e) { v = null; }
    if (!v) {
      if (await dialog({ title: 'הקובץ הזה פגום, לא שלם, או שהוא לא גיבוי של המחברת.\nלא שיניתי כלום.', ok: againLabel })) again();
      return;
    }
    const n = v.nbs.length;
    if (!await dialog({ title: 'הקובץ תקין. לשחזר ממנו ' + nbCountText(n) + '?\nמה שכבר קיים כאן לא יימחק. מחברת שנמצאת גם כאן וגם בגיבוי תתעדכן לפי הגיבוי.', ok: 'שחזור' })) return;
    // הקלטות שהקול שלהן שמור ב-Drive כקובץ נפרד: מורידים ובודקים לפני שכותבים משהו
    let miss = 0;
    for (;;) {
      try { await fetchRefAudio(v); break; } catch (err) {
        console.error(err);
        const ch = await dialog({ title: (err && err.auth ? 'ההקלטות בגיבוי הזה שמורות ב-Google Drive, וצריך חיבור ל-Drive כדי להוריד אותן.' : !navigator.onLine ? 'ההקלטות בגיבוי הזה שמורות ב-Google Drive, וצריך אינטרנט.' : 'לא הצלחתי להוריד חלק מההקלטות מ-Google Drive.') + '\nלא שיניתי כלום.',
          list: [{ label: 'נסה שוב', value: 'retry' }, { label: 'שחזור בלי ההקלטות החסרות', value: 'skip' }] });
        if (ch === 'skip') { miss = await fetchRefAudio(v, true); break; }
        if (ch !== 'retry') return;
      }
    }
    for (;;) {
      try { await applyRestore(v); break; } catch (err) {
        console.error(err);
        if (!await dialog({ title: 'השחזור לא הצליח.\nלא שיניתי כלום.', ok: 'נסה שוב' })) return;
      }
    }
    if (!library.hidden) renderLibrary();
    toast(miss ? 'השחזור הושלם ✓ (' + miss + ' הקלטות לא ירדו; שחזור נוסף מאותו גיבוי ינסה שוב)' : 'השחזור הושלם ✓');
  }
  // עמוד שקיים גם כאן וגם בגיבוי: הדף נשאר בגודל הגדול מהשניים (קודם חזר לגודל שבגיבוי והכתב החדש נעלם מהעין),
  // ובדף אינסופי שהתוכן שלו זז מאז הגיבוי, מיישרים את הכתב הישן עם החדש
  async function alignPages(v) {
    const cur = new Map();
    for (const n of lib.notebooks.values()) for (const p of allPages(n)) cur.set(p.id, p);
    const move = (r, dx, dy) => {
      if (r.pts) {
        const pts = Array.from(r.pts);
        for (let i = 0; i < pts.length; i += 3) { pts[i] += dx; pts[i + 1] += dy; }
        return Object.assign({}, r, { pts: r.pts instanceof Float32Array ? Float32Array.from(pts) : pts }, r.shape ? { shape: { k: r.shape.k, p: r.shape.p.map((q, i) => q + (i % 2 ? dy : dx)) } } : {});
      }
      return Object.assign({}, r, { cx: r.cx + dx, cy: r.cy + dy });
    };
    for (const nb of v.nbs) for (const p of allPages(nb)) {
      const c = cur.get(p.id);
      if (!c) continue;
      const dx = (c.sx || 0) - (p.sx || 0), dy = (c.sy || 0) - (p.sy || 0);
      const bx = Math.max(0, dx), by = Math.max(0, dy), hx = Math.max(0, -dx), hy = Math.max(0, -dy); // כמה מזיזים את הגיבוי / את מה שכאן
      if (bx || by) for (const k of ['recs', 'imgs']) v[k] = v[k].map((r) => (r.page === p.id ? move(r, bx, by) : r));
      if (hx || hy) {
        const ids = new Set(v.recs.concat(v.imgs).map((r) => r.id));
        for (const r of await DB.load(p.id)) if (!ids.has(r.id)) v.recs.push(move(r, hx, hy));
        for (const r of await DB.loadImgs(p.id)) if (!ids.has(r.id)) v.imgs.push(move(r, hx, hy));
        if (!v.pages.includes(p.id)) v.pages.push(p.id);
      }
      const h = Math.max((c.h || 0) + (c.h ? hy : 0), pageH(p) + by), w = Math.max((c.w || 0) + (c.w ? hx : 0), pageW(p) + bx);
      if (h > baseH(p)) p.h = h;
      if (!p.bg && w > PAGE_W0) p.w = w;
      for (const [k, q] of [['sx', bx], ['sy', by]]) if (q) p[k] = (p[k] || 0) + q;
    }
  }
  async function applyRestore(v) {
    flushLive(); clearSelection();
    await saveCurThumb();
    await saveChain;
    // על עותק: אם השחזור נכשל ומנסים שוב, לא מזיזים פעמיים
    v = Object.assign({}, v, { recs: v.recs.slice(), imgs: v.imgs.slice(), pages: v.pages.slice(),
      nbs: v.nbs.map((n) => Object.assign({}, n, { pages: n.pages.map((p) => Object.assign({}, p)) }, n.ptrash ? { ptrash: n.ptrash.map((p) => Object.assign({}, p)) } : {})) });
    await alignPages(v);
    const known = new Set([...lib.folders.keys(), ...v.folders.map((f) => f.id)]);
    const fRecs = v.folders.map((f) => Object.assign({}, lib.folders.get(f.id) || {}, f, { parent: f.parent && known.has(f.parent) ? f.parent : '' }));
    // עמוד שהועבר למחברת אחרת אחרי הגיבוי נשאר איפה שהוא עכשיו (אותו עמוד בשתי מחברות = מחיקה באחת מוחקת גם בשנייה)
    // מכשיר חדש: המחברת הריקה שנוצרת לבד משתמשת במזהה 'p1', כמו העמוד הראשון של המחברת הישנה. אם הוא ריק: מקבל מזהה חדש
    const first = [...lib.notebooks.values()].find((n) => n.pages.some((p) => p.id === 'p1'));
    if (first && !v.nbs.some((n) => n.id === first.id) && !(await DB.load('p1')).length && !(await DB.loadImgs('p1')).length) {
      const id = uid();
      first.pages.find((p) => p.id === 'p1').id = id;
      if (first.last === 'p1') first.last = id;
      if (curPage === 'p1') { curPage = id; settings.page = id; saveSettings(); }
      saveRec('notebooks', first);
    }
    const owner = new Map();
    for (const n of lib.notebooks.values()) for (const p of allPages(n)) owner.set(p.id, n.id);
    const has = (list, p) => list.some((q) => q.id === p.id);
    const nRecs = v.nbs.map((nb) => {
      const old = lib.notebooks.get(nb.id), here = (p) => !owner.has(p.id) || owner.get(p.id) === nb.id;
      const mine = nb.pages.filter(here), pages = mine.concat(old ? old.pages.filter((p) => !has(mine, p)) : []);
      if (!pages.length) pages.push({ id: uid(), type: 'grid' });
      // סל העמודים: עמוד שחי בגיבוי או כאן לא נכנס לסל
      const bt = (nb.ptrash || []).filter(here), ptrash = bt.concat((old && old.ptrash || []).filter((p) => !has(bt, p))).filter((p) => !has(pages, p));
      const o = Object.assign({}, old || {}, nb, { pages, ptrash, parent: nb.parent && known.has(nb.parent) ? nb.parent : '' });
      // הקלטות: מה שבגיבוי + מה שהוקלט כאן ולא נמצא בגיבוי
      const oldRecs = old && old.recs || [];
      // תמלול/סיכום שנעשה כאן ולא נמצא בגיבוי: נשאר
      for (const m of nb.recs || []) { const q = oldRecs.find((x) => x.id === m.id); if (q) { if (!m.tr && q.tr) m.tr = q.tr; if (!m.sum && q.sum) m.sum = q.sum; if (!m.title && q.title) m.title = q.title; if (q.trq && !m.tr) m.trq = 1; } }
      const recs = (nb.recs || []).concat(oldRecs.filter((m) => !(nb.recs || []).some((q) => q.id === m.id)));
      if (recs.length) o.recs = recs; else delete o.recs;
      return o;
    });
    // הקלטה פעילה: הפרטים שלה ממשיכים להתעדכן באותו אובייקט
    if (recorder) for (const n of nRecs) if (n.id === recorder.nb.id) n.recs = (n.recs || []).filter((m) => m.id !== recorder.meta.id).concat([recorder.meta]);
    // קול של הקלטה שכבר קיים כאן (או שמוקלט עכשיו) לא מוחלף: הוא שלם לפחות כמו זה שבגיבוי
    const haveIds = await haveAudio();
    const auds = v.auds.filter((a) => a.blob && !haveIds.has(a.id) && !(recorder && recorder.meta.id === a.id)).map((a) => ({ id: a.id, name: '', blob: a.blob }));
    const stks = v.stks.filter((s) => !haveIds.has(s.id)); // מדבקה שכבר קיימת כאן נשארת כמו שהיא
    await DB.restoreAll(fRecs, nRecs, v.recs, v.pages, v.imgs, v.files.concat(auds, stks)); // הכול או כלום
    if (stks.length) stkChanged();
    for (const f of v.files) dropPdf(f.id);
    for (const f of fRecs) { const o = lib.folders.get(f.id); if (o) Object.assign(o, f); else lib.folders.set(f.id, f); }
    for (const n of nRecs) { const o = lib.notebooks.get(n.id); if (o) Object.assign(o, n); else lib.notebooks.set(n.id, n); }
    // מחברת/תיקייה ששוחזרה לתוך תיקייה שנמצאת בסל: עוברת לספרייה הראשית, כדי שתראה אותה
    for (const r of fRecs.concat(nRecs)) {
      const item = lib.folders.get(r.id) || lib.notebooks.get(r.id);
      if (item && !item.trashed && item.parent && !folderAlive(item.parent)) {
        item.parent = '';
        saveRec(lib.folders.has(item.id) ? 'folders' : 'notebooks', item);
      }
    }
    for (const p of v.pages) { setThumbUrl(p, null); histories.delete(p); }
    // גם היסטוריית הביטול השמורה: אחרי השחזור היא לא מתאימה לעמוד (ביטול היה יכול להוסיף קו פעמיים)
    await persist(() => DB.delFiles(v.pages.map((p) => 'undo:' + p))).catch(() => {});
    if (curNb && v.pages.includes(curPage)) await openPage(curNb.id, curPage);
    else updatePageUI();
    sideReload();
  }

  // ===================== גיבוי ל-Google Drive =====================
  // הגיבוי נבנה ונבדק על המכשיר, נשמר ב"תיבת יציאה" (IndexedDB), ורק אז עולה ל-Drive.
  // בלי אינטרנט הוא מחכה בתיבה ועולה כשהאינטרנט חוזר. אחרי העלאה בודקים שהקובץ ב-Drive זהה (גודל + SHA-256).
  // הרשאה: drive.file = האפליקציה רואה רק קבצים שהיא עצמה יצרה.
  const DRIVE_CLIENT_ID = '274859711595-avqlksnejku2ffbbtbsiqjds2q97r16v.apps.googleusercontent.com';
  const DRIVE_SCOPE = 'https://www.googleapis.com/auth/drive.file';
  const DRIVE_FOLDER = 'המחברת שלי - גיבויים';
  const DRIVE_KEEP = 15;               // כמה גיבויים לשמור ב-Drive (הישנים יותר עוברים לאשפה של Drive)
  const DRIVE_EVERY = 10 * 60e3;       // גיבוי אוטומטי לכל היותר פעם ב-10 דקות, ורק כשהיו שינויים
  const OUTBOX = 'outbox:drive';
  const GAPI = 'https://www.googleapis.com/drive/v3/';
  const drv = { token: '', exp: 0, gis: null, busy: false, retry: 0, tries: 0, state: '', lastQ: 0 };
  try { const t = JSON.parse(localStorage.getItem('machberet.drivetok') || '{}'); if (t.exp > Date.now()) { drv.token = t.token; drv.exp = t.exp; } } catch (e) { /* ignore */ }
  let lastInput = 0;
  window.addEventListener('pointerdown', () => { lastInput = Date.now(); }, true);

  function setToken(token, sec) {
    drv.token = token; drv.exp = Date.now() + (+sec || 3600) * 1000;
    try { localStorage.setItem('machberet.drivetok', JSON.stringify({ token, exp: drv.exp })); } catch (e) { /* ignore */ }
  }
  function dropToken() { drv.token = ''; drv.exp = 0; try { localStorage.removeItem('machberet.drivetok'); } catch (e) { /* ignore */ } }
  const tokenOk = () => drv.token && drv.exp - 120e3 > Date.now();
  const needAuth = () => Object.assign(new Error('auth'), { auth: true });

  function loadGis() {
    if (window.google && google.accounts && google.accounts.oauth2) return Promise.resolve();
    if (!drv.gisP) {
      drv.gisP = new Promise((res, rej) => {
        const s = document.createElement('script');
        s.src = 'https://accounts.google.com/gsi/client';
        s.onload = () => res(); s.onerror = () => { drv.gisP = null; rej(new Error('gis')); };
        document.head.appendChild(s);
      });
    }
    return drv.gisP;
  }
  // חלון ההתחברות של Google. חייב לבוא מהקשה של המשתמש (אחרת הדפדפן חוסם אותו).
  // אם החלון לא נפתח (קורה באפליקציה מותקנת), עוברים לדף ההתחברות וחוזרים לאפליקציה.
  // after = מה לעשות אחרי חזרה מדף ההתחברות (ואם אין: לא עוברים דף, רק חלון)
  // באפליקציה לאנדרואיד Google חוסמת התחברות בתוך האפליקציה (מסך לבן): שם רק החיבור הקבוע
  const isNativeApp = () => { const C = window.Capacitor; return !!(C && C.isNativePlatform && C.isNativePlatform()); };
  async function signIn(after) {
    if (isNativeApp()) throw needAuth();
    if (!window.google || !google.accounts) {
      try { await loadGis(); } catch (e) { if (after && navigator.onLine) signInRedirect(after); throw needAuth(); }
    }
    return new Promise((res, rej) => {
      if (!drv.gis) drv.gis = google.accounts.oauth2.initTokenClient({ client_id: DRIVE_CLIENT_ID, scope: DRIVE_SCOPE, callback: () => {} });
      drv.gis.callback = (r) => {
        if (r && r.access_token && google.accounts.oauth2.hasGrantedAllScopes(r, DRIVE_SCOPE)) { setToken(r.access_token, r.expires_in); res(); }
        else rej(needAuth());
      };
      drv.gis.error_callback = (e) => {
        if (e && e.type === 'popup_failed_to_open' && after) { signInRedirect(after); return; } // הדף עובר; לא מציגים שגיאה
        rej(needAuth());
      };
      drv.gis.requestAccessToken({ prompt: settings.drive.email ? '' : 'select_account', login_hint: settings.drive.email || undefined });
    });
  }
  const appUrl = () => location.href.split(/[?#]/)[0].replace(/index\.html$/, '');
  function signInRedirect(after) {
    flushLive();
    try { sessionStorage.setItem('machberet.driveAfter', after || 'flush'); } catch (e) { /* ignore */ }
    const state = uid();
    try { sessionStorage.setItem('machberet.driveState', state); } catch (e) { /* ignore */ }
    const q = new URLSearchParams({ state, client_id: DRIVE_CLIENT_ID, redirect_uri: appUrl(), response_type: 'token', scope: DRIVE_SCOPE, include_granted_scopes: 'true' });
    if (settings.drive.email) q.set('login_hint', settings.drive.email); else q.set('prompt', 'select_account');
    saveChain.then(() => { location.href = 'https://accounts.google.com/o/oauth2/v2/auth?' + q; });
  }
  // חזרה מדף ההתחברות: הטוקן נמצא אחרי # בכתובת
  function readRedirectToken() {
    if (!/(access_token|error)=/.test(location.hash)) return '';
    const h = new URLSearchParams(location.hash.slice(1));
    history.replaceState(null, '', appUrl());
    let after = '', state = '';
    try { state = sessionStorage.getItem('machberet.driveState') || ''; sessionStorage.removeItem('machberet.driveState'); } catch (e) { /* ignore */ }
    try { after = sessionStorage.getItem('machberet.driveAfter') || ''; sessionStorage.removeItem('machberet.driveAfter'); } catch (e) { /* ignore */ }
    if (!state || h.get('state') !== state) return after ? 'failed' : ''; // לא התחברות שהתחילה כאן (קישור מבחוץ): מתעלמים
    if (h.get('access_token') && (h.get('scope') || '').includes(DRIVE_SCOPE)) { setToken(h.get('access_token'), h.get('expires_in')); return after || 'flush'; }
    return after ? 'failed' : '';
  }
  // after: ריק = בלי חלון התחברות (רק טוקן שכבר יש); אחרת חלון, ואם צריך מעבר לדף ההתחברות
  // ----- חיבור קבוע: Google Apps Script בחשבון שלי מחזיר טוקן טרי (בלי חלון התחברות, בלי תפוגה) -----
  // הכתובת והקוד הסודי נשמרים רק בהגדרות בטאבלט (לא בקוד: המאגר ציבורי)
  const scriptCfg = () => { const s = settings.drive && settings.drive.script; return s && s.url && s.key ? s : null; };
  // רק קוד סודי שגוי (error 'key') = "צריך להדביק שוב". תשובה לא תקינה (דף שגיאה זמני של Google, רשת שעוד לא
  // התעוררה אחרי פתיחה) = ניסיון חוזר לבד, בלי הודעה מפחידה. קודם כל תקלה כזו הציגה "החיבור הקבוע לא ענה".
  async function scriptToken() {
    const s = scriptCfg();
    for (let i = 0; ; i++) {
      let r = null, j = null;
      const ac = new AbortController(), timer = setTimeout(() => ac.abort(), 30000); // רשת תקועה: לא להשאיר את הסנכרון "עסוק" לתמיד
      try {
        r = await fetch(s.url, { method: 'POST', headers: { 'Content-Type': 'text/plain;charset=utf-8' }, body: JSON.stringify({ key: s.key }), cache: 'no-store', redirect: 'follow', signal: ac.signal });
        if (r.ok) j = await r.json().catch(() => null);
      } catch (e) { /* רשת / זמן */ } finally { clearTimeout(timer); }
      if (j && j.token) { setToken(j.token, 1800); return; } // הטוקן של הסקריפט תקף עד שעה; מבקשים חדש אחרי חצי שעה
      if (j && j.error === 'key') throw needAuth();
      if (i >= 2) throw new Error('script ' + (r ? r.status : 'net'));
      await new Promise((res) => setTimeout(res, i ? 6000 : 2500));
    }
  }
  // קוד חיבור = base64 של {u: כתובת הסקריפט, k: קוד סודי}. מתקבל כקישור (#drivelink=...) או בהדבקה
  function parseDriveLink(text) {
    try {
      let c = String(text || '').trim();
      const m = c.match(/drivelink=([A-Za-z0-9_\-+/=]+)/);
      if (m) c = m[1];
      const o = JSON.parse(atob(c.replace(/-/g, '+').replace(/_/g, '/')));
      if (/^https:\/\/script\.google\.com\/macros\/s\/[\w-]+\/exec$/.test(o.u) && /^\w{16,}$/.test(o.k)) return { url: o.u, key: o.k };
    } catch (e) { /* ignore */ }
    return null;
  }
  function readDriveLink() {
    if (!/drivelink=/.test(location.hash)) return null;
    const cfg = parseDriveLink(location.hash);
    history.replaceState(null, '', appUrl());
    return cfg || 'bad';
  }
  async function applyDriveLink(cfg) {
    if (cfg === 'bad') { info('קוד החיבור ל-Drive לא תקין. כדאי להעתיק אותו שוב, בשלמותו.'); return; }
    if (!navigator.onLine) { info('צריך אינטרנט כדי לחבר את Google Drive. אפשר לפתוח את הקישור שוב כשיהיה אינטרנט.'); return; }
    // התיקייה הישנה (מהחיבור לשעה) לא נראית לחיבור הקבוע. אם עוד יש טוקן ישן בתוקף, משנים לה את השם כדי שלא יהיו שתיים באותו שם
    if (tokenOk() && settings.drive.folderId) {
      try { await gfetch(GAPI + 'files/' + settings.drive.folderId, { method: 'PATCH', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ name: DRIVE_FOLDER + ' (ישן)' }) }); } catch (e) { console.error(e); }
    }
    dropToken();
    const prev = settings.drive.script;
    settings.drive.script = cfg;
    try { await scriptToken(); } catch (err) {
      console.error(err);
      settings.drive.script = prev;
      const again = await dialog({ title: (err.auth ? 'החיבור הקבוע לא עובד (הסקריפט לא מאושר או שהקוד שגוי).' : 'לא הצלחתי לדבר עם Google.') + '\nשום דבר לא השתנה.', ok: 'נסה שוב' });
      if (again) applyDriveLink(cfg);
      return;
    }
    saveSettings();
    finishConnect();
  }
  async function drivePasteLink() {
    const r = await dialog({ title: 'הדבקת קוד החיבור הקבוע ל-Drive', input: '', ok: 'חיבור' });
    if (!r || !r.text.trim()) return;
    applyDriveLink(parseDriveLink(r.text) || 'bad');
  }

  async function getToken(after) {
    if (tokenOk()) return drv.token;
    if (scriptCfg()) { await scriptToken(); return drv.token; }
    if (!after) throw needAuth();
    await signIn(after);
    return drv.token;
  }

  async function gfetch(url, opt, again) {
    opt = opt || {};
    // זמן קצוב (גם להעלאה גדולה ברשת איטית): בקשה תקועה לא משאירה את Drive "עסוק" עד סגירת האפליקציה
    const ac = new AbortController(), timer = setTimeout(() => ac.abort(), 180000 + (opt.body && opt.body.size || 0) / 50); // + זמן לפי הגודל (50KB בשנייה)
    let r;
    try { r = await fetch(url, Object.assign({}, opt, { signal: ac.signal, headers: Object.assign({ Authorization: 'Bearer ' + drv.token }, opt.headers || {}) })); }
    finally { clearTimeout(timer); }
    if (r.status === 401) {
      dropToken();
      if (scriptCfg() && !again) { await scriptToken(); return gfetch(url, opt, true); } // טוקן פג: מבקשים חדש ומנסים שוב
      throw needAuth();
    }
    if (!r.ok) throw Object.assign(new Error('drive ' + r.status), { status: r.status });
    return r;
  }
  const gjson = async (url, opt) => (await gfetch(url, opt)).json();
  const qs = (o) => new URLSearchParams(o).toString();
  const qstr = (s) => "'" + String(s).replace(/\\/g, '\\\\').replace(/'/g, "\\'") + "'";

  async function driveFolder() {
    const d = settings.drive;
    if (d.folderId) {
      try { const f = await gjson(GAPI + 'files/' + d.folderId + '?fields=id,trashed'); if (!f.trashed) return f.id; } catch (e) { if (e.auth) throw e; }
    }
    const found = await gjson(GAPI + 'files?' + qs({ q: "mimeType='application/vnd.google-apps.folder' and trashed=false and name=" + qstr(DRIVE_FOLDER), fields: 'files(id)', spaces: 'drive' }));
    let id = found.files && found.files[0] && found.files[0].id;
    if (!id) {
      id = (await gjson(GAPI + 'files?fields=id', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ name: DRIVE_FOLDER, mimeType: 'application/vnd.google-apps.folder' }) })).id;
    }
    if (d.folderId !== id) d.aud = {}; // תיקייה אחרת: לא יודעים אילו הקלטות כבר בה (driveFindAud בודק)
    d.folderId = id; saveSettings();
    return id;
  }
  async function sha256Hex(blob) {
    const h = await crypto.subtle.digest('SHA-256', await blob.arrayBuffer());
    return [...new Uint8Array(h)].map((b) => b.toString(16).padStart(2, '0')).join('');
  }
  // העלאה "ניתנת לחידוש" (מתאימה גם לקבצים גדולים), ובדיקה שמה שנשמר ב-Drive זהה למה ששלחנו
  async function driveUploadFile(blob, name, mime, folder) {
    const start = await gfetch('https://www.googleapis.com/upload/drive/v3/files?uploadType=resumable', {
      method: 'POST', headers: { 'Content-Type': 'application/json; charset=UTF-8', 'X-Upload-Content-Type': mime },
      body: JSON.stringify({ name, parents: [folder], mimeType: mime }),
    });
    const loc = start.headers.get('Location');
    if (!loc) throw new Error('no upload url');
    const up = await (await gfetch(loc, { method: 'PUT', headers: { 'Content-Type': mime }, body: blob })).json();
    const meta = await gjson(GAPI + 'files/' + up.id + '?fields=id,size,sha256Checksum');
    const ok = +meta.size === blob.size && (!meta.sha256Checksum || meta.sha256Checksum === await sha256Hex(blob));
    if (!ok) {
      gfetch(GAPI + 'files/' + up.id, { method: 'PATCH', headers: { 'Content-Type': 'application/json' }, body: '{"trashed":true}' }).catch(() => {});
      throw new Error('verify');
    }
    return up.id;
  }
  // ----- הקלטות ב-Drive: כל הקלטה קובץ אחד ("audio-…"), עולה פעם אחת; הגיבויים רק מפנים אליה -----
  const audName = (id) => 'audio-' + id.replace(/[^\w-]/g, '_') + '.bin';
  async function driveFindAud(folder, id, size) { // כמה קבצים באותו שם: זה שבגודל הנכון
    const l = await gjson(GAPI + 'files?' + qs({ q: qstr(folder) + ' in parents and trashed=false and name=' + qstr(audName(id)), fields: 'files(id,size)', pageSize: '10' }));
    const fs = l.files || [];
    return fs.find((f) => +f.size === size) || fs[0] || null;
  }
  // לפני העלאת גיבוי: מעלים את ההקלטות שהוא מפנה אליהן ועוד לא ב-Drive. false = הקלטה השתנתה/נמחקה (צריך גיבוי חדש)
  async function driveAudios(refs) {
    const d = settings.drive;
    if (!refs.some((r) => d.aud[r.id] !== r.size)) return true;
    const folder = await driveFolder();
    for (const r of refs) {
      if (d.aud[r.id] === r.size) continue;
      const have = await driveFindAud(folder, r.id, r.size); // אולי כבר עלה (והשמירה בהגדרות לא הספיקה)
      if (!(have && +have.size === r.size)) {
        const b = await recBlob(r.id);
        if (!b || b.size !== r.size) return false;
        await driveUploadFile(b, audName(r.id), 'application/octet-stream', folder);
      }
      d.aud[r.id] = r.size;
      saveSettings();
    }
    return true;
  }
  // שחזור: מורידים מ-Drive את הקול של הקלטות שמופיעות כהפניה ואין אותן כאן
  // skip = "שחזור בלי ההקלטות החסרות": הקלטה שלא ירדה מדלגים עליה (אפשר להוריד אותה בשחזור נוסף מאותו גיבוי).
  // מחזיר כמה הקלטות חסרות
  async function fetchRefAudio(v, skip) {
    const haveIds = await haveAudio();
    const need = v.auds.filter((a) => a.ref && !a.blob && !haveIds.has(a.id));
    if (!need.length) return 0;
    let folder;
    try {
      if (!navigator.onLine) throw new Error('offline');
      await getToken('');
      folder = await driveFolder();
    } catch (err) { if (skip) return need.length; throw err; }
    let i = 0, miss = 0;
    for (const a of need) {
      toast('מוריד הקלטות מ-Drive… ' + (++i) + '/' + need.length);
      try {
        const f = await driveFindAud(folder, a.id, a.size);
        if (!f) throw new Error('missing ' + a.id);
        const raw = await (await gfetch(GAPI + 'files/' + f.id + '?alt=media')).arrayBuffer();
        if (raw.byteLength !== a.size) throw new Error('size ' + a.id);
        a.blob = new Blob([raw], { type: a.mime });
      } catch (err) { if (!skip) throw err; console.error(err); miss++; }
    }
    return miss;
  }
  async function driveUpload(blob, name) {
    const folder = await driveFolder();
    await driveUploadFile(blob, name, 'application/json', folder);
    // הגיבויים הישנים (מעבר ל-15 האחרונים) עוברים לאשפה של Drive (אפשר לשחזר משם 30 יום). ההקלטות נשארות.
    try {
      const list = await gjson(GAPI + 'files?' + qs({ q: qstr(folder) + " in parents and trashed=false and name contains 'machberet-'", orderBy: 'createdTime desc', fields: 'files(id,name)', pageSize: '100' }));
      for (const f of (list.files || []).filter((x) => x.name.startsWith('machberet-')).slice(DRIVE_KEEP)) {
        await gfetch(GAPI + 'files/' + f.id, { method: 'PATCH', headers: { 'Content-Type': 'application/json' }, body: '{"trashed":true}' });
      }
    } catch (e) { console.error(e); } // ניקוי שנכשל לא פוגע בגיבוי
  }

  // "חתימה" של הספרייה: אם לא השתנתה מאז הגיבוי האחרון, אין צורך בגיבוי חדש
  function libSig() {
    let m = 0, p = 0;
    for (const n of lib.notebooks.values()) { m = Math.max(m, n.updated || 0, n.trashed || 0); p += n.pages.length; }
    for (const f of lib.folders.values()) m = Math.max(m, f.trashed || 0, f.created || 0);
    // גם שמות, צבעים, מיקום בתיקיות, סדר העמודים ומועדפים (קודם שינוי כזה לא גרם לגיבוי עד הכתיבה הבאה)
    const org = [...lib.notebooks.values()].map((n) => [n.id, n.name, n.parent, n.cover, n.pages.map((g) => g.id + g.type + (g.fav ? '*' : '')), (n.ptrash || []).map((g) => '-' + g.id)].concat(n.link ? ['~' + n.link] : []).join())
      .concat([...lib.folders.values()].map((f) => [f.id, f.name, f.parent, f.color, f.order].join()));
    return [lib.notebooks.size, lib.folders.size, p, m, hashOf(org.join('|')), settings.stkAt].join(':');
  }
  // מכין גיבוי של הכול ושם אותו בתיבת היציאה (מחליף גיבוי קודם שעוד לא עלה)
  async function queueDrive(stop) {
    const { blob, refs } = await buildBackup({}, true, stop);
    const sig = libSig(); // אחרי buildBackup: הוא שומר את העמוד הפתוח ומעדכן את התאריך. קודם: חתימה ישנה → גיבוי כפול מיותר
    const created = Date.now();
    await persist(() => DB.putFile({ id: OUTBOX, name: 'machberet-backup-' + fileStamp() + '.json', blob, created, sig, refs }));
    drv.lastQ = created;
  }
  function scheduleRetry() {
    clearTimeout(drv.retry);
    const wait = Math.min(15 * 60e3, 30e3 * Math.pow(2, Math.min(drv.tries, 5)));
    drv.retry = setTimeout(() => driveFlush(false), wait);
  }
  // מעלה את מה שבתיבת היציאה (בלי חלון התחברות; אם אין טוקן בתוקף, מחכה להקשה)
  async function driveFlush() {
    if (!settings.drive.on || !DRIVE_CLIENT_ID || drv.busy) return false;
    drv.busy = true;
    let done = false;
    try {
      const rec = await DB.getFile(OUTBOX);
      if (!rec) { drv.state = ''; return true; }
      if (!navigator.onLine) { drv.state = 'offline'; return false; }
      drv.state = 'up';
      refreshDriveUI();
      await getToken('');
      // קודם ההקלטות (קבצים נפרדים), ורק אז הגיבוי שמפנה אליהן
      if (!await driveAudios(rec.refs || [])) { // הקלטה נמחקה/השתנתה מאז שהגיבוי נבנה: בונים מחדש
        drv.busy = false;
        backupBusy = true;
        try { await queueDrive(); } finally { backupBusy = false; }
        return await driveFlush();
      }
      await driveUpload(rec.blob, rec.name);
      const now = await DB.getFile(OUTBOX); // אם בינתיים נוסף גיבוי חדש יותר, הוא נשאר בתיבה
      if (now && now.created === rec.created) await persist(() => DB.delFiles([OUTBOX]));
      const d = settings.drive;
      d.lastUp = rec.created; d.sig = rec.sig || d.sig;
      settings.lastBackup = Math.max(settings.lastBackup || 0, rec.created);
      saveSettings();
      drv.tries = 0; drv.state = now && now.created !== rec.created ? 'wait' : 'ok';
      done = true;
      if (drv.state === 'wait') setTimeout(driveFlush, 1000);
    } catch (err) {
      console.error(err);
      if (err.auth) drv.state = 'auth'; // צריך להתחבר שוב (מהקשה)
      else { drv.state = navigator.onLine ? 'retry' : 'offline'; drv.tries++; if (navigator.onLine) scheduleRetry(); }
    } finally { drv.busy = false; refreshDriveUI(); }
    return done;
  }
  // גיבוי אוטומטי: רק כשהיו שינויים, לא יותר מפעם ב-10 דקות, ורק כשלא כותבים (20 שניות בלי מגע)
  // soon = פתיחת הספרייה (מספיקה דקה מהגיבוי הקודם), 'leave' = יציאה מהאפליקציה (שתי דקות)
  async function driveAuto(soon) {
    if (!settings.drive.on || !DRIVE_CLIENT_ID || drv.busy || backupBusy) return;
    if (settings.drive.manual) { driveFlush(); return; } // גיבוי אוטומטי כבוי: רק מעלים מה שכבר ממתין (גיבוי שנעשה בלחיצה)
    try {
      const pending = await DB.getFile(OUTBOX);
      if (!pending && libSig() !== settings.drive.sig && Date.now() - drv.lastQ > (soon === 'leave' ? 120e3 : soon ? 60e3 : DRIVE_EVERY)) {
        backupBusy = true;
        try { await queueDrive(() => !document.hidden && (live || penIsDown || performance.now() - lastPenAt < 1500)); } finally { backupBusy = false; }
      }
    } catch (err) { if (err !== PAUSED) console.error(err); return; }
    driveFlush();
  }
  setInterval(() => {
    if (document.hidden || Date.now() - lastInput < 20e3) return;
    driveAuto(false);
  }, 60e3);
  // יציאה מהאפליקציה: מתחילים גיבוי מיד. אנדרואיד עלול לעצור אותו באמצע; אז הוא ממשיך בפתיחה הבאה (והנקודה על כפתור הספרייה נשארת)
  document.addEventListener('visibilitychange', () => { if (document.hidden && !recorder && !settings.drive.manual) driveAuto('leave'); });
  // יש כתב / שינוי שעוד לא ב-Drive: נקודה כתומה על כפתור הספרייה
  const unbacked = () => !!(settings.drive.on && DRIVE_CLIENT_ID && (pageDirty || libSig() !== settings.drive.sig));
  // פתיחת הספרייה (הקשה): אם הטוקן פג ויש מה להעלות, חלון ההתחברות נפתח ונסגר לבד
  function driveOnLibrary() {
    if (!settings.drive.on || !DRIVE_CLIENT_ID || !navigator.onLine) return;
    if (scriptCfg()) { driveAuto(true); return; } // חיבור קבוע: אין חלון התחברות
    if (isNativeApp()) { if (!tokenOk()) { drv.state = 'auth'; refreshDriveUI(); } else driveAuto(true); return; }
    if (!window.google) loadGis().catch(() => {}); // טוען מראש, כדי שחלון ההתחברות ייפתח מיד בהקשה הבאה
    const want = drv.state === 'auth' || drv.state === 'retry' || (!settings.drive.manual && libSig() !== settings.drive.sig);
    if (want && !tokenOk() && window.google && google.accounts) signIn('').then(() => driveAuto(true), () => { drv.state = 'auth'; refreshDriveUI(); });
    else driveAuto(true);
  }
  // הקשה על הודעת הגיבוי
  async function driveTapNote() {
    if (!navigator.onLine) { info('אין אינטרנט כרגע. הגיבוי שמור בטאבלט ויעלה לבד כשיהיה אינטרנט.'); return; }
    try { await getToken('flush'); } catch (e) { drv.state = 'auth'; refreshDriveUI(); return; }
    drv.tries = 0;
    if (await driveFlush()) toast('הגיבוי נבדק ונשמר ב-Google Drive ✓');
  }
  window.addEventListener('online', () => { drv.tries = 0; driveFlush(); });
  window.addEventListener('offline', () => { if (settings.drive.on) { drv.state = 'offline'; refreshDriveUI(); } });

  function refreshDriveUI() { if (!library.hidden) { renderSide(); if (libView === 'settings' && !libQuery) renderLibrary(); } }
  function driveStatusText() {
    const d = settings.drive;
    if (drv.state === 'up') return 'מעלה גיבוי ל-Drive…';
    if (drv.state === 'offline') return 'אין אינטרנט. הגיבוי שמור בטאבלט ויעלה כשיהיה אינטרנט.';
    if (drv.state === 'auth') return scriptCfg() ? 'החיבור הקבוע ל-Drive לא ענה. הקשה כאן לנסות שוב.'
      : isNativeApp() ? 'צריך להדביק שוב את קוד החיבור ל-Drive (הגדרות ← Drive ← "הדבקת קוד").' : 'צריך להתחבר שוב ל-Google כדי להעלות. הקשה כאן.';
    if (drv.state === 'retry') return 'ההעלאה ל-Drive לא הצליחה. אנסה שוב בעוד כמה דקות (או הקשה כאן).';
    return d.lastUp ? 'גובה ל-Drive: ' + stampText(d.lastUp) + (unbacked() ? ' · יש שינויים שעוד לא גובו' : ' ✓') : 'עוד לא גובה ל-Drive';
  }
  const driveError = (err) => (err && err.auth ? 'לא הצלחתי להתחבר לחשבון Google.' : !navigator.onLine ? 'אין חיבור לאינטרנט.' : 'לא הצלחתי לדבר עם Google Drive.');

  async function driveConnect() {
    if (!navigator.onLine) { info('צריך אינטרנט כדי להתחבר ל-Google Drive.'); return; }
    dropToken();
    settings.drive.email = '';
    try { await getToken('connect'); } catch (err) {
      console.error(err);
      if (await dialog({ title: driveError(err) + '\nשום דבר לא השתנה.', ok: 'נסה שוב' })) driveConnect();
      return;
    }
    finishConnect();
  }
  async function finishConnect() { // אחרי התחברות (מחלון, או חזרה מדף ההתחברות)
    try {
      try { settings.drive.email = (await gjson(GAPI + 'about?fields=user(emailAddress)')).user.emailAddress || ''; } catch (e) { if (e.auth) throw e; }
    } catch (err) {
      console.error(err);
      if (await dialog({ title: driveError(err) + '\nשום דבר לא השתנה.', ok: 'נסה שוב' })) driveConnect();
      return;
    }
    Object.assign(settings.drive, { on: true, folderId: '', sig: '' });
    saveSettings();
    toast('מחובר ל-Google Drive. מגבה…');
    refreshDriveUI();
    await driveNow(true);
  }
  // "גיבוי עכשיו": קודם התחברות (כל עוד ההקשה "טרייה"), ואז בניית הגיבוי והעלאה
  async function driveNow(hasToken) {
    if (backupBusy) { toast('גיבוי כבר בהכנה'); return; }
    if (!hasToken && navigator.onLine && !tokenOk()) { try { await getToken('now'); } catch (e) { drv.state = 'auth'; } }
    backupBusy = true;
    try { await queueDrive(); } catch (err) {
      console.error(err);
      backupBusy = false;
      if (await dialog({ title: 'הגיבוי לא הצליח.\nשום דבר לא נמחק או השתנה.', ok: 'נסה שוב' })) driveNow();
      return;
    }
    backupBusy = false;
    if (!navigator.onLine) { drv.state = 'offline'; refreshDriveUI(); toast('אין אינטרנט. הגיבוי שמור בטאבלט ויעלה כשיהיה אינטרנט.'); return; }
    if (await driveFlush()) toast('הגיבוי נבדק ונשמר ב-Google Drive ✓');
    else if (drv.state === 'retry' || drv.state === 'auth') {
      if (await dialog({ title: (drv.state === 'auth' ? 'לא הצלחתי להתחבר לחשבון Google.' : 'לא הצלחתי להעלות ל-Google Drive.') + '\nהגיבוי שמור בטאבלט ולא נמחק.', ok: 'נסה שוב' })) driveTapNote();
    }
  }
  async function driveDisconnect() {
    if (!await dialog({ title: 'לנתק את Google Drive?\nהגיבויים שכבר ב-Drive נשארים שם. המחברות בטאבלט לא נפגעות.', ok: 'ניתוק' })) return;
    const tok = drv.token;
    dropToken();
    // בחיבור קבוע לא מבטלים את הטוקן (זה היה מבטל גם את האישור של הסקריפט)
    if (tok && !scriptCfg() && window.google && google.accounts) try { google.accounts.oauth2.revoke(tok, () => {}); } catch (e) { /* ignore */ }
    Object.assign(settings.drive, { on: false, email: '', folderId: '', sig: '', script: null });
    saveSettings();
    persist(() => DB.delFiles([OUTBOX]));
    drv.state = '';
    refreshDriveUI();
  }
  async function driveRestore() {
    if (!navigator.onLine) { info('צריך אינטרנט כדי לשחזר מ-Google Drive.'); return; }
    let files;
    try {
      await getToken('restore');
      const folder = await driveFolder();
      files = (await gjson(GAPI + 'files?' + qs({ q: qstr(folder) + " in parents and trashed=false and name contains 'machberet-'", orderBy: 'createdTime desc', fields: 'files(id,name,size,createdTime)', pageSize: '50' }))).files || [];
    } catch (err) {
      console.error(err);
      if (await dialog({ title: driveError(err), ok: 'נסה שוב' })) driveRestore();
      return;
    }
    files = files.filter((f) => f.name.startsWith('machberet-'));
    if (!files.length) { info('אין עדיין גיבויים בתיקייה "' + DRIVE_FOLDER + '" ב-Drive.'); return; }
    const mb = (n) => (n < 1e6 ? Math.max(1, Math.round(n / 1e3)) + ' KB' : (n / 1e6).toFixed(1) + ' MB');
    const id = await dialog({ title: 'מאיזה גיבוי לשחזר?', list: files.map((f) => ({ label: stampText(Date.parse(f.createdTime)) + ' · ' + mb(+f.size || 0), value: f.id })) });
    if (!id) return;
    toast('מוריד מ-Drive…');
    let text;
    try { text = await (await gfetch(GAPI + 'files/' + id + '?alt=media')).text(); } catch (err) {
      console.error(err);
      if (await dialog({ title: driveError(err) + '\nלא שיניתי כלום.', ok: 'נסה שוב' })) driveRestore();
      return;
    }
    restoreFromText(text, 'בחירת גיבוי אחר', driveRestore);
  }

  // ----- דף שגדל -----
  function maybeGrow(list) {
    const pg = curPg();
    if (!pg || !list.length) return;
    if (pg.inf && !pg.bg) { growInf(pg, list); return; }
    if (!pg.grow) return;
    let bottom = 0;
    for (const st of list) bottom = Math.max(bottom, st.bbox[3]);
    if (bottom < PAGE_H - 250) return;
    while (bottom >= PAGE_H - 250) PAGE_H += GROW_STEP;
    pg.h = PAGE_H;
    saveRec('notebooks', curNb);
    invalidateCache(); clampView(); requestRender();
  }
  const GROW_STEP = 700; // 28 משבצות: הדף תמיד נגמר בסוף משבצת
  // ----- דף אינסופי: מתרחב לכל הכיוונים כשכותבים ליד קצה -----
  // ימינה/למטה: הדף פשוט גדל. שמאלה/למעלה: כל התוכן זז (גם בהיסטוריית הביטול) והתצוגה זזה איתו, אז שום דבר לא קופץ במסך.
  const INF_EDGE = 150, INF_STEP_W = 500; // 20 משבצות
  function growInf(pg, list) {
    let b0 = Infinity, b1 = Infinity, b2 = -Infinity, b3 = -Infinity;
    for (const st of list) { const b = st.bbox; if (!b) continue; b0 = Math.min(b0, b[0]); b1 = Math.min(b1, b[1]); b2 = Math.max(b2, b[2]); b3 = Math.max(b3, b[3]); }
    if (!(b2 > b0 - 1)) return;
    let changed = false;
    while (b2 >= PAGE_W - INF_EDGE) { PAGE_W += INF_STEP_W; changed = true; }
    while (b3 >= PAGE_H - INF_EDGE) { PAGE_H += GROW_STEP; changed = true; }
    let dx = 0, dy = 0;
    while (b0 + dx < INF_EDGE) dx += INF_STEP_W;
    while (b1 + dy < INF_EDGE) dy += GROW_STEP;
    if (changed) {
      pg.w = PAGE_W; pg.h = PAGE_H;
      saveRec('notebooks', curNb);
      invalidateCache(); clampView(); requestRender();
    }
    if (dx || dy) setTimeout(() => shiftInf(pg.id, dx, dy), 0); // אחרי שהפעולה הנוכחית נגמרה
  }
  function shiftInf(pid, dx, dy) {
    if (curPage !== pid || loading) return;
    if (busy() || penIsDown) { setTimeout(() => shiftInf(pid, dx, dy), 300); return; }
    const pg = curPg();
    shiftContent(dx, dy);
    PAGE_W += dx; PAGE_H += dy; pg.w = PAGE_W; pg.h = PAGE_H;
    saveRec('notebooks', curNb);
    view.ox -= dx * view.s; view.oy -= dy * view.s;
    invalidateCache(); clampView(); render();
  }
  // מזיז את כל התוכן של העמוד הפתוח (גם בהיסטוריית הביטול) ושומר
  function shiftContent(dx, dy) {
    if (!dx && !dy) return;
    clearSelection(); shapeEdit = null;
    const pg0 = curPg(); // כמה התוכן זז בסך הכול: שחזור מגיבוי ישן מיישר לפי זה את הכתב הישן עם החדש
    if (pg0) { pg0.sx = (pg0.sx || 0) + dx; pg0.sy = (pg0.sy || 0) + dy; }
    const memo = new Map();
    const mv = (it) => {
      let r = memo.get(it);
      if (r) return r;
      if (it.img) r = makeImg(Object.assign(imgRec(it), { cx: it.cx + dx, cy: it.cy + dy }));
      else {
        const p = Float32Array.from(it.pts);
        for (let i = 0; i < p.length; i += 3) { p[i] += dx; p[i + 1] += dy; }
        r = makeStroke({ id: it.id, page: it.page, type: it.type, color: it.color, size: it.size, t: it.t, g: it.g, pts: p,
          shape: it.shape ? { k: it.shape.k, p: it.shape.p.map((v, i) => v + (i % 2 ? dy : dx)) } : undefined });
      }
      memo.set(it, r);
      return r;
    };
    strokes = strokes.map(mv); images = images.map(mv);
    for (const a of undoStack.concat(redoStack)) { a.add = a.add.map(mv); a.remove = a.remove.map(mv); }
    const all = strokes.concat(images);
    if (all.length) persist(() => DB.put(all));
    pageDirty = true; saveUndoSoon();
  }
  // החזרת דף לגודל רגיל: הכתב עובר לתוך הדף הרגיל (צמוד לימין-למעלה אם הוא גדול ממנו); מה שלא נכנס מוסתר, לא נמחק
  async function normalSize() {
    const pg = curPg();
    if (!pg || busy() || loading) return;
    const base = baseH(pg);
    if (!pg.inf && PAGE_W <= PAGE_W0 && PAGE_H <= base) { toast('הדף כבר בגודל רגיל'); return; }
    let b0 = Infinity, b1 = Infinity, b2 = -Infinity, b3 = -Infinity;
    for (const st of strokes.concat(images)) { const b = st.bbox; if (!b) continue; b0 = Math.min(b0, b[0]); b1 = Math.min(b1, b[1]); b2 = Math.max(b2, b[2]); b3 = Math.max(b3, b[3]); }
    let dx = 0, dy = 0;
    if (b2 > b0 - 1) {
      const m = GRID, snap = (v) => Math.round(v / GRID) * GRID;
      if (b2 - b0 > PAGE_W0 - 2 * m) dx = snap(PAGE_W0 - m - b2);
      else if (b2 > PAGE_W0 - m) dx = snap(PAGE_W0 - m - b2);
      else if (b0 < m) dx = snap(m - b0);
      if (b3 - b1 > base - 2 * m || b1 < m) dy = snap(m - b1);
      else if (b3 > base - m) dy = snap(base - m - b3);
      if ((b2 - b0 > PAGE_W0 - 2 * m || b3 - b1 > base - 2 * m) &&
        !await dialog({ title: 'חלק מהכתב גדול מדף רגיל ולא ייכנס.\nהוא לא יימחק: אם תדליק שוב "דף אינסופי" הוא יחזור.', ok: 'החזרה לגודל רגיל' })) return;
    }
    if (curPg() !== pg) return;
    shiftContent(dx, dy);
    delete pg.inf; delete pg.w; delete pg.h; delete pg.grow;
    PAGE_W = PAGE_W0; PAGE_H = base;
    saveRec('notebooks', curNb);
    view.s = clampScale(view.s); invalidateCache(); clampView(); render(); updateUI();
    toast('הדף חזר לגודל רגיל');
  }
  function toggleInf() {
    const pg = curPg();
    if (!pg) return;
    if (pg.bg) { toast('בעמוד PDF אי אפשר דף אינסופי'); return; }
    pg.inf = !pg.inf;
    saveRec('notebooks', curNb);
    if (pg.inf) maybeGrow(strokes.concat(images));
    toast(pg.inf ? 'דף אינסופי: הדף יתרחב לכל כיוון כשכותבים ליד הקצה' : 'הדף לא יתרחב יותר');
    updateUI();
  }
  function growPage() {
    const pg = curPg();
    if (!pg) return;
    PAGE_H = Math.ceil(PAGE_H / GRID) * GRID + GROW_STEP;
    pg.h = PAGE_H;
    saveRec('notebooks', curNb);
    invalidateCache(); clampView(); render();
    toast('הדף הוארך');
  }
  // הקטנת הדף: מסיר את החלק הריק בסוף, בלי לחתוך כתב (משאיר 4 משבצות ריקות אחרי הכתב)
  function shrinkPage() {
    const pg = curPg();
    if (!pg) return;
    let bottom = 0, right = 0;
    for (const st of strokes.concat(images)) if (st.bbox) { bottom = Math.max(bottom, st.bbox[3]); right = Math.max(right, st.bbox[2]); }
    const base = baseH(pg), h = Math.max(base, Math.ceil((bottom + 4 * GRID) / GRID) * GRID);
    // דף אינסופי: גם החלק הריק בצד ימין מוסר
    const w = Math.max(PAGE_W0, Math.ceil((right + 4 * GRID) / GRID) * GRID);
    if (pg.w > PAGE_W0 && w < PAGE_W) {
      PAGE_W = w;
      if (w > PAGE_W0) pg.w = w; else delete pg.w;
      if (h < PAGE_H) { PAGE_H = h; if (h > base) pg.h = h; else delete pg.h; }
      saveRec('notebooks', curNb);
      view.s = clampScale(view.s); invalidateCache(); clampView(); render();
      toast('הדף הוקטן');
      return;
    }
    if (h >= PAGE_H) { toast(PAGE_H <= base ? 'הדף כבר בגודל רגיל' : 'אין חלק ריק להסרה בסוף הדף'); return; }
    PAGE_H = h;
    if (h > base) pg.h = h; else delete pg.h;
    saveRec('notebooks', curNb);
    invalidateCache(); clampView(); render();
    toast('הדף הוקטן');
  }

  function downloadBlob(blob, name) {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = name;
    document.body.appendChild(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 60000);
  }
  // שומר קובץ בתיקיית ההורדות. באפליקציה לאנדרואיד: דרך התוסף FileSaver, כי ה-WebView מתעלם מהורדות בלי שגיאה.
  // מחזיר { uri, mime } (אנדרואיד) או null (דפדפן). זורק שגיאה אם הקובץ לא נשמר שלם; err.old = האפליקציה המותקנת ישנה
  async function saveOut(blob, name) {
    if (!isNativeApp()) { downloadBlob(blob, name); return null; }
    const call = (m, o) => window.Capacitor.nativePromise('FileSaver', m, o || {});
    try { await call('begin', { name, mime: blob.type || 'application/octet-stream' }); }
    catch (e) { if (!/^(io|sdk)$/.test(e && e.message)) e.old = true; throw e; }
    const STEP = 3 * 512 * 1024;
    for (let i = 0; i < blob.size; i += STEP) {
      const url = await new Promise((res, rej) => { const r = new FileReader(); r.onload = () => res(r.result); r.onerror = () => rej(r.error); r.readAsDataURL(blob.slice(i, i + STEP)); });
      await call('append', { data: url.slice(url.indexOf(',') + 1) });
    }
    const f = await call('finish');
    if (f.size !== blob.size) throw new Error('size');
    return { uri: f.uri, mime: blob.type };
  }
  // אחרי שמירה באפליקציה: אפשר לפתוח או לשתף מיד
  async function savedDialog(f, title) {
    const how = await dialog({ title, list: [{ label: 'פתיחה', value: 'view' }, { label: 'שיתוף (Drive, וואטסאפ…)', value: 'send' }] });
    if (how) openSaved(f, how);
  }
  async function openSaved(f, how) {
    try { await window.Capacitor.nativePromise('FileSaver', 'open', { uri: f.uri, mime: f.mime, how }); }
    catch (e) { console.error(e); toast('לא הצלחתי לפתוח. אם הקובץ לא נמחק, הוא בתיקיית ההורדות.'); }
  }
  // "ה-PDF שייצאתי": 30 האחרונים, הקשה פותחת. הקבצים עצמם בהורדות; כאן רק הקישור אליהם
  async function pdfListMenu() {
    if (!settings.pdfs.length) { info('עוד אין קובצי PDF ברשימה.\nכל PDF שתייצא מעכשיו יופיע כאן.'); return; }
    const p2 = (v) => String(v).padStart(2, '0');
    const f = await dialog({ title: 'ה-PDF שייצאתי', list: settings.pdfs.map((p) => {
      const d = new Date(p.at), n = String(p.name);
      return { label: (n.length > 30 ? n.slice(0, 30) + '…' : n) + ' · ' + dayText(p.at) + ' ' + p2(d.getHours()) + ':' + p2(d.getMinutes()), value: p };
    }) });
    if (f) openSaved({ uri: f.uri, mime: 'application/pdf' }, 'view');
  }
  const OLD_APK = 'הקובץ לא נשמר.\nהאפליקציה המותקנת ישנה: צריך להתקין פעם אחת את קובץ ההתקנה החדש (machberet.apk).';

  // ===================== ייבוא PDF =====================
  // הקובץ נשמר פעם אחת; כל עמוד במחברת מפנה לעמוד שלו בקובץ, וכותבים מעליו כמו על דף ריק
  const pdfFile = $('#pdfFile');
  let pdfTarget = 'new', importBusy = false;
  function pickPdf(target) { pdfTarget = target; pdfFile.click(); }
  pdfFile.addEventListener('change', () => {
    const f = pdfFile.files[0];
    pdfFile.value = '';
    if (f) importPdf(f, pdfTarget);
  });
  async function importPdf(file, target) {
    if (importBusy) return;
    importBusy = true;
    let msg = null, ok = false, pinned = null;
    const dest = target === 'append' ? curNb : null; // המחברת שממנה ביקשו (אפשר לעבור למחברת אחרת בזמן הייבוא)
    try {
      toast('פותח את הקובץ…');
      const pdfjs = await loadPdfjs();
      const bytes = new Uint8Array(await file.arrayBuffer());
      let doc;
      try { doc = await pdfjs.getDocument({ data: bytes.slice(), isEvalSupported: false }).promise; } catch (err) {
        msg = err && err.name === 'PasswordException' ? 'הקובץ מוגן בסיסמה, ואי אפשר לפתוח אותו כאן.' : 'לא הצלחתי לפתוח את הקובץ.\nייתכן שהוא פגום, או שהוא לא PDF.';
        throw err;
      }
      const n = doc.numPages, fileId = uid(), pages = [];
      for (let i = 1; i <= n; i++) {
        const p = await doc.getPage(i);
        const v = p.getViewport({ scale: 1 });
        pages.push({ id: uid(), type: 'blank', bg: { file: fileId, n: i, h: Math.round(PAGE_W0 * v.height / v.width * 100) / 100 } });
        p.cleanup();
        if (n > 20 && i % 10 === 0) toast('מייבא… ' + i + '/' + n);
      }
      pdfPin.add(fileId); pinned = fileId; // לא משתחרר מהזיכרון, ולא נמחק ב-gcFiles, באמצע הייבוא
      await persist(() => DB.putFile({ id: fileId, name: String(file.name || ''), blob: new Blob([bytes], { type: 'application/pdf' }) }));
      pdfDocs.set(fileId, Promise.resolve(doc));
      flushLive(); clearSelection();
      try { await inkConvert(pages.map((pg) => ({ pg, doc })), true); } catch (e) { console.error(e); } // כתב יד → כתב עריך (אם המשתמש רוצה)
      if (dest && lib.notebooks.has(dest.id)) {
        dest.pages.push(...pages);
        dest.updated = Date.now();
        await persist(() => DB.putRec('notebooks', dest));
        await openPage(dest.id, pages[0].id);
      } else {
        const now = Date.now(), name = String(file.name || '').replace(/\.pdf$/i, '').trim().slice(0, 80) || 'PDF';
        const nb = { id: uid(), name, parent: !library.hidden && libView === 'folder' ? libFolder : '', created: now, updated: now, pages, last: pages[0].id };
        lib.notebooks.set(nb.id, nb);
        await persist(() => DB.putRec('notebooks', nb));
        closeLibrary();
        await openPage(nb.id, pages[0].id);
      }
      fitWidth(); render();
      toast(n === 1 ? 'נוסף עמוד אחד מה-PDF' : 'נוספו ' + n + ' עמודים מה-PDF');
      ok = true;
    } catch (err) { console.error(err); } finally { importBusy = false; if (pinned) { pdfPin.delete(pinned); pdfUsed.set(pinned, Date.now()); } }
    if (!ok && await dialog({ title: msg || 'הייבוא לא הצליח.\nשום דבר לא השתנה.', ok: 'נסה שוב' })) pickPdf(target);
  }

  // ===================== כתב יד מ-PDF (TALI's Notes ודומים) → כתב שאפשר לערוך =====================
  // בקבצים כאלה כל קו של כתב הוא צורה סגורה ממולאת: צד אחד של הקו הלוך והצד השני חזור.
  // מוצאים את נקודת הקצה (המקום שבו שני הצדדים נפגשים הכי טוב), מחלקים כל צד לאותו מספר נקודות,
  // והאמצע בין הצדדים = קו האמצע, המרחק ביניהם = העובי. עמוד שיש בו משהו אחר (טקסט, תמונה) לא מומר.
  const INK_OK_OPS = ['save', 'restore', 'transform', 'constructPath', 'clip', 'eoClip', 'endPath', 'fill', 'eoFill',
    'stroke', 'closeStroke', 'setFillRGBColor', 'setStrokeRGBColor', 'setFillGray', 'setStrokeGray', 'setGState',
    'setLineWidth', 'setLineCap', 'setLineJoin', 'setMiterLimit', 'setDash', 'dependency', 'setFillColorSpace', 'setStrokeColorSpace'];
  function inkResample(Q, M) {
    const L = [0];
    for (let i = 1; i < Q.length; i++) L.push(L[i - 1] + Math.hypot(Q[i][0] - Q[i - 1][0], Q[i][1] - Q[i - 1][1]));
    const T = L[L.length - 1], out = [];
    let j = 0;
    for (let i = 0; i < M; i++) {
      const s = M === 1 ? 0 : T * i / (M - 1);
      while (j < Q.length - 2 && L[j + 1] < s) j++;
      if (Q.length < 2) { out.push(Q[0]); continue; }
      const t = Math.min(1, Math.max(0, (s - L[j]) / (L[j + 1] - L[j] || 1)));
      out.push([Q[j][0] + (Q[j + 1][0] - Q[j][0]) * t, Q[j][1] + (Q[j + 1][1] - Q[j][1]) * t]);
    }
    return { out, T };
  }
  function inkCenterline(P) { // P: מתאר סגור → [[x, y, r], ...]
    const N = P.length;
    if (N < 4) {
      let cx = 0, cy = 0, r = 0;
      for (const p of P) { cx += p[0]; cy += p[1]; }
      cx /= N; cy /= N;
      for (const p of P) r = Math.max(r, Math.hypot(p[0] - cx, p[1] - cy));
      return [[cx, cy, r], [cx + 0.01, cy, r]];
    }
    const L = [0];
    for (let i = 1; i <= N; i++) { const a = P[i - 1], b = P[i % N]; L.push(L[i - 1] + Math.hypot(b[0] - a[0], b[1] - a[1])); }
    const T = L[N], sides = (k) => { const B = [P[0]]; for (let i = N - 1; i >= k; i--) B.push(P[i]); return [P.slice(0, k + 1), B]; };
    let best = N >> 1, bc = Infinity;
    for (let k = 1; k < N - 1; k++) {
      if (L[k] < 0.25 * T || L[k] > 0.75 * T) continue;
      const [A, B] = sides(k), ra = inkResample(A, 16).out, rb = inkResample(B, 16).out;
      let c = 0;
      for (let i = 0; i < 16; i++) c += Math.hypot(ra[i][0] - rb[i][0], ra[i][1] - rb[i][1]);
      if (c < bc) { bc = c; best = k; }
    }
    const [A, B] = sides(best);
    // נקודה כל חצי יחידה: כתב קטן שומר על הפרטים
    const M = Math.max(2, Math.min(800, Math.ceil(inkResample(A, 2).T / 0.5) + 1));
    const ra = inkResample(A, M).out, rb = inkResample(B, M).out;
    const C = ra.map((a, i) => [(a[0] + rb[i][0]) / 2, (a[1] + rb[i][1]) / 2, Math.hypot(a[0] - rb[i][0], a[1] - rb[i][1]) / 2]);
    // עובי ממוצע אמיתי = שטח הצורה / אורך קו האמצע (מדויק יותר ממרחק בין הצדדים)
    let area = 0, len = 0;
    for (let i = 0; i < N; i++) { const a = P[i], b = P[(i + 1) % N]; area += a[0] * b[1] - b[0] * a[1]; }
    for (let i = 1; i < C.length; i++) len += Math.hypot(C[i][0] - C[i - 1][0], C[i][1] - C[i - 1][1]);
    C.w = len > 0.5 ? Math.abs(area) / 2 / len : 0;
    return C;
  }
  function inkHex(c) {
    if (typeof c === 'string') return c.startsWith('#') ? c.slice(0, 7) : '#000000';
    return '#' + [0, 1, 2].map((i) => Math.round(+c[i] || 0).toString(16).padStart(2, '0')).join('');
  }
  // סורק עמוד: null אם אי אפשר להמיר אותו, אחרת { list: [{P, color, hl}], paper, h }
  async function inkScan(doc, n) {
    const pdfjs = await loadPdfjs(), OPS = pdfjs.OPS, names = {};
    for (const k in OPS) names[OPS[k]] = k;
    const page = await doc.getPage(n);
    const vp = page.getViewport({ scale: 1 }), k0 = PAGE_W0 / vp.width;
    const ol = await page.getOperatorList();
    page.cleanup();
    for (const f of ol.fnArray) if (!INK_OK_OPS.includes(names[f])) return null;
    const mul = (a, b) => [a[0] * b[0] + a[2] * b[1], a[1] * b[0] + a[3] * b[1], a[0] * b[2] + a[2] * b[3], a[1] * b[2] + a[3] * b[3], a[0] * b[4] + a[2] * b[5] + a[4], a[1] * b[4] + a[3] * b[5] + a[5]];
    let ctm = page.getViewport({ scale: k0 }).transform.slice(), path = null, color = '#000000', alpha = 1;
    const stack = [], list = [];
    let hz = 0, vt = 0;
    for (let i = 0; i < ol.fnArray.length; i++) {
      const f = ol.fnArray[i], a = ol.argsArray[i];
      if (f === OPS.save) stack.push([ctm, color, alpha]);
      else if (f === OPS.restore) { const s = stack.pop(); if (s) [ctm, color, alpha] = s; }
      else if (f === OPS.transform) ctm = mul(ctm, a);
      else if (f === OPS.setFillRGBColor) color = inkHex(a);
      else if (f === OPS.setGState) { for (const [key, v] of a[0]) if (key === 'ca') alpha = +v; }
      else if (f === OPS.constructPath) path = a;
      else if (f === OPS.endPath) path = null;
      else if ((f === OPS.fill || f === OPS.eoFill || f === OPS.stroke) && path) {
        const ops = path[0], c = path[1], subs = [];
        let cur = null, j = 0;
        const pt = (x, y) => [ctm[0] * x + ctm[2] * y + ctm[4], ctm[1] * x + ctm[3] * y + ctm[5]];
        for (const op of ops) {
          if (op === 19) { j += 4; cur = null; continue; } // מלבן = רקע, מדלגים
          if (op === 13) { cur = [pt(c[j], c[j + 1])]; subs.push(cur); j += 2; }
          else if (op === 14) { if (cur) cur.push(pt(c[j], c[j + 1])); j += 2; }
          else if (op === 15) { if (cur) cur.push(pt(c[j + 4], c[j + 5])); j += 6; }
          else if (op === 16 || op === 17) { if (cur) cur.push(pt(c[j + 2], c[j + 3])); j += 4; }
        }
        if (f === OPS.stroke) { // קווי הדף: אופקי / אנכי
          for (const s of subs) if (s.length === 2) {
            const dx = Math.abs(s[1][0] - s[0][0]), dy = Math.abs(s[1][1] - s[0][1]);
            if (dy < 0.5 && dx > PAGE_W0 * 0.5) hz++; else if (dx < 0.5 && dy > PAGE_W0 * 0.5) vt++;
          }
        } else for (const s of subs) if (s.length >= 2) list.push({ P: s, color, hl: alpha < 0.9 });
        path = null;
      }
    }
    if (!list.length) return null;
    return { list, paper: hz > 3 && vt > 3 ? 'grid' : hz > 3 ? 'lines' : 'blank', h: vp.height * k0 };
  }
  function inkRecs(scan, pageId) {
    const recs = [];
    for (const it of scan.list) {
      const C = inkCenterline(it.P), n = C.length, pts = new Float32Array(n * 3);
      // עובי ממוצע בלי הקצוות (שם שני הצדדים נפגשים והעובי 0). כדורי: רדיוס = גודל × 0.45; מדגש: גודל × 0.5
      let rsum = 0, rn = 0;
      for (let i = 0; i < n; i++) if (n < 5 || (i > 0 && i < n - 1)) { rsum += C[i][2]; rn++; }
      const r = C.w ? C.w / 2 : rn ? rsum / rn : 0.5;
      C.forEach((c, i) => { pts[i * 3] = c[0]; pts[i * 3 + 1] = c[1]; pts[i * 3 + 2] = 0.5; });
      if (it.hl) recs.push({ id: newId(), page: pageId, type: 'hl', color: it.color, size: Math.max(1, 2 * r), pts });
      else recs.push({ id: newId(), page: pageId, type: 'felt', color: it.color, size: Math.max(0.3, r / 0.45), pts });
    }
    return recs;
  }
  // items: [{ pg, doc }]. שואל לפני ההמרה. מחזיר כמה עמודים הומרו (העמודים משתנים במקום; שמירת המחברת על הקורא)
  async function inkConvert(items, quiet) {
    const found = [];
    for (const it of items) {
      try { const s = await inkScan(it.doc, it.pg.bg.n); if (s) found.push({ pg: it.pg, s }); } catch (e) { console.error(e); }
    }
    if (!found.length) { if (!quiet) toast('לא נמצא כתב יד שאפשר להמיר'); return 0; }
    const cnt = found.length === 1 ? 'בעמוד אחד' : 'ב-' + found.length + ' עמודים';
    if (!await dialog({ title: 'נמצא כתב יד ' + cnt + '.\nלהפוך אותו לכתב רגיל של המחברת, שאפשר לבחור בלאסו, להזיז, להעתיק ולמחוק?', ok: 'להפוך לכתב', cancel: 'להשאיר כמו שהוא' })) return 0;
    toast('ממיר כתב…');
    let done = 0;
    for (const { pg, s } of found) {
      const recs = inkRecs(s, pg.id);
      await persist(() => DB.put(recs));
      delete pg.bg;
      pg.type = s.paper;
      const h = Math.ceil(s.h / GRID) * GRID;
      if (h > PAGE_H0) pg.h = h; else delete pg.h;
      setThumbUrl(pg.id, null); histories.delete(pg.id);
      done++;
      await new Promise((r) => setTimeout(r));
    }
    return done;
  }
  async function inkConvertNb() {
    if (!curNb || viewOnly) return;
    flushLive(); clearSelection();
    const items = [], nb = curNb; // (אפשר לעבור למחברת אחרת בזמן הסריקה)
    for (const pg of nb.pages) if (pg.bg) { try { items.push({ pg, doc: await getPdf(pg.bg.file) }); } catch (e) { console.error(e); } }
    if (!items.length) { toast('אין במחברת עמודי PDF'); return; }
    let n = 0;
    try { n = await inkConvert(items); } catch (e) { console.error(e); }
    if (!n) return;
    nb.updated = Date.now();
    await persist(() => DB.putRec('notebooks', nb));
    if (curNb === nb) await openPage(nb.id, curPage);
    else sideReload();
    toast(n === 1 ? 'עמוד אחד הומר לכתב' : n + ' עמודים הומרו לכתב');
  }

  // ===================== הוספת תמונה (לוח, גלריה, מצלמה) =====================
  const IMG_MAX = 2048; // צד ארוך מקסימלי; תמונה גדולה יותר מוקטנת (חוסך מקום וזיכרון)
  async function prepImageBlob(blob) {
    const bmp = await createImageBitmap(blob);
    let w = bmp.width, h = bmp.height, out = blob;
    if (!w || !h) throw new Error('empty');
    const png = blob.type === 'image/png';
    if (Math.max(w, h) > IMG_MAX || !/^image\/(png|jpeg|webp)$/.test(blob.type) || blob.size > 4e6) {
      const k = Math.min(1, IMG_MAX / Math.max(w, h));
      const c = document.createElement('canvas');
      c.width = Math.max(1, Math.round(w * k)); c.height = Math.max(1, Math.round(h * k));
      const g = c.getContext('2d');
      if (!png) { g.fillStyle = '#fff'; g.fillRect(0, 0, c.width, c.height); }
      g.imageSmoothingQuality = 'high';
      g.drawImage(bmp, 0, 0, c.width, c.height);
      out = await new Promise((res) => c.toBlob(res, png ? 'image/png' : 'image/jpeg', 0.9));
      w = c.width; h = c.height;
      c.width = 0; // שחרור זיכרון מיד
    }
    if (bmp.close) bmp.close();
    if (!out) throw new Error('encode');
    return { blob: out, w, h };
  }
  let imgAt = null; // מקום שנבחר בלחיצה ארוכה; התמונה תמוקם שם
  async function insertImage(blob, retry) {
    const at = imgAt, pid = curPage;
    if (!curPage || loading) return;
    if (viewOnly) setViewOnly(false);
    let r;
    try { r = await prepImageBlob(blob); } catch (err) {
      console.error(err);
      if (await dialog({ title: 'לא הצלחתי לפתוח את התמונה.', ok: retry ? 'נסה שוב' : 'סגירה', noCancel: !retry }) && retry) retry();
      return;
    }
    backTo(pid);
    flushLive(); clearSelection();
    // במרכז מה שרואים על המסך, בגודל שנראה טבעי, ולא גדול מהמסך
    const vx0 = Math.max(0, -view.ox / view.s), vy0 = Math.max(0, -view.oy / view.s);
    const vx1 = Math.min(PAGE_W, (W - view.ox) / view.s), vy1 = Math.min(PAGE_H, (H - view.oy) / view.s);
    const vw = Math.max(100, vx1 - vx0), vh = Math.max(100, vy1 - vy0);
    let w = r.w / dpr / view.s, h = r.h / dpr / view.s;
    const k = Math.min(1, vw * 0.8 / w, vh * 0.8 / h, PAGE_W * 0.9 / w);
    w *= k; h *= k;
    imgAt = null;
    const x = Math.max(0, Math.min(PAGE_W - w, (at ? at.x : (vx0 + vx1) / 2) - w / 2));
    const y = Math.max(0, Math.min(PAGE_H - h, (at ? at.y : (vy0 + vy1) / 2) - h / 2));
    const im = makeImg({ id: newId(), page: curPage, blob: r.blob, mime: r.blob.type, cx: x + w / 2, cy: y + h / 2, iw: w, ih: h, ang: 0 });
    commit({ add: [im], remove: [] });
    sel = makeSel([im]);
    updateUI();
    render();
    toast('גוררים להזזה, פינה לשינוי גודל. חיתוך וסיבוב בסרגל.');
  }
  const galFile = $('#galFile'), camFile = $('#camFile');
  for (const inp of [galFile, camFile]) {
    inp.addEventListener('change', () => {
      const f = inp.files[0];
      inp.value = '';
      if (f) insertImage(f, () => inp.click());
    });
  }
  async function pasteImage() {
    let msg = 'לא הצלחתי לקרוא את הלוח.\nאם הדפדפן שואל, צריך לאשר גישה ללוח.';
    try {
      if (isNativeApp()) { // WebView חוסם קריאה מהלוח: דרך התוסף
        msg = 'לא הצלחתי לקרוא את הלוח.';
        const c = await window.Capacitor.nativePromise('AppTools', 'pasteImage', {});
        if (c && c.data) { insertImage(await (await fetch('data:' + c.mime + ';base64,' + c.data)).blob(), pasteImage); return; }
        msg = 'אין תמונה בלוח.\nמעתיקים תמונה (למשל צילום מסך: שיתוף ← העתקה), ואז מנסים שוב.';
      } else if (navigator.clipboard && navigator.clipboard.read) {
        for (const it of await navigator.clipboard.read()) {
          const t = it.types.find((x) => x.startsWith('image/'));
          if (t) { insertImage(await it.getType(t), pasteImage); return; }
        }
        msg = 'אין תמונה בלוח.\nמעתיקים תמונה (למשל צילום מסך: שיתוף ← העתקה), ואז מנסים שוב.';
      }
    } catch (err) { console.error(err); }
    if (await dialog({ title: msg, ok: 'נסה שוב' })) pasteImage();
  }
  document.addEventListener('paste', (e) => {
    if (!library.hidden || !dlg.hidden || !e.clipboardData) return;
    if (e.target && e.target.closest && e.target.closest('input, textarea')) return; // הדבקה בתוך שדה טקסט (חלון הקלדה): לא לדף
    const f = [...e.clipboardData.files].find((x) => x.type.startsWith('image/'));
    if (f) { e.preventDefault(); imgAt = null; insertImage(f); }
  });

  // ===================== ייצוא PDF =====================
  // כתב וקווי הדף כווקטורים (חדים בכל זום), עמוד PDF מיובא נשאר המקורי, ותמונות כמו שהן במחברת
  let pdfLibP = null;
  function loadPdfLib() {
    if (window.PDFLib) return Promise.resolve(window.PDFLib);
    if (!pdfLibP) {
      pdfLibP = new Promise((res, rej) => {
        const s = document.createElement('script');
        s.src = 'lib/pdf-lib.min.js';
        s.onload = () => (window.PDFLib ? res(window.PDFLib) : rej(new Error('pdflib')));
        s.onerror = () => rej(new Error('pdflib'));
        document.head.appendChild(s);
      });
      pdfLibP.catch(() => { pdfLibP = null; });
    }
    return pdfLibP;
  }
  const f2 = (v) => Math.round(v * 100) / 100;
  function pdfRgb(P, c) { const [r, g, b] = hexRgb(c); return P.rgb(r / 255, g / 255, b / 255); }
  // "קנבס" שמתרגם את ציור קווי הדף (drawPaper) לפקודות PDF
  function pdfPaperCtx(P, page, k, Hpt) {
    let d = '', fill = '#ffffff', strokeC = '#000000', lw = 1;
    return {
      globalAlpha: 1,
      set fillStyle(v) { fill = v; },
      set strokeStyle(v) { strokeC = v; },
      set lineWidth(v) { lw = v; },
      fillRect(x, y, w, h) { page.drawRectangle({ x: x * k, y: Hpt - (y + h) * k, width: w * k, height: h * k, color: pdfRgb(P, fill) }); },
      beginPath() { d = ''; },
      moveTo(x, y) { d += 'M ' + f2(x) + ' ' + f2(y) + ' '; },
      lineTo(x, y) { d += 'L ' + f2(x) + ' ' + f2(y) + ' '; },
      stroke() { if (d) page.drawSvgPath(d, { x: 0, y: Hpt, scale: k, borderColor: pdfRgb(P, strokeC), borderWidth: lw }); },
    };
  }
  // נקודות לאורך הקו המוחלק [x, y, רדיוס, ...], באותה עקומה כמו על המסך
  function strokeSamples(st) {
    const pts = st.pts, n = st.n, out = [], ar = st.arc;
    sp(pts, n, 0, B);
    out.push(B[0], B[1], radiusAt(st, B[2], 0));
    for (let i = 0; i < n - 1; i++) {
      sp(pts, n, i - 1, A); sp(pts, n, i, B); sp(pts, n, i + 1, C); sp(pts, n, i + 2, D);
      const steps = curveSteps(Math.hypot(C[0] - B[0], C[1] - B[1]), 3);
      const s0 = ar ? ar[Math.min(i, n - 1)] : 0, s1 = ar ? ar[Math.min(i + 1, n - 1)] : 0;
      for (let q = 1; q <= steps; q++) {
        const t = q / steps, t2 = t * t, t3 = t2 * t;
        const x = 0.5 * (2 * B[0] + (C[0] - A[0]) * t + (2 * A[0] - 5 * B[0] + 4 * C[0] - D[0]) * t2 + (3 * B[0] - A[0] - 3 * C[0] + D[0]) * t3);
        const y = 0.5 * (2 * B[1] + (C[1] - A[1]) * t + (2 * A[1] - 5 * B[1] + 4 * C[1] - D[1]) * t2 + (3 * B[1] - A[1] - 3 * C[1] + D[1]) * t3);
        out.push(x, y, radiusAt(st, B[2] + (C[2] - B[2]) * t, s0 + (s1 - s0) * t));
      }
    }
    return out;
  }
  function pdfStroke(P, page, st, k, Hpt) {
    const color = pdfRgb(P, st.color), S = strokeSamples(st), m = S.length / 3;
    const opacity = st.type === 'hl' ? HL_ALPHA : undefined;
    if (m === 1) { page.drawCircle({ x: S[0] * k, y: Hpt - S[1] * k, size: Math.max(0.2, S[2]) * k, color, opacity }); return; }
    const opt = (w) => ({ x: 0, y: Hpt, scale: k, borderColor: color, borderWidth: w, borderOpacity: opacity, borderLineCap: P.LineCapStyle.Round });
    page.pushOperators(P.pushGraphicsState(), P.setLineJoin(P.LineJoinStyle.Round));
    if (st.type === 'felt' || st.type === 'hl') { // עובי אחיד: מסלול אחד (גם כדי שמדגש שקוף לא יכהה בחפיפות)
      let d = 'M ' + f2(S[0]) + ' ' + f2(S[1]);
      for (let i = 1; i < m; i++) d += ' L ' + f2(S[i * 3]) + ' ' + f2(S[i * 3 + 1]);
      page.drawSvgPath(d, opt(Math.max(0.2, S[2] * 2)));
    } else { // עובי משתנה: רצפים של מקטעים באותו עובי (בקפיצות של 0.25), עם קצוות עגולים
      let d = '', q = -1;
      for (let i = 0; i < m - 1; i++) {
        const w = Math.max(0.25, Math.round((S[i * 3 + 2] + S[i * 3 + 5]) / 0.25) * 0.25);
        if (w !== q) { if (d) page.drawSvgPath(d, opt(q)); q = w; d = 'M ' + f2(S[i * 3]) + ' ' + f2(S[i * 3 + 1]); }
        d += ' L ' + f2(S[i * 3 + 3]) + ' ' + f2(S[i * 3 + 4]);
      }
      if (d) page.drawSvgPath(d, opt(q));
    }
    page.pushOperators(P.popGraphicsState());
  }
  async function pdfImage(P, doc, page, im, k, Hpt) {
    const c = im.crop, plain = c[0] === 0 && c[1] === 0 && c[2] === 1 && c[3] === 1;
    const png = im.mime === 'image/png';
    let bytes;
    if (plain && (png || im.mime === 'image/jpeg')) bytes = new Uint8Array(await im.blob.arrayBuffer());
    else { // חיתוך / סוג אחר: מכינים את החלק שמוצג (הסיבוב נעשה ב-PDF עצמו)
      const b = await decodeImg(im);
      if (!b) return;
      const cv = document.createElement('canvas');
      cv.width = Math.max(1, Math.round((c[2] - c[0]) * b.width)); cv.height = Math.max(1, Math.round((c[3] - c[1]) * b.height));
      const g = cv.getContext('2d');
      if (!png) { g.fillStyle = '#fff'; g.fillRect(0, 0, cv.width, cv.height); }
      g.drawImage(b, c[0] * b.width, c[1] * b.height, (c[2] - c[0]) * b.width, (c[3] - c[1]) * b.height, 0, 0, cv.width, cv.height);
      const blob = await new Promise((res) => cv.toBlob(res, png ? 'image/png' : 'image/jpeg', 0.92));
      cv.width = 0; // שחרור זיכרון מיד (בייצוא PDF עם הרבה תמונות)
      if (!blob) throw new Error('encode');
      bytes = new Uint8Array(await blob.arrayBuffer());
    }
    const emb = png ? await doc.embedPng(bytes) : await doc.embedJpg(bytes);
    // הפינה השמאלית-תחתונה של התמונה; ב-PDF הציר למעלה, ולכן סיבוב עם כיוון השעון הוא שלילי
    const [bx, by] = imgWorld(im, -im.iw / 2, im.ih / 2);
    page.drawImage(emb, { x: bx * k, y: Hpt - by * k, width: im.iw * k, height: im.ih * k, rotate: P.degrees(-im.ang) });
  }
  // עמוד מהקובץ המקורי (וקטורי). אם אי אפשר (למשל קובץ מוצפן): כתמונה ברזולוציה גבוהה
  async function pdfSrcPage(P, srcDocs, bg) {
    let src = srcDocs.get(bg.file);
    if (src === undefined) {
      try { src = await P.PDFDocument.load(await fileBytes(bg.file)); } catch (e) { console.error(e); src = null; }
      srcDocs.set(bg.file, src);
    }
    if (!src || bg.n > src.getPageCount()) return null;
    return src.getPage(bg.n - 1);
  }
  async function pdfRasterBg(P, doc, page, pg, k, Hpt) {
    const pdoc = await getPdf(pg.bg.file), p = await pdoc.getPage(pg.bg.n);
    const v1 = p.getViewport({ scale: 1 }), vp = p.getViewport({ scale: 2000 / v1.width });
    const c = document.createElement('canvas');
    c.width = Math.round(vp.width); c.height = Math.round(vp.height);
    const g = c.getContext('2d');
    g.fillStyle = '#fff'; g.fillRect(0, 0, c.width, c.height);
    await p.render({ canvasContext: g, viewport: vp }).promise;
    p.cleanup(); // משאבי העמוד ב-pdf.js
    const blob = await new Promise((res) => c.toBlob(res, 'image/jpeg', 0.9));
    c.width = 0;
    if (!blob) throw new Error('encode');
    const emb = await doc.embedJpg(new Uint8Array(await blob.arrayBuffer()));
    page.drawImage(emb, { x: 0, y: Hpt - pg.bg.h * k, width: PAGE_W0 * k, height: pg.bg.h * k });
  }
  let exportBusy = false;
  async function exportPdf(pages, name) {
    if (exportBusy || !pages.length) return;
    exportBusy = true;
    let failed = false, saved = null, old = false;
    try {
      toast('מכין PDF…');
      flushLive();
      await saveChain;
      const P = await loadPdfLib();
      const doc = await P.PDFDocument.create();
      const srcDocs = new Map();
      let i = 0;
      for (const pg of pages) {
        if (pages.length > 3) toast('מכין PDF… ' + (++i) + '/' + pages.length);
        const data = await pageData(pg.id), H = pg.id === curPage ? PAGE_H : pageH(pg), PW = pg.id === curPage ? PAGE_W : pageW(pg);
        let k = Math.min(595.28 / PAGE_W0, 14000 / PW, 14000 / H), emb = null, rot = 0; // רוחב A4 (דף אינסופי: עד גבול הגודל של PDF)
        if (pg.bg) {
          const sp = await pdfSrcPage(P, srcDocs, pg.bg);
          if (sp) {
            try {
              const cb = sp.getCropBox();
              emb = await doc.embedPage(sp, { left: cb.x, bottom: cb.y, right: cb.x + cb.width, top: cb.y + cb.height });
              rot = ((sp.getRotation().angle % 360) + 360) % 360;
              k = (rot % 180 ? emb.height : emb.width) / PW;
            } catch (e) { console.error(e); emb = null; }
          }
        }
        const Hpt = H * k, page = doc.addPage([PW * k, Hpt]);
        withH(H, () => drawPaper(pdfPaperCtx(P, page, k, Hpt), pg.type, false, 0.8, 0, 0, PAGE_W, H, gsOf(pg)), PW);
        if (emb) {
          const w0 = emb.width, h0 = emb.height, base = Hpt - (rot % 180 ? w0 : h0);
          const o = rot === 90 ? [0, base + w0, -90] : rot === 180 ? [w0, base + h0, 180] : rot === 270 ? [h0, base, 90] : [0, base, 0];
          page.drawPage(emb, { x: o[0], y: o[1], rotate: P.degrees(o[2]) });
        } else if (pg.bg) await pdfRasterBg(P, doc, page, pg, k, Hpt);
        for (const im of data.images) await pdfImage(P, doc, page, im, k, Hpt);
        for (const st of data.strokes) if (st.type !== 'tape') pdfStroke(P, page, st, k, Hpt);
      }
      const bytes = await doc.save();
      // בדיקה: פותחים את הקובץ שנוצר ומוודאים שכל העמודים שם
      if ((await P.PDFDocument.load(bytes)).getPageCount() !== pages.length) throw new Error('verify');
      saved = await saveOut(new Blob([bytes], { type: 'application/pdf' }), 'machberet-' + safeName(name) + '-' + fileStamp() + '.pdf');
      toast('ה-PDF נשמר בתיקיית ההורדות ✓');
    } catch (err) { console.error(err); failed = true; old = !!err.old; } finally { exportBusy = false; }
    if (old) { info(OLD_APK); return; }
    if (saved) {
      const own = [...lib.notebooks.values()].find((n) => n.pages.includes(pages[0]));
      settings.pdfs = [Object.assign({ uri: saved.uri, name, at: Date.now() }, own ? { nb: own.id, pg: pages[0].id } : {})].concat(settings.pdfs).slice(0, 30);
      saveSettings();
      savedDialog(saved, 'ה-PDF נשמר בתיקיית ההורדות ✓');
    }
    if (failed && await dialog({ title: 'הייצוא ל-PDF לא הצליח.\nשום דבר לא השתנה.', ok: 'נסה שוב' })) exportPdf(pages, name);
  }
  async function exportPdfMenu() {
    if (!curNb) return;
    const nb = curNb, pg = curPg();
    let what = 'all';
    if (nb.pages.length > 1) {
      what = await dialog({ title: 'ייצוא ל-PDF', list: [
        { label: 'העמוד הזה', value: 'page' }, { label: 'כל המחברת (' + nb.pages.length + ' עמודים)', value: 'all' }] });
      if (!what) return;
    }
    exportPdf(what === 'page' && pg ? [pg] : nb.pages.slice(), nb.name + (what === 'page' ? '-עמוד' + (nb.pages.indexOf(pg) + 1) : ''));
  }

  // ===================== תפריט "..." =====================
  const paperGrid = $('#paperGrid');
  buildPaperTiles(paperGrid, () => curType, setPaper);
  function updateMenu() {
    paperGrid.querySelectorAll('[data-paper]').forEach((b) => b.classList.toggle('active', b.dataset.paper === curType));
    // מוצג רק מה שרלוונטי עכשיו: גודל רגיל / הסרת ריק רק לדף שגדל, כתיבה בין עמודים רק בגלילה רציפה
    const pg = curPg(), big = !!pg && (!!pg.inf || PAGE_W > PAGE_W0 || PAGE_H > baseH(pg));
    $('#normalBtn').hidden = !big;
    $('#shrinkBtn').hidden = !big;
    $('#crossBtn').hidden = !settings.continuous;
    $('#pdfListBtn').hidden = !isNativeApp(); // בדפדפן אי אפשר לפתוח קובץ מההורדות
    $('#darkBtn').classList.toggle('on', settings.dark);
    $('#growBtn').classList.toggle('on', !!(curPg() && curPg().grow));
    $('#infBtn').classList.toggle('on', !!(curPg() && curPg().inf));
    $('#crossBtn').classList.toggle('on', settings.cross);
    $('#fingerBtn').textContent = 'ציור באצבע: ' + FINGER_NAMES[settings.finger];
    $('#contBtn').classList.toggle('on', settings.continuous);
    $('#favBtn').classList.toggle('on', !!(curPg() && curPg().fav));
    $('#fullBtn').classList.toggle('on', !!document.fullscreenElement);
    $('#viewBtn').classList.toggle('on', viewOnly);
    $('#fastBtn').classList.toggle('on', settings.fastInk);
  }
  $('#more').addEventListener('click', (e) => {
    e.stopPropagation();
    const wasHidden = menu.hidden;
    closePops();
    if (wasHidden) updateMenu();
    menu.hidden = !wasHidden;
  });
  document.addEventListener('pointerdown', (e) => {
    const t = e.target;
    if (!menu.hidden && !menu.contains(t) && !t.closest('#more')) closeMenu();
    if (!palette.hidden && !palette.contains(t) && !t.closest('.swatch.add')) closePalette();
    // החלפת גודל/צבע בסרגל לא סוגרת את תפריט העט, כדי לראות את השינוי ב"נסה כאן"
    const keepPen = t.closest('.swatch:not(.add)');
    for (const [k, el] of Object.entries(pops)) {
      if (k === 'pen' && keepPen) continue;
      if (!el.hidden && !el.contains(t) && !t.closest('[data-tool=' + k + ']')) el.hidden = true;
    }
    if (!colorEdit.hidden && !colorEdit.contains(t)) colorEdit.hidden = true;
    if (!ctxMenu.hidden && !ctxMenu.contains(t)) ctxMenu.hidden = true;
    if (!pagesPanel.hidden && !pagesPanel.contains(t) && !t.closest('#pagesBtn') && !t.closest('#dlg') && !t.closest('#pgDlg') && !t.closest('#popMenu')) pagesPanel.hidden = true;
  });
  menu.addEventListener('click', async (e) => {
    const btn = e.target.closest('button');
    if (!btn) return;
    if (btn.dataset.paper) return; // סוג דף: מטופל באריחים, והתפריט נשאר פתוח כדי לראות את השינוי
    if (btn.classList.contains('msub-head')) { // קבוצה: נפתחת/נסגרת במקום, אחת בכל פעם
      const k = btn.dataset.sub;
      menu.querySelectorAll('.msub').forEach((d) => { d.hidden = d.dataset.sub !== k || !d.hidden; });
      menu.querySelectorAll('.msub-head').forEach((h) => h.classList.toggle('open', !menu.querySelector('.msub[data-sub="' + h.dataset.sub + '"]').hidden));
      return;
    }
    const cmd = btn.dataset.cmd;
    closeMenu();
    if (cmd === 'fit') { fitWidth(); render(); }
    else if (cmd === 'cont') {
      settings.continuous = !settings.continuous; saveSettings();
      clearOthers(); clampView(); render();
      if (split) { withSide(() => { clearOthers(); clampView(); }); drawSide(); }
      toast(settings.continuous ? 'גלילה רציפה: העמודים אחד אחרי השני' : 'עמוד אחד בכל פעם');
    } else if (cmd === 'fav') { const pg = curPg(); if (pg) { pg.fav = !pg.fav; saveRec('notebooks', curNb); toast(pg.fav ? 'העמוד נוסף למועדפים ★' : 'העמוד הוסר מהמועדפים'); } }
    else if (cmd === 'inf') toggleInf();
    else if (cmd === 'normal') normalSize();
    else if (cmd === 'cross') {
      settings.cross = !settings.cross; saveSettings(); updateUI();
      toast(settings.cross ? 'קו שעובר לעמוד הבא נשמר בשני העמודים' : 'קו נשאר רק בעמוד שבו התחיל');
    }
    else if (cmd === 'finger') {
      settings.finger = { auto: 'on', on: 'off', off: 'auto' }[settings.finger];
      saveSettings();
      toast({ auto: 'אצבע מציירת רק אם העט עוד לא נגע במסך במכשיר הזה', on: 'אצבע אחת מציירת, שתיים גוללות ומזיזות', off: 'אצבע רק גוללת ומזיזה' }[settings.finger]);
      updateUI();
    }
    else if (cmd === 'grow') { const pg = curPg(); if (pg) { pg.grow = !pg.grow; saveRec('notebooks', curNb); toast(pg.grow ? 'הדף יתארך כשכותבים ליד הסוף' : 'הדף לא יתארך יותר'); } }
    else if (cmd === 'shrink') shrinkPage();
    else if (cmd === 'dark') { settings.dark = !settings.dark; saveSettings(); applyDark(); }
    else if (cmd === 'full') toggleFullscreen();
    else if (cmd === 'view') setViewOnly(!viewOnly);
    else if (cmd === 'hidebar') setBarHidden(true);
    else if (cmd === 'backup') exportBackup({ nb: curNb && curNb.id });
    else if (cmd === 'imgGal') { imgAt = null; galFile.click(); }
    else if (cmd === 'imgCam') { imgAt = null; camFile.click(); }
    else if (cmd === 'imgPaste') { imgAt = null; pasteImage(); }
    else if (cmd === 'stk') openStickers();
    else if (cmd === 'pdfAdd') pickPdf('append');
    else if (cmd === 'pdfInk') inkConvertNb();
    else if (cmd === 'pdfExport') exportPdfMenu();
    else if (cmd === 'pdfList') pdfListMenu();
    else if (cmd === 'recs') recListMenu();
    else if (cmd === 'sums') sumListMenu();
    else if (cmd === 'ask') askNotebook();
    else if (cmd === 'aihist') aiHistMenu();
    else if (cmd === 'fast') {
      if (recorder || recPaused) { toast('קודם עוצרים את ההקלטה, ואז משנים'); return; }
      if (importBusy || exportBusy || backupBusy) { toast('יש פעולה באמצע. אפשר לנסות שוב בעוד רגע'); return; }
      settings.fastInk = !settings.fastInk;
      saveSettings();
      flushLive();
      saveChain.then(() => location.reload()); // הגדרת הקנבס נקבעת רק בטעינה
    } else if (cmd === 'clear') {
      clearSelection();
      if (!(strokes.length || images.length) || viewOnly || loading) return;
      if (await dialog({ title: 'לנקות את כל הדף?\nאפשר להחזיר עם "ביטול".', ok: 'ניקוי' })) commit({ add: [], remove: strokes.concat(images) });
    }
  });

  // ===================== הקלטה =====================
  // הקלטה שייכת למחברת שבה התחילה: nb.recs = [{id, start, dur, mime}] (start = Date.now() בתחילת ההקלטה, dur במילישניות).
  // הקול במאגר files: { id: 'rec:…', blob }. בזמן ההקלטה כל 5 שניות נשמר חלק ('recpart:<id>:<מספר>'),
  // כך שגם אם האפליקציה נסגרת באמצע, מה שהוקלט עד אז לא הולך לאיבוד (מאוחד בפתיחה הבאה, recRecover).
  // כל קו שומר מתי נכתב (t). הקשה באצבע על כתב = ניגון מהרגע שבו נכתב (קצת לפני).
  const REC_SLICE = 5000, REC_LEAD = 1.5;
  const recBtn = $('#recBtn'), recTime = $('#recTime'), player = $('#player');
  const plPlay = $('#plPlay'), plSeek = $('#plSeek'), plTime = $('#plTime'), plDur = $('#plDur'), plList = $('#plList');
  let recorder = null, recBusy = false, wakeLock = null;
  const audio = new Audio();
  audio.preload = 'auto';
  let play = null; // { nb, meta, url }
  const fmtTime = (sec) => {
    sec = Math.max(0, Math.floor(sec || 0));
    const h = Math.floor(sec / 3600), m = Math.floor(sec / 60) % 60, s = String(sec % 60).padStart(2, '0');
    return h ? h + ':' + String(m).padStart(2, '0') + ':' + s : m + ':' + s;
  };
  const partPrefix = (id) => 'recpart:' + id + ':';

  // הקול של הקלטה: הקובץ השלם, ואם עוד לא אוחד (הקלטה פעילה / נקטעה) מחברים את החלקים
  async function recBlob(id) {
    const r = await DB.getFile(id);
    const keys = (await DB.fileIds()).map(String).filter((k) => k.startsWith(partPrefix(id))).sort();
    if (!keys.length) { const q = r || await DB.getFile(id); return q && q.blob ? q.blob : null; } // (אוחד בדיוק עכשיו, בין שתי הקריאות)
    const parts = r && r.blob ? [r.blob] : [];
    for (const k of keys) { const p = await DB.getFile(k); if (p && p.blob) parts.push(p.blob); }
    return parts.length ? new Blob(parts, { type: (parts[parts.length - 1].type || 'audio/webm') }) : null;
  }
  // ההקלטות שהקול שלהן כבר כאן, גם אם עוד לא אוחדו מהחלקים (אחרת שחזור + איחוד = הקול פעמיים)
  async function haveAudio() {
    return new Set((await DB.fileIds()).map(String).map((s) => (s.startsWith('recpart:') ? s.slice(8, s.lastIndexOf(':')) : s)));
  }
  // איחוד החלקים לקובץ אחד (בפעולה אחת: אם נכשל, החלקים נשארים)
  async function mergeRec(id) {
    const keys = (await DB.fileIds()).map(String).filter((k) => k.startsWith(partPrefix(id)));
    if (!keys.length) return;
    const blob = await recBlob(id);
    if (blob) await DB.mergeFile({ id, blob }, keys);
  }
  // בפתיחה: הקלטה שנקטעה (האפליקציה נסגרה באמצע) מאוחדת ונשמרת
  async function recRecover() {
    try {
      const keys = (await DB.fileIds()).map(String).filter((k) => k.startsWith('recpart:'));
      const ids = new Set(keys.map((k) => k.slice(8, k.lastIndexOf(':'))));
      for (const id of ids) {
        if (recorder && recorder.meta.id === id) continue;
        const nb = [...lib.notebooks.values()].find((n) => (n.recs || []).some((m) => m.id === id));
        if (nb) { await persist(() => mergeRec(id)); nb.updated = Date.now(); saveRec('notebooks', nb); }
        else await persist(() => DB.delFiles(keys.filter((k) => k.startsWith(partPrefix(id))))); // המחברת נמחקה סופית
      }
    } catch (err) { console.error(err); }
  }

  // השהיה: החלק הנוכחי נסגר ונשמר (המיקרופון משתחרר). "המשך" = חלק חדש באותה הקלטה (אותו grp),
  // כך שכל חלק שומר start/dur אמיתיים, והקשה על כתב מנגנת בדיוק מהרגע הנכון גם אחרי השהיות.
  let recPaused = null; // { nb, grp, part, mime, total }
  const recPauseBtn = $('#recPause');
  // הזמן שהוקלט בכל ההקלטה (כל החלקים, בלי ההשהיות)
  function grpMs(nb, grp, live) {
    let t = 0;
    for (const m of nb.recs || []) if ((m.grp || m.id) === grp && m !== live) t += m.dur || 0;
    return t + (live ? Date.now() - live.start : 0);
  }
  function updateRecUI() {
    const on = !!recorder, paused = !on && !!recPaused;
    recBtn.classList.toggle('rec-on', on);
    recBtn.classList.toggle('rec-paused', paused);
    recBtn.disabled = recBusy;
    recBtn.title = on ? 'עצירת ההקלטה' : paused ? 'סיום ההקלטה (מושהית)' : 'הקלטה';
    recTime.textContent = on ? fmtTime(grpMs(recorder.nb, recorder.meta.grp, recorder.meta) / 1000) : paused ? fmtTime(recPaused.total / 1000) : '';
    recPauseBtn.hidden = !on && !paused;
    recPauseBtn.disabled = recBusy;
    recPauseBtn.classList.toggle('paused', paused);
    recPauseBtn.title = paused ? 'המשך ההקלטה' : 'השהיית ההקלטה';
    recPauseBtn.setAttribute('aria-label', recPauseBtn.title);
  }
  // הקלטה ארוכה מתחלקת לחלקים של 15 דקות (לתמלול בקטעים). כל החלקים באותה קבוצה (grp), part = מספר החלק.
  // החלק החדש מתחיל לפני שהקודם נעצר, על אותו מיקרופון, כך שאין רגע שלא הוקלט.
  const REC_PART_MS = 15 * 60e3;
  let recTimer = 0;
  function makePart(stream, nb, mime, grp, part) {
    let mr = null;
    try { mr = new MediaRecorder(stream, Object.assign({ audioBitsPerSecond: 32000 }, mime ? { mimeType: mime } : {})); }
    catch (e) { try { mr = new MediaRecorder(stream); } catch (e2) { mr = null; } }
    if (!mr) return null;
    const meta = { id: 'rec:' + uid(), start: Date.now(), dur: 0, mime: mr.mimeType || mime || 'audio/webm', part };
    meta.grp = grp || meta.id;
    const R = { mr, stream, nb, meta, mime, seq: 0, done: false, final: false, pausing: false };
    mr.ondataavailable = (e) => {
      if (!e.data || !e.data.size) return;
      const id = partPrefix(meta.id) + String(R.seq++).padStart(6, '0'), blob = e.data;
      meta.dur = Date.now() - meta.start;
      persist(() => DB.putFile({ id, blob }), true);
      saveRec('notebooks', nb);
    };
    mr.onstop = () => finishPart(R);
    mr.onerror = (e) => {
      console.error(e);
      if (recorder === R) { R.final = true; R.pausing = true; } // תקלה בחלק הפעיל: משהים (מה שהוקלט נשמר, אפשר להמשיך)
      try { if (mr.state !== 'inactive') mr.stop(); else finishPart(R); } catch (er) { finishPart(R); }
    };
    try { mr.start(REC_SLICE); } catch (err) { console.error(err); return null; }
    meta.start = Date.now();
    nb.recs = (nb.recs || []).concat([meta]);
    saveRec('notebooks', nb);
    return R;
  }
  function recTick() {
    const R = recorder;
    if (R && !recBusy && Date.now() - R.meta.start >= REC_PART_MS) {
      const nw = makePart(R.stream, R.nb, R.mime, R.meta.grp, (R.meta.part || 1) + 1);
      if (nw) { // אם החלק החדש לא התחיל, ממשיכים בחלק הנוכחי
        recorder = nw;
        try { R.mr.stop(); } catch (e) { finishPart(R); }
      }
    }
    updateRecUI();
  }
  async function keepAwake() {
    try { if (recorder && navigator.wakeLock && !wakeLock) { wakeLock = await navigator.wakeLock.request('screen'); wakeLock.addEventListener('release', () => { wakeLock = null; }); } } catch (e) { /* ignore */ }
  }
  // באפליקציה לאנדרואיד: שירות שמשאיר את המיקרופון פועל גם כשיוצאים מהאפליקציה (בלעדיו נשמר שקט)
  function recService(on) {
    if (isNativeApp()) window.Capacitor.nativePromise('AppTools', on ? 'recStart' : 'recStop', {}).catch((e) => console.error(e));
  }
  // resume = המשך של הקלטה מושהית (חלק חדש באותה קבוצה, באותה מחברת)
  async function startRec(resume) {
    if (recorder || recBusy || !curNb) return;
    const P = resume ? recPaused : null;
    if (resume && !P) return;
    if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia || !window.MediaRecorder) { info('המכשיר הזה לא תומך בהקלטה.'); return; }
    recBusy = true; updateRecUI();
    let stream = null;
    try {
      stream = await navigator.mediaDevices.getUserMedia({ audio: { echoCancellation: true, noiseSuppression: true } });
    } catch (err) {
      console.error(err);
      recBusy = false; updateRecUI();
      info('אין גישה למיקרופון.\nצריך לאשר למחברת להשתמש במיקרופון (אם לא נשאלת: הגדרות הטאבלט ← אפליקציות ← המחברת שלי ← הרשאות ← מיקרופון).');
      return;
    }
    const types = ['audio/webm;codecs=opus', 'audio/webm', 'audio/mp4', 'audio/ogg;codecs=opus'];
    const mime = P ? P.mime : types.find((t) => MediaRecorder.isTypeSupported && MediaRecorder.isTypeSupported(t)) || '';
    const R = P ? makePart(stream, P.nb, P.mime, P.grp, P.part + 1) : makePart(stream, curNb, mime, null, 1);
    if (!R) {
      stream.getTracks().forEach((t) => t.stop());
      recBusy = false; updateRecUI();
      info('ההקלטה לא הצליחה להתחיל. נסה שוב.');
      return;
    }
    recorder = R;
    recPaused = null;
    recBusy = false;
    clearInterval(recTimer);
    recTimer = setInterval(recTick, 1000);
    updateRecUI();
    keepAwake();
    recService(true);
    recGuard();
    toast(P ? 'ממשיך להקליט… (אותה הקלטה)' : 'מקליט… אפשר לכתוב במקביל');
  }
  // final = סוף ההקלטה; pause = השהיה (אפשר להמשיך)
  function stopRec(pause) {
    const R = recorder;
    if (!R || recBusy) return;
    R.final = true;
    R.pausing = !!pause;
    recBusy = true; updateRecUI();
    try { R.mr.stop(); } catch (e) { finishPart(R); }
  }
  async function togglePause() {
    if (recorder) { stopRec(true); return; }
    if (!recPaused || recBusy) return;
    if (recPaused.nb !== curNb) { // ההקלטה המושהית במחברת אחרת: הקשה על הכתב כאן לא תמצא אותה
      if (!await dialog({ title: 'ההקלטה המושהית שמורה במחברת "' + recPaused.nb.name + '".\nלסיים אותה ולהתחיל הקלטה חדשה כאן?', ok: 'הקלטה חדשה' })) return;
      recPaused = null;
      startRec();
      return;
    }
    startRec(true);
  }
  recPauseBtn.addEventListener('click', togglePause);
  // חזרה (כפתור אחורה באנדרואיד) בזמן הקלטה: לא יוצאים מהאפליקציה, אלא משהים ושומרים. חזרה נוספת = יציאה רגילה
  let recHist = false;
  function recGuard() {
    if (recHist) return;
    try { history.pushState({ rec: 1 }, '', location.href); recHist = true; } catch (e) { /* ignore */ }
  }
  function backPause() {
    if (!recorder || recBusy) return false;
    recorder.viaBack = true;
    stopRec(true);
    return true;
  }
  window.addEventListener('popstate', () => { // בדפדפן
    if (!recHist) return;
    recHist = false;
    backPause();
  });
  // באפליקציה לאנדרואיד: MainActivity שואלת את זה בלחיצה על "חזרה" (true = טופל, לא יוצאים)
  window.__appBack = () => backPause();
  // חלק נגמר: מאחדים את הקול שלו. ואם זה הסוף (עצירה / תקלה): משחררים את המיקרופון
  async function finishPart(R) {
    if (R.done) return;
    R.done = true;
    const last = R.final || recorder === R;
    // נעצר בלי שביקשנו (המערכת סגרה את המיקרופון, תקלה): נשמר כהשהיה, כדי שאפשר יהיה להמשיך את אותה הקלטה
    const pause = last && (R.pausing || !R.final);
    R.meta.dur = Math.max(R.meta.dur, Date.now() - R.meta.start);
    if (last) {
      clearInterval(recTimer); recTimer = 0;
      R.stream.getTracks().forEach((t) => t.stop());
      if (wakeLock) { wakeLock.release().catch(() => {}); wakeLock = null; }
      if (recorder === R) recorder = null;
      recService(false);
      recPaused = pause ? { nb: R.nb, grp: R.meta.grp, part: R.meta.part || 1, mime: R.mime, total: grpMs(R.nb, R.meta.grp, null) } : null;
      if (recHist) { recHist = false; try { history.back(); } catch (e) { /* ignore */ } }
    }
    R.nb.updated = Date.now();
    saveRec('notebooks', R.nb);
    try { await persist(() => mergeRec(R.meta.id)); } catch (err) { console.error(err); } // נכשל: החלקים נשארים ומאוחדים בפתיחה הבאה
    if (!last) return;
    recBusy = false;
    updateRecUI();
    if (pause) { if (R.viaBack) toast('ההקלטה הושהתה ונשמרה ✓ ▶ ליד המיקרופון = המשך. חזרה שוב = יציאה'); else if (R.pausing) toast('ההקלטה הושהתה ונשמרה ✓ ▶ ליד המיקרופון = המשך'); else toast('ההקלטה נעצרה ונשמרה ✓ ▶ ליד המיקרופון = המשך'); }
    else toast('ההקלטה נשמרה ✓ הקשה באצבע על מה שכתבת = ניגון מאותו רגע');
  }
  recBtn.addEventListener('click', () => {
    if (recorder) stopRec();
    else if (recPaused) { recPaused = null; updateRecUI(); toast('ההקלטה נשמרה ✓ הקשה באצבע על מה שכתבת = ניגון מאותו רגע'); }
    else startRec();
  });
  // יציאה מהאפליקציה (מסך הבית, החלפת אפליקציה, סגירה): ההקלטה ממשיכה ברקע אם המערכת מאפשרת,
  // אבל כל מה שהוקלט נשמר מיד (גם האורך), כך שגם אם המערכת סוגרת את האפליקציה שום דבר לא הולך לאיבוד
  function recFlush() {
    const R = recorder;
    if (!R) return;
    try { if (R.mr.state === 'recording') R.mr.requestData(); } catch (e) { /* ignore */ }
    R.meta.dur = Math.max(R.meta.dur, Date.now() - R.meta.start);
    saveRec('notebooks', R.nb);
  }
  document.addEventListener('visibilitychange', () => {
    if (!recorder) return;
    if (document.hidden) recFlush();
    else {
      keepAwake();
      if (recorder.mr.state === 'inactive') finishPart(recorder); // נעצר ברקע: נשמר כהשהיה
      updateRecUI();
    }
  });
  window.addEventListener('pagehide', recFlush);

  // ----- ניגון -----
  const recAt = (nb, t) => (nb.recs || []).find((m) => t >= m.start - 1000 && t <= m.start + m.dur + 3000);
  function audioTap(cx, cy) {
    const nb = curNb;
    if (!nb || !nb.recs || !nb.recs.length || loading) return false;
    const x = wx(cx), y = wy(cy), R = 14 / view.s;
    let hit = null;
    for (let i = strokes.length - 1; i >= 0 && !hit; i--) {
      const st = strokes[i];
      if (fin(st.t) && hitStrokeSeg(st, x, y, x, y, R)) { const m = recAt(nb, st.t); if (m) hit = { m, t: st.t }; }
    }
    if (!hit) { // טקסט שהומר מכתב יד: לפי הכתב המקורי
      const im = imageAt(x, y);
      const ts = im && im.ink ? im.ink.strokes.map((s) => s.t).filter(fin) : [];
      for (const t of ts.sort((a, b) => a - b)) { const m = recAt(nb, t); if (m) { hit = { m, t }; break; } }
    }
    if (!hit) return false;
    if (recorder && recorder.meta.id === hit.m.id) { toast('ההקלטה עדיין פעילה. עצור אותה כדי לנגן.'); return true; }
    openPlayer(nb, hit.m, Math.max(0, (hit.t - hit.m.start) / 1000 - REC_LEAD), true);
    return true;
  }
  const plTotal = () => (play ? (isFinite(audio.duration) && audio.duration > 0 ? audio.duration : play.meta.dur / 1000) : 0);
  // קובץ מהקלטה בדפדפן לפעמים בלי אורך ידוע, ואז קפיצה לאמצע לא מדויקת: גורמים לו לקרוא את כל הקובץ פעם אחת
  function audioReady() {
    return new Promise((res) => {
      let done = false;
      const fin2 = () => { if (done) return; done = true; audio.removeEventListener('durationchange', check); audio.currentTime = 0; res(); };
      const check = () => { if (isFinite(audio.duration)) fin2(); };
      const go2 = () => {
        if (isFinite(audio.duration)) { done = true; res(); return; }
        audio.addEventListener('durationchange', check);
        audio.currentTime = 1e7;
        setTimeout(fin2, 2500);
      };
      if (audio.readyState >= 1) go2(); else audio.addEventListener('loadedmetadata', go2, { once: true });
      audio.addEventListener('error', () => { if (!done) { done = true; res(); } }, { once: true });
    });
  }
  let playTok = 0;
  async function openPlayer(nb, meta, sec, autoplay) {
    if (!play || play.meta.id !== meta.id) {
      closePlayer(true);
      const tok = ++playTok; // שתי הקשות מהירות: רק האחרונה פותחת (אחרת הקול הראשון נשאר בזיכרון)
      let blob = null;
      try { blob = await recBlob(meta.id); } catch (err) { console.error(err); }
      if (tok !== playTok) return;
      if (!blob) { toast('ההקלטה לא נמצאה'); return; }
      play = { nb, meta, url: URL.createObjectURL(blob) };
      audio.src = play.url;
      player.hidden = false;
      resize(true); // הדף לא זז כשהנגן נפתח
      updatePlayerUI();
      await audioReady();
      if (!play || play.meta.id !== meta.id) return;
    }
    player.hidden = false;
    audio.currentTime = Math.min(sec, Math.max(0, plTotal() - 0.2));
    if (autoplay) audio.play().catch((err) => console.error(err));
    updatePlayerUI();
  }
  function closePlayer(keepBar) {
    audio.pause();
    if (play) { URL.revokeObjectURL(play.url); play = null; }
    audio.removeAttribute('src');
    if (!keepBar && !player.hidden) { player.hidden = true; resize(true); }
  }
  function recOnOpen(nbId) { if (play && play.nb.id !== nbId && !(split && split.nb === play.nb)) closePlayer(); }
  let seeking = false;
  function updatePlayerUI() {
    if (!play) return;
    const tot = plTotal();
    plPlay.classList.toggle('playing', !audio.paused);
    plPlay.setAttribute('aria-label', audio.paused ? 'ניגון' : 'השהיה');
    plTime.textContent = fmtTime(audio.currentTime);
    plDur.textContent = fmtTime(tot);
    if (!seeking) plSeek.value = tot ? Math.round(audio.currentTime / tot * 1000) : 0;
    plList.textContent = recName(play.nb, play.meta);
  }
  ['timeupdate', 'play', 'pause', 'ended', 'durationchange'].forEach((ev) => audio.addEventListener(ev, updatePlayerUI));
  plPlay.addEventListener('click', () => {
    if (!play) return;
    if (audio.paused) { if (audio.ended || audio.currentTime >= plTotal() - 0.1) audio.currentTime = 0; audio.play().catch((err) => console.error(err)); }
    else audio.pause();
  });
  plSeek.addEventListener('input', () => { seeking = true; plTime.textContent = fmtTime(plSeek.value / 1000 * plTotal()); });
  plSeek.addEventListener('change', () => { seeking = false; if (play) audio.currentTime = plSeek.value / 1000 * plTotal(); updatePlayerUI(); });
  $('#plBack').addEventListener('click', () => { if (play) audio.currentTime = Math.max(0, audio.currentTime - 10); });
  $('#plFwd').addEventListener('click', () => { if (play) audio.currentTime = Math.min(plTotal(), audio.currentTime + 10); });
  $('#plClose').addEventListener('click', () => closePlayer());
  // הקלטות לפי קבוצה (הקלטה ארוכה = כמה חלקים של 15 דקות), בסדר ההקלטה
  function recGroups(nb) {
    const map = new Map();
    for (const m of nb.recs || []) { const g = m.grp || m.id; if (!map.has(g)) map.set(g, []); map.get(g).push(m); }
    return [...map.values()];
  }
  function recName(nb, m) {
    const gs = recGroups(nb), gi = gs.findIndex((g) => g.includes(m)), g = gs[gi] || [m];
    return 'הקלטה ' + (gi + 1) + (g.length > 1 ? ' · חלק ' + (g.indexOf(m) + 1) + '/' + g.length : '');
  }
  const recLabel = (nb, m) => {
    const d = new Date(m.start), p = (n) => String(n).padStart(2, '0');
    const g = recGroups(nb).find((x) => x.includes(m)), t = g && g[0] === m ? grpTopic(g) : ''; // הכותרת רק בשורה של החלק הראשון
    return recName(nb, m) + (t ? ' · ' + t : '') + ' · ' + dayText(m.start) + ' ' + p(d.getHours()) + ':' + p(d.getMinutes()) + ' · ' + fmtTime(m.dur / 1000);
  };
  // חלק נגמר: ממשיכים לבד לחלק הבא של אותה הקלטה
  audio.addEventListener('ended', () => {
    if (!play || segPlay || Date.now() - segStopAt < 1500) return; // רמקול של קטע: לא ממשיכים לחלק הבא
    const g = recGroups(play.nb).find((x) => x.includes(play.meta));
    const next = g && g[g.indexOf(play.meta) + 1];
    if (next && !(recorder && recorder.meta.id === next.id)) openPlayer(play.nb, next, 0, true);
  });
  // ----- חלון ההקלטות במחברת: ניגון, מחיקה של אחת (פח בכל שורה), ומחיקה של כמה יחד (סימון + "מחיקת הנבחרות") -----
  const recDlg = $('#recDlg'), recListEl = $('#recList'), recDelSel = $('#recDelSel'), recSelAll = $('#recSelAll');
  let recDlgNb = null;
  const recChecked = new Set();
  function recListMenu() {
    const nb = play ? play.nb : curNb;
    if (!nb) return;
    if (!(nb.recs || []).length) { toast('אין הקלטות במחברת הזו. כפתור המיקרופון בסרגל מתחיל הקלטה.'); return; }
    recDlgNb = nb;
    recChecked.clear();
    renderRecList();
    recDlg.hidden = false;
  }
  function closeRecList() { recDlg.hidden = true; recDlgNb = null; recChecked.clear(); }
  function renderRecList() {
    const nb = recDlgNb;
    if (!nb) return;
    const list = nb.recs || [];
    if (!list.length) { closeRecList(); return; }
    for (const id of [...recChecked]) if (!list.some((m) => m.id === id)) recChecked.delete(id);
    recListEl.textContent = '';
    list.forEach((m, i) => {
      const live = !!(recorder && recorder.meta.id === m.id);
      const row = document.createElement('div');
      row.className = 'rec-row' + (recChecked.has(m.id) ? ' sel' : '') + (live ? ' live' : '');
      const cb = document.createElement('input');
      cb.type = 'checkbox'; cb.checked = recChecked.has(m.id); cb.disabled = live;
      cb.setAttribute('aria-label', 'סימון למחיקה');
      cb.addEventListener('change', () => { if (cb.checked) recChecked.add(m.id); else recChecked.delete(m.id); renderRecList(); });
      const pb = document.createElement('button');
      pb.className = 'rec-play';
      pb.innerHTML = '<svg viewBox="0 0 24 24"><path d="' + ICONS.play + '"/></svg>';
      const sp = document.createElement('span');
      sp.textContent = live ? recLabel(nb, m) + ' · מקליט עכשיו' : recLabel(nb, m);
      pb.appendChild(sp);
      pb.addEventListener('click', () => {
        if (live) { toast('ההקלטה עדיין פעילה. עצור אותה כדי לנגן.'); return; }
        closeRecList();
        openPlayer(nb, m, 0, true);
      });
      const db = document.createElement('button');
      db.className = 'rec-del';
      db.disabled = live;
      db.setAttribute('aria-label', 'מחיקת ההקלטה');
      db.innerHTML = '<svg viewBox="0 0 24 24"><path d="' + ICONS.del + '"/></svg>';
      db.addEventListener('click', () => deleteRecs(nb, [m]));
      const tb = document.createElement('button');
      tb.className = 'rec-tr';
      tb.textContent = m.tr ? 'תמלול ✓' : 'תמלול';
      tb.disabled = live;
      tb.addEventListener('click', () => transcribeOpen(nb, m));
      row.append(cb, pb, tb, db);
      recListEl.appendChild(row);
    });
    const n = recChecked.size, selectable = list.filter((m) => !(recorder && recorder.meta.id === m.id));
    recDelSel.disabled = !n;
    const ng = recGroups(nb).filter((g) => g.some((m) => recChecked.has(m.id))).length;
    $('#recSumSel').disabled = ng < 2;
    $('#recSumSel').textContent = ng >= 2 ? 'סיכום משותף (' + ng + ')' : 'סיכום משותף';
    $('#recSumSel').hidden = recGroups(nb).length < 2;
    recDelSel.textContent = n ? 'מחיקת הנבחרות (' + n + ')' : 'מחיקת הנבחרות';
    recSelAll.textContent = n && n === selectable.length ? 'ביטול הבחירה' : 'בחירת הכול';
    recSelAll.hidden = selectable.length < 2;
  }
  recSelAll.addEventListener('click', () => {
    const list = (recDlgNb && recDlgNb.recs || []).filter((m) => !(recorder && recorder.meta.id === m.id));
    if (recChecked.size === list.length) recChecked.clear(); else list.forEach((m) => recChecked.add(m.id));
    renderRecList();
  });
  recDelSel.addEventListener('click', () => {
    if (!recDlgNb) return;
    deleteRecs(recDlgNb, (recDlgNb.recs || []).filter((m) => recChecked.has(m.id)));
  });
  $('#recDlgClose').addEventListener('click', closeRecList);
  recDlg.addEventListener('pointerdown', (e) => { if (e.target === recDlg) closeRecList(); });
  plList.addEventListener('click', () => recListMenu());
  // מחיקה עם אישור (אחת או כמה). הכתב נשאר; הקול נמחק לגמרי
  async function deleteRecs(nb, metas, grpLabel) { // grpLabel = מוחקים הקלטה שלמה (כל החלקים) מהספרייה
    metas = metas.filter((m) => !(recorder && recorder.meta.id === m.id));
    if (!metas.length) return;
    const title = grpLabel ? 'למחוק את ההקלטה?\n' + grpLabel + '\nכולל התמלול והסיכומים שלה. הכתב נשאר. אי אפשר להחזיר.' : metas.length === 1
      ? 'למחוק את ההקלטה?\n' + recLabel(nb, metas[0]) + '\nהכתב נשאר. אי אפשר להחזיר את ההקלטה.'
      : 'למחוק ' + metas.length + ' הקלטות?\nהכתב נשאר. אי אפשר להחזיר את ההקלטות.';
    if (!await dialog({ title, ok: 'מחיקה', danger: true })) return;
    const ids = new Set(metas.map((m) => m.id));
    if (play && ids.has(play.meta.id)) closePlayer();
    nb.recs = (nb.recs || []).filter((m) => !ids.has(m.id));
    if (!nb.recs.length) delete nb.recs;
    if (recPaused && recPaused.nb === nb && !(nb.recs || []).some((m) => (m.grp || m.id) === recPaused.grp)) { recPaused = null; updateRecUI(); }
    nb.updated = Date.now();
    saveRec('notebooks', nb);
    persist(async () => {
      const keys = (await DB.fileIds()).map(String).filter((k) => [...ids].some((id) => k === id || k.startsWith(partPrefix(id))));
      if (keys.length) await DB.delFiles(keys);
    });
    for (const id of ids) recChecked.delete(id);
    if (play) updatePlayerUI();
    renderRecList();
    if (trView && trView.nb === nb) renderTr();
    if (!library.hidden && libView === 'recs') renderLibrary();
    toast(metas.length === 1 || grpLabel ? 'ההקלטה נמחקה' : metas.length + ' הקלטות נמחקו');
  }

  // ===================== תמלול (Gemini) =====================
  // כל חלק של 15 דקות מתומלל בנפרד, בתור (כמו הגיבוי ל-Drive): חלק שנכשל מנסים שוב אחר כך.
  // meta.tr = { segs: [[שנייה מתחילת החלק, טקסט], …], model, at }. meta.trq = מחכה לתמלול (נשמר, ממשיך אחרי פתיחה מחדש).
  // סיכומים נשמרים בחלק הראשון של ההקלטה: meta.sum = { a: רק מהתמלול, b: מורחב }.
  const TR_PROMPT = 'זו הקלטה מהרצאה או משיעור (בעיקר בעברית, לפעמים מונחים באנגלית). ' +
    'תמלל אותה מילה במילה, בשפה שבה דיברו, בלי לתרגם, בלי לסכם ובלי להוסיף הערות. ' +
    'חלק לקטעים קצרים (משפט עד כמה משפטים, בערך כל 10 עד 40 שניות). לכל קטע: time = זמן ההתחלה מתחילת הקובץ בפורמט MM:SS, ' +
    'ו-text = מה שנאמר. מילה שלא ברורה: [לא ברור]. שקט ארוך או רעש: לדלג. נוסחאות: בטקסט רגיל (², √, ×), בלי LaTeX. ' +
    'בנוסף, title = כותרת בעברית לנושאי ההקלטה: הנושאים העיקריים שנלמדו (1 עד 4), כל אחד בכמה מילים, מופרדים ב-" · ", ' +
    'למשל "גבולות · רציפות · משפט ערך הביניים". אם יש רק נושא אחד, כותרת אחת. לא רק הנושא הראשון.';
  const TR_SCHEMA = { type: 'OBJECT', properties: {
    title: { type: 'STRING' },
    segs: { type: 'ARRAY', items: { type: 'OBJECT', properties: { time: { type: 'STRING' }, text: { type: 'STRING' } }, required: ['time', 'text'] } },
  }, required: ['title', 'segs'] };
  const cleanTitle = (s) => String(s || '').replace(/[#*"״]+/g, '').replace(/^\s*(כותרת|נושא)\s*:\s*/, '').replace(/\s+/g, ' ').trim().slice(0, 120);
  // כותרת ההקלטה: נקבעה מהסיכום (g[0].title), או מהתמלול של כל חלק (חלקים עם נושאים שונים: "א · ב")
  function grpTopic(g) {
    if (g[0].title) return g[0].title;
    const ts = [];
    for (const m of g) { const t = m.tr && m.tr.title; if (t && !ts.includes(t)) ts.push(t); }
    return ts.join(' · ').slice(0, 160);
  }
  // שורה ראשונה של סיכום: "# כותרת"
  function sumHead(text) {
    const m = String(text || '').match(/^\s*#{1,3}\s+(.+)/);
    return m ? cleanTitle(m[1]) : '';
  }
  const SUM_A = 'זה תמלול של הרצאה (עם זמנים). כתוב סיכום מסודר בעברית, רק על בסיס מה שנאמר בתמלול. ' +
    'אל תוסיף מידע, הסברים או דוגמאות שלא מופיעים בו. אם משהו בתמלול לא ברור, כתוב שהוא לא ברור. ' +
    'מבנה: כותרות קצרות לפי נושאים (לפי סדר ההרצאה, עם הזמן שבו הנושא מתחיל, למשל "(12:30)"), ומתחת לכל אחת נקודות. בסוף: "נקודות חשובות" (3-6). בלי LaTeX.';
  const SUM_B = 'זה תמלול של הרצאה (עם זמנים). כתוב סיכום מורחב בעברית שעוזר ללמוד את החומר: ' +
    'סכם את מה שנאמר לפי נושאים (כותרות קצרות עם הזמן שבו הנושא מתחיל), ובנוסף מותר לך להוסיף ידע משלך: ' +
    'הסברים למושגים, דוגמאות, הקשר, ותיקון אם נראה שנאמר משהו לא נכון. ' +
    'חובה: כל משפט או נקודה שאינם מהתמלול מתחילים ב-"➕ תוספת:" כדי שיהיה ברור מה נאמר בהרצאה ומה הוספת. ' +
    'בסוף: "נקודות חשובות" (3-6). בלי LaTeX: נוסחאות בטקסט רגיל עם ², √, ×, ÷.';
  const trState = new Map(); // id → { s: 'run' | 'wait' | 'err', err, n: ניסיונות }
  let trBusy = false, trTimer = 0;
  const isLive = (m) => !!(recorder && recorder.meta.id === m.id);
  const fmtMs = (sec) => { const s = Math.max(0, Math.floor(sec)), h = Math.floor(s / 3600), mm = String(Math.floor(s / 60) % 60).padStart(h ? 2 : 1, '0'); return (h ? h + ':' : '') + mm + ':' + String(s % 60).padStart(2, '0'); };
  function parseTime(t) {
    const p = String(t || '').trim().replace(/[[\]()]/g, '').split(':').map(Number);
    if (!p.length || p.some((x) => !isFinite(x))) return 0;
    return p.reduce((a, x) => a * 60 + x, 0);
  }
  function trSegs(raw, dur) {
    let arr = null;
    try { arr = JSON.parse(raw.replace(/^```(?:json)?\s*|\s*```$/g, '')); } catch (e) { arr = null; }
    let title = '';
    if (arr && !Array.isArray(arr) && typeof arr === 'object') { title = cleanTitle(arr.title); arr = Array.isArray(arr.segs) ? arr.segs : null; }
    if (!Array.isArray(arr)) { // לא JSON: שורות בצורה [12:30] טקסט
      arr = raw.split('\n').map((ln) => { const m = ln.match(/^\s*\[?\(?(\d{1,2}(?::\d{2}){1,2})\)?\]?\s*[-–:]?\s*(.+)$/); return m ? { time: m[1], text: m[2] } : (ln.trim() ? { time: '', text: ln.trim() } : null); }).filter(Boolean);
    }
    let last = 0;
    const segs = [];
    for (const o of arr) {
      if (!o || typeof o.text !== 'string' || !o.text.trim()) continue;
      let s = o.time ? parseTime(o.time) : last;
      if (dur && s > dur + 5) s = last; // זמן לא הגיוני: אחרי הקטע הקודם
      s = Math.max(last, s);
      last = s;
      segs.push([s, o.text.trim().slice(0, 4000)]);
    }
    segs.title = title;
    return segs;
  }
  // הפרטים העדכניים של הקלטה (שחזור מחליף את האובייקטים ב-nb.recs באובייקטים חדשים עם אותו id)
  const liveMeta = (nb, m) => (nb.recs || []).find((x) => x.id === m.id) || m;
  function trFind() { // החלק הבא בתור
    for (const nb of lib.notebooks.values()) {
      if (nb.trashed) continue;
      for (const m of nb.recs || []) {
        const st = trState.get(m.id);
        if (m.trq && !m.tr && !isLive(m) && !(st && (st.s === 'err' || st.s === 'run'))) return { nb, m };
      }
    }
    return null;
  }
  function trSchedule(ms) { clearTimeout(trTimer); trTimer = setTimeout(trPump, ms); }
  async function trPump() {
    if (trBusy) return;
    const job = trFind();
    if (!job) return;
    if (!navigator.onLine) return; // ממשיך באירוע online
    const { nb, m } = job;
    trBusy = true;
    const st = trState.get(m.id) || { n: 0 };
    st.s = 'run'; st.err = ''; trState.set(m.id, st);
    trRefresh(nb);
    const t0 = Date.now();
    let ok = false;
    try {
      const blob = await recBlob(m.id);
      if (!blob) throw aiErr('gone');
      if (blob.size > 14e6) throw aiErr('big');
      const mime = (m.mime || 'audio/webm').split(';')[0].replace('audio/mp4', 'audio/m4a');
      const data = await blobB64(blob);
      let segs, model;
      try {
        const text = await gemini({
          contents: [{ role: 'user', parts: [{ inlineData: { mimeType: mime, data } }, { text: TR_PROMPT }] }],
          generationConfig: { responseMimeType: 'application/json', responseSchema: TR_SCHEMA },
        }, 345000, true); // ברקע: בלי הודעות על המסך
        segs = trSegs(text, m.dur / 1000);
        model = aiUsed;
      } catch (e) {
        // מכסה / עומס / איטי גם במודל הקל: Whisper דרך Groq (אם המפתח שמור בסקריפט)
        if (!(e && ['quota', 'busy', 'slow'].includes(e.ai))) throw e;
        try { segs = await whisper(mime, data, m.dur / 1000); } catch (w) {
          console.error('whisper', w);
          throw w && (w.ai === 'nokey' || w.ai === 'oldscript') ? e : w; // אין Groq: השגיאה המקורית של Gemini
        }
        model = 'whisper';
      }
      if (!segs.length) throw aiErr('empty');
      const lm = liveMeta(nb, m); // אם בינתיים היה שחזור: ההקלטה ברשימה הנוכחית (אחרת התוצאה הולכת לאיבוד)
      lm.tr = { segs: segs.slice(), model, at: Date.now() };
      if (segs.title) lm.tr.title = segs.title;
      delete lm.trq;
      nb.updated = Date.now();
      saveRec('notebooks', nb);
      trState.delete(m.id);
      ok = true;
    } catch (e) {
      console.error(e);
      if (e && e.ai === 'gone') { delete m.trq; trState.delete(m.id); saveRec('notebooks', nb); }
      else {
        if (e && e.ai === 'script' && Date.now() - t0 > 200000) e.ai = 'slow'; // הסקריפט נעצר אחרי 6 דקות
        st.n++;
        const retry = ['net', 'slow', 'quota', 'wquota', 'busy', 'groq', 'gemini', 'empty', 'offline'].includes(e && e.ai) && st.n < 6;
        st.err = aiErrText(e);
        st.s = 'err';
        st.auto = retry;
        if (retry) setTimeout(() => { if (trState.get(m.id) === st && st.s === 'err') { st.s = ''; trSchedule(50); } }, Math.min(15 * 60e3, 30e3 * 2 ** (st.n - 1)));
      }
    } finally { trBusy = false; }
    trRefresh(nb);
    if (ok && !trFind() && !(trView && trView.nb === nb)) toast('התמלול הושלם ✓ (הקלטות במחברת ← תמלול)');
    trSchedule(ok ? 300 : 1500);
  }
  window.addEventListener('online', () => trSchedule(1000));
  // ----- Whisper (Groq) דרך הסקריפט: גיבוי לתמלול כשנגמרת המכסה של Gemini -----
  // בקשה לסקריפט (Gemini / Whisper): מחזיר את ה-JSON, או זורק שגיאה מתאימה
  async function scriptPost(body, ms) {
    const s = scriptCfg();
    if (!s) throw aiErr('noscript');
    if (!navigator.onLine) throw aiErr('offline');
    let r;
    const ac = new AbortController(), timer = setTimeout(() => ac.abort(), ms || 150000);
    try {
      r = await fetch(s.url, { method: 'POST', headers: { 'Content-Type': 'text/plain;charset=utf-8' }, body: JSON.stringify(Object.assign({ key: s.key }, body)), cache: 'no-store', redirect: 'follow', signal: ac.signal });
    } catch (e) { throw aiErr(ac.signal.aborted ? 'slow' : 'net'); } finally { clearTimeout(timer); }
    if (!r.ok) throw aiErr('net', 'script ' + r.status);
    const j = await r.json().catch(() => null);
    if (!j) throw aiErr('script'); // דף HTML = הסקריפט לא מאושר
    return j;
  }
  async function scriptOp(body, ms) {
    const j = await scriptPost(body, ms);
    if (j.error) {
      console.error(body.op, j);
      const st = +j.status || 0;
      const e = aiErr(j.error === 'groq' ? (st === 429 ? 'wquota' : st === 413 ? 'big' : st >= 500 ? 'busy' : 'groq') : j.error === 'nokey' ? 'nokey' : j.error === 'key' ? 'script' : 'net', j.message);
      e.status = st || j.error;
      throw e;
    }
    if (!j.result) throw aiErr('oldscript'); // סקריפט ישן מחזיר טוקן
    return j.result;
  }
  async function whisper(mime, data, dur) {
    const res = await scriptOp({ op: 'whisper', mime, data, lang: 'he', prompt: 'הרצאה באוניברסיטה, הנדסת חשמל. מונחים באנגלית נשארים באנגלית.' }, 345000);
    const segs = [];
    let last = 0;
    for (const s of res.segments || []) {
      const t = String(s.text || '').trim();
      if (!t || (s.ns > 0.6 && s.lp < -0.7)) continue; // שקט ש-Whisper "שמע" בו משהו
      let st = Math.max(last, +s.start || 0);
      if (dur && st > dur + 5) st = last;
      last = st;
      segs.push([st, t.slice(0, 4000)]);
    }
    segs.title = '';
    // כותרת: Whisper לא נותן. בקשה קצרה למודל הקל (אם יש לו מכסה); אחרת הכותרת תגיע מהסיכום
    if (segs.length) {
      try {
        const txt = segs.map((x) => x[1]).join(' ').slice(0, 30000);
        segs.title = cleanTitle(await gemini2({ contents: [{ role: 'user', parts: [{ text: 'זה תמלול של הרצאה. כתוב רק כותרת בעברית לנושאים העיקריים שנלמדו (1 עד 4), כל אחד בכמה מילים, מופרדים ב-" · ". בלי שום טקסט נוסף.\n\n' + txt }] }] }, 30000, liteModel(), true));
      } catch (e) { console.error('title', e); }
    }
    return segs;
  }
  function trRefresh(nb) {
    if (trView && trView.nb === nb) renderTr();
    if (recDlgNb === nb && !recDlg.hidden) renderRecList();
    if (!library.hidden && libView === 'recs') renderLibrary();
  }

  // ----- חלון התמלול (#trDlg) -----
  const trDlg = $('#trDlg'), trBody = $('#trBody');
  let trView = null; // { nb, grp: [metas] }
  const grpOf = (nb, m) => recGroups(nb).find((g) => g.includes(m)) || [m];
  // ניגון מתוך הספרייה: פותחים את המחברת ואז מנגנים
  async function playInNb(nb, m, sec) {
    if (!library.hidden) {
      closeLibrary();
      if (nb !== curNb) { try { await openPage(nb.id, nb.last); } catch (e) { console.error(e); } }
    }
    openPlayer(nb, m, sec, true);
  }
  async function transcribeOpen(nb, m, q) {
    const g = grpOf(nb, m);
    if (g.some(isLive)) { toast('ההקלטה עדיין פעילה. עצור אותה כדי לתמלל.'); return; }
    const need = g.filter((x) => !x.tr);
    if (need.length && !need.some((x) => x.trq)) {
      if (!scriptCfg()) { info(aiErrText(aiErr('noscript'))); return; }
      const dur = g.reduce((a, x) => a + x.dur, 0) / 1000;
      if (!await dialog({ title: 'לתמלל את ' + recName(nb, g[0]).replace(/ · חלק.*$/, '') + ' (' + fmtTime(dur) + ')?\nההקלטה נשלחת ל-Gemini (צריך אינטרנט). כל 15 דקות לוקחות בערך דקה-שתיים, ואפשר להמשיך לכתוב בינתיים.', ok: 'תמלול' })) return;
      for (const x of need) { x.trq = 1; trState.delete(x.id); }
      nb.updated = Date.now();
      saveRec('notebooks', nb);
      trSchedule(50);
    }
    closeRecList();
    trView = { nb, grp: g, q: (q || '').toLowerCase() };
    renderTr();
    trDlg.hidden = false;
    const hit = trBody.querySelector('.tr-seg.hit');
    if (hit) hit.scrollIntoView({ block: 'center' }); else trBody.scrollTop = 0;
  }
  function trText(g) { // כל התמלול כטקסט, עם זמן מתחילת ההקלטה
    const t0 = g[0].start, lines = [];
    for (const m of g) if (m.tr) for (const [s, t] of m.tr.segs) lines.push('[' + fmtMs((m.start - t0) / 1000 + s) + '] ' + t);
    return lines.join('\n');
  }
  function renderTr() {
    if (!trView) return;
    const { nb } = trView;
    // הקבוצה מחדש (אולי נמחקו חלקים)
    const g = trView.grp.filter((m) => (nb.recs || []).includes(m));
    if (!g.length) { closeTr(); return; }
    trView.grp = g;
    $('#trTitle').textContent = 'תמלול · ' + recDisp(nb, g);
    trBody.textContent = '';
    const t0 = g[0].start;
    g.forEach((m, i) => {
      if (g.length > 1) { const h = document.createElement('h4'); h.textContent = 'חלק ' + (i + 1) + '/' + g.length; trBody.appendChild(h); }
      const off = (m.start - t0) / 1000;
      if (m.tr) {
        if (m.tr.model === 'whisper') {
          const w = document.createElement('p');
          w.className = 'tr-src';
          w.textContent = 'תומלל ב-Whisper (המכסה של Gemini נגמרה)';
          trBody.appendChild(w);
        }
        m.tr.segs.forEach(([s, t], si) => {
          const row = document.createElement('div');
          row.className = 'tr-seg' + (trView.q && t.toLowerCase().includes(trView.q) ? ' hit' : '');
          const b = document.createElement('button');
          b.className = 'tr-time';
          b.textContent = fmtMs(off + s);
          b.title = 'ניגון מכאן (סוגר את החלון)';
          b.addEventListener('click', () => { closeTr(); playInNb(nb, m, Math.max(0, s - 1)); });
          const spk = document.createElement('button');
          spk.className = 'tr-spk';
          spk.dataset.k = m.id + '|' + si;
          spk.setAttribute('aria-label', 'השמעת הקטע');
          spk.innerHTML = '<svg viewBox="0 0 24 24"><path d="M4 9.5v5h3.5L12 18.5v-13L7.5 9.5z M15.5 9a4 4 0 0 1 0 6 M18 6.5a7.5 7.5 0 0 1 0 11"/></svg>';
          spk.addEventListener('click', () => playSeg(nb, m, si));
          const p = document.createElement('span');
          p.textContent = t;
          row.append(b, spk, p);
          trBody.appendChild(row);
        });
        markSeg();
        return;
      }
      const st = trState.get(m.id), p = document.createElement('p');
      if (st && st.s === 'run') { p.className = 'ai-wait'; p.textContent = 'מתמלל… (בערך דקה-שתיים)'; trBody.appendChild(p); return; }
      if (st && st.s === 'err') {
        p.className = 'ai-err';
        p.textContent = st.err + (st.auto ? ' אנסה שוב לבד עוד מעט.' : '');
        const b = document.createElement('button');
        b.className = 'tr-retry';
        b.textContent = 'נסה שוב';
        b.addEventListener('click', () => { trState.delete(m.id); m.trq = 1; saveRec('notebooks', nb); renderTr(); trSchedule(50); });
        trBody.append(p, b);
        return;
      }
      p.className = 'ai-wait';
      p.textContent = m.trq ? (navigator.onLine ? 'מחכה בתור…' : 'מחכה לאינטרנט…') : 'לא תומלל.';
      trBody.appendChild(p);
    });
    const done = g.every((m) => m.tr);
    $('#trSumA').disabled = !done;
    $('#trSumB').disabled = !done;
    $('#trCopy').disabled = !g.some((m) => m.tr);
  }
  function closeTr() { trDlg.hidden = true; trView = null; }
  $('#trClose').addEventListener('click', closeTr);
  trDlg.addEventListener('pointerdown', (e) => { if (e.target === trDlg) closeTr(); });
  $('#trCopy').addEventListener('click', async () => {
    if (!trView) return;
    try { await navigator.clipboard.writeText(trText(trView.grp)); toast('התמלול הועתק'); } catch (e) { toast('לא הצלחתי להעתיק'); }
  });
  // ----- רמקול ליד כל קטע: מנגן רק את הקטע (עד תחילת הקטע הבא), החלון נשאר פתוח -----
  let segPlay = null; // { id, i, end }
  function markSeg() {
    for (const b of trBody.querySelectorAll('.tr-spk')) b.classList.toggle('on', !!segPlay && b.dataset.k === segPlay.id + '|' + segPlay.i);
  }
  async function playSeg(nb, m, i) {
    if (segPlay && segPlay.id === m.id && segPlay.i === i && !audio.paused) { audio.pause(); return; }
    const segs = m.tr.segs, s = segs[i][0], end = i + 1 < segs.length ? segs[i + 1][0] + 0.3 : Infinity;
    segPlay = null;
    await openPlayer(nb, m, Math.max(0, s - 0.3), true); // (מעבר להקלטה אחרת עוצר את הקודמת; לכן segPlay נקבע אחרי)
    if (play && play.meta.id === m.id) segPlay = { id: m.id, i, end };
    markSeg();
  }
  let segStopAt = 0;
  const segStop = () => { segPlay = null; segStopAt = Date.now(); markSeg(); };
  audio.addEventListener('timeupdate', () => {
    if (segPlay && play && play.meta.id === segPlay.id && audio.currentTime >= segPlay.end) { audio.pause(); segStop(); }
  });
  audio.addEventListener('pause', () => { if (segPlay) segStop(); });

  // ----- סיכומים: של הקלטה אחת (נשמר ב-meta.sum של החלק הראשון), או של כמה יחד (nb.msum = [{ids, a, b}]) -----
  const SUM_MULTI = 'אלה תמלולים של כמה הקלטות (למשל כמה שיעורים באותו קורס), לפי הסדר. ' +
    'חבר אותן לסיכום אחד: לפי נושאים ולא לפי הקלטות, חבר בין דברים שקשורים זה לזה גם אם נאמרו בהקלטות שונות, ' +
    'וציין ליד כל נושא מאיפה הוא (למשל "הקלטה 2, 12:30"). אם יש סתירה בין הקלטות, ציין אותה. ';
  const SUM_TITLE = { a: 'סיכום (רק מההרצאה)', b: 'סיכום מורחב (עם תוספות של Gemini)' };
  const SUM_HEAD = ' השורה הראשונה של התשובה: "# " ואחריה הנושאים העיקריים (1 עד 4, כל אחד בכמה מילים) מופרדים ב-" · ", ' +
    'למשל "# גבולות · רציפות · משפט ערך הביניים". אם יש רק נושא אחד, כותרת אחת. לא רק הנושא הראשון.';
  let summing = false;
  // items = [{ nb, g }] (אפשר ממחברות שונות). סיכום משותף נשמר במחברת של ההקלטה הראשונה
  async function summarizeItems(items, kind, fresh) {
    if ((summing && !aiDlg.hidden) || !items.length) return;
    const multi = items.length > 1, cross = items.some((x) => x.nb !== items[0].nb);
    const nb = items[0].nb, groups = items.map((x) => x.g);
    const ids = groups.map((g) => g[0].id);
    let store, holder = nb; // איפה נשמר
    if (multi) {
      for (const n of lib.notebooks.values()) {
        const f = (n.msum || []).find((x) => x && Array.isArray(x.ids) && x.ids.length === ids.length && x.ids.every((id) => ids.includes(id)));
        if (f) { store = f; holder = n; break; }
      }
    } else store = groups[0][0].sum;
    const title = (multi ? groups.length + ' הקלטות · ' : recDisp(nb, groups[0]) + ' · ') + SUM_TITLE[kind];
    const again = () => summarizeItems(items, kind, true);
    aiNb = nb;
    if (!fresh && store && store[kind]) { aiShow(title, store[kind], null, again, 'סיכום מחדש'); return; }
    summing = true;
    aiShow(title, null);
    const token = aiToken;
    try {
      const body = multi
        ? items.map((x) => '=== ' + (cross ? x.nb.name + ' · ' : '') + grpTitle(x.nb, x.g) + ' (' + dayText(x.g[0].start) + ') ===\n' + trText(x.g)).join('\n\n')
        : trText(groups[0]);
      const prompt = (multi ? SUM_MULTI : '') + (kind === 'a' ? SUM_A : SUM_B) + SUM_HEAD + '\n\n' + (multi ? 'התמלולים:\n' : 'התמלול:\n') + body;
      const text = await gemini({ contents: [{ role: 'user', parts: [{ text: prompt }] }] }, 300000);
      if (multi) {
        // אם בינתיים היה שחזור, הרשימה הוחלפה: מחפשים שוב את הסיכום המשותף ברשימה הנוכחית
        if (store && !(holder.msum || []).includes(store)) store = (holder.msum || []).find((x) => x && Array.isArray(x.ids) && x.ids.length === ids.length && x.ids.every((id) => ids.includes(id)));
        if (!store) { store = { ids }; holder.msum = (holder.msum || []).concat([store]); }
        store[kind] = text;
      } else {
        const m0 = liveMeta(nb, groups[0][0]);
        m0.sum = Object.assign({}, m0.sum, { [kind]: text });
        if (sumHead(text)) m0.title = sumHead(text); // הסיכום רואה את כל ההקלטה: הכותרת שלו גוברת על כותרות החלקים
      }
      holder.updated = Date.now();
      saveRec('notebooks', holder);
      if (token === aiToken) aiShow(title, text, null, again, 'סיכום מחדש');
    } catch (e) {
      console.error(e);
      if (token === aiToken) aiShow(title, null, aiErrText(e), again);
    } finally { summing = false; }
  }
  $('#trSumA').addEventListener('click', () => { if (trView) summarizeItems([{ nb: trView.nb, g: trView.grp }], 'a'); });
  $('#trSumB').addEventListener('click', () => { if (trView) summarizeItems([{ nb: trView.nb, g: trView.grp }], 'b'); });
  const grpTitle = (nb, g) => recName(nb, g[0]).replace(/ · חלק.*$/, '');
  const recDisp = (nb, g) => { const t = grpTopic(g); return grpTitle(nb, g) + (t ? ' · ' + t : ''); };
  // מספר ההקלטה במחברת שלה ("2"), ועם שם המחברת אם היא לא המחברת של השורה ("פיזיקה 3")
  function recShort(id, here) {
    for (const n of lib.notebooks.values()) {
      const gi = recGroups(n).findIndex((g) => g[0].id === id);
      if (gi >= 0) return (n === here ? '' : n.name + ' ') + (gi + 1);
    }
    return '?';
  }
  function findMulti(ids) { // סיכום משותף שמור בדיוק לקבוצה הזו
    for (const n of lib.notebooks.values()) for (const x of n.msum || []) {
      if (x && Array.isArray(x.ids) && x.ids.length === ids.length && x.ids.every((id) => ids.includes(id)) && (x.a || x.b)) return x;
    }
    return null;
  }
  async function multiSummary(items) {
    if (items.length < 2) { toast('סמן לפחות שתי הקלטות'); return; }
    const missing = items.filter((x) => !x.g.every((m) => m.tr));
    if (missing.length) { info('צריך קודם לתמלל: ' + missing.map((x) => x.nb.name + ' · ' + grpTitle(x.nb, x.g)).join(', ') + '.'); return; }
    const f = findMulti(items.map((x) => x.g[0].id)) || {};
    const kind = await dialog({ title: 'סיכום משותף של ' + items.length + ' הקלטות\n✓ = כבר שמור', list: [{ label: 'סיכום (רק מההרצאות)' + (f.a ? ' ✓' : ''), value: 'a' }, { label: 'סיכום מורחב (עם תוספות)' + (f.b ? ' ✓' : ''), value: 'b' }] });
    if (kind !== 'a' && kind !== 'b') return;
    summarizeItems(items, kind);
  }
  // מחלון ההקלטות: סיכום משותף של ההקלטות המסומנות
  $('#recSumSel').addEventListener('click', () => {
    const nb = recDlgNb;
    if (nb) multiSummary(recGroups(nb).filter((g) => g.some((m) => recChecked.has(m.id))).map((g) => ({ nb, g })));
  });

  // ----- ספרייה ← "הקלטות": לפי תיקייה, ובתוכה לפי מחברת. חיפוש בתוך התמלולים -----
  const libRecChecked = new Set(); // id של החלק הראשון בכל הקלטה
  function allRecItems() {
    const out = [];
    for (const nb of aliveNbs()) for (const g of recGroups(nb)) out.push({ nb, g });
    return out;
  }
  function renderRecsView(q) {
    const items = allRecItems();
    for (const id of [...libRecChecked]) if (!items.some((x) => x.g[0].id === id)) libRecChecked.delete(id);
    const ql = (q || '').toLowerCase();
    const hits = (x) => { // קטעים שמתאימים לחיפוש
      const out = [];
      for (const m of x.g) if (m.tr) for (const [, t] of m.tr.segs) if (t.toLowerCase().includes(ql)) out.push(t);
      return out;
    };
    // שורת פעולות: סיכום משותף
    const head = document.createElement('div');
    head.className = 'trash-head';
    const hint = document.createElement('span');
    hint.textContent = items.length ? 'סימון כמה הקלטות (גם ממחברות שונות) ← סיכום משותף' : '';
    const sb = document.createElement('button');
    sb.className = 'tbtn';
    const n = libRecChecked.size;
    const savedM = n >= 2 && findMulti([...libRecChecked]);
    sb.textContent = n >= 2 ? 'סיכום משותף (' + n + ')' + (savedM ? ' ✓' : '') : 'סיכום משותף';
    sb.disabled = n < 2;
    sb.addEventListener('click', () => multiSummary(items.filter((x) => libRecChecked.has(x.g[0].id))));
    head.append(hint, sb);
    if (items.length) libBody.appendChild(head);
    if (!items.length) { emptyMsg('אין הקלטות עדיין.\nכפתור המיקרופון בסרגל של המחברת מתחיל הקלטה.'); return; }
    // קיבוץ: תיקייה → מחברת
    const byFolder = new Map();
    for (const x of items) {
      let sn = null;
      if (ql) { sn = hits(x); if (!sn.length && !x.nb.name.toLowerCase().includes(ql) && !grpTopic(x.g).toLowerCase().includes(ql)) continue; }
      x.snip = sn;
      const fk = x.nb.parent && lib.folders.has(x.nb.parent) ? x.nb.parent : '';
      if (!byFolder.has(fk)) byFolder.set(fk, new Map());
      const nm = byFolder.get(fk);
      if (!nm.has(x.nb)) nm.set(x.nb, []);
      nm.get(x.nb).push(x);
    }
    if (!byFolder.size) { emptyMsg('לא נמצא בתמלולים'); return; }
    const fname = (fk) => (fk ? folderPath(fk).map((f) => f.name).join(' › ') : 'בלי תיקייה');
    const keys = [...byFolder.keys()].sort((a, b) => (a === '' ? 1 : b === '' ? -1 : fname(a).localeCompare(fname(b), 'he')));
    for (const fk of keys) {
      secTitle(fname(fk));
      for (const [nb, list] of byFolder.get(fk)) {
        const box = document.createElement('div');
        box.className = 'lrec-nb';
        const nh = document.createElement('button');
        nh.className = 'lrec-nbname';
        nh.textContent = nb.name;
        nh.style.borderInlineStartColor = coverOf(nb);
        nh.addEventListener('click', openNb(nb));
        box.appendChild(nh);
        for (const x of list) {
          const g = x.g, first = g[0];
          const row = document.createElement('div');
          row.className = 'lrec-row' + (libRecChecked.has(first.id) ? ' sel' : '');
          const cb = document.createElement('input');
          cb.type = 'checkbox'; cb.checked = libRecChecked.has(first.id);
          cb.setAttribute('aria-label', 'סימון לסיכום משותף');
          cb.addEventListener('change', () => { if (cb.checked) libRecChecked.add(first.id); else libRecChecked.delete(first.id); renderLibrary(); });
          const live = g.some(isLive);
          const info2 = document.createElement('button');
          info2.className = 'lrec-info';
          const d = new Date(first.start), p2 = (v) => String(v).padStart(2, '0');
          const dur = g.reduce((a, m) => a + m.dur, 0) / 1000;
          const topic = grpTopic(g);
          if (topic) { const t0 = document.createElement('span'); t0.className = 'lrec-title'; t0.textContent = topic; info2.appendChild(t0); }
          const t1 = document.createElement('span');
          t1.textContent = grpTitle(nb, g) + ' · ' + dayText(first.start) + ' ' + p2(d.getHours()) + ':' + p2(d.getMinutes()) + ' · ' + fmtTime(dur);
          const t2 = document.createElement('span');
          t2.className = 'lrec-st';
          const done = g.every((m) => m.tr), some = g.some((m) => m.tr || m.trq);
          // סיכומים משותפים שההקלטה הזו בהם: "משותף 1+2+4 ✓" (שם מחברת אם ההקלטה ממחברת אחרת)
          const multis = [];
          for (const n2 of lib.notebooks.values()) for (const s of n2.msum || []) {
            if (!(s && Array.isArray(s.ids) && s.ids.includes(first.id) && (s.a || s.b))) continue;
            multis.push(s.ids.map((id) => recShort(id, nb)).join('+'));
          }
          const inMulti = multis.length > 0;
          const sm = first.sum || {};
          t2.textContent = live ? 'מקליט עכשיו' : !done ? (some ? 'בתמלול…' : 'לא תומלל') :
            'תומלל ✓' + (sm.a ? ' · סיכום ✓' : '') + (sm.b ? ' · מורחב ✓' : '') + multis.map((t) => ' · משותף ' + t + ' ✓').join('') + (!sm.a && !sm.b && !inMulti ? ' · עוד לא סוכם' : '');
          if (done && (sm.a || sm.b || inMulti)) t2.classList.add('done');
          info2.append(t1, t2);
          if (x.snip && x.snip.length) {
            const s3 = document.createElement('span');
            s3.className = 'lrec-snip';
            s3.textContent = '"' + x.snip[0].slice(0, 140) + '"' + (x.snip.length > 1 ? ' (+' + (x.snip.length - 1) + ')' : '');
            info2.appendChild(s3);
          }
          info2.disabled = live;
          info2.addEventListener('click', () => transcribeOpen(nb, first, ql));
          const pb = document.createElement('button');
          pb.className = 'lrec-play';
          pb.disabled = live;
          pb.setAttribute('aria-label', 'ניגון (פותח את המחברת)');
          pb.innerHTML = '<svg viewBox="0 0 24 24"><path d="' + ICONS.play + '"/></svg>';
          pb.addEventListener('click', () => playInNb(nb, first, 0));
          const sbtn = document.createElement('button');
          sbtn.className = 'lrec-sum';
          sbtn.textContent = sm.a || sm.b ? 'סיכום ✓' : 'סיכום';
          if (sm.a || sm.b) sbtn.classList.add('done');
          sbtn.disabled = live;
          sbtn.addEventListener('click', async () => {
            if (!done) { info('צריך קודם לתמלל את ההקלטה (הקשה על השורה).'); return; }
            const s = first.sum || {};
            const kind = await dialog({ title: nb.name + ' · ' + grpTitle(nb, g), list: [
              { label: 'סיכום (רק מההרצאה)' + (s.a ? ' ✓' : ''), value: 'a' }, { label: 'סיכום מורחב (עם תוספות)' + (s.b ? ' ✓' : ''), value: 'b' }] });
            if (kind === 'a' || kind === 'b') summarizeItems([{ nb, g }], kind);
          });
          const dbtn = document.createElement('button');
          dbtn.className = 'rec-del';
          dbtn.disabled = live || (recPaused && recPaused.grp === (first.grp || first.id));
          dbtn.setAttribute('aria-label', 'מחיקת ההקלטה');
          dbtn.innerHTML = '<svg viewBox="0 0 24 24"><path d="' + ICONS.del + '"/></svg>';
          dbtn.addEventListener('click', () => deleteRecs(nb, g.slice(), nb.name + ' · ' + recDisp(nb, g) + ' · ' + fmtTime(dur)));
          row.append(cb, pb, info2, sbtn, dbtn);
          box.appendChild(row);
        }
        libBody.appendChild(box);
      }
    }
  }

  // ===================== חלון צף ליד הדף (סיכום / תשובה): פתוח בזמן הכתיבה, אפשר להדביק לדף =====================
  const sumPanel = $('#sumPanel'), spBody = $('#spBody');
  let spText = '';
  async function openSumPanel(title, text, nb) {
    aiToken++; aiDlg.hidden = true;
    if (trView) closeTr();
    closeRecList();
    if (!library.hidden) {
      closeLibrary();
      if (nb && nb !== curNb && nbAlive(nb)) { try { await openPage(nb.id, nb.last); } catch (e) { console.error(e); } }
    }
    spText = text;
    $('#spTitle').textContent = title;
    spBody.innerHTML = aiMd(text);
    spBody.scrollTop = 0;
    sumPanel.classList.remove('min');
    sumPanel.hidden = false;
  }
  $('#aiPin').addEventListener('click', () => { if (aiText) openSumPanel(aiTitleNow, aiText, aiNb); });
  $('#spClose').addEventListener('click', () => { sumPanel.hidden = true; });
  $('#spMin').addEventListener('click', () => sumPanel.classList.toggle('min'));
  // הזזה בגרירת הכותרת
  (() => {
    const head = $('#spHead');
    let drag = null;
    head.addEventListener('pointerdown', (e) => {
      if (e.target.closest('button')) return;
      const r = sumPanel.getBoundingClientRect();
      drag = { id: e.pointerId, dx: e.clientX - r.left, dy: e.clientY - r.top };
      head.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    head.addEventListener('pointermove', (e) => {
      if (!drag || e.pointerId !== drag.id) return;
      const w = sumPanel.offsetWidth, h = sumPanel.offsetHeight;
      sumPanel.style.left = Math.max(0, Math.min(window.innerWidth - w, e.clientX - drag.dx)) + 'px';
      sumPanel.style.top = Math.max(0, Math.min(window.innerHeight - Math.min(h, 60), e.clientY - drag.dy)) + 'px';
      sumPanel.style.right = 'auto';
    });
    const end = () => { drag = null; };
    head.addEventListener('pointerup', end);
    head.addEventListener('pointercancel', end);
  })();
  // מה שמסומן בחלון (אם יש). נקרא ב-pointerdown, לפני שהלחיצה מבטלת את הסימון
  let spSel = '';
  const panelSel = () => {
    const s = window.getSelection && window.getSelection();
    return s && !s.isCollapsed && spBody.contains(s.anchorNode) && spBody.contains(s.focusNode) ? s.toString().trim() : '';
  };
  for (const id of ['#spPaste', '#spCopy']) $(id).addEventListener('pointerdown', (e) => { spSel = panelSel(); e.preventDefault(); });
  $('#spCopy').addEventListener('click', async () => {
    const t = spSel || panelSel() || spText;
    try { await navigator.clipboard.writeText(t); toast(spSel ? 'החלק המסומן הועתק' : 'הועתק'); } catch (e) { toast('לא הצלחתי להעתיק'); }
    spSel = '';
  });
  $('#spPaste').addEventListener('click', () => {
    const t = spSel || panelSel();
    spSel = '';
    pasteText(t || mdPlain(spText), !!t);
  });
  function mdPlain(md) { // בלי סימני markdown
    return md.split('\n').map((ln) => ln.replace(/^\s*#{1,6}\s+/, '').replace(/^\s*[-*]\s+/, '• ').replace(/\*\*(.+?)\*\*/g, '$1').replace(/`([^`]+)`/g, '$1')).join('\n').replace(/\n{3,}/g, '\n\n').trim();
  }
  // טקסט ← תמונה על הדף (גלישת שורות, שורה = משבצת), במרכז מה שרואים. אפשר להזיז / לשנות גודל / למחוק כמו תמונה
  async function pasteText(text, part) {
    if (!curPage || loading || !text) return;
    if (viewOnly) setViewOnly(false);
    flushLive(); clearSelection();
    const vx0 = Math.max(0, -view.ox / view.s), vy0 = Math.max(0, -view.oy / view.s);
    const vx1 = Math.min(PAGE_W, (W - view.ox) / view.s);
    const pid = curPage, maxW = Math.max(150, Math.min(PAGE_W * 0.85, (vx1 - vx0) * 0.9));
    const fs = 15, gap = 25, pad = 4;
    const font = (px, b) => (b ? 'bold ' : '') + px + 'px system-ui, "Segoe UI", Roboto, Arial, sans-serif';
    const m = document.createElement('canvas').getContext('2d');
    m.font = font(fs);
    const out = []; // { t, rtl }
    for (const para of text.split('\n')) {
      const rtl = /[֐-׿]/.test(para) || !/[A-Za-z]/.test(para);
      if (!para.trim()) { out.push({ t: '', rtl }); continue; }
      let line = '';
      for (const w of para.split(/\s+/)) {
        const tryL = line ? line + ' ' + w : w;
        if (line && m.measureText(tryL).width > maxW - pad * 2) { out.push({ t: line, rtl }); line = w; } else line = tryL;
      }
      if (line) out.push({ t: line, rtl });
    }
    while (out.length && !out[out.length - 1].t) out.pop();
    if (!out.length) return; // רק רווחים / שורות ריקות: אין מה להדביק
    const cw = Math.min(maxW, Math.max(...out.map((l) => m.measureText(l.t).width)) + pad * 2), chh = out.length * gap + pad;
    const K = Math.max(1, Math.min(4, Math.sqrt(14e6 / (cw * chh))));
    const c = document.createElement('canvas');
    c.width = Math.ceil(cw * K); c.height = Math.ceil(chh * K);
    const g = c.getContext('2d');
    g.scale(K, K);
    g.font = font(fs); g.fillStyle = '#1d1f24'; g.textBaseline = 'middle';
    out.forEach((l, i) => {
      g.direction = l.rtl ? 'rtl' : 'ltr'; g.textAlign = l.rtl ? 'right' : 'left';
      g.fillText(l.t, l.rtl ? cw - pad : pad, pad / 2 + i * gap + gap / 2);
    });
    const blob = await new Promise((res, rej) => c.toBlob((b) => (b ? res(b) : rej(new Error('blob'))), 'image/png'));
    backTo(pid);
    // מיושר לשורות של הדף
    const x = Math.max(0, Math.min(PAGE_W - cw, (vx0 + vx1) / 2 - cw / 2));
    const y = Math.max(0, Math.round((vy0 + 40) / gap) * gap - pad / 2);
    const im = makeImg({ id: newId(), page: curPage, blob, mime: 'image/png', cx: x + cw / 2, cy: y + chh / 2, iw: cw, ih: chh, ang: 0 });
    commit({ add: [im], remove: [] });
    sel = makeSel([im]);
    updateUI();
    render();
    toast((part ? 'החלק המסומן הודבק' : 'הסיכום הודבק') + ' ✓ גוררים להזזה, פינה לשינוי גודל');
  }
  // "..." ← "סיכומים במחברת": כל הסיכומים השמורים (של הקלטה אחת, ומשותפים שכוללים הקלטה מכאן)
  function nbSummaries(nb) {
    const out = [], mine = new Set((nb.recs || []).map((m) => m.id));
    for (const g of recGroups(nb)) {
      const s = g[0].sum;
      if (s && s.a) out.push({ title: recDisp(nb, g) + ' · ' + SUM_TITLE.a, text: s.a });
      if (s && s.b) out.push({ title: recDisp(nb, g) + ' · ' + SUM_TITLE.b, text: s.b });
    }
    for (const n of lib.notebooks.values()) for (const x of n.msum || []) {
      if (!x || !Array.isArray(x.ids) || !x.ids.some((id) => mine.has(id))) continue;
      const lbl = 'סיכום משותף (' + x.ids.length + ' הקלטות)';
      const ha = sumHead(x.a), hb = sumHead(x.b);
      if (x.a) out.push({ title: lbl + (ha ? ' · ' + ha : '') + ' · רק מההרצאות', text: x.a });
      if (x.b) out.push({ title: lbl + (hb ? ' · ' + hb : '') + ' · מורחב', text: x.b });
    }
    return out;
  }
  async function sumListMenu() {
    const nb = curNb;
    if (!nb) return;
    const list = nbSummaries(nb);
    if (!list.length) { info('אין סיכומים במחברת הזו עדיין.\nיוצרים ב-"..." ← "הקלטות במחברת" ← תמלול ← סיכום, או בספרייה ← הקלטות.'); return; }
    const i = await dialog({ title: 'סיכומים במחברת\nנפתח בחלון ליד הדף, אפשר להמשיך לכתוב', list: list.map((x, k) => ({ label: x.title, value: String(k) })) });
    if (i === null || i === undefined || i === false || !list[+i]) return;
    openSumPanel(list[+i].title, list[+i].text, nb);
  }

  // ===================== הפעלה =====================
  inkDark = settings.dark;
  document.body.classList.toggle('dark', settings.dark);
  document.body.classList.toggle('nobar', settings.barHidden);
  // באפליקציה לאנדרואיד: פס דק מעל הסרגל, כדי שהנקודות של ריבוי המשימות (One Vision) לא יסתירו כפתורים
  document.body.classList.toggle('native', isNativeApp());
  showBar.hidden = !settings.barHidden;
  fillAllSizes();
  buildColors();
  updateUI();
  updateUndoUI();
  resize();

  async function boot(again) {
    try {
      lib.folders.clear(); lib.notebooks.clear();
      const [fs, nbs] = await Promise.all([DB.all('folders'), DB.all('notebooks')]);
      for (const f of fs) lib.folders.set(f.id, f);
      for (const n of nbs) if (n && Array.isArray(n.pages) && n.pages.length) lib.notebooks.set(n.id, n);
      // 7.16 נתן לשנות גודל משבצת לעמוד (אי-הבנה, הוסר ב-7.17): מחזירים עמודים ששונו לגודל הרגיל
      for (const n of lib.notebooks.values()) {
        if (n.pages.some((p) => p.gs)) { n.pages.forEach((p) => { delete p.gs; }); await persist(() => DB.putRec('notebooks', n)); }
      }
      if (!lib.notebooks.size) {
        // פעם ראשונה אחרי העדכון: הדף הקיים (p1) הופך לעמוד הראשון של מחברת
        const now = Date.now();
        const nb = { id: uid(), name: 'המחברת שלי', parent: '', created: now, updated: now, pages: [{ id: 'p1', type: 'grid' }] };
        lib.notebooks.set(nb.id, nb);
        await persist(() => DB.putRec('notebooks', nb));
      }
      const nb = lib.notebooks.get(settings.nb);
      if (nb && nbAlive(nb)) await openPage(nb.id, settings.page); else await openLatest();
      // פתיחת האפליקציה: תמיד מהספרייה הראשית (בקשת המשתמש), המחברת האחרונה פתוחה מאחוריה
      openLibrary();
      if (libView !== 'root') go('root');
    } catch (err) {
      console.error(err);
      // תקלה רגעית באחסון בזמן ההפעלה: מנסים שוב, ולא נשארים על דף ריק בלי מחברות
      if ((again || 0) < 3) { await new Promise((r) => setTimeout(r, 400)); return boot((again || 0) + 1); }
      setStatus('⚠ אין גישה לאחסון');
      dialog({ title: 'המחברות לא נטענו.\nהן לא נמחקו. צריך לפתוח שוב.', ok: 'נסה שוב', noCancel: true }).then(() => location.reload());
    }
  }
  const driveAfter = DRIVE_CLIENT_ID ? readRedirectToken() : '';
  const driveLink = DRIVE_CLIENT_ID ? readDriveLink() : null;
  boot().then(() => {
    recRecover(); // הקלטה שנקטעה באמצע
    trSchedule(8000); // תמלול שחיכה בתור
    if (driveLink) { // נפתח קישור החיבור הקבוע: רק באישור (קישור של מישהו אחר היה מעביר אליו את הגיבויים)
      if (driveLink === 'bad') { applyDriveLink(driveLink); return; }
      dialog({ title: 'נפתח קישור שמחבר את הגיבוי ל-Google Drive.\nכל המחברות וההקלטות יגובו לחשבון שבקישור.\nלאשר רק אם זה הקישור שלך.', ok: 'זה שלי, לחבר' })
        .then((ok) => { if (ok) applyDriveLink(driveLink); else setTimeout(driveFlush, 1000); });
      return;
    }
    // חזרה מדף ההתחברות של Google: ממשיכים את מה שהתחיל
    if (driveAfter === 'connect') finishConnect();
    else if (driveAfter === 'now') driveNow(true);
    else if (driveAfter === 'restore') driveRestore();
    else if (driveAfter === 'failed') info('ההתחברות ל-Google לא הושלמה. אפשר לנסות שוב מההגדרות בספרייה.');
    else setTimeout(driveFlush, 5000); // גיבוי שחיכה בטאבלט (למשל בלי אינטרנט)
  });
  if (navigator.storage && navigator.storage.persist) navigator.storage.persist().catch(() => {});
  if ('serviceWorker' in navigator && (location.protocol === 'https:' || location.hostname === 'localhost')) {
    const hadSw = !!navigator.serviceWorker.controller, bootAt = Date.now();
    navigator.serviceWorker.register('sw.js').catch(() => {});
    // גרסה חדשה הותקנה ברקע: ב-20 השניות הראשונות טוענים מחדש מיד; אחרי זה רק כשנמצאים בספרייה בלי לגעת במסך.
    // אם משהו באמצע (כתיבה, הקלטה, גיבוי, חלון פתוח) מחכים שייגמר ומנסים שוב (קודם: ויתור עד הפתיחה הבאה)
    const updBlocked = () => busy() || penIsDown || loading || recorder || recPaused || recBusy || saveFail ||
      drv.busy || backupBusy || importBusy || exportBusy || converting || mathBusy || trBusy || summing || explaining || asking ||
      libSearch.value || ['dlg', 'textDlg', 'pgDlg', 'triDlg', 'recDlg', 'stkDlg', 'trDlg', 'aiDlg', 'sumPanel', 'player', 'popMenu'].some((id) => !$('#' + id).hidden);
    let updWait = false, updGo = false;
    const tryUpdate = async () => {
      if (updGo) return;
      const early = Date.now() - bootAt < 20000, idle = !library.hidden && Date.now() - lastInput > 3000;
      if (!updBlocked() && (early || idle)) {
        updGo = true;
        flushLive();
        try { await saveChain; } catch (e) { /* ignore */ }
        if (!updBlocked()) { location.reload(); return; }
        updGo = false;
      }
      setTimeout(tryUpdate, 2000);
    };
    navigator.serviceWorker.addEventListener('controllerchange', () => {
      if (!hadSw || updWait) return; // התקנה ראשונה: אין גרסה ישנה
      updWait = true;
      tryUpdate();
    });
  }
})();
