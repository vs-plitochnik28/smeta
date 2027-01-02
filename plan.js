'use strict';
// Раскладка плитки: геометрия, подсчёт, рисование развёрток и 3D.
// Все размеры в сантиметрах, шов плитки в миллиметрах.
// Стены нумеруются по часовой стрелке от дальней; у каждой «лево-право», как видит стоящий внутри.
(function (g) {
const EPS = 0.15;
const mod = (a, n) => ((a % n) + n) % n;
const r1 = x => Math.round(x * 10) / 10;
const fmt = x => r1(x).toLocaleString('ru-RU');

// тип: [название, ширина, глубина, высота, от пола, плитку под ним не кладём, облицован, цвет]
const TYPES = {
  duct: ['Короб', 30, 30, 250, 0, 0, 1, '#e2d9c4'],
  part: ['Перегородка', 10, 100, 250, 0, 0, 1, '#e2d9c4'],
  niche: ['Ниша с полочками', 60, 12, 60, 110, 0, 1, '#e2d9c4'],
  shelf: ['Полочка', 30, 12, 1, 120, 0, 1, '#d8cbb0'],
  led: ['Профиль с лентой', 100, 1, 2, 220, 0, 0, '#ffb45e'],
  box: ['Инсталляция (короб)', 100, 20, 120, 0, 0, 1, '#e4e2dc'],
  wc: ['Унитаз подвесной', 36, 53, 34, 8, 0, 0, '#ffffff'],
  sink: ['Раковина с тумбой', 60, 45, 85, 0, 0, 0, '#765548'],
  tray: ['Душевой поддон', 90, 90, 12, 0, 0, 1, '#ffffff'],
  bath: ['Ванна', 170, 70, 58, 0, 0, 0, '#ffffff'],
  mirror: ['Зеркало', 60, 3, 80, 110, 0, 0, '#bfd9e2'],
  wash: ['Стиральная машина', 60, 55, 85, 0, 0, 0, '#f4f5f4'],
  dry: ['Сушильная машина', 60, 60, 85, 0, 0, 0, '#e8eaea'],
  glass: ['Душевое стекло', 90, 1, 200, 0, 0, 0, '#a9d3dc'],
  cab: ['Шкаф', 40, 35, 180, 0, 0, 0, '#8f7a63'],
  own: ['Свой предмет', 50, 50, 50, 0, 0, 0, '#c9cfc6']
};
const FACES = { tray: ['top', 'front', 'left', 'right'], bath: ['front', 'left', 'right'], box: ['front', 'left', 'right', 'top', 'bottom'] };
const opName = q => q.win ? 'Окно' : 'Дверь';
const FNAME = { top: 'верх', front: 'перед', left: 'левый бок', right: 'правый бок', bottom: 'низ' };
// Короба и перегородки: контур сверху ('plan') или сбоку ('prof'), вытянутый в объём
const GEN = { duct: 1, part: 1, shelf: 1 };
const SHAPES = { rect: 'Прямоугольный', L: 'Угловой, Г-образный', cut: 'Со срезанным углом', tri: 'Треугольный', step: 'Со ступенькой', U: 'П-образный, с проходом', free: 'Своя форма по точкам' };
const isProf = o => o.shape === 'step' || o.shape === 'U' || o.shape === 'free' && o.axis === 'prof';
const profSide = o => o.w < o.d; // профиль виден с торца стены или спереди: по большей стороне
function polyOf(o) {
  const prof = isProf(o), W = prof && profSide(o) ? o.d : o.w, K = prof ? o.h : o.d, a = Math.max(1, Math.min(o.a ?? W / 2, W - 1)), b = Math.max(1, Math.min(o.b ?? K / 2, K - 1)), a2 = Math.min(a, W / 2 - .5); let P;
  if (o.shape === 'L' || o.shape === 'step') P = [[0, 0], [W, 0], [W, K - b], [W - a, K - b], [W - a, K], [0, K]];
  else if (o.shape === 'cut') P = [[0, 0], [W, 0], [W, K - b], [W - a, K], [0, K]];
  else if (o.shape === 'tri') P = [[0, 0], [W, 0], [0, K]];
  else if (o.shape === 'U') P = [[0, 0], [a2, 0], [a2, K - b], [W - a2, K - b], [W - a2, 0], [W, 0], [W, K], [0, K]];
  else if (o.shape === 'free' && o.pts?.length > 2) P = o.pts.map(p => [...p]);
  else P = [[0, 0], [W, 0], [W, K], [0, K]];
  if (o.flip) P = P.map(([x, y]) => [W - x, y]);
  if (area2(P) < 0) P.reverse(); return { P, prof, W, K };
}
const area2 = P => P.reduce((s, p, i) => { const q = P[(i + 1) % P.length]; return s + p[0] * q[1] - q[0] * p[1]; }, 0) / 2;
// Часть контура внутри прямоугольника
function clipTo(P, x0, y0, x1, y1) {
  for (const [k, v, g] of [[0, x0, 1], [0, x1, -1], [1, y0, 1], [1, y1, -1]]) {
    const out = []; P.forEach((p, i) => { const q = P[(i + 1) % P.length], a = (p[k] - v) * g, b = (q[k] - v) * g; if (a >= 0) out.push(p); if (a * b < 0) { const t = a / (a - b); out.push([p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t]); } }); P = out; if (!P.length) break;
  } return P;
}
// Контур, нарезанный на прямоугольники (косые края мелкими ступенями)
function rectsOf(P) {
  const ys = [...new Set(P.map(p => p[1]))].sort((a, b) => a - b), out = [];
  for (let i = 0; i + 1 < ys.length; i++) {
    const cr = y => P.map((p, j) => [p, P[(j + 1) % P.length]]).filter(([p, q]) => (p[1] - y) * (q[1] - y) < 0).map(([p, q]) => p[0] + (q[0] - p[0]) * (y - p[1]) / (q[1] - p[1])).sort((a, b) => a - b);
    const h = ys[i + 1] - ys[i]; if (h < .05) continue; const slant = P.some((p, j) => { const q = P[(j + 1) % P.length]; return Math.abs(p[0] - q[0]) > .01 && Math.abs(p[1] - q[1]) > .01 && Math.min(p[1], q[1]) < ys[i + 1] && Math.max(p[1], q[1]) > ys[i]; }), n = slant ? Math.ceil(h / 3) : 1;
    for (let k = 0; k < n; k++) { const y = ys[i] + h * k / n, c = cr(y + h / n / 2); for (let j = 0; j + 1 < c.length; j += 2) out.push({ x: c[j], y, w: c[j + 1] - c[j], h: h / n }); }
  } return out;
}
// Грани: углы TL, TR, BR в местных координатах [вдоль стены, вверх, от стены]
function genFaces(o) {
  const { P, prof, W, K } = polyOf(o), F = [], N = P.length, len = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
  if (!prof) {
    P.forEach((A, i) => { const B = P[(i + 1) % N], w = len(A, B); if (w > .3) F.push({ TL: [B[0], o.h, B[1]], TR: [A[0], o.h, A[1]], BR: [A[0], 0, A[1]], w, h: o.h, up: true }); });
    F.push({ TL: [0, o.h, 0], TR: [W, o.h, 0], BR: [W, o.h, K], w: W, h: K, up: false, mask: P, nm: 'верх' }, { TL: [0, 0, K], TR: [W, 0, K], BR: [W, 0, 0], w: W, h: K, up: false, mask: P.map(([x, y]) => [x, K - y]), nm: 'низ' });
    return F;
  }
  const side = profSide(o), dz = side ? o.w : o.d, M = side ? ([u, y, z]) => [o.w - z, y, u] : p => p, add = (TL, TR, BR, w, h, up, mask) => w > .3 && h > .3 && F.push({ TL: M(TL), TR: M(TR), BR: M(BR), w, h, up, mask });
  add([0, K, dz], [W, K, dz], [W, 0, dz], W, K, true, P); add([W, K, 0], [0, K, 0], [0, 0, 0], W, K, true, P.map(([x, y]) => [W - x, y]));
  P.forEach((A, i) => {
    const B = P[(i + 1) % N], l = len(A, B);
    if (Math.abs(A[0] - B[0]) < .01) B[1] > A[1] ? add([A[0], B[1], dz], [A[0], B[1], 0], [A[0], A[1], 0], dz, l, true) : add([A[0], A[1], 0], [A[0], A[1], dz], [A[0], B[1], dz], dz, l, true);
    else B[0] < A[0] ? add([...B, 0], [...A, 0], [...A, dz], l, dz, false) : add([...A, dz], [...B, dz], [...B, 0], l, dz, false);
  });
  return F;
}
// Полочки в нише: высота от низа ниши, пустые ширина и глубина = во всю нишу
function shelvesOf(o, dep = o.d) {
  const L = o.shelves || [], sum = L.reduce((a, q) => a + Math.max(.3, q.t || 1), 0), gap = Math.max(0, (o.h - sum) / (L.length + 1)); let y = gap;
  return L.map(q => { const t = Math.min(o.h, Math.max(.3, q.t || 1)), w = Math.min(o.w, q.w || o.w), d = Math.min(dep, q.d || dep), r = { t, w, d, x: Math.max(0, Math.min(q.x ?? (o.w - w) / 2, o.w - w)), y: Math.max(0, Math.min(o.even ? y : q.y || 0, o.h - t)) }; y += t + gap; return r; });
}
const toRoom = (i, u, v, D) => [[u, v], [D.L - v, u], [D.L - u, D.W - v], [v, D.W - u]][i];
const box2 = ps => { const x = Math.min(...ps.map(p => p[0])), y = Math.min(...ps.map(p => p[1])); return { x, y, w: Math.max(...ps.map(p => p[0])) - x, h: Math.max(...ps.map(p => p[1])) - y }; };
// В каких предметах можно утопить нишу
const HOST = o => o.type === 'box' || (o.type === 'duct' || o.type === 'part') && (!o.shape || o.shape === 'rect');
const SURF = ['w0', 'w1', 'w2', 'w3'];
const newLay = tile => ({ tile, rot: false, pat: 'grid', ox: 0, oy: 0, top: null });

function dims(r) {
  const d = r.dimensions, c = v => r1((v || 0) * 100);
  return { L: c(d.length || d.walls[0]), W: c(d.width || d.walls[1]), H: c(d.height) };
}
const wallLen = (D, i) => i % 2 ? D.W : D.L;

// Габарит предмета в координатах комнаты: x вдоль стены 1, z от стены 1, y вверх
function aabb(o, D, raw) {
  const len = wallLen(D, o.wall), dep = o.wall % 2 ? D.L : D.W;
  const u = raw ? o.off : Math.max(0, Math.min(o.off || 0, len - o.w)), t = raw ? o.dist : Math.max(0, Math.min(o.dist || 0, dep - o.d));
  const y0 = o.elev || 0, y1 = y0 + o.h;
  const b = [
    [u, u + o.w, t, t + o.d], [D.L - t - o.d, D.L - t, u, u + o.w],
    [D.L - u - o.w, D.L - u, D.W - t - o.d, D.W - t], [t, t + o.d, D.W - u - o.w, D.W - u]][o.wall];
  return { x0: b[0], x1: b[1], z0: b[2], z1: b[3], y0, y1, u, t };
}
/* Полочки и профили крепятся к любой грани: o.at = { id предмета или 'room', f грань, p отступ вглубь от габарита }.
   Грань описываем как участок «виртуальной стены» с той же нормалью: номер стены, начало, расстояние до неё. */
const ATT = { shelf: 1, led: 1 };
const HOSTS = Object.fromEntries(['box', 'duct', 'part', 'niche', 'shelf', 'cab', 'own', 'tray', 'bath', 'sink', 'wash', 'dry', 'mirror', 'glass'].map(k => [k, 1]));
const SIDES = { front: 'перед', left: 'левый бок', right: 'правый бок', rear: 'сзади', top: 'сверху', under: 'снизу' }, NSIDES = { back: 'задняя стенка', left: 'левый бок', right: 'правый бок', bottom: 'низ', ceil: 'верх' };
const TONES = { w: ['Тёплый', '#ffb765'], n: ['Нейтральный', '#ffe9c9'], c: ['Холодный', '#cfe3ff'], x: ['Свой цвет', ''] };
const ledCol = o => o.tone === 'x' ? o.color : (TONES[o.tone] || TONES.w)[1];
function frame(at, H, o, D) {
  if (!H) {
    const len = wallLen(D, o.wall), dep = o.wall % 2 ? D.L : D.W;
    return at ? { k: o.wall, u: 0, t: 0, y: at.f === 'ceil' ? D.H : 0, fw: len, fd: dep, hor: at.f === 'ceil' ? -1 : 1 } : { k: o.wall, u: 0, t: Math.max(0, o.dist || 0), y: 0, fw: len, fh: D.H, hor: 0 };
  }
  const h = H.v || H.o, N = h.type === 'niche', b = H.b, w = h.wall, len = wallLen(D, w), dep = w % 2 ? D.L : D.W, d = N ? H.nd : h.d, t1 = N ? b.t : b.t + d, t0 = t1 - d, f = at.f, lim = ['front', 'rear'].includes(f) ? d : ['left', 'right'].includes(f) ? h.w : h.h, p = Math.max(0, Math.min(at.p || 0, lim - .5));
  const plus = u => ({ k: (w + 3) % 4, u: dep - t1, t: u, y: b.y0, fw: d, fh: h.h, hor: 0 }), minus = u => ({ k: (w + 1) % 4, u: t0, t: len - u, y: b.y0, fw: d, fh: h.h, hor: 0 }), flat = (y, hor) => ({ k: w, u: b.u, t: t0, y, fw: h.w, fd: d, hor });
  if (f === 'left') return N ? plus(b.u) : minus(b.u + p); if (f === 'right') return N ? minus(b.u + h.w) : plus(b.u + h.w - p);
  if (f === 'top') return flat(b.y1 - p, 1); if (f === 'bottom') return flat(b.y0 + p, 1); if (f === 'under') return flat(b.y0 + p, -1); if (f === 'ceil') return flat(b.y1 - p, -1);
  if (f === 'rear') return { k: (w + 2) % 4, u: len - b.u - h.w, t: dep - t0 - p, y: b.y0, fw: h.w, fh: h.h, hor: 0 };
  return { k: w, u: b.u, t: N ? t0 : t1 - p, y: b.y0, fw: h.w, fh: h.h, hor: 0 };
}
function attach(x, H, D) {
  if (x.o.type === 'niche') { // лицевая плоскость ниши лежит на грани, глубина уходит внутрь короба
    const { o } = x, F = frame(H ? o.at : null, H, { ...o, dist: 0 }, D), f = H && o.at.f, deep = H ? (f === 'left' || f === 'right' ? H.o.w : H.o.d) - 1 : 1e4, c = (v, m) => Math.max(0, Math.min(v || 0, Math.max(0, m))), w = Math.max(1, Math.min(o.w, F.fw - (H ? 2 : 0))), h = Math.max(1, Math.min(o.h, F.fh - (H ? 2 : 0))), off = c(o.off, F.fw - w), elev = c(o.elev, F.fh - h);
    x.nd = Math.max(1, Math.min(o.d, deep)); x.host = H || undefined; x.hw = H ? H.o.wall : o.wall; x.fc = { ...F, off, elev, dist: 0 }; x.v = { ...o, wall: F.k, w, h, d: x.nd, off: F.u + off, dist: F.t, elev: F.y + elev }; x.b = aabb(x.v, D, true);
    x.t = H ? F.k === x.hw ? { ['w' + F.k]: { x: x.b.u, y: x.b.y0, w, h } } : {} : touch(x.b, D); if (H) ((H.cuts ||= {})[f] ||= []).push({ x: off, y: elev, w, h }); return;
  }
  const { o } = x, F = frame(H || o.at?.id === 'room' ? o.at : null, H, o, D), led = o.type === 'led', N = H && (H.o.type === 'niche'), c = (v, m) => Math.max(0, Math.min(v || 0, Math.max(0, m))); let { w, h, d } = o;
  if (led) { const a = Math.max(.5, o.sw || 1.6), e = Math.max(.3, o.sd || 1), L = m => Math.max(1, Math.min(o.len || m, m)), up = o.dir === 'v'; [w, h, d] = F.hor ? up ? [a, e, L(F.fd)] : [L(F.fw), e, a] : up ? [a, L(F.fh), e] : [L(F.fw), a, e]; }
  else if (N) { w = Math.min(w, F.fw); d = Math.min(d, F.hor ? F.fd : o.at.f === 'back' ? H.nd : H.o.w); h = Math.min(h, H.o.h); }
  const off = H && w > F.fw + .01 ? o.at.f === 'right' ? F.fw - w : o.at.f === 'left' ? 0 : (F.fw - w) / 2 : c(o.off, F.fw - w), y = F.hor ? 0 : c(o.elev, F.fh - h), z = F.hor ? c(o.dist, F.fd - d) : 0;
  x.host = H || undefined; x.hw = H ? H.hw ?? H.o.wall : o.wall; x.fc = { ...F, off, elev: y, dist: z };
  x.v = { ...o, wall: F.k, w, h, d, off: F.u + off, dist: F.t + z, elev: F.hor > 0 ? F.y : F.hor < 0 ? F.y - h : F.y + y };
  x.b = aabb(x.v, D, true); x.t = H ? F.k === x.hw ? { ['w' + F.k]: { x: x.b.u, y: x.b.y0, w, h } } : {} : touch(x.b, D);
}
const NF = { front: 1, left: 1, right: 1, rear: 1 };
/* Проём: свободное место между коробами и стенами, открытое спереди. Тела всех предметов храним коробками в координатах комнаты */
function solids(objs, D) {
  return objs.filter(x => !ATT[x.o.type] && !['niche', 'mirror', 'glass'].includes(x.o.type)).flatMap(x => {
    const { o, b } = x, one = (u0, u1, t0, t1, y0, y1) => { const p = toRoom(o.wall, b.u + u0, b.t + t0, D), q = toRoom(o.wall, b.u + u1, b.t + t1, D); return { o, x0: Math.min(p[0], q[0]), x1: Math.max(p[0], q[0]), z0: Math.min(p[1], q[1]), z1: Math.max(p[1], q[1]), y0: b.y0 + y0, y1: b.y0 + y1 }; };
    if (!GEN[o.type]) return [one(0, o.w, 0, o.d, 0, o.h)]; const { P, prof } = polyOf(o);
    return rectsOf(P).map(r => !prof ? one(r.x, r.x + r.w, r.y, r.y + r.h, 0, o.h) : profSide(o) ? one(0, o.w, r.x, r.x + r.w, r.y, r.y + r.h) : one(r.x, r.x + r.w, 0, o.d, r.y, r.y + r.h));
  });
}
const wallUV = (i, x, z, D) => i === 0 ? [x, z] : i === 1 ? [z, D.L - x] : i === 2 ? [D.L - x, D.W - z] : [D.W - z, x];
// Проём, в котором лежит точка (u, y, t) перед стеной k: от стенки до стенки, глубина по соседнему коробу
function nookAt(S, k, u, y, t, D) {
  const Q = S.map(s => { const a = wallUV(k, s.x0, s.z0, D), b = wallUV(k, s.x1, s.z1, D); return { o: s.o, u0: Math.min(a[0], b[0]), u1: Math.max(a[0], b[0]), t0: Math.min(a[1], b[1]), t1: Math.max(a[1], b[1]), y0: s.y0, y1: s.y1 }; });
  if (Q.some(s => u > s.u0 && u < s.u1 && y > s.y0 && y < s.y1 && t > s.t0 + .2 && t < s.t1 - .2)) return null;
  const at = (s, v) => v > s.u0 + .05 && v < s.u1 - .05, back = Math.max(0, ...Q.filter(s => at(s, u) && y > s.y0 && y < s.y1 && s.t1 <= t + .3).map(s => s.t1)), row = Q.filter(s => y > s.y0 - .05 && y < s.y1 + .05 && s.t0 < back + 2 && s.t1 > back + 4);
  let L = 0, R = wallLen(D, k), l = null, r = null, d = 0; for (const s of row) { if (s.u1 <= u + .1 && s.u1 > L - .1) { L = s.u1; l = s; } if (s.u0 >= u - .1 && s.u0 < R + .1) { R = s.u0; r = s; } }
  if (R - L < 8 || R - L > 160) return null; let ends = [l, r].filter(Boolean); if (!ends.length) { const u0 = Q.filter(s => at(s, (L + R) / 2) && s.y1 <= y + .1 && s.y1 > 50 && s.t0 < back + 2 && s.t1 > back + 4); if (!u0.length) return null; ends = null; d = Math.min(60, Math.max(...u0.map(s => s.t1)) - back); } // узкий туалет: инсталляция от стены до стены
  if (ends) d = Math.min(60, ...ends.map(s => Math.max(...row.filter(q => Math.abs(q.u0 - s.u0) < .1 || Math.abs(q.u1 - s.u1) < .1).map(q => q.t1)) - back));
  if (d < 5 || t > back + d + 4) return null;
  const m = (L + R) / 2, lo = Math.max(0, ...Q.filter(s => at(s, m) && s.y1 <= y + .1 && s.t1 > back + 2 && s.t0 < back + d - 2).map(s => s.y1)), hi = Math.min(D.H, ...Q.filter(s => at(s, m) && s.y0 >= y - .1 && s.t1 > back + 2 && s.t0 < back + d - 2).map(s => s.y0));
  return { k, back, L, R, w: r1(R - L), d: r1(d), lo, hi };
}
// Полочка «во всю ширину проёма»: размер берём по месту
function fit(x, objs, D) {
  const v = x.v || x.o, n = nookAt(solids(objs, D), v.wall, x.b.u + v.w / 2, x.b.y0 + v.h / 2, x.b.t + 2, D); if (!n) return; x.nook = n; if (!x.v) x.hw = v.wall;
  x.v = { ...v, off: n.L, w: n.w, d: n.d, dist: n.back, elev: x.b.y0 }; x.b = aabb(x.v, D, true); x.t = touch(x.b, D); x.fc ||= { k: v.wall, hor: 0, fw: wallLen(D, v.wall), fh: D.H, off: n.L, elev: x.b.y0, dist: n.back };
}
// Проёмы рядом с предметом: над ним, слева и справа
function nooks(o, objs, D) {
  const x = objs.find(q => q.o === o); if (!x) return []; const S = solids(objs, D), b = x.b, out = [], add = (name, u, y, t) => { const n = u > 0 && u < wallLen(D, o.wall) && y < D.H - 8 && nookAt(S, o.wall, u, y, t, D); if (n && n.hi - n.lo > 12 && !out.some(q => Math.abs(q.L - n.L) < 1 && Math.abs(q.lo - n.lo) < 1)) out.push({ ...n, name }); };
  for (const s of S.filter(s => s.o === o)) { const p = wallUV(o.wall, s.x0, s.z0, D), q = wallUV(o.wall, s.x1, s.z1, D); for (const m of [.5, .1, .9]) add('над ним', p[0] + (q[0] - p[0]) * m, s.y1 + 4, Math.min(p[1], q[1]) + 3); } const mid = (b.y0 + b.y1) / 2; add('слева', b.u - 4, mid, b.t + 3); add('справа', b.u + o.w + 4, mid, b.t + 3); return out;
}
function sink(x, objs, D) {
    const { o } = x, b = x.b = { ...aabb({ ...o, dist: 0 }, D) }, r = { x: b.u, y: b.y0, w: o.w, h: o.h }, front = q => q.b.t + q.o.d; x.t = { ['w' + o.wall]: r };
    const over = objs.filter(q => q.o.type !== 'niche' && q.o.wall === o.wall && HOST(q.o) && q.b.u < r.x + r.w - .1 && q.b.u + q.o.w > r.x + .1 && q.b.y0 < r.y + r.h - .1 && q.b.y1 > r.y + .1).sort((a, c) => front(c) - front(a))[0];
    const inn = over && r.x > over.b.u - .1 && r.x + r.w < over.b.u + over.o.w + .1 && r.y > over.b.y0 - .1 && r.y + r.h < over.b.y1 + .1;
    x.nd = Math.max(1, o.d); if (inn) { x.host = over; x.nd = Math.max(1, Math.min(o.d, over.o.d)); b.t = front(over); ((over.cuts ||= {}).front ||= []).push({ x: r.x - over.b.u, y: r.y - over.b.y0, w: r.w, h: r.h }); } else if (over) x.clash = over.o.name;
}
// Где стоят все предметы: сначала обычные, потом ниши, потом то, что к ним прикреплено
function locate(list, D) {
  const objs = list.map(o => { const b = aabb(o, D); return { o, b, t: touch(b, D) }; });
  for (const x of objs) if (x.o.type === 'niche') { const H = NF[x.o.at?.f] && objs.find(q => q.o.id === x.o.at.id && HOST(q.o)); H ? attach(x, H, D) : sink(x, objs, D); }
  const ok = new Set(), go = (x, way) => { if (ok.has(x)) return; const { o } = x; let H = null; if (o.at && o.at.id !== 'room') { H = objs.find(q => q.o.id === o.at.id && q !== x && HOSTS[q.o.type] && !way.includes(q)); if (H && ATT[H.o.type]) go(H, [...way, x]); } if (H || o.type === 'led') attach(x, H, D); if (o.type === 'shelf' && o.fit) fit(x, objs, D); ok.add(x); };
  for (const x of objs) if (ATT[x.o.type]) go(x, [x]);
  return objs;
}
// След предмета на поверхности, к которой он прижат вплотную
function touch(b, D) {
  const T = .5, out = {}, h = b.y1 - b.y0;
  if (b.y0 < T) out.floor = { x: b.x0, y: b.z0, w: b.x1 - b.x0, h: b.z1 - b.z0 };
  if (b.z0 < T) out.w0 = { x: b.x0, y: b.y0, w: b.x1 - b.x0, h };
  if (b.x1 > D.L - T) out.w1 = { x: b.z0, y: b.y0, w: b.z1 - b.z0, h };
  if (b.z1 > D.W - T) out.w2 = { x: D.L - b.x1, y: b.y0, w: b.x1 - b.x0, h };
  if (b.x0 < T) out.w3 = { x: D.W - b.z1, y: b.y0, w: b.z1 - b.z0, h };
  return out;
}
function cutOut(list, h) {
  const out = [];
  for (const a of list) {
    const x0 = Math.max(a.x, h.x), x1 = Math.min(a.x + a.w, h.x + h.w), y0 = Math.max(a.y, h.y), y1 = Math.min(a.y + a.h, h.y + h.h);
    if (x1 - x0 < 1e-6 || y1 - y0 < 1e-6) { out.push(a); continue; }
    const put = f => f.w > .6 && f.h > .6 && out.push(f); // щели до 6 мм у предмета закрывает затирка
    if (y0 > a.y) put({ x: a.x, y: a.y, w: a.w, h: y0 - a.y });
    if (y1 < a.y + a.h) put({ x: a.x, y: y1, w: a.w, h: a.y + a.h - y1 });
    if (x0 > a.x) put({ x: a.x, y: y0, w: x0 - a.x, h: y1 - y0 });
    if (x1 < a.x + a.w) put({ x: x1, y: y0, w: a.x + a.w - x1, h: y1 - y0 });
  }
  return out;
}

// Раскладывает плитку по прямоугольнику rect с вырезами holes
function lay(rect, holes, tile, l, thr, mask) {
  const tw = l.rot ? tile.h : tile.w, th = l.rot ? tile.w : tile.h, j = tile.j / 10, px = tw + j, py = th + j;
  const res = { rect, tile, lay: l, tw, th, j, pieces: [], full: 0, area: 0, narrow: 0, edges: { l: Infinity, r: Infinity, b: Infinity, t: Infinity } };
  if (!(tw >= 1 && th >= 1) || rect.w <= 0 || rect.h <= 0) return res;
  if (rect.w / px * rect.h / py > 9000) { res.tooMany = true; return res; }
  const lx = Math.min(thr, tw / 2), ly = Math.min(thr, th / 2), shift = l.pat === 'half' ? 2 : l.pat === 'third' ? 3 : 1, E = res.edges;
  const hs = holes.filter(h => h.x < rect.x + rect.w && h.x + h.w > rect.x && h.y < rect.y + rect.h && h.y + h.h > rect.y);
  for (let r = -Math.ceil(l.oy / py) - 1, y; (y = l.oy + r * py) < rect.h - EPS; r++) {
    const c0 = Math.max(0, y), c1 = Math.min(rect.h, y + th); if (c1 - c0 < EPS) continue;
    const sx = l.ox + mod(r, shift) / shift * px;
    for (let x = mod(sx, px) - px; x < rect.w - EPS; x += px) {
      const a0 = Math.max(0, x), a1 = Math.min(rect.w, x + tw); if (a1 - a0 < EPS) continue;
      let fr = [{ x: rect.x + a0, y: rect.y + c0, w: a1 - a0, h: c1 - c0 }];
      for (const h of hs) fr = cutOut(fr, h);
      if (!fr.length) continue;
      let cl = null; if (mask) { cl = clipTo(mask, rect.x + a0, rect.y + c0, rect.x + a1, rect.y + c1); if (cl.length < 3 || Math.abs(area2(cl)) < .6) continue; const q = box2(cl); fr = [q]; }
      if (a0 <= j + EPS) E.l = Math.min(E.l, a1 - a0); if (a1 >= rect.w - j - EPS) E.r = Math.min(E.r, a1 - a0);
      if (c0 <= j + EPS) E.b = Math.min(E.b, c1 - c0); if (c1 >= rect.h - j - EPS) E.t = Math.min(E.t, c1 - c0);
      const bx = Math.min(...fr.map(f => f.x)), by = Math.min(...fr.map(f => f.y)), bw = Math.max(...fr.map(f => f.x + f.w)) - bx, bh = Math.max(...fr.map(f => f.y + f.h)) - by;
      const ar = cl ? Math.abs(area2(cl)) : fr.reduce((s, f) => s + f.w * f.h, 0), full = ar > tw * th - .5 && bw > tw - .05 && bh > th - .05;
      const nar = bw < lx - .01 || bh < ly - .01;
      res.area += ar; if (full) res.full++; if (nar) res.narrow++;
      res.pieces.push({ cx: rect.x + x, cy: rect.y + y, fr, bx, by, bw, bh, full, nar });
    }
  }
  return res;
}

// Подбирает сдвиг сетки: сначала без узких полосок, потом меньше подрезок
function best(rect, holes, tile, l, thr, quick) {
  const tw = l.rot ? tile.h : tile.w, th = l.rot ? tile.w : tile.h, j = tile.j / 10, cur = { ...l, ox: 0, oy: 0 };
  if (tw * th * 9000 < rect.w * rect.h) return cur;
  const cost = c => { const r = lay(rect, holes, tile, c, thr); let mn = 30; for (const p of r.pieces) mn = Math.min(mn, p.bw, p.bh); return r.narrow * 1000 + (r.pieces.length - r.full) * 3 - mn; };
  const cand = (size, t) => { const p = t + j, s = [0, (size - t) / 2, (size + j) / 2, size - t]; if (!quick) for (let i = 1, st = Math.max(1, p / 40); i * st < p; i++) s.push(i * st); return s.map(v => r1(mod(v, p))); };
  for (let pass = 0; pass < 2; pass++) for (const [k, size, t] of [['ox', rect.w, tw], ['oy', rect.h, th]]) {
    let bc = cost(cur), bv = cur[k];
    for (const v of cand(size, t)) { const c = cost({ ...cur, [k]: v }); if (c < bc - 1e-6) { bc = c; bv = v; } }
    cur[k] = bv;
  }
  return cur;
}
const score = r => { let mn = 30; for (const p of r.pieces) mn = Math.min(mn, p.bw, p.bh); return r.narrow * 1000 + (r.pieces.length - r.full) * 3 - mn; };
// Пол подбирается вместе со стенами: швы общие, поэтому смотрим на подрезки сразу везде
function fitFloor(room, p) {
  const P = room.plan, l = P.lays.floor, T = id => p.tiles.find(t => t.id === id), t = T(l.tile); if (!t) return;
  const b = build(room, p), S = Object.fromEntries(b.surfs.map(s => [s.id, s])), D = b.D, z = sizeOf(t, l), boxes = b.objs.filter(x => x.o.type === 'box' && T(x.o.lay.tile)), cur = { ...l, ox: 0, oy: 0 };
  if (z.tw * z.th * 9000 < D.L * D.W) return;
  const cost = (c, k) => {
    let v = score(lay(S.floor.rect, S.floor.holes, t, c, p.minCut)); if (!P.sync) return v;
    const E = lays(room, p, D, c); for (const i of k === 'ox' ? [0, 2] : [1, 3]) { const id = 'w' + i, w = E.l[id], q = T(w.tile); if (!q) continue; v += score(lay(S[id].rect, S[id].holes, q, w, p.minCut));
      for (const x of boxes) if (x.o.wall === i) { const m = x.b.u + x.o.w / 2; if (!seams(q, w, 'x', wallLen(D, i), .5).some(u => Math.abs(u - m) < .3)) v += 400; } }
    return v;
  };
  for (let pass = 0; pass < 2; pass++) for (const [k, size, tt] of [['ox', D.L, z.tw], ['oy', D.W, z.th]]) {
    const P1 = tt + z.j, c = [0, (size - tt) / 2, (size + z.j) / 2, size - tt]; for (let i = 1, st = Math.max(1, P1 / 40); i * st < P1; i++) c.push(i * st);
    for (const x of boxes) { const m = x.b.u + x.o.w / 2, i = x.o.wall; if ((i % 2 === 0) === (k === 'ox')) c.push((i === 0 || i === 1 ? m : size - m) + z.j / 2); }
    let bc = Infinity, bv = 0; for (const v0 of c) { const v = Math.round(mod(v0, P1) * 100) / 100, q = cost({ ...cur, [k]: v }, k); if (q < bc - 1e-6) { bc = q; bv = v; } } cur[k] = bv;
  }
  l.ox = cur.ox; l.oy = cur.oy;
}
// Общая высота рядов для всех стен с той же плиткой
function fitRows(room, p, id) {
  const P = room.plan, l = P.lays[id], t = p.tiles.find(x => x.id === l.tile); if (!t) return;
  const ids = SURF.filter(k => P.lays[k].tile === l.tile && P.lays[k].rot === l.rot), z = sizeOf(t, l), H = dims(room).H, c = [0, H - z.th, (H - z.th) / 2, (H + z.j) / 2]; for (let v = 1, st = Math.max(1, z.py / 40); v * st < z.py; v++) c.push(v * st);
  let bc = Infinity, bv = l.oy; for (const v0 of c) { const v = Math.round(mod(v0, z.py) * 100) / 100; ids.forEach(k => P.lays[k].oy = v); const q = build(room, p).surfs.filter(s => ids.includes(s.id)).reduce((a, s) => a + score(s.regions[0]), 0); if (q < bc - 1e-6) { bc = q; bv = v; } }
  ids.forEach(k => P.lays[k].oy = bv);
}
function fitSurf(room, p, id) {
  const P = room.plan; if (id === 'floor') return fitFloor(room, p); if (id[0] === 'w' && P.sync) return fitRows(room, p, id);
  const s = build(room, p).surfs.find(x => x.id === id); if (!s) return; const l = id[0] === 'w' ? P.lays[id] : P[id[0] === 'z' ? 'zones' : 'objects'].find(o => o.id === id.slice(2)).lay, t = p.tiles.find(x => x.id === l.tile); if (!t) return;
  const n = best(s.rect, s.holes, t, l, p.minCut); if (!s.fixX) l.ox = n.ox; if (!s.fixY) l.oy = n.oy;
}
function fitAll(room, p) {
  const P = room.plan, done = []; fitFloor(room, p);
  for (const k of SURF) { const l = P.lays[k], key = P.sync ? l.tile + l.rot : k; if (!done.includes(key)) { done.push(key); fitSurf(room, p, k); } }
  for (const o of P.objects) if (o.lay.tile) fitSurf(room, p, 'o:' + o.id); for (const z of P.zones) fitSurf(room, p, 'z:' + z.id);
}
function align(rect, tile, l, how) {
  const tw = l.rot ? tile.h : tile.w, th = l.rot ? tile.w : tile.h, j = tile.j / 10;
  const f = (s, t) => how === 'tile' ? r1(mod((s - t) / 2, t + j)) : how === 'joint' ? r1(mod((s + j) / 2, t + j)) : 0;
  return { ox: f(rect.w, tw), oy: f(rect.h, th) };
}

/* Стыковка швов. Линия шва = середина промежутка между плитками. */
const sizeOf = (t, l) => { const tw = l.rot ? t.h : t.w, th = l.rot ? t.w : t.h, j = t.j / 10; return { tw, th, j, px: tw + j, py: th + j }; };
const shiftAt = (l, z, v) => { const n = l.pat === 'half' ? 2 : l.pat === 'third' ? 3 : 1; return mod(Math.floor((v - l.oy) / z.py), n) / n * z.px; };
// Швы раскладки l вдоль оси ('x' на высоте at или 'y'), в пределах size
function seams(t, l, axis, size, at) {
  const z = sizeOf(t, l), p = axis === 'x' ? z.px : z.py, a = axis === 'x' ? l.ox + shiftAt(l, z, at) : l.oy, out = [];
  if (!(p > 1)) return out; for (let v = mod(a - z.j / 2, p); v < size - .5; v += p) if (v > .5) out.push(v); return out;
}
// Где швы пола подходят к стене i (в координатах этой стены)
function floorSeams(t, l, D, i) {
  if (i === 0) return seams(t, l, 'x', D.L, .5);
  if (i === 2) return seams(t, l, 'x', D.L, D.W - .5).map(v => D.L - v);
  const s = seams(t, l, 'y', D.W); return i === 1 ? s : s.map(v => D.W - v);
}
// Сдвиг стены, при котором больше всего швов продолжают швы пола
function follow(target, t, l, len) {
  const z = sizeOf(t, l), sh = shiftAt(l, z, .5); let b = { ox: l.ox, ok: 0, all: 0, dev: 0 };
  if (!target.length || !(z.px > 1)) return b; b.ok = -1;
  for (const v of target) {
    const ox = mod(v + z.j / 2 - sh, z.px), own = seams(t, { ...l, ox }, 'x', len, .5), few = target.length <= own.length ? target : own, many = few === own ? target : own;
    let ok = 0, dev = 0; for (const a of few) { const d = many.length ? Math.min(...many.map(q => Math.abs(q - a))) : 99; if (d <= .25) { ok++; dev += d; } }
    if (ok > b.ok || ok === b.ok && dev < b.dev - 1e-6) b = { ox, ok, all: few.length, dev };
  }
  if (b.ok < 0) b.ok = 0; return b;
}
// Фактические раскладки пола и стен с учётом стыковки швов
function lays(room, p, D, over) {
  const P = room.plan, T = id => p.tiles.find(t => t.id === id), out = { floor: over || P.lays.floor }, ft = T(out.floor.tile), m = {};
  SURF.forEach((id, i) => {
    let l = P.lays[id]; const t = T(l.tile);
    if (P.sync && t) {
      const first = SURF.map(k => P.lays[k]).find(k => k.tile === l.tile && k.rot === l.rot); l = { ...l, oy: first.oy };
      if (ft) { const f = follow(floorSeams(ft, out.floor, D, i), t, l, wallLen(D, i)); if (f.all) { l.ox = f.ox; m[id] = f; } }
    }
    out[id] = l;
  });
  return { l: out, m };
}

/* Душевой поддон: слив и уклон */
function drainOf(o) {
  const q = o.drain || {}, w = Math.min(q.w || 10, o.w), h = Math.min(q.h || 10, o.d);
  const c = (v, a, b) => Math.max(0, Math.min(v ?? (a - b) / 2, a - b)); return { x: c(q.x, o.w, w), y: c(q.y, o.d, h), w, h };
}
function fallOf(o) {
  const q = drainOf(o), gaps = { back: q.y, front: o.d - q.y - q.h, left: q.x, right: o.w - q.x - q.w }, env = o.fall !== 'one';
  const keys = o.drain?.kind === 'line' ? (q.w >= q.h ? ['back', 'front'] : ['left', 'right']) : Object.keys(gaps);
  const near = keys.reduce((a, b) => gaps[b] < gaps[a] ? b : a), opp = { back: 'front', front: 'back', left: 'right', right: 'left' }[near];
  const run = env ? Math.max(...Object.values(gaps)) : gaps[opp], drop = run * (o.slope ?? 2) / 100;
  // доля спуска от 0 (край) до 1 (слив)
  const f = (v, g) => g > .01 ? Math.max(0, v) / g : 1;
  const side = { back: (x, y) => f(y, gaps.back), front: (x, y) => f(o.d - y, gaps.front), left: x => f(x, gaps.left), right: x => f(o.w - x, gaps.right) };
  const at = env ? (x, y) => Math.min(1, ...Object.values(side).map(g => g(x, y))) : (x, y) => Math.min(1, side[opp](x, y));
  return { q, env, near, opp, gaps, drop, at, far: !env && gaps[near] > 10, lines: env ? [[0, 0, q.x, q.y], [o.w, 0, q.x + q.w, q.y], [0, o.d, q.x, q.y + q.h], [o.w, o.d, q.x + q.w, q.y + q.h]].filter(a => Math.hypot(a[2] - a[0], a[3] - a[1]) > 1) : [] };
}
const crosses = (a, x0, y0, x1, y1) => { let t0 = 0, t1 = 1; const dx = a[2] - a[0], dy = a[3] - a[1]; for (const [p, q] of [[-dx, a[0] - x0], [dx, x1 - a[0]], [-dy, a[1] - y0], [dy, y1 - a[1]]]) { if (Math.abs(p) < 1e-9) { if (q < 0) return false; } else { const v = q / p; if (p < 0) t0 = Math.max(t0, v); else t1 = Math.min(t1, v); } } return t1 - t0 > .004; };

// Собирает все поверхности помещения
function build(room, p) {
  const D = dims(room), P = room.plan, tiles = Object.fromEntries(p.tiles.map(t => [t.id, t])), thr = p.minCut;
  const ok = D.L >= 30 && D.W >= 30 && D.H >= 30; if (!ok) return { ok, D, surfs: [], objs: [] };
  const objs = locate(P.objects, D);
  const ops = [];
  room.openings.forEach((o, i) => { const w = r1((o.w || 0) * 100), h = r1((o.h || 0) * 100), len = wallLen(D, o.wall); if (!w || !h) return; for (let k = 0; k < Math.min(20, o.n || 0); k++) { const x = Math.max(0, Math.min((o.x ?? (len - w) / 2) + k * (w + 10), len - w)); ops.push({ i, k, id: 'p:' + i, wall: o.wall, x, y: Math.min(o.y || 0, Math.max(0, D.H - h)), w, h, win: (o.y || 0) > 0 }); } });
  const surfs = [], LS = lays(room, p, D);
  for (const id of ['floor', ...SURF]) {
    const wall = id !== 'floor', i = wall ? +id[1] : -1, w = wall ? wallLen(D, i) : D.L, h = wall ? D.H : D.W;
    const op = ops.filter(o => o.wall === i), foot = objs.filter(x => x.o.cut && !x.v && x.t[id]).flatMap(x => GEN[x.o.type] ? genFoot(x, id, D) : [x.t[id]]);
    const zones = P.zones.filter(z => z.surf === id).map(z => { const x = Math.max(0, Math.min(z.x, w)), y = Math.max(0, Math.min(z.y, h)); return { z, r: { x, y, w: Math.max(0, Math.min(z.w, w - x)), h: Math.max(0, Math.min(z.h, h - y)) } }; });
    const cuts = objs.filter(x => x.o.type === 'niche' && !x.host && x.t[id]).map(x => x.t[id]), holes = [...op, ...foot, ...cuts], l = LS.l[id], rect = { x: 0, y: 0, w, h: wall && l.top ? Math.min(h, l.top) : h };
    const s = { id, name: wall ? 'Стена ' + (i + 1) : 'Пол', wall, w, h, ops: op, foot: [...foot, ...cuts], cuts, objs: objs.filter(x => x.t[id]), regions: [], rect, holes: [...holes, ...zones.map(z => z.r)], match: LS.m[id], fixX: !!LS.m[id], sharedY: wall && P.sync, plan: wall ? null : ops };
    if (tiles[l.tile]) s.regions.push(lay(rect, s.holes, tiles[l.tile], l, thr));
    zones.forEach((z, n) => { if (!tiles[z.z.lay.tile]) return; const hz = [...holes, ...zones.slice(n + 1).map(q => q.r)], reg = lay(z.r, hz, tiles[z.z.lay.tile], z.z.lay, thr); reg.zone = z.z.id; s.regions.push(reg); surfs.push({ id: 'z:' + z.z.id, view: true, name: z.z.name, wall, w: z.r.w, h: z.r.h, dx: z.r.x, dy: z.r.y, ops: [], foot: [], objs: [], regions: [reg], rect: z.r, holes: hz }); });
    surfs.push(s);
  }
  for (const x of objs) {
    const { o, b } = x, t = tiles[o.lay.tile]; x.faces = {}; if (o.type === 'niche' || o.type === 'led') continue; if (GEN[o.type]) { genSurfs(x, t, LS.l, tiles, P.sync, D, thr).forEach(s => surfs.push(s)); continue; } if (!t) continue;
    const len = wallLen(D, o.wall), skip = { bottom: b.y0 < .5, left: b.u < .5, right: b.u + o.w > len - .5, top: b.y1 > D.H - .5 };
    const list = (FACES[o.type] || ['front', 'left', 'right', 'top']).filter(f => !skip[f]), main = o.type === 'tray' ? 'top' : 'front';
    const L = objLay(o, b, t, LS.l['w' + o.wall], P.sync), mr = { x: 0, y: 0, w: o.w, h: main === 'top' ? o.d : o.h }, fall = o.type === 'tray' ? fallOf(o) : null;
    const mh = fall ? [fall.q] : x.cuts?.front || [], M = lay(mr, mh, t, L.l, thr); if (fall) for (const q of M.pieces) if (fall.lines.some(a => crosses(a, q.bx + .3, q.by + .3, q.bx + q.bw - .3, q.by + q.bh - .3))) { q.diag = true; if (q.full) { q.full = false; M.full--; } }
    for (const f of list) {
      const flat = f === 'top' || f === 'bottom', w = f === 'front' || flat ? o.w : o.d, h = flat ? o.d : o.h, rect = { x: 0, y: 0, w, h }, z = sizeOf(t, L.l);
      // Швы главной грани переходят на соседние
      let l = L.l; if (f !== main) { if (main === 'top') l = f === 'front' ? { ...L.l, oy: 0 } : { ...L.l, pat: 'grid', rot: !L.l.rot, oy: 0, ox: f === 'left' ? L.l.oy : w - L.l.oy - z.th }; else if (flat) l = { ...L.l, pat: 'grid', oy: best(rect, [], t, { ...L.l, pat: 'grid' }, thr, true).oy }; else l = { ...L.l, ox: best(rect, [], t, L.l, thr, true).ox }; }
      const ch = f === main ? mh : x.cuts?.[f] || [], reg = f === main ? M : lay(rect, ch, t, l, thr);
      const s = { id: f === main ? 'o:' + o.id : 'f:' + o.id + ':' + f, face: f, side: f !== main, name: o.name + (f === main ? '' : ', ' + FNAME[f]), wall: !flat, w, h, ops: [], foot: fall ? [] : ch, cuts: fall || !ch.length ? null : ch, objs: [], regions: [reg], rect, holes: ch, fixX: L.fixX, fixY: L.fixY, center: L.center, fall: f === main ? fall : null };
      surfs.push(s); x.faces[f] = s;
    }
  }
  for (const x of objs) if (x.o.type === 'niche') nicheSurfs(x, tiles, LS.l, P.sync, thr).forEach(s => surfs.push(s));
  const order = s => s.id === 'floor' ? 0 : s.id[0] === 'w' ? 1 : s.id[0] === 'o' ? 2 : 3;
  return { ok, D, surfs: surfs.sort((a, b) => order(a) - order(b)), objs, ops };
}

// Внутренние грани ниши и полочки. Начало координат: левый нижний угол ниши на лицевой плоскости, глубина уходит в минус
function nicheSurfs(x, tiles, L, sync, thr) {
  const o = x.v || x.o, d = x.nd, W = o.w, H = o.h, t = tiles[o.lay.tile], st = tiles[o.sl?.tile] || t, out = [];
  const hf = x.v ? o.at.f : 'front', hs = x.host && (x.host.faces[hf] || x.host.gen?.find(s => s.cutF === hf)), wl = x.host ? hs?.regions[0]?.lay : L['w' + o.wall], at = x.v ? { x: x.fc.off, y: x.fc.elev } : x.host ? { x: x.b.u - x.host.b.u, y: x.b.y0 - x.host.b.y0 } : { x: x.b.u, y: x.b.y0 };
  const add = (key, name, quad, w, h, up, tile, lay0, main) => {
    if (w < .3 || h < .3) return; const rect = { x: 0, y: 0, w, h }, q = Math.min(thr, w, h); let l = { ...lay0 }, same = false, reg = null;
    if (tile) {
      if (main && sync && wl && wl.tile === l.tile && wl.rot === l.rot) { l = { ...wl, top: null, oy: wl.oy - at.y, ox: wl.ox - at.x }; same = true; }
      else if (!main) { const v = [false, true].map(rot => { const k = best(rect, [], tile, { ...l, rot, pat: 'grid' }, q, true); return { k, n: lay(rect, [], tile, k, q).pieces.length }; }); l = v[1].n < v[0].n ? v[1].k : v[0].k; }
      reg = lay(rect, [], tile, l, q);
    }
    out.push({ id: main ? 'o:' + o.id : 'f:' + o.id + ':' + key, niche: true, quad, bg: tile ? tile.color : o.color, side: !main, name: main ? o.name : o.name + ', ' + name, wall: up, w, h, ops: [], foot: [], objs: [], regions: reg ? [reg] : [], rect, holes: [], fixX: same || !main, fixY: same || !main, shelves: main ? S : null });
  };
  const Q = (TL, TR, BR) => ({ TL, TR, BR }), S = shelvesOf(o, d);
  add('b', '', Q([0, H, -d], [W, H, -d], [W, 0, -d]), W, H, true, t, o.lay, true);
  add('l', 'левый бок', Q([0, H, 0], [0, H, -d], [0, 0, -d]), d, H, true, t, o.lay); add('r', 'правый бок', Q([W, H, -d], [W, H, 0], [W, 0, 0]), d, H, true, t, o.lay);
  add('n', 'низ', Q([0, 0, -d], [W, 0, -d], [W, 0, 0]), W, d, false, t, o.lay); add('t', 'верх', Q([0, H, 0], [W, H, 0], [W, H, -d]), W, d, false, t, o.lay);
  S.forEach((q, i) => {
    const a = q.x, b = q.x + q.w, y1 = q.y + q.t, zb = -d, z = q.d - d, n = 'полочка ' + (i + 1), many = q.t > 1.5, e = (k, nm, quad, w, h, up, on) => { const c = out.length; add('s' + i + k, n + nm, quad, w, h, up, on ? st : null, o.sl?.tile ? o.sl : o.lay); if (!on && out[c]) { out[c].bg = st ? st.color : o.color; out[c].bare = true; } };
    e('t', '', Q([a, y1, zb], [b, y1, zb], [b, y1, z]), q.w, q.d, false, true); e('b', ', низ', Q([a, q.y, z], [b, q.y, z], [b, q.y, zb]), q.w, q.d, false, many);
    e('f', ', торец', Q([a, y1, z], [b, y1, z], [b, q.y, z]), q.w, q.t, true, many);
    if (a > .3) e('l', ', левый торец', Q([a, y1, zb], [a, y1, z], [a, q.y, z]), q.d, q.t, true, many); if (b < W - .3) e('r', ', правый торец', Q([b, y1, z], [b, y1, zb], [b, q.y, zb]), q.d, q.t, true, many);
  });
  return x.gen = out;
}

const faceOf = (f, o) => { const q = (k, v) => Math.abs(f.TL[k] - v) < .01 && Math.abs(f.BR[k] - v) < .01; return q(2, o.d) ? 'front' : q(2, 0) ? 'rear' : q(0, 0) ? 'left' : q(0, o.w) ? 'right' : ''; };
function genFoot(x, id, D) {
  const { o, b } = x, { P, prof, W } = polyOf(o);
  if (id === 'floor') { const R = prof ? rectsOf(P).filter(q => q.y < .01).map(q => profSide(o) ? { x: 0, y: q.x, w: o.w, h: q.w } : { x: q.x, y: 0, w: q.w, h: o.d }) : rectsOf(P); return R.map(q => box2([toRoom(o.wall, b.u + q.x, b.t + q.y, D), toRoom(o.wall, b.u + q.x + q.w, b.t + q.y + q.h, D)])); }
  if (prof && !profSide(o) && id === 'w' + o.wall) return rectsOf(P).map(q => ({ x: b.u + q.x, y: b.y0 + q.y, w: q.w, h: q.h }));
  return [x.t[id]];
}
function genSurfs(x, t, L, tiles, sync, D, thr) {
  const { b, fc } = x, o = x.v || x.o, ft = tiles[L.floor.tile], len = wallLen(D, o.wall), dep = o.wall % 2 ? D.L : D.W, pl = polyOf(o);
  x.poly = (pl.prof ? [[0, 0], [o.w, 0], [o.w, o.d], [0, o.d]] : pl.P).map(([u, v]) => toRoom(o.wall, b.u + u, b.t + v, D));
  const hid = f => x.nook ? on(f, 2, 0, -1) || on(f, 0, 0, -1) || on(f, 0, o.w, 1) : fc.hor > 0 ? on(f, 1, 0, -1) : fc.hor < 0 ? on(f, 1, o.h, 1) : on(f, 2, 0, -1) || x.host?.o.type === 'niche' && (o.at.f !== 'left' && fc.off < .3 && on(f, 0, 0, -1) || o.at.f !== 'right' && fc.off + o.w > fc.fw - .3 && on(f, 0, o.w, 1));
  // грани, прижатые к стенам, полу и потолку, не видны и не облицовываются
  const on = (F, k, v, s) => [F.TL, F.TR, F.BR].every(p => s > 0 ? p[k] > v - .5 : p[k] < v + .5);
  const F = genFaces(o).filter(f => !(on(f, 0, -b.u, -1) || on(f, 0, len - b.u, 1) || on(f, 2, -b.t, -1) || on(f, 2, dep - b.t, 1) || on(f, 1, -b.y0, -1) || on(f, 1, D.H - b.y0, 1) || fc && hid(f)));
  const sh = o.type === 'shelf', wgt = f => (f.up !== sh ? 1e6 : 0) + (sh && f.nm === 'верх' ? 1e6 : 0) + f.w * f.h, main = F.reduce((a, f) => !a || wgt(f) > wgt(a) ? f : a, null), rows = !sh && sync && t && SURF.map(k => L[k]).find(q => q.tile === o.lay.tile && q.rot === o.lay.rot); let n = 1;
  x.gen = F.map(f => {
    const m = f === main, bare = sh && !m && o.h <= 1.5, cutF = x.cuts && f.up ? faceOf(f, o) : '', cut = x.cuts?.[cutF] || null, hl = cut || [], lim = sh ? Math.min(thr, f.w, f.h) : thr, rect = { x: 0, y: 0, w: f.w, h: f.h }, low = Math.min(f.TL[1], f.BR[1]); let l = { ...o.lay }, fixX = false, fixY = false;
    if (t) {
      if (f.up && rows) { l.oy = rows.oy - b.y0 - low; fixY = true; }
      if (sh && m) l = [false, true].map(rot => ({ k: { ...l, rot: l.rot !== rot } })).map(v => ({ ...v, n: lay(rect, [], t, v.k, lim, f.mask).pieces.length })).reduce((a, b) => b.n < a.n ? b : a).k;
      if (f.up && sync && ft && !sh) { // вертикальные швы продолжают швы пола под гранью
        const A = toRoom(o.wall, b.u + f.TL[0], b.t + f.TL[2], D), B = toRoom(o.wall, b.u + f.TR[0], b.t + f.TR[2], D), ax = Math.abs(A[1] - B[1]) < .05 ? 0 : Math.abs(A[0] - B[0]) < .05 ? 1 : -1;
        if (ax >= 0) { const T = (ax ? seams(ft, L.floor, 'y', D.W) : seams(ft, L.floor, 'x', D.L, Math.max(.5, Math.min(D.W - .5, A[1])))).map(v => (v - A[ax]) * Math.sign(B[ax] - A[ax])).filter(v => v > .5 && v < f.w - .5); if (T.length) { l.ox = follow(T, t, l, f.w).ox; fixX = true; } }
      }
      if (!m && !bare) { const q = best(rect, [], t, sh ? { ...l, rot: false } : l, lim, true); if (sh) l.rot = false; if (!fixX) l.ox = q.ox; if (!fixY) l.oy = q.oy; }
    }
    return { id: m ? 'o:' + o.id : 'f:' + o.id + ':' + n, gen: true, quad: f, mask: f.mask, bg: bare && t ? t.color : o.color, cuts: cut, cutF: cut ? cutF : '', side: !m && (sh || Math.min(f.w, f.h) < 15), name: m ? o.name : `${o.name}, ${f.nm || 'грань ' + ++n}`, wall: f.up, w: f.w, h: f.h, ops: [], foot: hl, objs: [], regions: t && !bare ? [lay(rect, hl, t, l, lim, f.mask)] : [], rect, holes: hl, fixX: fixX || !m, fixY: fixY || !m };
  });
  x.gen.forEach((s, i) => { if (s.id[0] === 'f') s.id = 'f:' + o.id + ':' + i; });
  return x.gen;
}

// Раскладка предмета: у инсталляции шов всегда по центру, ряды продолжают ряды стены
function objLay(o, b, t, wl, sync) {
  const l = { ...o.lay }, z = sizeOf(t, l), out = { l, fixX: false, fixY: false, center: o.type === 'box' };
  if (o.type === 'tray') return out;
  const same = sync && wl && wl.tile === l.tile && wl.rot === l.rot;
  if (same) { l.oy = wl.oy - b.y0; out.fixY = true; }
  if (out.center) { l.pat = 'grid'; l.ox = mod((o.w + z.j) / 2, z.px); out.fixX = true; } else if (same) { l.ox = wl.ox - b.u; out.fixX = true; }
  return out;
}

// Сколько плиток: целые плюс раскрой кусков с повторным использованием обрезков
function pack(tile, cuts) {
  const A = tile.w, B = tile.h, K = .3, free = []; let n = 0;
  cuts.sort((x, y) => y.a * y.b - x.a * x.b);
  for (const c of cuts) {
    let bi = -1, bs = Infinity;
    free.forEach((f, i) => { if (c.a <= f.a + .01 && c.b <= f.b + .01 && f.a * f.b < bs) { bs = f.a * f.b; bi = i; } });
    let f; if (bi < 0) { n++; f = { a: A, b: B }; } else f = free.splice(bi, 1)[0];
    const ra = f.a - c.a - K, rb = f.b - c.b - K;
    // два прямых реза, больший остаток сохраняем целым
    const v = Math.max(ra, 0) * f.b > Math.max(rb, 0) * f.a;
    if (ra > 1) free.push({ a: ra, b: v ? f.b : c.b }); if (rb > 1) free.push({ a: v ? c.a : f.a, b: rb });
  }
  return n;
}
function count(p, rooms) {
  const m = {}; for (const t of p.tiles) m[t.id] = { tile: t, full: 0, cuts: [], area: 0, tooMany: false };
  for (const r of rooms || p.rooms) for (const s of build(r, p).surfs) if (!s.view) for (const g of s.regions) {
    const c = m[g.tile.id]; c.full += g.full; c.area += g.area; c.tooMany ||= !!g.tooMany;
    for (const q of g.pieces) if (!q.full) c.cuts.push(g.lay.rot ? { a: Math.min(q.bh, g.tile.w), b: Math.min(q.bw, g.tile.h) } : { a: Math.min(q.bw, g.tile.w), b: Math.min(q.bh, g.tile.h) });
  }
  return Object.values(m).filter(c => c.area > 0 || c.tooMany).map(c => {
    const under = pack(c.tile, c.cuts), total = c.full + under, buy = Math.ceil(+(total * (100 + p.reserve) / 100).toFixed(6));
    return { tile: c.tile, full: c.full, cuts: c.cuts.length, under, total, buy, area: c.area / 1e4, tooMany: c.tooMany, boxes: c.tile.box > 0 ? Math.ceil(buy / c.tile.box) : 0 };
  });
}

/* ── Рисование ── */
const imgs = new Map(); let onImg = () => {};
const pic = t => { if (!t.img) return null; let i = imgs.get(t.img); if (!i) { i = new Image(); i.onload = () => onImg(); i.src = t.img; imgs.set(t.img, i); } return i.complete && i.naturalWidth ? i : null; };
const shade = (hex, f) => { const n = parseInt(hex.slice(1), 16); return `rgb(${[n >> 16, n >> 8 & 255, n & 255].map(v => Math.max(0, Math.min(255, Math.round(v * f)))).join()})`; };
function paintOp(c, h, x, y, k) {
  const w = h.w * k, H = h.h * k, l = Math.max(1.5, 3 * k); c.fillStyle = h.win ? '#cfe6ee' : '#a47c55'; c.fillRect(x, y, w, H); c.strokeStyle = h.win ? '#fff' : '#6f5236'; c.lineWidth = l; c.strokeRect(x + l / 2, y + l / 2, w - l, H - l);
  if (!h.win) { c.fillStyle = '#e9d9b8'; c.beginPath(); c.arc(x + w * .88, y + H * .52, Math.max(2, 2.5 * k), 0, 7); c.fill(); }
}
function paint(c, s, k, o) {
  if (!s.mask) return paint0(c, s, k, o);
  c.save(); c.beginPath(); s.mask.forEach(([x, y], i) => c[i ? 'lineTo' : 'moveTo'](x * k, (s.wall ? s.h - y : y) * k)); c.closePath(); c.clip(); paint0(c, s, k, o); c.restore();
}
function paint0(c, s, k, o = {}) {
  const dx = s.dx || 0, dy = s.dy || 0, X = x => (x - dx) * k, Y = (y, h) => s.wall ? (s.h - (y - dy) - h) * k : (y - dy) * k;
  const R = (r, col) => { c.fillStyle = col; c.fillRect(X(r.x), Y(r.y, r.h), r.w * k, r.h * k); };
  c.fillStyle = s.bg || '#cdc8bd'; c.fillRect(0, 0, s.w * k, s.h * k);
  const seam = Math.max(1.5, (o.seam || 0) * k); // тонкий шов рисуем чуть толще, иначе его не видно; расчёт это не меняет
  for (const g of s.regions) {
    const t = g.tile, e = Math.max(0, seam / k - g.j) / 2; R(g.rect, t.grout);
    const thin = (p, f) => { const L = f.x - p.cx < .01 ? e : 0, Q = p.cx + g.tw - f.x - f.w < .01 ? e : 0, B = f.y - p.cy < .01 ? e : 0, U = p.cy + g.th - f.y - f.h < .01 ? e : 0; return f.w - L - Q > .1 && f.h - B - U > .1 ? { x: f.x + L, y: f.y + B, w: f.w - L - Q, h: f.h - B - U } : f; };
    if (g.tooMany) { R(g.rect, t.color); continue; }
    const im = pic(t);
    g.pieces.forEach((p0, i) => {
      const p = e ? { ...p0, fr: p0.fr.map(f => thin(p0, f)) } : p0;
      const col = shade(t.color, 1 + ((i * 7919) % 11 - 5) / 260);
      if (im) {
        c.save(); c.beginPath(); for (const f of p.fr) c.rect(X(f.x), Y(f.y, f.h), f.w * k, f.h * k); c.clip();
        c.translate(X(p.cx) + g.tw * k / 2, Y(p.cy, g.th) + g.th * k / 2); if (g.lay.rot) c.rotate(Math.PI / 2);
        c.drawImage(im, -t.w * k / 2, -t.h * k / 2, t.w * k, t.h * k); c.restore();
      } else for (const f of p.fr) R(f, col);
      if (p.nar) for (const f of p.fr) R(f, 'rgba(176,66,36,.68)');
    });
  }
  for (const h of s.foot) R(h, '#a9a498');
  if (!o.noOps) for (const h of s.ops) paintOp(c, h, X(h.x), Y(h.y, h.h), k);
  if (o.text && s.shelves) for (const q of s.shelves) { c.fillStyle = 'rgba(118,85,72,.85)'; c.fillRect(q.x * k, (s.h - q.y - q.t) * k, q.w * k, Math.max(3, q.t * k)); }
  if (s.fall) {
    const F = s.fall, g = s.regions[0], q = F.q; c.lineCap = 'round';
    if (g) { c.strokeStyle = g.tile.grout; c.lineWidth = Math.max(seam, g.j * k) * 1.25; for (const a of F.lines) { c.beginPath(); c.moveTo(X(a[0]), Y(a[1], 0)); c.lineTo(X(a[2]), Y(a[3], 0)); c.stroke(); } }
    c.fillStyle = '#7f8a8e'; c.fillRect(X(q.x), Y(q.y, 0), q.w * k, q.h * k); c.strokeStyle = '#3f484b'; c.lineWidth = Math.max(1, .5 * k); c.strokeRect(X(q.x), Y(q.y, 0), q.w * k, q.h * k);
    const long = q.w >= q.h, n = Math.max(3, Math.round(Math.max(q.w, q.h) / 2.5)); c.strokeStyle = '#2f3739'; c.lineWidth = Math.max(1, .35 * k); for (let i = 1; i < n; i++) { c.beginPath(); if (long) { c.moveTo(X(q.x + q.w * i / n), Y(q.y + q.h * .2, 0)); c.lineTo(X(q.x + q.w * i / n), Y(q.y + q.h * .8, 0)); } else { c.moveTo(X(q.x + q.w * .2), Y(q.y + q.h * i / n, 0)); c.lineTo(X(q.x + q.w * .8), Y(q.y + q.h * i / n, 0)); } c.stroke(); }
    if (o.text) for (const e of F.env ? ['back', 'front', 'left', 'right'] : [F.opp]) { // стрелки: куда течёт вода
      const gp = F.gaps[e]; if (gp * k < 34) continue; const mx = q.x + q.w / 2, my = q.y + q.h / 2, v = { back: [mx, gp * .3, mx, gp * .8], front: [mx, s.h - gp * .3, mx, s.h - gp * .8], left: [gp * .3, my, gp * .8, my], right: [s.w - gp * .3, my, s.w - gp * .8, my] }[e], [x1, y1, x2, y2] = v.map(n => n * k), an = Math.atan2(y2 - y1, x2 - x1);
      for (const [col, lw] of [['#fff', 6], ['#4a674f', 3]]) { c.strokeStyle = col; c.lineWidth = lw; c.beginPath(); c.moveTo(x1, y1); c.lineTo(x2, y2); for (const d of [2.5, -2.5]) { c.moveTo(x2, y2); c.lineTo(x2 + 9 * Math.cos(an + d), y2 + 9 * Math.sin(an + d)); } c.stroke(); }
    }
  }
  if (o.text) for (const g of s.regions) for (const p of g.pieces) {
    if (p.full) continue;
    const cw = p.bw < g.tw - .05, ch = p.bh < g.th - .05; if (!cw && !ch) continue;
    const tx = cw && ch ? fmt(p.bw) + '×' + fmt(p.bh) : fmt(cw ? p.bw : p.bh), f = p.fr.reduce((a, b) => b.w * b.h > a.w * a.h ? b : a), w = f.w * k, h = f.h * k;
    c.font = '700 11px Manrope, sans-serif'; const m = c.measureText(tx).width + 4; let rot = false;
    if (m > w || h < 12) { if (m > h || w < 12) continue; rot = true; }
    c.save(); c.translate(X(f.x) + w / 2, Y(f.y, f.h) + h / 2); if (rot) c.rotate(-Math.PI / 2);
    c.textAlign = 'center'; c.textBaseline = 'middle'; c.lineWidth = 3; c.strokeStyle = p.nar ? '#fff' : 'rgba(255,255,255,.85)'; c.strokeText(tx, 0, 0); c.fillStyle = p.nar ? '#8f2600' : '#2f221c'; c.fillText(tx, 0, 0); c.restore();
  }
}
// Развёртка с размерами. Возвращает масштаб и отступы для перетаскивания
function draw2d(cv, s, W, maxH, dpr, active, vw = { z: 1, x: 0, y: 0 }) {
  const pad = 26, k0 = Math.min((W - pad * 2) / s.w, (maxH - pad * 2) / s.h), H = Math.ceil(s.h * k0 + pad * 2), k = k0 * vw.z, w = s.w * k, h = s.h * k, hold = (v, size, box, base) => size <= box ? base : Math.max(box - size - pad, Math.min(pad, v));
  // при увеличении не даём схеме уехать за край
  const ox = hold((W - s.w * k0) / 2 + vw.x, w, W - pad * 2, (W - w) / 2), oy = hold(pad + vw.y, h, H - pad * 2, (H - h) / 2); vw.x = ox - (W - s.w * k0) / 2; vw.y = oy - pad;
  cv.width = W * dpr; cv.height = H * dpr; cv.style.height = H + 'px'; const c = cv.getContext('2d'); c.lineJoin = 'round';
  c.scale(dpr, dpr); c.fillStyle = '#f8efdc'; c.fillRect(0, 0, W, H);
  c.save(); c.translate(ox, oy); c.beginPath(); c.rect(0, 0, w, h); c.clip(); paint(c, s, k, { text: true });
  const boxes = [];
  const mark = (q, on) => { c.strokeStyle = on ? '#a8492f' : '#3a4f3f'; c.lineWidth = on ? 3 : 2; c.strokeRect(q.x * k + 1, q.y * k + 1, q.w * k - 2, q.h * k - 2); };
  if (!s.view) for (const q of s.ops) { const y = s.h - q.y - q.h, t = { id: q.id, op: q, x: q.x, y, w: q.w, h: q.h }; if (active === q.id) mark(t, true); c.font = '700 12px Manrope, sans-serif'; c.textAlign = 'center'; c.textBaseline = 'middle'; c.lineWidth = 4; c.strokeStyle = '#fff'; c.fillStyle = '#2f221c'; const n = opName(q), a = (q.x + q.w / 2) * k, b = (y + q.h / 2) * k; if (q.w * k > 34) { c.strokeText(n, a, b); c.fillText(n, a, b); } boxes.push(t); }
  if (!s.view) for (const x of s.objs) {
    const r = x.t[s.id], y = s.wall ? s.h - r.y - r.h : r.y, on = active === x.o.id;
    c.fillStyle = on ? 'rgba(168,73,47,.28)' : 'rgba(67,90,72,.2)'; c.strokeStyle = on ? '#a8492f' : '#3a4f3f'; c.lineWidth = 2; c.beginPath();
    if (s.id === 'floor' && x.poly) { x.poly.forEach((p, i) => c[i ? 'lineTo' : 'moveTo'](p[0] * k, p[1] * k)); c.closePath(); } else c.rect(r.x * k + 1, y * k + 1, r.w * k - 2, r.h * k - 2); c.fill(); c.stroke();
    c.font = '700 12px Manrope, sans-serif'; c.textAlign = 'center'; c.textBaseline = 'middle'; c.save(); c.beginPath(); c.rect(r.x * k, y * k, r.w * k, r.h * k); c.clip(); c.lineWidth = 4; c.strokeStyle = '#fff'; c.fillStyle = '#3a4f3f'; const ls = x.o.name.split(' '), fs = Math.max(8, Math.min(12, 12 * (r.w * k - 6) / Math.max(...ls.map(l => c.measureText(l).width)), (r.h * k - 4) / ls.length)); c.font = `700 ${fs}px Manrope, sans-serif`;
    if (r.h * k >= 11) ls.forEach((l, n) => { const q = [(r.x + r.w / 2) * k, (y + r.h / 2) * k + (n - (ls.length - 1) / 2) * fs * 1.1]; c.strokeText(l, ...q); c.fillText(l, ...q); }); c.restore();
    if (x.o.type === 'niche') for (const q of shelvesOf(x.v || x.o, x.nd)) { c.fillStyle = '#765548'; c.fillRect((r.x + q.x) * k, (y + r.h - q.y - q.t) * k, q.w * k, Math.max(2.5, q.t * k)); }
    if (x.o.type === 'led') { c.fillStyle = x.o.on ? ledCol(x.o) : '#f4f1ea'; c.strokeStyle = on ? '#a8492f' : '#765548'; c.lineWidth = 1.5; const q = [r.x * k, y * k, Math.max(3, r.w * k), Math.max(3, r.h * k)]; c.fillRect(...q); c.strokeRect(...q); }
    boxes.push({ id: x.o.id, x: r.x, y, w: r.w, h: r.h, thin: !!ATT[x.o.type] });
  }
  // На плане пола проёмы видны полосками вдоль стен
  for (const q of s.plan || []) { const T = 8, t = { id: q.id, op: q, ...[{ x: q.x, y: 0, w: q.w, h: T }, { x: s.w - T, y: q.x, w: T, h: q.w }, { x: s.w - q.x - q.w, y: s.h - T, w: q.w, h: T }, { x: 0, y: s.h - q.x - q.w, w: T, h: q.w }][q.wall] }; c.fillStyle = q.win ? '#9fcbd9' : '#a47c55'; c.fillRect(t.x * k, t.y * k, t.w * k, t.h * k); mark(t, active === q.id); boxes.push(t); }
  if (s.fall) { const q = s.fall.q; boxes.push({ id: 'drain', ...q }); }
  c.restore(); c.strokeStyle = '#3a4f3f'; c.lineWidth = 1.5; c.strokeRect(ox, oy, w, h);
  c.fillStyle = '#2f221c'; c.font = '700 13px Manrope, sans-serif'; c.textAlign = 'center'; c.textBaseline = 'middle';
  const side = (t, b, l, r) => { c.fillText(t, ox + w / 2, oy - pad / 2); c.fillText(b, ox + w / 2, oy + pad / 2 + h); for (const [x, q] of [[l, ox - 13], [r, ox + w + 13]]) { c.save(); c.translate(q, oy + h / 2); c.rotate(-Math.PI / 2); c.fillText(x, 0, 0); c.restore(); } };
  s.id === 'floor' ? side(`Стена 1, ${fmt(s.w)} см`, 'Стена 3', 'Стена 4', `Стена 2, ${fmt(s.h)} см`) : s.fall ? side(`У стены, ${fmt(s.w)} см`, 'Со стороны входа', `${fmt(s.h)} см`, '') : side(`${fmt(s.w)} см`, '', `${fmt(s.h)} см`, '');
  return { k, ox, oy, boxes, W, H };
}

// Предмет висит (палец ведёт его по стене) или стоит (палец ведёт по полу)
const modes = new Map(), hangs = o => modes.get(o.id) ?? (o.elev > 25 || ['niche', 'box', 'duct', 'part', 'mirror'].includes(o.type));
// Ниши едут вместе с коробом: запоминаем места, потом возвращаемую функцию зовём после каждого сдвига
function carry(objs, o, D) {
  const b = aabb(o, D), K = objs.filter(x => x.o.type === 'niche' && !x.o.at && x.host?.o === o).map(x => ({ o: x.o, u: x.b.u - b.u, y: x.b.y0 - b.y0 }));
  return () => { const q = aabb(o, D); for (const k of K) { k.o.wall = o.wall; k.o.off = r1(q.u + k.u); k.o.elev = r1(q.y0 + k.y); } };
}

/* ── 3D ── */
let V = null;
function view3d(T3, onPick, onMove) {
  if (V) { if (onPick) { V.onPick = onPick; V.onMove = onMove; } return V; }
  const r = new T3.WebGLRenderer({ antialias: true, preserveDrawingBuffer: true }); r.setPixelRatio(Math.min(2, devicePixelRatio || 1)); r.setClearColor('#ebe1c8');
  const scene = new T3.Scene(), cam = new T3.PerspectiveCamera(48, 1, 5, 8000);
  // Камера: th и ph углы, R расстояние, F расстояние, при котором комната видна целиком
  const C0 = { th: Math.atan2(.52, .8), ph: 1.0 }, eye = { ...C0, R: 600, F: 600, c: new T3.Vector3() };
  const amb = new T3.AmbientLight('#ffffff', 2.1); scene.add(amb); const sun = new T3.DirectionalLight('#ffffff', 1.5); sun.position.set(.45, 1, .7); scene.add(sun);
  let root = null, key = '', D0 = null, fresh = true, B0 = null, act = null, walls = [], groups = {}; const el = r.domElement; el.style.cssText = 'display:block;width:100%;height:100%;touch-action:none';
  const key1 = () => act && (act[1] === ':' ? act : 'o:' + act); // что сейчас выбрано
  const render = () => {
    // Предметы у стен, которые повёрнуты к нам спиной, делаем прозрачными, чтобы не закрывали плитку
    if (root) for (const q of root.children) if (q.userData.wall) { const n = new T3.Vector3(0, 0, 1).applyAxisAngle(new T3.Vector3(0, 1, 0), q.rotation.y), back = cam.position.clone().sub(q.position).dot(n) < 0; if (q.userData.back !== back) { q.userData.back = back; q.traverse(m => { const a = m.material; if (!a || m.userData.wall || m.userData.keep) return; a.userData.op ??= a.opacity; a.opacity = back ? m.userData.id === key1() ? .85 : m.userData.op ? .4 : .22 : a.userData.op; a.transparent = a.opacity < 1; a.depthWrite = !back; a.needsUpdate = true; }); } }
    r.render(scene, cam);
  };
  const clampN = (v, a, b) => Math.max(a, Math.min(b, v));
  function look() {
    eye.ph = clampN(eye.ph, .18, 1.52); eye.R = clampN(eye.R, eye.F * .22, eye.F * 1.8);
    if (D0) { eye.c.x = clampN(eye.c.x, 0, D0.L); eye.c.y = clampN(eye.c.y, 0, D0.H); eye.c.z = clampN(eye.c.z, 0, D0.W); }
    const q = Math.sin(eye.ph) * eye.R; cam.position.set(eye.c.x + q * Math.sin(eye.th), eye.c.y + Math.cos(eye.ph) * eye.R, eye.c.z + q * Math.cos(eye.th)); cam.lookAt(eye.c); cam.updateMatrixWorld(); render();
  }
  const lam = (col, op) => new T3.MeshLambertMaterial({ color: col, transparent: op != null, opacity: op ?? 1 });
  const tex = s => {
    const k = Math.min(4, 1500 / Math.max(s.w, s.h)), c = document.createElement('canvas'); c.width = Math.max(8, Math.round(s.w * k)); c.height = Math.max(8, Math.round(s.h * k));
    const x = c.getContext('2d'); x.scale(c.width / (s.w * k), c.height / (s.h * k)); paint(x, s, k, { seam: .8, noOps: true });
    if (s.id[0] === 'w') { x.font = '800 ' + 13 * k + 'px Manrope, sans-serif'; x.textAlign = 'center'; x.fillStyle = 'rgba(47,34,28,.5)'; x.fillText(s.id[1] * 1 + 1, s.w * k / 2, 17 * k); }
    const t = new T3.CanvasTexture(c); t.colorSpace = T3.SRGBColorSpace; t.anisotropy = 8; return t;
  };
  // Плоскость с вырезами под ниши: прямоугольники вокруг них
  function holed(w, h, cuts) {
    let R = [{ x: 0, y: 0, w, h }]; for (const q of cuts) R = R.flatMap(a => { const x0 = Math.max(a.x, q.x), x1 = Math.min(a.x + a.w, q.x + q.w), y0 = Math.max(a.y, q.y), y1 = Math.min(a.y + a.h, q.y + q.h); return x1 <= x0 || y1 <= y0 ? [a] : [{ x: a.x, y: a.y, w: a.w, h: y0 - a.y }, { x: a.x, y: y1, w: a.w, h: a.y + a.h - y1 }, { x: a.x, y: y0, w: x0 - a.x, h: y1 - y0 }, { x: x1, y: y0, w: a.x + a.w - x1, h: y1 - y0 }].filter(b => b.w > .001 && b.h > .001); });
    const P = [], U = [], N = [], I = []; for (const r of R) { const n = P.length / 3; for (const [x, y] of [[r.x, r.y], [r.x + r.w, r.y], [r.x + r.w, r.y + r.h], [r.x, r.y + r.h]]) { P.push(x - w / 2, y - h / 2, 0); U.push(x / w, y / h); N.push(0, 0, 1); } I.push(n, n + 1, n + 2, n, n + 2, n + 3); }
    const g = new T3.BufferGeometry(); g.setAttribute('position', new T3.Float32BufferAttribute(P, 3)); g.setAttribute('normal', new T3.Float32BufferAttribute(N, 3)); g.setAttribute('uv', new T3.Float32BufferAttribute(U, 2)); g.setIndex(I); return g;
  }
  const plane = (s, sel) => { const m = new T3.Mesh(s.cuts?.length ? holed(s.w, s.h, s.cuts) : new T3.PlaneGeometry(s.w, s.h), new T3.MeshLambertMaterial({ map: tex(s) })); m.userData.id = s.id; if (sel === s.id) { const e = new T3.LineSegments(new T3.EdgesGeometry(s.cuts?.length ? new T3.PlaneGeometry(s.w, s.h) : m.geometry), new T3.LineBasicMaterial({ color: '#a8492f' })); e.position.z = .4; m.add(e); } return m; };
  // Плоская грань любого контура
  function facet(s, id) {
    if (s.cuts?.length) { const m = plane(s), q = s.quad; m.userData.id = id; const g = new T3.Group(); m.rotation.y = { front: 0, rear: Math.PI, left: -Math.PI / 2, right: Math.PI / 2 }[s.cutF]; m.position.set((q.TL[0] + q.TR[0]) / 2, s.h / 2, (q.TL[2] + q.TR[2]) / 2); g.add(m); return g; }
    const f = s.quad, pts = (s.mask || [[0, 0], [s.w, 0], [s.w, s.h], [0, s.h]]).map(([x, y]) => [x, s.wall ? s.h - y : y]), pos = [], uv = [];
    for (const [x, y] of pts) { for (let i = 0; i < 3; i++) pos.push(f.TL[i] + (f.TR[i] - f.TL[i]) * x / s.w + (f.BR[i] - f.TR[i]) * y / s.h); uv.push(x / s.w, 1 - y / s.h); }
    const idx = T3.ShapeUtils.triangulateShape(pts.map(([x, y]) => new T3.Vector2(x, -y)), []).flatMap(([a, b, c]) => { const [A, B, C] = [pts[a], pts[b], pts[c]]; return (B[0] - A[0]) * (C[1] - A[1]) - (B[1] - A[1]) * (C[0] - A[0]) < 0 ? [a, b, c] : [a, c, b]; });
    const g = new T3.BufferGeometry(); g.setAttribute('position', new T3.Float32BufferAttribute(pos, 3)); g.setAttribute('uv', new T3.Float32BufferAttribute(uv, 2)); g.setIndex(idx); g.computeVertexNormals();
    const m = new T3.Mesh(g, new T3.MeshLambertMaterial({ map: tex(s) })); m.userData.id = id; m.add(new T3.LineSegments(new T3.EdgesGeometry(g), new T3.LineBasicMaterial({ color: '#8a7a66' }))); return m;
  }
  // Профиль с лентой: корпус, рассеиватель, ореол на поверхности и точечные источники вдоль
  function ledMesh(x, o, G, B) {
    const { w, h, d } = o, F = x.fc, on = o.on, col = ledCol(o), pow = Math.max(.1, Math.min(1, (o.pow ?? 80) / 100)), i = Math.min(.25, Math.min(w, h, d) * .2), y = F.hor;
    B(w, h, d, 0, 0, 0, '#b4babd').userData.keep = true; const m = on ? new T3.MeshBasicMaterial({ color: new T3.Color(col).lerp(new T3.Color('#ffffff'), .55) }) : lam('#f7f4ec');
    (y ? B(w - i * 2, .25, d - i * 2, i, y > 0 ? h : -.25, i, m) : B(w - i * 2, h - i * 2, .25, i, i, d, m)).userData.keep = true; if (!on) return G;
    const r = 42, D2 = y ? d : h, lo = y ? F.dist : F.elev, fh = y ? F.fd : F.fh, a0 = Math.max(-r, -F.off), a1 = Math.min(w + r, F.fw - F.off), b0 = Math.max(-r, -lo), b1 = Math.min(D2 + r, fh - lo), n = 96, cv = document.createElement('canvas'); cv.width = cv.height = n; const c = cv.getContext('2d'), I = c.createImageData(n, n);
    for (let q = 0; q < n * n; q++) { const u = a0 + (a1 - a0) * (q % n + .5) / n, v = b1 - (b1 - b0) * (Math.floor(q / n) + .5) / n, s = Math.hypot(Math.max(0, -u, u - w), Math.max(0, -v, v - D2)) / r; I.data.set([255, 255, 255, 255 * Math.max(0, Math.exp(-s * 3.4) - .034)], q * 4); } c.putImageData(I, 0, 0);
    const g = new T3.Mesh(new T3.PlaneGeometry(a1 - a0, b1 - b0), new T3.MeshBasicMaterial({ map: new T3.CanvasTexture(cv), color: col, transparent: true, opacity: .75 * pow, depthWrite: false, blending: T3.AdditiveBlending, side: 2 })); g.userData.keep = true;
    if (y) { g.rotation.x = Math.PI / 2; g.scale.y = 1; g.position.set((a0 + a1) / 2, y > 0 ? .35 : h - .35, (b0 + b1) / 2); } else g.position.set((a0 + a1) / 2, (b0 + b1) / 2, .35); G.add(g);
    const L = Math.max(w, h, d), N = Math.max(1, Math.min(x.nl || 1, Math.ceil(L / 40))), out = y ? 14 : 12;
    for (let j = 0; j < N; j++) { const t = (j + .5) / N, p = new T3.PointLight(col, (x.host?.o.type === 'niche' ? 85 : 150) * pow * Math.min(1.6, L / N / 40 + .25), 260, 1.3); const along = v => v === L ? L * t : v / 2; y ? p.position.set(along(w), y > 0 ? out : h - out, F.fd < 40 && x.host?.o.type === 'niche' ? F.fd - F.dist + 2 : along(d)) : p.position.set(along(w), along(h), out); G.add(p); }
    return G;
  }
  // Ставит группу предмета на место; прикреплённое к боку короба остаётся в группе стены самого короба
  function put(x, q) { const o = x.v || x.o, b = x.b; q.rotation.set(0, 0, 0); q.scale.set(1, 1, 1); walls[o.wall].add(q); q.position.set(b.u, b.y0, b.t); if (x.v && x.hw !== o.wall) { root.updateMatrixWorld(true); walls[x.hw].attach(q); } }
  function furniture(x) {
    const o = x.v || x.o, G = new T3.Group(), { w, d, h } = o, id = 'o:' + o.id;
    const B = (bw, bh, bd, px, py, pz, m) => { const q = new T3.Mesh(new T3.BoxGeometry(bw, bh, bd), typeof m === 'string' ? lam(m) : m); q.position.set(px + bw / 2, py + bh / 2, pz + bd / 2); q.userData.id = id; G.add(q); return q; };
    const C = (rx, hh, rz, px, py, pz, col, ax) => { const q = new T3.Mesh(new T3.CylinderGeometry(1, 1, 1, 40), lam(col)); q.scale.set(rx, hh, rz); if (ax) { q.rotation.x = Math.PI / 2; q.scale.set(rx, hh, rz); } q.position.set(px, py, pz); q.userData.id = id; G.add(q); };
    const col = o.color;
    if (ATT[o.type]) { const e = 3, q = B(w + e * 2, h + e * 2, d + e * 2, -e, -e, -e, '#ffffff'); q.material.visible = false; q.userData.pad = q.userData.keep = true; } // невидимая зона, чтобы попасть пальцем
    if (o.type === 'led') return ledMesh(x, o, G, B);
    if (x.gen) return G;
    if (o.type === 'bath') { const t = Math.min(6, w / 5, d / 5); B(w, h * .35, d, 0, 0, 0, col); for (const a of [[w, t, 0, 0], [w, t, 0, d - t]]) B(a[0], h * .65, a[1], a[2], h * .35, a[3], col); for (const p of [0, w - t]) B(t, h * .65, d - t * 2, p, h * .35, t, col); B(w - t * 2, .5, d - t * 2, t, h * .35, t, '#dbe6e8'); }
    else if (o.type === 'wc') { C(w / 2, h * .92, d * .42, w / 2, h * .46, d * .56, col); B(w * .8, h * .92, d * .4, w * .1, 0, 0, col); C(w * .47, 2, d * .4, w / 2, h - 1, d * .56, '#eef1ef'); }
    else if (o.type === 'sink') { B(w * .96, h - 14, d * .94, w * .02, 0, 0, col); B(w, 12, d, 0, h - 14, 0, '#ffffff'); C(w * .36, .6, d * .32, w / 2, h - 1.8, d * .55, '#cfdadc'); B(3, 16, 3, w / 2 - 1.5, h - 2, 3, '#8d979b'); B(3, 2.4, 14, w / 2 - 1.5, h + 11.6, 3, '#8d979b'); }
    else if (o.type === 'wash' || o.type === 'dry') { B(w, h, d, 0, 0, 0, col); C(Math.min(w, h) * .32, 1.6, Math.min(w, h) * .32, w / 2, h * .45, d + .4, '#5f6d73', 1); C(Math.min(w, h) * .25, 2.2, Math.min(w, h) * .25, w / 2, h * .45, d + .5, o.type === 'wash' ? '#a9c8d3' : '#39454a', 1); B(w * .9, h * .09, .6, w * .05, h * .86, d, '#c8d0d0'); }
    else if (o.type === 'glass') B(w, h, d, 0, 0, 0, lam(col, .38));
    else if (o.type === 'tray') { const D = x.faces.top ? Math.min(x.faces.top.fall.drop, Math.max(0, h - .5)) : 0; if (h - D > .3) B(w, h - D - .25, d, 0, 0, 0, col); if (!x.faces.top) B(w * .9, .4, d * .9, w * .05, h, d * .05, '#e6ebea'); if (!x.faces.top) { const q = drainOf(o); B(q.w, .8, q.h, q.x, h, q.y, '#7d888c'); } }
    else {
      const cu = x.cuts; if (!cu) B(w, h, d, 0, 0, 0, col); else { // в коробе есть ниша: рисуем его пустотелым
        const P = (g, px, py, pz, rx, ry) => { const q = new T3.Mesh(g, lam(col)); q.position.set(px, py, pz); q.rotation.set(rx, ry, 0); q.userData.id = id; G.add(q); };
        P(holed(w, h, cu.front || []), w / 2, h / 2, d, 0, 0); P(holed(d, h, cu.left || []), 0, h / 2, d / 2, 0, -Math.PI / 2); P(holed(d, h, cu.right || []), w, h / 2, d / 2, 0, Math.PI / 2); P(new T3.PlaneGeometry(w, d), w / 2, h, d / 2, -Math.PI / 2, 0); P(new T3.PlaneGeometry(w, d), w / 2, 0, d / 2, Math.PI / 2, 0);
      }
      if (o.type === 'box' && h > 60 && !cu?.front?.some(q => q.x < w / 2 + 12 && q.x + q.w > w / 2 - 12 && q.y < Math.min(h - 20, 98) + 16 && q.y + q.h > Math.min(h - 20, 98))) B(24, 16, 1, w / 2 - 12, Math.min(h - 20, 98), d, '#f7f8f6'); }
    return G;
  }
  function update(b, sel, k2, a2) {
    B0 = b; act = a2; groups = {};
    if (root) { scene.remove(root); root.traverse(m => { m.geometry?.dispose(); if (m.material) { m.material.map?.dispose(); m.material.dispose(); } }); }
    root = new T3.Group(); const { L, W, H } = b.D, by = Object.fromEntries(b.surfs.map(s => [s.id, s]));
    const f = plane(by.floor, sel); f.rotation.x = -Math.PI / 2; f.position.set(L / 2, 0, W / 2); root.add(f);
    const wall = [[0, 0, 0], [L, 0, -Math.PI / 2], [L, W, Math.PI], [0, W, Math.PI / 2]].map(([x, z, a], i) => { const q = new T3.Group(); q.position.set(x, 0, z); q.rotation.y = a; q.userData.wall = true; const m = plane(by['w' + i], sel); m.userData.wall = true; m.children.forEach(e => e.userData.wall = true); m.position.set(by['w' + i].w / 2, H / 2, 0); q.add(m); root.add(q); return q; }); walls = wall;
    for (const q of b.ops) {
      const k = Math.min(4, 700 / Math.max(q.w, q.h)), cv = document.createElement('canvas'); cv.width = Math.max(4, Math.round(q.w * k)); cv.height = Math.max(4, Math.round(q.h * k)); paintOp(cv.getContext('2d'), q, 0, 0, k);
      const t = new T3.CanvasTexture(cv); t.colorSpace = T3.SRGBColorSpace; const m = new T3.Mesh(new T3.PlaneGeometry(q.w, q.h), new T3.MeshLambertMaterial({ map: t, side: 2 })); m.userData.id = q.id; m.userData.op = q; m.position.set(q.x + q.w / 2, q.y + q.h / 2, .3);
      if (act === q.id) { const e = new T3.LineSegments(new T3.EdgesGeometry(m.geometry), new T3.LineBasicMaterial({ color: '#a8492f' })); e.position.z = .5; e.userData.wall = true; m.add(e); }
      wall[q.wall].add(m);
    }
    const lit = b.objs.filter(x => x.o.type === 'led' && x.o.on), len = x => Math.max(x.v.w, x.v.h, x.v.d), all = lit.reduce((a, x) => a + Math.ceil(len(x) / 40), 0), K = Math.min(1, 14 / Math.max(1, all)); lit.forEach((x, i) => x.nl = i < 14 ? Math.max(1, Math.floor(Math.ceil(len(x) / 40) * K)) : 1);
    amb.intensity = lit.length ? 1 : 2.1; sun.intensity = lit.length ? .55 : 1.5; r.setClearColor(lit.length ? '#9a8d74' : '#ebe1c8'); // с включённой лентой в комнате вечер
    for (const x of b.objs) {
      const o = x.v || x.o, q = furniture(x); for (const s of x.gen || []) q.add(facet(s, 'o:' + o.id));
      for (const [n, s] of Object.entries(x.faces)) { const m = plane(s, sel); m.userData.id = 'o:' + o.id; const e = .15; if (n === 'front') m.position.set(o.w / 2, o.h / 2, o.d + e); if (n === 'top' && s.fall) { const D = Math.min(s.fall.drop, Math.max(0, o.h - .5)), ge = new T3.PlaneGeometry(o.w, o.d, 48, 48), a = ge.attributes.position; for (let i = 0; i < a.count; i++) a.setZ(i, -D * s.fall.at(a.getX(i) + o.w / 2, o.d / 2 - a.getY(i))); ge.computeVertexNormals(); m.geometry.dispose(); m.geometry = ge; } if (n === 'top') { m.rotation.x = -Math.PI / 2; m.position.set(o.w / 2, o.h + e, o.d / 2); } if (n === 'bottom') { m.rotation.x = Math.PI / 2; m.position.set(o.w / 2, -e, o.d / 2); } if (n === 'left') { m.rotation.y = -Math.PI / 2; m.position.set(-e, o.h / 2, o.d / 2); } if (n === 'right') { m.rotation.y = Math.PI / 2; m.position.set(o.w + e, o.h / 2, o.d / 2); } q.add(m); }
      if (act === o.id) { const e = new T3.LineSegments(new T3.EdgesGeometry(new T3.BoxGeometry(o.w + 1, o.h + 1, o.d + 1)), new T3.LineBasicMaterial({ color: '#a8492f' })); if (o.type === 'niche') { e.geometry.dispose(); e.geometry = new T3.EdgesGeometry(new T3.BoxGeometry(o.w, o.h, x.nd)); } e.position.set(o.w / 2, o.h / 2, o.type === 'niche' ? .3 - x.nd / 2 : o.d / 2); e.userData.wall = true; q.add(e); }
      groups[o.id] = q; q.userData.dim = [o.w, o.h, o.d] + ''; put(x, q);
    }
    scene.add(root);
    const nk = k2 + '|' + [L, W, H]; D0 = b.D; if (nk !== key) { key = nk; fresh = true; } render();
  }
  // Расстояние, с которого комната помещается целиком под исходным углом
  function fitR(D) {
    const c = new T3.Vector3(D.L / 2, D.H * .44, D.W / 2), q = Math.sin(C0.ph), dir = new T3.Vector3(q * Math.sin(C0.th), Math.cos(C0.ph), q * Math.cos(C0.th)); let lo = 20, hi = 6000;
    for (let i = 0; i < 24; i++) { const m = (lo + hi) / 2; cam.position.copy(c).addScaledVector(dir, m); cam.lookAt(c); cam.updateMatrixWorld(); let fit = true; for (const x of [0, D.L]) for (const y of [0, D.H]) for (const z of [0, D.W]) { if (x && z && y) continue; const v = new T3.Vector3(x, y, z).project(cam); if (Math.abs(v.x) > .95 || Math.abs(v.y) > .95 || v.z > 1) fit = false; } fit ? hi = m : lo = m; }
    return hi;
  }
  function reset() { if (!D0) return; Object.assign(eye, C0); eye.F = eye.R = fitR(D0); eye.c.set(D0.L / 2, D0.H * .44, D0.W / 2); look(); }
  function zoom(f) { eye.R *= f; look(); }
  function size() {
    const p = el.parentNode; if (!p || !p.clientWidth) return; const w = p.clientWidth, h = p.clientHeight;
    if (w !== size.w || h !== size.h) { size.w = w; size.h = h; r.setSize(w, h, false); cam.aspect = w / h; cam.fov = 42; cam.updateProjectionMatrix(); if (D0 && !fresh) { const f = fitR(D0); eye.R *= f / eye.F; eye.F = f; } } // размер окна сменился: ракурс сохраняем
    if (fresh && D0) { fresh = false; reset(); } else look();
  }
  /* Жесты. Один палец на предмете двигает его, мимо предмета крутит комнату, два пальца меняют масштаб и сдвигают вид */
  const rc = new T3.Raycaster(), aim = e => { const q = el.getBoundingClientRect(); rc.setFromCamera(new T3.Vector2((e.clientX - q.left) / q.width * 2 - 1, 1 - (e.clientY - q.top) / q.height * 2), cam); };
  const backOf = o => { while (o) { if (o.userData.back !== undefined && o.userData.wall) return o.userData.back; o = o.parent; } return false; };
  const pick = e => { aim(e); const h = rc.intersectObject(root, true).filter(h => h.object.userData.id && h.object.type === 'Mesh'), isO = x => 'op'.includes(x.object.userData.id[0]), mine = act && h.find(x => x.object.userData.id === key1()), solid = h.find(x => !isO(x) || !backOf(x.object.parent)), ghost = h.find(isO); if (mine && backOf(mine.object.parent)) return { h: mine }; if (solid && isO(solid)) return { h: solid }; return ghost ? { h: ghost, ghost: true } : { h: solid }; };
  const planeHit = (n, p) => { const d = rc.ray.direction.dot(n); if (Math.abs(d) < 1e-4) return null; const t = p.clone().sub(rc.ray.origin).dot(n) / d; return t > 0 ? rc.ray.origin.clone().addScaledVector(rc.ray.direction, t) : null; };
  const toWall = (v, i, D) => i === 0 ? [v.x, v.z] : i === 1 ? [v.z, D.L - v.x] : i === 2 ? [D.L - v.x, D.W - v.z] : [D.W - v.z, v.x];
  const snap = (v, mx) => { mx = Math.max(0, mx); v = clampN(v, 0, mx); return v < 4 ? 0 : v > mx - 4 ? r1(mx) : Math.round(v); };
  const place = o => { if (o.mesh) { walls[o.wall].add(o.mesh); o.mesh.position.set(o.off + o.w / 2, o.elev + o.h / 2, .3); walls.forEach(w => w.userData.back = undefined); return render(); } const L = locate(B0.objs.map(x => x.o), B0.D); for (const x of L) { const q = groups[x.o.id], v = x.v || x.o; if (!q) continue;
      if (x.o === o && o.type === 'niche' && x.v) x.b.t += x.nd + .5; else if (x.o === o && o.type === 'niche') x.b.t = Math.max(0, ...L.filter(k => HOST(k.o) && k.o.wall === o.wall && k.b.u < x.b.u + o.w && k.b.u + k.o.w > x.b.u && k.b.y0 < x.b.y1 && k.b.y1 > x.b.y0).map(k => k.b.t + k.o.d)) + o.d + .5; // пока тянем, показываем нишу перед стеной
      if (x.o.type === 'led' && q.userData.dim !== [v.w, v.h, v.d] + '') { q.userData.dim = [v.w, v.h, v.d] + ''; q.traverse(m => { m.geometry?.dispose(); m.material?.map?.dispose(); m.material?.dispose(); }); q.clear(); x.nl = 2; q.add(...furniture(x).children); }
      put(x, q); }
    walls.forEach(w => w.userData.back = undefined); render(); };
  const pts = new Map(); let st = null; // st: что делает текущий жест
  const two = () => { const [a, b] = [...pts.values()]; return { d: Math.max(10, Math.hypot(a.x - b.x, a.y - b.y)), x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 }; };
  function undo() { if ((st?.kind === 'obj' || st?.kind === 'att') && st.mv) { Object.assign(st.o, st.was); st.kids?.(); place(st.o); } }
  const scr = v => { const p = v.clone().project(cam), q = el.getBoundingClientRect(); return [q.left + (p.x + 1) / 2 * q.width, q.top + (1 - p.y) / 2 * q.height]; };
  // Полочка или профиль: крепим к той поверхности, на которую показывает палец
  function stick(e) {
    const o = st.o, D = B0.D, led = o.type === 'led', nic = o.type === 'niche', free = o.type === 'shelf' && o.fit !== false, S = free ? solids(B0.objs, D) : null; aim({ clientX: e.clientX + st.sx, clientY: e.clientY + st.sy }); const mid = (v, m) => { m = Math.max(0, m); return Math.abs(v - m / 2) < 2 ? r1(m / 2) : snap(v, m); };
    // полочка в проёме: встаёт на заднюю стенку и тянется от стенки до стенки
    const into = (k, P, t, y) => { const [u] = toWall(P, k, D), n = free && nookAt(S, k, u, y, t, D); if (!n) return false; if (o.fit !== true) st.own = { w: o.w, d: o.d }; Object.assign(o, { at: null, wall: k, dist: r1(n.back), off: r1(n.L), w: n.w, d: n.d, fit: true, elev: r1(clampN(y - o.h / 2, n.lo, Math.max(n.lo, n.hi - o.h))) }); st.nk = n; return true; };
    const was = st.nk, loose = () => { st.nk = null; if (free && o.fit) { o.fit = null; if (st.own) Object.assign(o, st.own); } };
    for (const h of rc.intersectObject(root, true)) {
      const id = h.object.userData.id, u = h.object.userData; if (!id || u.pad || h.object.type !== 'Mesh' || !h.face) continue; const P = h.point; if (was && free) { const [u, t] = toWall(P, was.k, D); if (u > was.L - 1 && u < was.R + 1 && t > was.back - 1 && t < was.back + was.d + 1 && P.y > was.lo + 1 && P.y < was.hi && into(was.k, new T3.Vector3(...(([x, z]) => [x, P.y, z])(toRoom(was.k, (was.L + was.R) / 2, t, D))), was.back + 2, P.y)) break; }
      const hang = (i, y) => { o.at = null; o.wall = i; o.dist = 0; const x = { o }; attach(x, null, D); o.off = mid(toWall(P, i, D)[0] - x.v.w / 2, x.fc.fw - x.v.w); o.elev = snap(y - x.v.h / 2, D.H - x.v.h); };
      if (id[0] === 'w') { if (into(+id[1], P, 2, P.y)) break; loose(); hang(+id[1], P.y); break; } if (u.op) { loose(); hang(u.op.wall, P.y); break; }
      if (id === 'floor') { if (!led) continue; o.at = { id: 'room', f: 'floor', p: 0 }; const x = { o }; attach(x, null, D); const q = toWall(P, o.wall, D); o.off = mid(q[0] - x.v.w / 2, x.fc.fw - x.v.w); o.dist = mid(q[1] - x.v.d / 2, x.fc.fd - x.v.d); break; }
      const H = B0.objs.find(x => 'o:' + x.o.id === id); if (!H || !(nic ? HOST(H.o) : HOSTS[H.o.type]) || st.ban.has(H.o.id) || backOf(h.object.parent)) continue;
      const n = h.face.normal.clone().transformDirection(h.object.matrixWorld), v = H.v || H.o, N = v.type === 'niche', a = toWall(P, v.wall, D), c = toWall(P.clone().add(n), v.wall, D), nu = c[0] - a[0], nt = c[1] - a[1], b = H.b, t1 = N ? b.t : b.t + v.d, t0 = N ? b.t - H.nd : b.t; let f = '', p = 0;
      if (nic && Math.abs(n.y) > .5) continue; if (n.y > .95) { if (!N && free && into(v.wall, P, b.t + 2, Math.max(P.y + 6, Math.min(P.y + 30, D.H - 5)))) break; f = N ? 'bottom' : 'top'; p = N ? P.y - b.y0 : b.y1 - P.y; } else if (n.y < -.95) { if (!led) continue; f = N ? 'ceil' : 'under'; p = N ? b.y1 - P.y : P.y - b.y0; }
      else if (nt > .95) { f = N ? 'back' : 'front'; p = N ? 0 : t1 - a[1]; if (N && Math.abs(a[1] - t0) > 1.5) continue; } else if (nt < -.95) { f = 'rear'; p = a[1] - t0; if (nic && v.type === 'box') continue; }
      else if (nu > .95) { f = N ? 'left' : 'right'; p = N ? 0 : b.u + v.w - a[0]; } else if (nu < -.95) { f = N ? 'right' : 'left'; p = N ? 0 : a[0] - b.u; } else return;
      if (f === 'front' && into(v.wall, P, a[1] + 2, P.y)) break; loose(); o.at = { id: H.o.id, f, p: p < .6 ? 0 : r1(p) }; const x = { o }; attach(x, H, D); const F = x.fc, q = toWall(P, F.k, D); o.off = mid(q[0] - F.u - x.v.w / 2, F.fw - x.v.w); if (F.hor) o.dist = mid(q[1] - F.t - x.v.d / 2, F.fd - x.v.d); else o.elev = mid(P.y - F.y - x.v.h / 2, F.fh - x.v.h); break;
    }
    place(o);
  }
  el.addEventListener('touchstart', e => e.preventDefault(), { passive: false }); el.addEventListener('touchmove', e => e.preventDefault(), { passive: false });
  el.addEventListener('contextmenu', e => e.preventDefault());
  el.addEventListener('pointerdown', e => {
    if (e.isPrimary) pts.clear(); // новый жест: забываем пальцы, чей отрыв телефон не сообщил
    pts.set(e.pointerId, { x: e.clientX, y: e.clientY }); try { el.setPointerCapture(e.pointerId); } catch { /* палец уже поднят */ }
    if (pts.size === 2) { undo(); st = { kind: 'zoom', p: two() }; return; } if (pts.size > 2 || !root) return;
    const q = pick(e), h = q.h; st = { kind: 'turn', x: e.clientX, y: e.clientY, mv: false, hit: h?.object.userData.id };
    if (e.button === 2 || !h || q.ghost || !'op'.includes(h.object.userData.id[0])) return;
    if (h.object.userData.op) { const p = h.object.userData.op, o = { id: p.id, mesh: h.object, op: p, wall: p.wall, off: p.x, elev: p.y, w: p.w, h: p.h }; Object.assign(st, { kind: 'obj', o, was: { wall: o.wall, off: o.off, elev: o.elev }, hang: true, dy: o.elev - h.point.y, du: o.off - toWall(h.point, o.wall, B0.D)[0] }); return; }
    const x = B0.objs.find(k => 'o:' + k.o.id === h.object.userData.id); if (!x) return; const b = x.b, o = x.o;
    if (ATT[o.type] || o.type === 'niche') { // запоминаем, где на экране точка крепления, чтобы предмет не прыгал под палец
      const v = x.v || o, [X, Z] = toRoom(v.wall, b.u + v.w / 2, b.t + (x.fc?.hor ? v.d / 2 : 0), B0.D), Y = x.fc?.hor ? x.fc.hor > 0 ? b.y0 : b.y1 : b.y0 + v.h / 2, [sx, sy] = scr(new T3.Vector3(X, Y, Z)), ban = new Set([o.id]); for (let i = 0; i < 9; i++) for (const q of B0.objs) if (q.o.at && ban.has(q.o.at.id)) ban.add(q.o.id);
      return void Object.assign(st, { kind: 'att', o, was: { wall: o.wall, off: o.off, dist: o.dist, elev: o.elev, at: o.at, fit: o.fit, w: o.w, d: o.d }, sx: sx - e.clientX, sy: sy - e.clientY, ban });
    }
    Object.assign(st, { kind: 'obj', o, was: { wall: o.wall, off: o.off, dist: o.dist, elev: o.elev }, hang: hangs(o), kids: carry(B0.objs, o, B0.D), pt: toWall(h.point, o.wall, B0.D)[1], py: h.point.y, dx: (b.x0 + b.x1) / 2 - h.point.x, dz: (b.z0 + b.z1) / 2 - h.point.z, dy: b.y0 - h.point.y, du: b.u - toWall(h.point, o.wall, B0.D)[0] });
  });
  el.addEventListener('pointermove', e => {
    const p = pts.get(e.pointerId); if (!p || !st) return; const mx = e.clientX - p.x, my = e.clientY - p.y; p.x = e.clientX; p.y = e.clientY;
    if (st.kind === 'zoom') {
      if (pts.size < 2) return; const n = two(), o = st.p, u = eye.R * .0021 * (420 / Math.max(200, el.clientHeight)); eye.R *= o.d / n.d;
      const right = new T3.Vector3(1, 0, 0).applyQuaternion(cam.quaternion), up = new T3.Vector3(0, 1, 0).applyQuaternion(cam.quaternion); eye.c.addScaledVector(right, -(n.x - o.x) * u).addScaledVector(up, (n.y - o.y) * u); st.p = n; return look();
    }
    if (!st.mv && Math.hypot(e.clientX - st.x, e.clientY - st.y) < 7) return;
    if (st.kind === 'turn') { st.mv = true; eye.th -= mx * .0085; eye.ph -= my * .0085; return look(); }
    if (!st.mv) { st.mv = true; act = st.o.id; } if (st.kind === 'att') return stick(e); aim(e); const D = B0.D, o = st.o;
    if (st.hang) { // висит на стене: ведём по той стене, на которую показывает палец
      let bw = -1, bp = null, bd = Infinity; walls.forEach((q, i) => { const n = new T3.Vector3(0, 0, 1).applyAxisAngle(new T3.Vector3(0, 1, 0), q.rotation.y); if (cam.position.clone().sub(q.position).dot(n) < 0 && i !== o.wall) return; const a = planeHit(n, q.position.clone().addScaledVector(n, st.pt || 0)); if (!a) return; const [u] = toWall(a, i, D), len = wallLen(D, i), out = Math.max(0, -u, u - len) + Math.max(0, -a.y, a.y - D.H) + (i === o.wall ? 0 : 4); if (out < bd) { bd = out; bw = i; bp = a; } });
      if (bw < 0) return; if (bw !== o.wall) st.du = -o.w / 2; o.wall = bw; o.off = snap(toWall(bp, bw, D)[0] + st.du, wallLen(D, bw) - o.w); if (!o.op || o.op.win) o.elev = o.op ? Math.max(1, snap(bp.y + st.dy, D.H - o.h)) : snap(bp.y + st.dy, D.H - o.h);
    } else {
      const a = planeHit(new T3.Vector3(0, 1, 0), new T3.Vector3(0, st.py, 0)); if (!a) return; const c = { x: a.x + st.dx, z: a.z + st.dz }, gap = i => toWall(c, i, D)[1]; let w = o.wall; for (let i = 0; i < 4; i++) if (gap(i) < gap(w) - 12 && gap(i) < o.d / 2 + 12) w = i;
      const [u, v] = toWall(c, w, D); o.wall = w; o.off = snap(u - o.w / 2, wallLen(D, w) - o.w); o.dist = snap(v - o.d / 2, (w % 2 ? D.L : D.W) - o.d);
    }
    st.kids?.(); place(o);
  });
  const end = e => {
    if (!pts.delete(e.pointerId)) return; const s = st; if (s?.kind === 'zoom') { if (!pts.size) st = null; return; } st = null; if (!s) return;
    if (s.kind !== 'turn' && s.mv) return V.onMove(s.o.id, s.o); if (!s.mv && e.type === 'pointerup' && s.hit) V.onPick(s.hit);
  };
  el.addEventListener('pointerup', end); el.addEventListener('pointercancel', end);
  el.addEventListener('wheel', e => { e.preventDefault(); zoom(Math.exp(clampN(e.deltaY, -60, 60) * .004)); }, { passive: false });
  return V = { el, update, size, render, onPick, onMove, reset, zoom, cam, get groups() { return groups; } };
}
g.Plan = { HOST, nooks, nookAt, solids, ATT, HOSTS, SIDES, NSIDES, TONES, ledCol, locate, attach, carry, modes, hangs, shelvesOf, TYPES, SURF, newLay, dims, aabb, wallLen, lay, best, fitAll, fitSurf, drainOf, fallOf, opName, GEN, SHAPES, polyOf, isProf, profSide, genFaces, rectsOf, seams, floorSeams, align, build, count, pack, paint, draw2d, view3d, fmt, r1, setOnImg: f => onImg = f };
})(typeof window === 'undefined' ? globalThis : window);
