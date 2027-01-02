// Tooltips and highlighting for the charts, and the BibTeX button
const tip = document.body.appendChild(Object.assign(document.createElement('div'), { id: 'tip', hidden: true }));
tip.setAttribute('role', 'status');
function show(el, x, y) {
  tip.replaceChildren(...el.dataset.tip.split('\n').map((s, i) => Object.assign(document.createElement(i ? 'span' : 'b'), { textContent: s })));
  tip.hidden = false;
  const w = tip.offsetWidth, h = tip.offsetHeight;
  tip.style.left = Math.max(8, Math.min(x + 14, document.documentElement.clientWidth - w - 8)) + 'px';
  tip.style.top = (y + 18 + h > innerHeight ? Math.max(8, y - h - 12) : y + 18) + 'px';
}
function focusOn(el) {
  for (const svg of document.querySelectorAll('svg.net')) {
    const id = el && svg.contains(el) ? el.dataset.id : null, near = new Set([id]);
    svg.classList.toggle('focus', !!id);
    for (const e of svg.querySelectorAll('.edge')) {
      const on = !!id && (e.dataset.a === id || e.dataset.b === id);
      e.classList.toggle('on', on);
      if (on) near.add(e.dataset.a).add(e.dataset.b);
    }
    for (const m of svg.querySelectorAll('.mark')) m.classList.toggle('near', near.has(m.dataset.id));
  }
}
let tapped = null; // mark whose details were opened by touch
const hide = () => { tip.hidden = true; tapped = null; focusOn(null); };
const showAt = el => { const b = el.querySelector('.dot, .hit').getBoundingClientRect(); focusOn(el); show(el, b.right, b.top + b.height / 2); };
const isTouch = e => e.pointerType === 'touch';
for (const el of document.querySelectorAll('.mark')) {
  el.addEventListener('pointerenter', e => { if (isTouch(e)) return; focusOn(el); show(el, e.clientX, e.clientY); });
  el.addEventListener('pointermove', e => { if (!isTouch(e)) show(el, e.clientX, e.clientY); });
  el.addEventListener('pointerleave', e => { if (!isTouch(e)) hide(); });
  el.addEventListener('click', e => {
    if (!isTouch(e) || tapped === el) return;
    e.preventDefault();
    focusOn(el); show(el, e.clientX, e.clientY); tapped = el;
  });
  el.addEventListener('focus', () => showAt(el));
  el.addEventListener('blur', hide);
}
addEventListener('pointerdown', e => { if (isTouch(e) && !e.target.closest?.('.mark')) hide(); });
addEventListener('keydown', e => { if (e.key === 'Escape') hide(); });
// moving to a mark with the keyboard can scroll the page; the details then follow the mark
addEventListener('scroll', () => { const el = document.activeElement; if (!tip.hidden && el?.matches('.mark:focus-visible')) showAt(el); else hide(); }, { passive: true });

const copy = document.getElementById('copy-bib');
copy?.addEventListener('click', async () => {
  const pre = document.getElementById('bib');
  try { await navigator.clipboard.writeText(pre.textContent + '\n'); copy.textContent = 'Copied'; }
  catch { pre.hidden = false; getSelection().selectAllChildren(pre); copy.textContent = 'Press Ctrl+C to copy'; }
  setTimeout(() => { copy.textContent = 'Copy BibTeX'; }, 2500);
});
