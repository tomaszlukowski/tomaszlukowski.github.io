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
for (const svg of document.querySelectorAll('.plot svg')) {
  // one Tab stop per chart; the arrow keys move between its marks
  const marks = [...svg.querySelectorAll('.mark')];
  const stop = el => { for (const m of marks) m.setAttribute('tabindex', m === el ? 0 : -1); };
  stop(marks.at(-1)); // the newest
  svg.setAttribute('aria-description', 'Use the arrow keys to move between the marks');
  svg.addEventListener('focusin', e => { const el = e.target.closest('.mark'); if (el) stop(el); });
  svg.addEventListener('keydown', e => {
    const i = marks.indexOf(e.target.closest('.mark'));
    const to = { ArrowRight: i + 1, ArrowDown: i + 1, ArrowLeft: i - 1, ArrowUp: i - 1, Home: 0, End: marks.length - 1 }[e.key];
    if (i < 0 || to === undefined || e.ctrlKey || e.metaKey || e.altKey) return;
    e.preventDefault();
    marks[Math.max(0, Math.min(to, marks.length - 1))].focus();
  });
}
for (const plot of document.querySelectorAll('.plot')) {
  // charts wider than the screen start at the newest years and fade where they are cut
  const fade = () => {
    plot.classList.toggle('more-left', plot.scrollLeft > 2);
    plot.classList.toggle('more-right', plot.scrollLeft + plot.clientWidth < plot.scrollWidth - 2);
  };
  plot.scrollLeft = plot.scrollWidth;
  plot.addEventListener('scroll', fade, { passive: true });
  new ResizeObserver(fade).observe(plot);
}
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
addEventListener('scroll', () => { const el = document.activeElement; if (!tip.hidden && el?.matches('.mark:focus-visible')) showAt(el); else hide(); }, { capture: true, passive: true }); // capture: also when a chart is swiped

const copy = document.getElementById('copy-bib');
copy?.addEventListener('click', async () => {
  const pre = document.getElementById('bib'), note = document.getElementById('bib-note');
  try {
    await navigator.clipboard.writeText(pre.textContent + '\n');
    note.textContent = 'Copied';
    setTimeout(() => { note.textContent = ''; }, 2500);
  } catch {
    pre.hidden = false;
    getSelection().selectAllChildren(pre);
    note.textContent = 'Your browser did not allow copying. Select and copy the text below.';
  }
});
