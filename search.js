// Search and topic filter of the list of papers. Both are kept in the address, so that
// going back restores them and the home page can link to the papers of a topic.
const plain = s => s.toLowerCase().replace(/ł/g, 'l').normalize('NFD').replace(/[\u0300-\u036f]/g, '');
const byId = id => document.getElementById(id);
const q = byId('q'), topic = byId('topic'), found = byId('found'), clear = byId('clear');
const items = [...document.querySelectorAll('.papers li')].map(el => [el, plain(
  [...el.querySelectorAll('.title, .authors, .meta')].map(e => e.textContent).join(' ') + ' ' + el.dataset.search)]);
// a pasted arXiv link or a number with a version finds the paper as well
const query = s => plain(s).replace(/\S*arxiv\.org\/\w+\//g, '').replace(/(\d{4}\.\d{4,5})(v\d+)?(\.pdf)?(?=[\s?#]|$)\S*/g, '$1').trim();
let saving;
function update() {
  const words = query(q.value).split(/\s+/);
  let n = 0;
  for (const [el, text] of items) {
    el.hidden = !(words.every(w => text.includes(w)) && (!topic.value || el.dataset.topics.split(' ').includes(topic.value)));
    if (!el.hidden) n++;
  }
  for (const s of document.querySelectorAll('.year')) s.hidden = !s.querySelector('li:not([hidden])');
  const filtered = q.value.trim() || topic.value;
  clear.hidden = !filtered;
  found.textContent = !filtered ? `${items.length} papers` : n ? `${n} of ${items.length} papers`
    : `No papers match${q.value.trim() ? ` “${q.value.trim()}”` : ''}${topic.value ? ` in ${topic.selectedOptions[0].text}` : ''}. Try a co-author, a topic, a year or an arXiv number.`;
  // browsers limit how often the address may change, so wait for a pause in typing
  clearTimeout(saving);
  saving = setTimeout(() => {
    const params = new URLSearchParams();
    if (q.value.trim()) params.set('q', q.value.trim());
    if (topic.value) params.set('topic', topic.value);
    history.replaceState(null, '', location.pathname + (params.size ? `?${params}` : '') + location.hash);
  }, 200);
}
const start = new URLSearchParams(location.search);
q.value = start.get('q') || '';
topic.value = start.get('topic') || '';
if (topic.selectedIndex < 0) topic.value = '';
document.querySelector('.filter').hidden = false;
q.addEventListener('input', update); topic.addEventListener('change', update);
clear.addEventListener('click', () => { q.value = topic.value = ''; update(); q.focus(); });
update();
