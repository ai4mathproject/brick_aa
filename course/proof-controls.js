import {msg} from '../i18n/ui.js';

export function witnessInput(doc, previous, label, onChange, live) {
  const input=doc.createElement('input');
  input.type='text';
  input.className='argument witness-input';
  input.autocomplete='off';
  input.spellcheck=false;
  input.placeholder=msg('填写你选择的见证','Enter your witness');
  input.setAttribute('aria-label',label+' · '+input.placeholder);
  input.value=previous || '';
  const commit=()=>{
    const value=input.value.trim();
    if (!live && !value) { input.value=previous; return; }
    onChange(value,true);
  };
  // The toolbox previews each keystroke. In an existing brick, commit on
  // change so that repainting its row does not interrupt text entry.
  input.addEventListener(live?'input':'change',commit);
  input.addEventListener('keydown',event=>{
    if(event.key==='Enter' && !event.isComposing) {
      event.preventDefault();
      if(!live) input.blur();
    }
  });
  return input;
}

export function showLessonTools(declaration,level) {
  let note=declaration.parentElement.querySelector('[data-lesson-tools]');
  if(!note) {
    note=declaration.ownerDocument.createElement('p');
    note.dataset.lessonTools='';
    note.className='lesson-tools';
    declaration.after(note);
  }
  const ops=level.proofPolicy?.tactics;
  note.hidden=!ops?.length;
  if(ops?.length) note.textContent=msg('本关可用 tactic：','Available tactics: ')+ops.join(', ');
}
