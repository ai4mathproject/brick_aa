import {algebraWorld} from './lesson.js';

// The course list and prerequisite graph use the same authored world entries.
export function extensionWorld({key, title, description, position, requires, ...content}) {
  const id = 'aa-' + key;
  const [zh, en] = title;
  const [zhIntro, enIntro] = description;
  const [x, y] = position;
  return {
    id, name:key, zh, en, zhIntro, enIntro, x, y, requires,
    levels:algebraWorld({id:'algebra-' + key, title, description, ...content}),
  };
}

export function factsOf(world, ...names) {
  return names.map(name => {
    const fact = world.levels.find(level => level.provedTheorem?.name === name)?.provedTheorem;
    if (!fact) throw new Error('Missing course theorem ' + name + ' in ' + world.name);
    return fact;
  });
}

// Each translation keeps the question, explanation, hint and conclusion together.
export function exercise(zh, en, proof) {
  const [title, intro, hint, takeaway] = zh.map((text, i) => [text, en[i]]);
  return {title, intro, hint, takeaway, ...proof};
}
