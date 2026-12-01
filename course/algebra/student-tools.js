// Lean Init has Exists.intro. This spelling lets a student choose one witness
// and leaves its defining property as an explicit goal, including for equalities.
export const witnessSyntax = 'local macro "use " w:term : tactic => `(tactic| refine Exists.intro $w ?_)';

export function withWitnessSyntax(source) {
  // Some advanced worlds reuse the environment of an earlier exercise.
  // Introduce the local notation once, before any earlier proof that uses it.
  return [witnessSyntax, ...source.split('\n').filter(line=>line!==witnessSyntax)].join('\n');
}
