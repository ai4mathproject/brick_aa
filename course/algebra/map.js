// Coordinates are [horizontal position, prerequisite layer] in the studio map.
export const algebraGraph = {
  width: 172,
  nodes: {
    'algebra-functions': [240, 0], 'algebra-operations': [126, 1],
    'algebra-group': [126, 2], 'algebra-cyclic': [126, 3],
    'algebra-cosets': [126, 4], 'algebra-fibers': [354, 4],
    'algebra-lagrange': [126, 5], 'algebra-hom': [354, 5],
    'algebra-actions': [126, 6], 'algebra-isomorphism': [354, 6],
    'algebra-orbit': [126, 7], 'algebra-counting': [126, 8],
    'algebra-conjugation': [240, 9],
  },
  edges: [
    ['algebra-functions', 'algebra-operations'], ['algebra-functions', 'algebra-fibers', 'right'],
    ['algebra-operations', 'algebra-group'], ['algebra-group', 'algebra-cyclic'],
    ['algebra-cyclic', 'algebra-cosets'], ['algebra-cosets', 'algebra-lagrange'],
    ['algebra-cosets', 'algebra-hom'], ['algebra-fibers', 'algebra-hom'],
    ['algebra-hom', 'algebra-isomorphism'], ['algebra-lagrange', 'algebra-actions'],
    ['algebra-actions', 'algebra-orbit'], ['algebra-orbit', 'algebra-counting'],
    ['algebra-counting', 'algebra-conjugation'], ['algebra-hom', 'algebra-conjugation', 'right'],
  ],
};
