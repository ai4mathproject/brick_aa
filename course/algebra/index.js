import { basicLevels } from './basics.js';
import { operationLevels, groupLevels, fiberLevels } from './foundations.js';
import { cyclicLevels } from './cyclic.js';
import { cosetLevels, homLevels } from './quotients.js';
import { isomorphismLevels } from './isomorphism.js';
import { actionLevels } from './actions.js';

// Revisit partitions after concrete cosets so that the quotient construction
// is fresh when students build the first isomorphism theorem.
export const algebraLevels = [
  ...basicLevels, ...operationLevels, ...groupLevels, ...cyclicLevels, ...cosetLevels,
  ...fiberLevels, ...homLevels, ...isomorphismLevels, ...actionLevels,
];
