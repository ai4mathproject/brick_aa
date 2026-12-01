import { basicLevels } from './basics.js';
import { operationLevels, groupLevels, fiberLevels } from './foundations.js';
import { cyclicLevels } from './cyclic.js';
import { cosetLevels, homLevels } from './quotients.js';
import { isomorphismLevels } from './isomorphism.js';
import { actionLessons, countingLevels } from './actions.js';
import { lagrangeLevels } from './lagrange.js';
import { orbitLevels } from './orbit.js';
import { conjugationLevels } from './conjugation.js';

// Revisit partitions after concrete cosets so that the quotient construction
// is fresh when students build the first isomorphism theorem.
export const algebraLevels = [
  ...basicLevels, ...operationLevels, ...groupLevels, ...cyclicLevels, ...cosetLevels, ...lagrangeLevels,
  ...fiberLevels, ...homLevels, ...isomorphismLevels,
  ...actionLessons, ...orbitLevels, ...countingLevels, ...conjugationLevels,
];
