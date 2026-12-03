import {ringsWorld, domainWorld} from './rings.js';
import {modRingWorld} from './residue-rings.js';
import {ringMapsWorld} from './ring-maps.js';
import {factorWorld} from './factor-rings.js';
import {primeWorld} from './prime-ideals.js';
import {crtWorld} from './crt.js';
import {polynomialWorld} from './polynomials.js';
import {irreducibleWorld} from './irreducibility.js';
import {fractionWorld} from './fractions.js';
import {vectorWorld} from './vector-spaces.js';
import {moduleWorld} from './modules.js';
import {extensionWorldOne} from './simple-extensions.js';
import {degreeWorld} from './field-degree.js';
import {splittingWorld} from './splitting-fields.js';
import {finiteFieldsWorld} from './finite-fields.js';
import {galoisWorld} from './galois.js';
import {cyclotomicWorld} from './cyclotomic.js';
import {radicalsWorld} from './radicals.js';

import {factorizationWorld} from './factorization.js';

import {smithWorld} from './pid-modules.js';

import {localizationWorld} from './localization.js';

import {noetherWorld} from './noetherian.js';

import {groebnerWorld} from './groebner.js';

import {spectrumWorld} from './spectrum.js';

import {integralWorld} from './integral-closure.js';

import {tensorWorld} from './tensors.js';

import {localGeneratorsWorld} from './local-generators.js';

import {matrixWorld} from './matrix-rings.js';

import {quaternionWorld} from './quaternions.js';

import {simpleWorld} from './simple-modules.js';

import {semisimpleWorld} from './semisimple.js';

import {representationWorld} from './representations.js';

export const laterWorlds = [
  ringsWorld, domainWorld, modRingWorld, ringMapsWorld, factorWorld, primeWorld, crtWorld, polynomialWorld,
  irreducibleWorld, fractionWorld, vectorWorld, moduleWorld, extensionWorldOne, degreeWorld, splittingWorld, finiteFieldsWorld,
  galoisWorld,
  cyclotomicWorld,
  radicalsWorld,
  factorizationWorld,
  smithWorld,
  localizationWorld,
  noetherWorld,
  groebnerWorld,
  spectrumWorld,
  integralWorld,
  tensorWorld,
  localGeneratorsWorld,
  matrixWorld,
  quaternionWorld,
  simpleWorld,
  semisimpleWorld,
  representationWorld,
];
