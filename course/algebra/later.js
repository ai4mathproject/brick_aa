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

export const laterWorlds = [
  ringsWorld, domainWorld, modRingWorld, ringMapsWorld, factorWorld, primeWorld, crtWorld, polynomialWorld,
  irreducibleWorld, fractionWorld, vectorWorld, moduleWorld, extensionWorldOne, degreeWorld, splittingWorld, finiteFieldsWorld,
  galoisWorld,
  cyclotomicWorld,
  radicalsWorld,
];
