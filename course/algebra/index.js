import {laterWorlds} from './later.js';
import {freeWordLevels} from './free-words.js';
import {freeAbelianLevels} from './free-abelian.js';
import {binaryOperationLevels} from './binary-operations.js';
import {withWitnessSyntax} from './student-tools.js';
import {squareSylowLevels,squareVertexLevels} from './square-stabilizers.js';
import {cayleyLevels,burnsideLevels} from './burnside.js';
import {assembleCourse} from './catalog.js';
import {tutorialLevels} from './tutorial.js';
import {basicLevels} from './basics.js';
import {operationLevels,groupLevels,fiberLevels} from './foundations.js';
import {groupExampleLevels} from './group-examples.js';
import {residueLevels} from './residues.js';
import {permutationLevels} from './permutations.js';
import {cyclicLevels} from './cyclic.js';
import {dihedralLevels} from './dihedral.js';
import {presentationLevels} from './presentation.js';
import {mapExampleLevels,obstructionLevels} from './structure-examples.js';
import {orderApplicationLevels} from './order-applications.js';
import {cosetLevels,homLevels} from './quotients.js';
import {lagrangeLevels} from './lagrange.js';
import {isomorphismLevels,imageDefinitions} from './isomorphism.js';
import {classificationLevels} from './cyclic-classification.js';
import {actionLessons,countingLevels} from './actions.js';
import {orbitLevels} from './orbit.js';
import {conjugationLevels,conjElementDefinition} from './conjugation.js';
import {orientationLevels} from './orientation.js';
import {centerSubgroupLevels} from './center-subgroup.js';
import {generalQuotientLevels} from './general-quotients.js';
import {towerLevels} from './tower.js';
import {semidirectLevels} from './semidirect.js';
import {finiteTheoremLevels,sylowTheoryLevels} from './finite-theorems.js';

function pick(levels,...numbers) {
  const byNumber=new Map(levels.map(l=>[Number(l.id.split('-').at(-1)),l]));
  return numbers.map(n=>{
    if (!byNumber.has(n)) throw Error('Missing '+levels[0].id+' chapter exercise '+n);
    return byNumber.get(n);
  });
}

// The early image lessons only use the image subtype, not the later kernel
// quotient construction. The first triangle puzzle only needs conjugation of
// an element. Keep unrelated late theorems out of their Lean environments.
import {homPrelude} from './theory.js';
import {sixSymmetries} from './actions.js';
const earlyImage=pick(isomorphismLevels,1,2).map(l=>{
  const prelude=withWitnessSyntax(homPrelude+'\n\n'+imageDefinitions);
  return {...l,prelude,packPrelude:prelude,librarySource:prelude,priorTheorems:[]};
});
const triangleConjugation=withWitnessSyntax(sixSymmetries+'\n\n'+conjElementDefinition);
const triangleStart={...conjugationLevels[0],prelude:triangleConjugation,packPrelude:triangleConjugation,librarySource:triangleConjugation,priorTheorems:[]};
const arithmetic=countingLevels.find(l=>l.provedTheorem?.name==='unique_of_small_cofactor').provedTheorem;
const normality=pick(conjugationLevels,2,3,4,5,6,7).map(l=>{
  const remove=s=>s.replace(arithmetic.source,'');
  return {...l,prelude:remove(l.prelude),packPrelude:remove(l.packPrelude),priorTheorems:l.priorTheorems.filter(f=>f!==arithmetic)};
});

export const algebraLevels=assembleCourse({
  tools:[tutorialLevels[0],...pick(basicLevels,1,2),...tutorialLevels.slice(1)],
  group:[...pick(binaryOperationLevels,1,2),...pick(operationLevels,3),...pick(binaryOperationLevels,3,4,5),
    ...pick(groupExampleLevels,2,1,3),...pick(binaryOperationLevels,6),...pick(operationLevels,4,5),
    ...pick(groupLevels,1,2,3,4,5),...pick(groupExampleLevels,4),...pick(groupLevels,6),...pick(groupExampleLevels,5)],
  cyclic:[...pick(residueLevels,1,2),...pick(fiberLevels,1),...pick(residueLevels,3,4,5,6,7,8,9,10,11),
    ...pick(cyclicLevels,1,2,3,4,5,6),...pick(residueLevels,12,13,14,15,16)],
  permutations:[...pick(operationLevels,1,2),...permutationLevels],
  dihedral:[...dihedralLevels,triangleStart,...pick(countingLevels,4)],
  maps:[...basicLevels.slice(2),...pick(homLevels,1,2),...earlyImage,...mapExampleLevels],
  free:[...freeWordLevels,...presentationLevels],
  freeabelian:freeAbelianLevels,
  cosets:[...pick(cyclicLevels,7,9,8),...cosetLevels,...centerSubgroupLevels],
  lagrange:[...lagrangeLevels,...orderApplicationLevels],
  quotients:[...normality,...pick(homLevels,3,4,5),...orientationLevels,...fiberLevels.slice(1),...obstructionLevels,...generalQuotientLevels],
  isomorphism:[...pick(homLevels,6,7,8),...isomorphismLevels.filter(l=>!earlyImage.some(e=>e.id===l.id)),...classificationLevels],
  tower:towerLevels,
  semidirect:semidirectLevels,
  actions:[...actionLessons,...orbitLevels,...pick(countingLevels,1,2),...squareVertexLevels,...cayleyLevels],
  counting:[...pick(countingLevels,5,3),...burnsideLevels,...finiteTheoremLevels.slice(0,5)],
  sylow:[...finiteTheoremLevels.slice(5),...sylowTheoryLevels,...pick(countingLevels,9,10,6,7,8),...pick(conjugationLevels,8,9),...squareSylowLevels],
  ...Object.fromEntries(laterWorlds.map(world => [world.name, world.levels])),
});
