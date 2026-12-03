export const fieldModel = `structure FieldModel where
  values : Type
  laws : Field values
attribute [instance] FieldModel.laws`;

export const embeddingChain = `def chainEmbedding {K L E : Type} [Field K] [Field L] [Field E] (i : RingEmbedding K L)
    (j : RingEmbedding L E) : RingEmbedding K E where
  toFun x := j.toFun (i.toFun x)
  map_add a b := by rw [i.map_add,j.map_add]
  map_mul a b := by rw [i.map_mul,j.map_mul]
  map_one := by rw [i.map_one,j.map_one]
  injective := fun {_ _} h => i.injective (j.injective h)`;

export const cubePolynomial = `abbrev rationalBase : FieldModel := ⟨Rat,inferInstance⟩

def cubicTwo : DenseNonzero Int := .next (-2) (.next 0 (.next 0 (.constant 1 (by decide))))
def cubicOverQ := toRationalPolynomial cubicTwo
theorem cubeTest : EisensteinAt 2 cubicTwo := by
  refine ⟨twoPrime,by decide,?_,by decide⟩
  intro i hi
  change i<3 at hi
  match i with
  | 0 | 1 | 2 => decide
  | n+3 => omega`;
