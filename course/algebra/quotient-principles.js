// Induction on quotient representatives, stated as ordinary inference rules
// so students can select the rule with apply and then introduce representatives.
export const quotientPrinciples = `theorem onRepresentatives {A : Type} {s : Setoid A} {P : Quotient s → Prop}
    (q : Quotient s) (onClass : ∀ a, P (Quotient.mk s a)) : P q :=
  Quotient.inductionOn q onClass

theorem onRepresentativePairs {A B : Type} {s : Setoid A} {t : Setoid B}
    {P : Quotient s → Quotient t → Prop} (q : Quotient s) (v : Quotient t)
    (onClasses : ∀ a b, P (Quotient.mk s a) (Quotient.mk t b)) : P q v :=
  Quotient.inductionOn₂ q v onClasses

theorem descendFrom {A B : Type} (s : Setoid A) (formula : A → B)
    (respects : ∀ x y, s.r x y → formula x = formula y) :
    ∃ F : Quotient s → B, ∀ x, F (Quotient.mk s x) = formula x :=
  ⟨Quotient.lift formula respects, fun _ => rfl⟩`;

export const inclusionPrinciple = `theorem sameSetByInclusions {A : Type} {S T : A → Prop}
    (forward : ∀ x, S x → T x) (backward : ∀ x, T x → S x) : S = T :=
  funext (fun x => propext ⟨forward x, backward x⟩)`;
