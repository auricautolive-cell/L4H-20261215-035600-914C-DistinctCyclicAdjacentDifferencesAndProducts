import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (A : Finset ℝ), 3 < A.card → (∀ x ∈ A, x ≠ 0) →
    ¬ (A.card = 4 ∧ ∃ s t : ℝ,
         ∀ x : ℝ, x ∈ A ↔ x = s ∨ x = -s ∨ x = t ∨ x = -t) →
    ∃ a : Fin A.card ≃ {x : ℝ // x ∈ A},
      (Function.Injective fun i : Fin A.card => (a i).val - (a (finRotate A.card i)).val) ∧
      (Function.Injective fun i : Fin A.card => (a i).val * (a (finRotate A.card i)).val)
