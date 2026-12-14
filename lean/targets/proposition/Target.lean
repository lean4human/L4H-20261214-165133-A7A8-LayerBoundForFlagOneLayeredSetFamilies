import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m r N : ℕ) (layers : Fin (N + 1) → Finset (Finset (Fin m))),
    let occursInLayer (S : Finset (Fin m)) (i : Fin (N + 1)) : Prop :=
      ∃ F ∈ layers i, S ⊆ F
    let shareMember (u v : Fin m) : Prop :=
      ∃ (i : Fin (N + 1)) (F : Finset (Fin m)), F ∈ layers i ∧ u ∈ F ∧ v ∈ F
    1 ≤ r →
    r ≤ m →
    (∀ i, (layers i).Nonempty) →
    (∀ (i : Fin (N + 1)) (F : Finset (Fin m)), F ∈ layers i → F.card = r) →
    (∀ (i j : Fin (N + 1)) (F : Finset (Fin m)),
      F ∈ layers i → F ∈ layers j → i = j) →
    (∀ (S : Finset (Fin m)) (i j k : Fin (N + 1)),
      S.Nonempty → i ≤ j → j ≤ k →
        occursInLayer S i → occursInLayer S k → occursInLayer S j) →
    (∀ (i : Fin (N + 1)) (F : Finset (Fin m)), F ∈ layers i →
      ¬ ∃ C : Finset (Fin m), F ⊆ C ∧ C.card = r + 1 ∧
        (∀ u ∈ C, ∀ v ∈ C, u ≠ v → shareMember u v)) →
    N + 1 ≤ m - r + 1
