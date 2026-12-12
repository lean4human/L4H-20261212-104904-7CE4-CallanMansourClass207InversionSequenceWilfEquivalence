import Mathlib

def wishpool_target_prop : Prop :=
  let occurs := fun (n : ℕ) (e : (i : Fin (n + 1)) → Fin (i.val + 1))
      (p : Fin 3 → ℕ) =>
    ∃ f : Fin 3 → Fin (n + 1), StrictMono f ∧
      ∀ a b : Fin 3,
        ((e (f a)).val < (e (f b)).val ↔ p a < p b) ∧
        ((e (f a)).val = (e (f b)).val ↔ p a = p b)
  let count := fun (n : ℕ) (patterns : List (Fin 3 → ℕ)) =>
    Nat.card {e : ((i : Fin (n + 1)) → Fin (i.val + 1)) //
      ∀ p ∈ patterns, ¬ occurs n e p}
  ∀ n : ℕ,
    count n [![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![2, 0, 1]] =
      count n [![1, 0, 1], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]]
