import CLBase

namespace C207
open Finset

variable {R : Type*} [CommRing R]

theorem rankA_lt (s : Finset ℕ) (y : R) :
    (∑ a ∈ s, y ^ (s.filter (· < a)).card) = ∑ i ∈ range s.card, y^i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    have hfil : (insert a s).filter (· < a) = s := by
      rw [filter_insert]
      simp only [lt_self_iff_false, ↓reduceIte]
      exact filter_true_of_mem ha
    rw [sum_insert hn, hfil, card_insert_of_notMem hn, sum_range_succ, add_comm, ← ih]
    congr 1
    apply sum_congr rfl
    intro b hb
    rw [filter_insert,ite_eq_right (not_lt.mpr (ha b hb).le)]

theorem rankA_gt (s : Finset ℕ) (y : R) :
    (∑ a ∈ s, y ^ (s.filter (a < ·)).card) = ∑ i ∈ range s.card, y^i := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    have hfil : (insert a s).filter (a < ·) = s := by
      rw [filter_insert]
      simp only [lt_self_iff_false, ↓reduceIte]
      exact filter_true_of_mem ha
    rw [sum_insert hn, hfil, card_insert_of_notMem hn, sum_range_succ, add_comm, ← ih]
    congr 1
    apply sum_congr rfl
    intro b hb
    rw [filter_insert,ite_eq_right (not_lt.mpr (ha b hb).le)]

end C207
