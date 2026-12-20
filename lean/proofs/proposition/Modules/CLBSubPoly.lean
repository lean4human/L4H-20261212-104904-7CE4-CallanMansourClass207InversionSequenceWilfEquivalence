import CLBSubBase

namespace C207
open Polynomial Finset
noncomputable section

variable {R : Type*} [CommRing R] {N : ℕ} {q : R}

namespace BSub

theorem inv_poly {P : Polynomial R} (h : ∀ v, (P.eval v)^N = 0) :
    ∃ Q : Polynomial R, ∀ v, Ring.inverse (1 - P.eval v) = Q.eval v := by
  refine ⟨∑ i ∈ range N, P ^ i, fun v => ?_⟩
  have hu : IsUnit (1 - P.eval v) :=
    (show IsNilpotent (P.eval v) from ⟨N, h v⟩).isUnit_one_sub
  apply hu.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ hu, ← coe_evalRingHom]
  simp only [map_sum, map_pow, coe_evalRingHom]
  have hs := mul_geom_sum (P.eval v) N
  rw [h v] at hs
  linear_combination hs

theorem positive {n : ℕ} {w : List ℕ} (hw : w ∈ words true (n+1)) :
    0 < slack w + flag true w - 1 := by
  have hlt := top_lt hw
  have hlen := (word_bounds hw).1
  unfold slack
  by_cases ht : top w = n
  · rw [words, mem_biUnion] at hw
    obtain ⟨u, hu, hh⟩ := hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hh
    have h : flag true (a :: u) = 1 := by
      rw [flag, ht, ite_eq_left]
      refine BTree.legal_cons.mpr ⟨?_, BTree.above (word_bounds hu).2⟩
      intro b hb
      have := (word_bounds hu).2 b hb
      simp only [bad, ↓reduceIte]
      omega
    omega
  · omega

end BSub

theorem yB_one (N : ℕ) (z q : R) : yB N z q 1 = 1 := by
  have h : fB N z 0 = 0 := by
    unfold fB total
    apply sum_eq_zero
    intro i _
    refine mul_eq_zero_of_right _ (sum_eq_zero fun w hw => ?_)
    exact zero_pow (BSub.positive hw).ne'
  simp [yB, xB, h]

theorem yB_poly (hq : q^N = 0) (z : R) :
    ∃ P : Polynomial R, ∀ v, yB N z q v = P.eval v := by
  obtain ⟨Q,hQ⟩ := BSub.inv_poly (N := N) (P := C q * X) (by
    intro v
    simp [mul_pow, hq])
  let U := C (1+q) * (1-X) * Q
  have hu (v : R) : U.eval v = xB q v := by
    have he := hQ v
    simp only [eval_mul, eval_C, eval_X] at he
    simp [U, xB, he]
  refine ⟨1 + fB N (C z) U, fun v => ?_⟩
  simp only [yB, fB, total, ← coe_evalRingHom, map_add, map_one, map_sum,
    map_mul, map_pow]
  simp only [coe_evalRingHom, eval_C, hu]

end
end C207
