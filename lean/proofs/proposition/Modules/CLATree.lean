import CLATreeLow

namespace C207
open Finset
open scoped Classical

variable {R : Type*} [CommRing R] {w : List ℕ} {x a j : ℕ}

theorem legalA_high (hx : top w < x) : legal false w x := by
  rw [legal,List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h := le_top (List.getElem_mem hj)
  simp only [bad, Bool.false_eq_true, ite_false]
  omega

theorem legalA_new (hx : top w < x) : legal false (x :: w) a ↔ legal false w a := by
  rw [legalA_cons]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro t ht
  have := le_top ht
  simp only [bad,Bool.false_eq_true,ite_false]
  omega

theorem flagA_high (hj : 0 < j) : flag false ((top w+j) :: w) = 1 := by
  have hx : top w < top w + j := by omega
  rw [flag,topA_cons,max_eq_left hx.le,ite_eq_left ((legalA_new hx).mpr (legalA_high hx))]

theorem sitesA_high (hx : top w < x) :
    sites false (x :: w) = insert x (sites false w ∪ Ioo (top w) x) := by
  ext a
  rw [mem_siteA,topA_cons,max_eq_left hx.le,legalA_new hx,mem_insert,mem_union,
    mem_siteA,mem_Ioo]
  constructor
  · rintro ⟨ha,hl⟩
    by_cases h : a ≤ top w
    · exact Or.inr (Or.inl ⟨h,hl⟩)
    rcases ha.eq_or_lt with he|he
    · exact Or.inl he
    exact Or.inr (Or.inr ⟨lt_of_not_ge h,he⟩)
  · rintro (rfl | ⟨hle,hl⟩ | ⟨ha,hb⟩)
    · exact ⟨le_rfl,legalA_high hx⟩
    · exact ⟨hle.trans hx.le,hl⟩
    exact ⟨hb.le,legalA_high ha⟩

private theorem aboveA_high (hx : top w < x) (a : ℕ) :
    aboveA (x :: w) a =
      aboveA w a ∪ (Ioo (top w) x).filter (a < ·) := by
  ext b
  simp only [aboveA,sitesA_high hx,mem_filter,mem_insert,mem_union,mem_Ioo,List.mem_cons]
  constructor
  · rintro ⟨h,ha,hn⟩
    rcases h with rfl | hb | hb
    · exact False.elim (hn (Or.inl rfl))
    · exact Or.inl ⟨hb,ha,fun hw => hn (Or.inr hw)⟩
    exact Or.inr ⟨hb,ha⟩
  · rintro (⟨hb,ha,hn⟩ | ⟨⟨ht,hl⟩,ha⟩)
    · exact ⟨Or.inr (Or.inl hb),ha,fun h => h.elim
        ((lt_of_le_of_lt (mem_siteA.mp hb).1 hx).ne) hn⟩
    exact ⟨Or.inr (Or.inr ⟨ht,hl⟩),ha,fun h => h.elim hl.ne
      (fun hw => ht.not_ge (le_top hw))⟩

private theorem disjointA_high (w : List ℕ) (x : ℕ) :
    Disjoint (sites false w) (Ioo (top w) x) :=
  disjoint_left.mpr fun _ ha hb => (mem_Ioo.mp hb).1.not_ge (mem_siteA.mp ha).1

private theorem aboveA_old (hx : top w < x) (ha : a ∈ sites false w) :
    (aboveA (x :: w) a).card = (Ioo (top w) x).card + (aboveA w a).card := by
  have h : ∀ b ∈ Ioo (top w) x, a < b :=
    fun _ hb => lt_of_le_of_lt (mem_siteA.mp ha).1 (mem_Ioo.mp hb).1
  have hd : Disjoint (aboveA w a) (Ioo (top w) x) :=
    (disjointA_high w x).mono_left (fun _ hh => (mem_filter.mp hh).1)
  rw [aboveA_high hx,filter_true_of_mem h,card_union_of_disjoint hd,add_comm]

private theorem aboveA_between (hx : top w < x) (ha : top w < a) :
    aboveA (x :: w) a = (Ioo (top w) x).filter (a < ·) := by
  have h : aboveA w a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨h1,h2,_⟩ := mem_filter.mp hb
    exact (ha.trans h2).not_ge (mem_siteA.mp h1).1
  rw [aboveA_high hx,h,empty_union]

private theorem tA_above (hx : top w < x) (y : R) :
    tA (x :: w) y = y^(Ioo (top w) x).card * tA w y +
      (∑ i ∈ range (Ioo (top w) x).card, y^i) + 1 := by
  have hn : x ∉ sites false w ∪ Ioo (top w) x := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hx.not_ge (mem_siteA.mp h).1
    exact (mem_Ioo.mp h).2.false
  have he : aboveA (x :: w) x = ∅ := by
    rw [aboveA_between hx hx]
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact (mem_Ioo.mp (mem_filter.mp hb).1).2.not_ge (mem_filter.mp hb).2.le
  rw [tA,sitesA_high hx,sum_insert hn,sum_union (disjointA_high w x),he,
      card_empty,pow_zero,add_comm,← rankA_gt,tA,mul_sum]
  refine congrArg (· + 1) (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_))
  · intro a ha
    rw [aboveA_old hx ha,pow_add]
  · intro a ha
    rw [aboveA_between hx (mem_Ioo.mp ha).1]

theorem tA_high (hj : 0 < j) (y : R) :
    tA ((top w + j) :: w) y = y^(j-1) * tA w y + (∑ i ∈ range (j-1), y^i) + 1 := by
  have hx : top w < top w + j := by omega
  have hc : (Ioo (top w) (top w+j)).card = j-1 := by rw [Nat.card_Ioo]; omega
  rw [tA_above hx,hc]

end C207
