import CLTotal

namespace C207.BTree

open Finset
open scoped Classical
noncomputable section

def lower (w : List ℕ) := (range (top w)).filter (legal true w)

def start (w : List ℕ) := top w + 1 - flag true w

theorem legal_cons {w : List ℕ} {x y : ℕ} :
    legal true (x :: w) y ↔ (∀ a ∈ w, ¬ bad true a x y) ∧ legal true w y :=
  List.pairwise_cons

theorem above {w : List ℕ} {x : ℕ} (h : ∀ a ∈ w, a < x) : legal true w x := by
  rw [legal, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h w[j] (List.getElem_mem hj)
  simp only [bad, ↓reduceIte]
  omega

theorem gap {w : List ℕ} {x y m : ℕ} (hx : legal true w x)
    (hm : m ∈ w) (hxy : x < y) (hym : y < m) : y ∉ w := by
  intro hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [legal, List.pairwise_iff_getElem] at hx
  rcases lt_trichotomy i j with h|rfl|h
  · exact hx i j hi hj h (Or.inr (Or.inr (by simpa using And.intro hxy (hxy.trans hym))))
  · omega
  · exact hx j i hj hi h (Or.inr (Or.inr (by simpa using And.intro (hxy.trans hym) hxy)))

theorem upwards {w : List ℕ} {x y m : ℕ} (hx : legal true w x)
    (hm : m ∈ w) (hxy : x ≤ y) (hym : y < m) : legal true w y := by
  rcases hxy.eq_or_lt with rfl|h
  · exact hx
  have hy := gap hx hm h hym
  rw [legal, List.pairwise_iff_getElem] at hx ⊢
  intro i j hi hj hij
  have hbad := hx i j hi hj hij
  have hne : w[j] ≠ y := fun he => hy (he ▸ List.getElem_mem hj)
  simp only [bad, ↓reduceIte] at hbad ⊢
  omega

variable {w : List ℕ} {a : ℕ}

theorem start_le : top w ≤ start w ∧ start w ≤ top w + 1 := by
  unfold start flag
  split <;> omega

theorem mem_lower : a ∈ lower w ↔ a < top w ∧ legal true w a := by
  simp [lower]

theorem lo_iff (ht : top w ≤ a) : legal true w a ↔ start w ≤ a := by
  rcases ht.eq_or_lt with rfl|h
  · unfold start flag
    split <;> simp_all
  · exact iff_of_true (above fun _ hc => lt_of_le_of_lt (le_top hc) h)
      (le_trans start_le.2 h)

theorem lower_interval (hm : top w ∈ w) :
    ∃ k ≤ top w, lower w = Ico k (top w) := by
  by_cases h : (lower w).Nonempty
  · let k := (lower w).min' h
    have hk : k ∈ lower w := min'_mem _ _
    obtain ⟨hk1,hk2⟩ := mem_lower.mp hk
    refine ⟨k, hk1.le, ?_⟩
    ext i
    exact ⟨fun hi => mem_Ico.mpr ⟨min'_le _ _ hi,(mem_lower.mp hi).1⟩,
      fun hi => mem_lower.mpr ⟨(mem_Ico.mp hi).2, upwards hk2 hm
        (mem_Ico.mp hi).1 (mem_Ico.mp hi).2⟩⟩
  · exact ⟨top w, le_rfl, by simp [not_nonempty_iff_eq_empty.mp h]⟩

theorem low_step (hbound : top w ≤ w.length) (hm : top w ∈ w) (ha : a ∈ lower w) :
    slack (a :: w) = slack w + 1 ∧ flag true (a :: w) = 0 ∧
    (lower (a :: w)).card = top w - a := by
  obtain ⟨hlt,hl⟩ := mem_lower.mp ha
  have ht : top (a :: w) = top w := max_eq_right hlt.le
  have hlen : top w ≤ w.length → slack (a :: w) = slack w + 1 := by
    simp only [slack, ht, List.length_cons]
    omega
  have hb : ¬legal true (a :: w) (top w) :=
    fun h => (legal_cons.mp h).1 _ hm (Or.inl ⟨hlt,rfl⟩)
  have e : lower (a :: w) = Ico a (top w) := by
    ext i
    rw [mem_lower, ht, legal_cons, mem_Ico]
    constructor
    · rintro ⟨hi, h, _⟩
      have := h _ hm
      simp only [bad, ↓reduceIte] at this
      omega
    · rintro ⟨hai,hi⟩
      refine ⟨hi, ?_, upwards hl hm hai hi⟩
      intro c hc
      have hne : c = i → a < c → False := by
        rintro rfl hac
        exact gap hl hm hac hi hc
      simp only [bad, ↓reduceIte]
      rintro (⟨hac, hic⟩ | h)
      · exact hne hic.symm hac
      · omega
  exact ⟨hlen hbound, by simp [flag, ht, hb], by rw [e, Nat.card_Ico]⟩

theorem high_step (hm : top w ∈ w) (ha : start w ≤ a) :
    slack (a :: w) = w.length + 1 - a ∧ flag true (a :: w) = 1 ∧
    (lower (a :: w)).card = a - start w := by
  have hta := le_trans start_le.1 ha
  have ht : top (a :: w) = a := max_eq_left hta
  have hb : legal true (a :: w) a := by
    refine legal_cons.mpr ⟨?_, (lo_iff hta).mpr ha⟩
    intro c hc
    simp only [bad, ↓reduceIte]
    omega
  have e : lower (a :: w) = Ico (start w) a := by
    ext i
    rw [mem_lower, ht, legal_cons, mem_Ico]
    constructor
    · rintro ⟨hi, h, hl⟩
      have := h _ hm
      simp only [bad, ↓reduceIte] at this
      exact ⟨(lo_iff (by omega : top w ≤ i)).mp hl,hi⟩
    · rintro ⟨hai,hi⟩
      have hti := le_trans start_le.1 hai
      refine ⟨hi, ?_, (lo_iff hti).mpr hai⟩
      intro c hc
      have := le_top hc
      simp only [bad, ↓reduceIte]
      omega
  exact ⟨by simp [slack, ht], by simp [flag, ht, hb], by rw [e, Nat.card_Ico]⟩

theorem split_choices (hl : top w < w.length) :
    choices true w = lower w ∪ Ico (start w) (w.length + 1) := by
  ext i
  rw [choices, mem_filter, mem_range, mem_union, mem_lower, mem_Ico]
  have hs : top w ≤ start w := start_le.1
  rcases lt_or_ge i (top w) with hi|hi
  · exact ⟨fun h => Or.inl ⟨hi,h.2⟩, fun h => by
      rcases h with h|h
      · exact ⟨by omega,h.2⟩
      · omega⟩
  · rw [lo_iff hi]
    omega

end
end C207.BTree
