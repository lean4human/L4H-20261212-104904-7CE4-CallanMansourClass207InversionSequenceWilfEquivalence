import CLBase

namespace C207
namespace Bridge
open scoped Classical
noncomputable section

abbrev Seq (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

variable {n : ℕ}

def truncateSeq (e : Seq (n+1)) : Seq n := fun i => e i.castSucc

def encode : {n : ℕ} → Seq n → List ℕ
  | 0, _ => []
  | n+1, e => (e (Fin.last n)).val :: encode (truncateSeq e)

theorem len_encode (e : Seq n) : (encode e).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encode,ih]

theorem encode_injective : Function.Injective (@encode n) := by
  induction n with
  | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    intro e f h
    simp only [encode] at h
    obtain ⟨h1,h2⟩ := List.cons.inj h
    funext i
    cases i using Fin.lastCases with
    | last => exact Fin.ext h1
    | cast i => exact congrFun (ih h2) i

theorem encode_add (e : Seq n) (x : ℕ) (hx : x < n+1) :
    ∃ f : Seq (n+1), encode f = x :: encode e := by
  let f : Seq (n+1) := Fin.lastCases (motive := fun i => Fin (i.val+1)) ⟨x,hx⟩ e
  have hp : truncateSeq f = e := by
    funext i
    simp [truncateSeq,f]
  exact ⟨f,by rw [encode,hp]; simp [f]⟩

theorem mem_encode (e : Seq n) (x : ℕ) :
    x ∈ encode e ↔ ∃ i : Fin n, (e i).val = x := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨i,hi⟩)
      · exact ⟨_,rfl⟩
      · exact ⟨i.castSucc,hi⟩
    · rintro ⟨i,hi⟩
      cases i using Fin.lastCases with
      | last => exact .inl hi.symm
      | cast i => exact .inr ⟨i,hi⟩

theorem legal_encode (b : Bool) (e : Seq n) (x : ℕ) :
    legal b (encode e) x ↔
      ∀ i j : Fin n, i < j → ¬ bad b (e i).val (e j).val x := by
  induction n with
  | zero => simp [legal,encode]
  | succ n ih =>
    rw [encode,legal,List.pairwise_cons]
    constructor
    · rintro ⟨hl,hr⟩ i j hij
      cases j using Fin.lastCases with
      | last =>
        cases i using Fin.lastCases with
        | last => exact False.elim (lt_irrefl _ hij)
        | cast i => exact hl _ ((mem_encode _ _).mpr ⟨i,rfl⟩)
      | cast j =>
        cases i using Fin.lastCases with
        | last => exact False.elim (not_lt_of_ge (Fin.le_last _) hij)
        | cast i => exact (ih _).mp hr i j hij
    · intro h
      constructor
      · intro y hy
        obtain ⟨i,rfl⟩ := (mem_encode _ _).mp hy
        exact h i.castSucc (Fin.last n) (Fin.castSucc_lt_last _)
      · exact (ih _).mpr fun i j hij => h i.castSucc j.castSucc hij

def clean (b : Bool) (e : Seq n) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ bad b (e i).val (e j).val (e k).val

theorem clean_succ (b : Bool) (e : Seq (n+1)) :
    clean b e ↔ clean b (truncateSeq e) ∧ legal b (encode (truncateSeq e)) (e (Fin.last n)).val := by
  rw [legal_encode]
  constructor
  · intro h
    exact ⟨fun i j k hij hjk => h i.castSucc j.castSucc k.castSucc hij hjk,
      fun i j hij => h i.castSucc j.castSucc _ hij (Fin.castSucc_lt_last j)⟩
  · rintro ⟨h,g⟩ i j k hij hjk
    cases i using Fin.lastCases with
    | last => exact False.elim (not_lt_of_ge (Fin.le_last _) hij)
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last _) hjk)
      | cast j =>
        cases k using Fin.lastCases with
        | last => exact g i j hij
        | cast k => exact h i j k hij hjk

theorem mem_cons (b : Bool) (w : List ℕ) (x : ℕ) :
    x :: w ∈ words b (n+1) ↔ w ∈ words b n ∧ x ∈ choices b w := by
  rw [words,Finset.mem_biUnion]
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact ⟨hv,hy⟩
  · exact fun h => ⟨w,h.1,Finset.mem_image.mpr ⟨x,h.2,rfl⟩⟩

theorem encode_clean (b : Bool) (e : Seq n) : encode e ∈ words b n ↔ clean b e := by
  induction n with
  | zero => simp [encode,words,clean]
  | succ n ih =>
    rw [encode,mem_cons,ih,clean_succ,choices,Finset.mem_filter,Finset.mem_range,len_encode]
    exact and_congr_right fun _ => and_iff_right (e (Fin.last n)).isLt

theorem words_encoded (b : Bool) (w : List ℕ) (hw : w ∈ words b n) :
    ∃ e : Seq n, encode e = w := by
  induction n generalizing w with
  | zero =>
    have h : w = [] := by simpa [words] using hw
    exact ⟨fun i => Fin.elim0 i,by simp [encode,h]⟩
  | succ n ih =>
    rw [words,Finset.mem_biUnion] at hw
    obtain ⟨v,hv,hw⟩ := hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨e,rfl⟩ := ih v hv
    rw [choices,Finset.mem_filter,Finset.mem_range,len_encode] at hx
    exact encode_add e x hx.1

theorem count_clean (b : Bool) (n : ℕ) :
    Nat.card {e : Seq n // clean b e} = (words b n).card := by
  let f : {e : Seq n // clean b e} → ↥(words b n) :=
    fun e => ⟨encode e.val,(encode_clean b _).mpr e.property⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => Subtype.ext (encode_injective (congrArg Subtype.val h))
    · rintro ⟨w,hw⟩
      obtain ⟨e,rfl⟩ := words_encoded b w hw
      exact ⟨⟨e,(encode_clean b _).mp hw⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card,Fintype.card_coe]

def pats : Bool → List (Fin 3 → ℕ)
  | false => [![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![2, 0, 1]]
  | true => [![1, 0, 1], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]]

def pair (x y i j : ℕ) := (x < y ↔ i < j) ∧ (x = y ↔ i = j)

def matchesAt (w p : Fin 3 → ℕ) := ∀ i j, pair (w i) (w j) (p i) (p j)

theorem pair_swap {x y i j : ℕ} (h : pair x y i j) : pair y x j i := by
  unfold pair at *
  omega

theorem matches_iff (w p : Fin 3 → ℕ) :
    matchesAt w p ↔ pair (w 0) (w 1) (p 0) (p 1) ∧
      pair (w 0) (w 2) (p 0) (p 2) ∧ pair (w 1) (w 2) (p 1) (p 2) := by
  constructor
  · exact fun h => ⟨h 0 1,h 0 2,h 1 2⟩
  · rintro ⟨h1,h2,h3⟩ i j
    have hr : ∀ i, pair (w i) (w i) (p i) (p i) := fun _ => by simp [pair]
    fin_cases i <;> fin_cases j <;>
      first | exact hr _ | exact h1 | exact h2 | exact h3 | exact pair_swap h1 |
        exact pair_swap h2 | exact pair_swap h3

theorem bad_iff (b : Bool) (w : Fin 3 → ℕ) :
    bad b (w 0) (w 1) (w 2) ↔ ∃ p ∈ pats b, matchesAt w p := by
  cases b <;> simp [pats,bad,matches_iff,pair] <;> omega

def occurs (e : Seq n) (p : Fin 3 → ℕ) :=
  ∃ f : Fin 3 → Fin n, StrictMono f ∧ matchesAt (fun a => (e (f a)).val) p

theorem avoids_iff (b : Bool) (e : Seq n) :
    (∀ p ∈ pats b, ¬ occurs e p) ↔ clean b e := by
  constructor
  · intro h i j k hij hjk hb
    let f : Fin 3 → Fin n := ![i,j,k]
    have hm : StrictMono f := by
      intro a c h
      fin_cases a <;> fin_cases c <;>
        first | exact hij | exact hjk | exact lt_trans hij hjk | exact False.elim ((by decide : ¬ _) h)
    obtain ⟨p,hp,hh⟩ := (bad_iff b (fun a => (e (f a)).val)).mp hb
    exact h p hp ⟨f,hm,hh⟩
  · rintro h p hp ⟨f,hm,hh⟩
    exact h (f 0) (f 1) (f 2) (hm (by decide)) (hm (by decide))
      ((bad_iff b (fun a => (e (f a)).val)).mpr ⟨p,hp,hh⟩)

theorem count_avoids (b : Bool) (n : ℕ) :
    Nat.card {e : Seq n // ∀ p ∈ pats b, ¬ occurs e p} = (words b n).card := by
  exact (Nat.card_congr (Equiv.subtypeEquivRight (avoids_iff b))).trans (count_clean b n)

end
end Bridge

theorem bridge (h : ∀ n : ℕ, (words false (n+1)).card = (words true (n+1)).card) :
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
      count n [![1, 0, 1], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]] := by
  intro occurs count n
  exact (Bridge.count_avoids false (n+1)).trans
    ((h n).trans (Bridge.count_avoids true (n+1)).symm)

end C207
