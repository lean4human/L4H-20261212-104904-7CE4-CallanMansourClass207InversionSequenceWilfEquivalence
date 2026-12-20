import Target

namespace C207
open Finset
open scoped Classical
noncomputable section

def bad (b : Bool) (a c x : ℕ) : Prop :=
  (c < a ∧ x = a) ∨ (a = c ∧ x < a) ∨
    if b then x < a ∧ x < c else c < a ∧ c ≤ x ∧ x < a

def legal (b : Bool) (w : List ℕ) (x : ℕ) : Prop :=
  w.Pairwise (fun c a => ¬ bad b a c x)

def choices (b : Bool) (w : List ℕ) : Finset ℕ :=
  (range (w.length + 1)).filter (legal b w)

def words (b : Bool) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => (words b n).biUnion fun w => (choices b w).image fun x => x :: w

def top (w : List ℕ) : ℕ := w.foldr max 0

def sites (b : Bool) (w : List ℕ) : Finset ℕ :=
  (range (top w + 1)).filter (legal b w)

def slack (w : List ℕ) := w.length - top w

def flag (b : Bool) (w : List ℕ) : ℕ := if legal b w (top w) then 1 else 0

variable {R : Type*} [CommRing R]

def total (b : Bool) (N : ℕ) (z : R) (f : List ℕ → R) : R :=
  ∑ n ∈ range N, z^(n+1) * ∑ w ∈ words b (n+1), f w

def allCount (b : Bool) (N : ℕ) (z : R) : R :=
  1 + total b N z (fun _ => 1)

end
end C207
