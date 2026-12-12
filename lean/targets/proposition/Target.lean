import Mathlib

abbrev TomonPoint := ℝ × ℝ

def TomonInBox (a b x : TomonPoint) : Prop :=
  min a.1 b.1 ≤ x.1 ∧ x.1 ≤ max a.1 b.1 ∧
  min a.2 b.2 ≤ x.2 ∧ x.2 ≤ max a.2 b.2

def TomonBoxAdj {n : ℕ} (p : Fin n → TomonPoint) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ a, a ≠ i → a ≠ j → ¬ TomonInBox (p i) (p j) (p a)

def TomonComparable (flipped : Bool) (a b : TomonPoint) : Prop :=
  a.1 ≤ b.1 ∧ if flipped then b.2 ≤ a.2 else a.2 ≤ b.2

def TomonIsCover {n : ℕ} (flipped : Bool) (p : Fin n → TomonPoint) (i j : Fin n) : Prop :=
  i ≠ j ∧ TomonComparable flipped (p i) (p j) ∧
    ∀ a, a ≠ i → a ≠ j → ¬ (TomonComparable flipped (p i) (p a) ∧ TomonComparable flipped (p a) (p j))

def TomonHasseAdj {n : ℕ} (flipped : Bool) (p : Fin n → TomonPoint) (i j : Fin n) : Prop :=
  TomonIsCover flipped p i j ∨ TomonIsCover flipped p j i

def TomonHasseUnion : Prop :=
  ∀ (n : ℕ) (p : Fin n → TomonPoint), Function.Injective p →
    ∀ i j, TomonBoxAdj p i j ↔ TomonHasseAdj false p i j ∨ TomonHasseAdj true p i j

def wishpool_target_prop : Prop := TomonHasseUnion
