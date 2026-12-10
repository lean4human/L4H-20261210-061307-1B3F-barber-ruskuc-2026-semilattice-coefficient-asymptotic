import Mathlib

def barberRuskucIsDiagonal {Y : Type} [SemilatticeInf Y]
    (r : Y → Y → Prop) : Prop :=
  (∀ x : Y, r x x) ∧
  (∀ x y u v : Y, r x y → r u v → r (x ⊓ u) (y ⊓ v))

noncomputable def barberRuskucDscCoefficient (Y : Type) [SemilatticeInf Y] : ℚ :=
  (Nat.card {r : Y → Y → Prop // barberRuskucIsDiagonal r ∧ Equivalence r} : ℚ) /
    (Nat.card {r : Y → Y → Prop // barberRuskucIsDiagonal r} : ℚ)

def wishpool_target_prop : Prop :=
  ∀ ε : ℚ, 0 < ε →
    ∃ N : ℕ, ∀ (Y : Type) [SemilatticeInf Y] [Finite Y] [Nonempty Y],
      N ≤ Nat.card Y → barberRuskucDscCoefficient Y < ε
