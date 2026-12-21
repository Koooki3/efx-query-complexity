/-
  EFXQuery.Common: Shared foundations for EFX Query Complexity (Lean 4.35.0-rc2).

  Contains:
    1. Generic totally ordered commutative additive group `OrderedAddVal α`.
    2. Concrete instances for `Int` (ℤ) and exact rationals `QVal` (ℚ), constructed
       zero-dependency via quotient of `(num : Int, den : Nat, den > 0)`.
    3. List valuation, multiplicity (`countIn`), `sumNat`, `allFin`, `ceilLog2`, `halveIter`.
    4. Valuation-FREE `RawOracle m σ`, `ValidBundle m`, `ExecState σ`, `queryRaw`,
       and separate `OracleSound v orc` predicate so algorithms cannot access `v`.
    5. Deterministic comparison decision tree `AllocCompTree` for F1, F2, F3 lower bounds.
-/

namespace EFXQuery

/-! ## Section 1: Generic Ordered Additive Valuations & Concrete Instances (ℤ, ℚ) -/

class OrderedAddVal (α : Type) where
  zero : α
  add : α → α → α
  sub : α → α → α
  le : α → α → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  sub_add_cancel : ∀ a b, sub (add a b) b = a
  add_sub_cancel : ∀ a b, add (sub a b) b = a
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  le_of_add_le_add_left : ∀ {a b c}, le (add c a) (add c b) → le a b

instance : OrderedAddVal Int where
  zero := 0
  add := (· + ·)
  sub := (· - ·)
  le := (· ≤ ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  add_zero := Int.add_zero
  sub_add_cancel := Int.add_sub_cancel
  add_sub_cancel := Int.sub_add_cancel
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left := fun h c => Int.add_le_add_left h c
  le_of_add_le_add_left := fun h => Int.le_of_add_le_add_left h

/-! ### Exact Rational Numbers `QVal` (ℚ) -/

structure QPre where
  num : Int
  den : Int
  den_pos : 0 < den

private def qEquiv (a b : QPre) : Prop := a.num * b.den = b.num * a.den

private theorem qEquiv_refl (a : QPre) : qEquiv a a := rfl

private theorem qEquiv_symm {a b : QPre} (h : qEquiv a b) : qEquiv b a := h.symm

private theorem qEquiv_trans {a b c : QPre} (h1 : qEquiv a b) (h2 : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at h1 h2 ⊢
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
      _ = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by rw [Int.mul_right_comm]
  have hne : b.den ≠ 0 := by have := b.den_pos; omega
  exact Int.eq_of_mul_eq_mul_right hne hmul

private instance qSetoid : Setoid QPre where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

/-- Exact rational numbers ℚ constructed as `Quotient qSetoid` (zero external dependencies). -/
def QVal : Type := Quotient qSetoid

namespace QVal

def mk (n d : Int) (hd : 0 < d) : QVal := Quotient.mk qSetoid ⟨n, d, hd⟩

def zero : QVal := mk 0 1 (by omega)

private def addPre (a b : QPre) : QPre :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def subPre (a b : QPre) : QPre :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def lePre (a b : QPre) : Prop := a.num * b.den ≤ b.num * a.den

private theorem int_mul_le_of_mul_pos {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y := by
  apply Classical.byContradiction
  intro hnot
  have hlt : y < x := by omega
  have hmul : y * d < x * d := Int.mul_lt_mul_of_pos_right hlt hd
  omega

def add : QVal → QVal → QVal :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (addPre a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    show qEquiv (addPre a₁ b₁) (addPre a₂ b₂)
    change qEquiv a₁ a₂ at ha; change qEquiv b₁ b₂ at hb
    unfold qEquiv at ha hb; unfold qEquiv addPre
    dsimp only
    calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
      _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
            rw [Int.add_mul]
            have t1 : a₁.num * b₁.den * (a₂.den * b₂.den) = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
              rw [Int.mul_assoc, Int.mul_left_comm b₁.den a₂.den b₂.den, ← Int.mul_assoc]
            have t2 : b₁.num * a₁.den * (a₂.den * b₂.den) = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
              rw [Int.mul_assoc, Int.mul_comm a₂.den b₂.den, Int.mul_left_comm a₁.den b₂.den a₂.den, ← Int.mul_assoc]
            rw [t1, t2]
      _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
            rw [ha, hb]
      _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
            rw [Int.add_mul]
            have t1 : a₂.num * b₂.den * (a₁.den * b₁.den) = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by
              rw [Int.mul_assoc, Int.mul_left_comm b₂.den a₁.den b₁.den, Int.mul_comm b₂.den b₁.den, ← Int.mul_assoc]
            have t2 : b₂.num * a₂.den * (a₁.den * b₁.den) = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
              rw [Int.mul_assoc, Int.mul_comm a₁.den b₁.den, Int.mul_left_comm a₂.den b₁.den a₁.den, Int.mul_comm a₂.den a₁.den, ← Int.mul_assoc]
            rw [t1, t2])

def sub : QVal → QVal → QVal :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (subPre a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    show qEquiv (subPre a₁ b₁) (subPre a₂ b₂)
    change qEquiv a₁ a₂ at ha; change qEquiv b₁ b₂ at hb
    unfold qEquiv at ha hb; unfold qEquiv subPre
    dsimp only
    calc (a₁.num * b₁.den - b₁.num * a₁.den) * (a₂.den * b₂.den)
      _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) - (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
            rw [Int.sub_mul]
            have t1 : a₁.num * b₁.den * (a₂.den * b₂.den) = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
              rw [Int.mul_assoc, Int.mul_left_comm b₁.den a₂.den b₂.den, ← Int.mul_assoc]
            have t2 : b₁.num * a₁.den * (a₂.den * b₂.den) = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
              rw [Int.mul_assoc, Int.mul_comm a₂.den b₂.den, Int.mul_left_comm a₁.den b₂.den a₂.den, ← Int.mul_assoc]
            rw [t1, t2]
      _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) - (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
            rw [ha, hb]
      _ = (a₂.num * b₂.den - b₂.num * a₂.den) * (a₁.den * b₁.den) := by
            rw [Int.sub_mul]
            have t1 : a₂.num * b₂.den * (a₁.den * b₁.den) = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by
              rw [Int.mul_assoc, Int.mul_left_comm b₂.den a₁.den b₁.den, Int.mul_comm b₂.den b₁.den, ← Int.mul_assoc]
            have t2 : b₂.num * a₂.den * (a₁.den * b₁.den) = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
              rw [Int.mul_assoc, Int.mul_comm a₁.den b₁.den, Int.mul_left_comm a₂.den b₁.den a₁.den, Int.mul_comm a₂.den a₁.den, ← Int.mul_assoc]
            rw [t1, t2])

def le : QVal → QVal → Prop :=
  Quotient.lift₂ lePre (by
    intro a₁ b₁ a₂ b₂ ha hb
    change qEquiv a₁ a₂ at ha; change qEquiv b₁ b₂ at hb
    unfold qEquiv at ha hb
    unfold lePre
    apply propext
    constructor
    · intro h
      have h1 : (a₁.num * b₁.den) * (a₂.den * b₂.den) ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) :=
        Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a₂.den_pos b₂.den_pos))
      have lhs : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
        calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
          _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
                rw [Int.mul_assoc, Int.mul_left_comm b₁.den a₂.den b₂.den, ← Int.mul_assoc]
          _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
          _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
                rw [Int.mul_assoc, Int.mul_comm b₁.den b₂.den, Int.mul_left_comm a₁.den b₂.den b₁.den, ← Int.mul_assoc]
      have rhs : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
          _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
                rw [Int.mul_assoc, Int.mul_comm a₂.den b₂.den, Int.mul_left_comm a₁.den b₂.den a₂.den, ← Int.mul_assoc]
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
          _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
                rw [Int.mul_assoc, Int.mul_comm a₁.den a₂.den, Int.mul_left_comm b₁.den a₂.den a₁.den, Int.mul_comm b₁.den a₁.den, ← Int.mul_assoc]
      rw [lhs, rhs] at h1
      exact int_mul_le_of_mul_pos (Int.mul_pos a₁.den_pos b₁.den_pos) h1
    · intro h
      have h1 : (a₂.num * b₂.den) * (a₁.den * b₁.den) ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) :=
        Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a₁.den_pos b₁.den_pos))
      have lhs : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
        calc (a₂.num * b₂.den) * (a₁.den * b₁.den)
          _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by
                rw [Int.mul_assoc, Int.mul_left_comm b₂.den a₁.den b₁.den, Int.mul_comm b₂.den b₁.den, ← Int.mul_assoc]
          _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by rw [ha]
          _ = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
                rw [Int.mul_assoc, Int.mul_left_comm a₂.den b₁.den b₂.den, ← Int.mul_assoc]
      have rhs : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
        calc (b₂.num * a₂.den) * (a₁.den * b₁.den)
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
                rw [Int.mul_assoc, Int.mul_comm a₁.den b₁.den, Int.mul_left_comm a₂.den b₁.den a₁.den, Int.mul_comm a₂.den a₁.den, ← Int.mul_assoc]
          _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by rw [hb]
          _ = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
                rw [Int.mul_assoc, Int.mul_left_comm b₂.den a₁.den a₂.den, Int.mul_comm b₂.den a₂.den, ← Int.mul_assoc]
      rw [lhs, rhs] at h1
      exact int_mul_le_of_mul_pos (Int.mul_pos a₂.den_pos b₂.den_pos) h1)

instance : OrderedAddVal QVal where
  zero := QVal.zero
  add := QVal.add
  sub := QVal.sub
  le := QVal.le
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound; show qEquiv (addPre a b) (addPre b a)
    unfold qEquiv addPre; dsimp only
    rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den])
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound; show qEquiv (addPre (addPre a b) c) (addPre a (addPre b c))
    unfold qEquiv addPre; dsimp only
    have h1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
        a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc a.num, Int.mul_assoc b.num,
          Int.mul_right_comm b.num c.den a.den, Int.mul_assoc b.num a.den c.den,
          Int.mul_assoc c.num, Int.mul_comm b.den a.den, Int.add_assoc]
    rw [h1, Int.mul_assoc a.den b.den c.den])
  add_zero := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound; show qEquiv (addPre a ⟨0, 1, by omega⟩) a
    unfold qEquiv addPre; dsimp only; simp)
  sub_add_cancel := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound; show qEquiv (subPre (addPre a b) b) a
    unfold qEquiv subPre addPre; dsimp only
    have h1 : ((a.num * b.den + b.num * a.den) * b.den - b.num * (a.den * b.den)) =
        a.num * (b.den * b.den) := by
      rw [Int.add_mul, Int.mul_assoc a.num, Int.mul_assoc b.num, Int.add_sub_cancel]
    rw [h1, Int.mul_assoc a.num, Int.mul_comm (b.den * b.den) a.den, ← Int.mul_assoc,
        Int.mul_assoc a.den b.den b.den, Int.mul_assoc a.num a.den (b.den * b.den)])
  add_sub_cancel := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound; show qEquiv (addPre (subPre a b) b) a
    unfold qEquiv addPre subPre; dsimp only
    have h1 : ((a.num * b.den - b.num * a.den) * b.den + b.num * (a.den * b.den)) =
        a.num * (b.den * b.den) := by
      rw [Int.sub_mul, Int.mul_assoc a.num, Int.mul_assoc b.num, Int.sub_add_cancel]
    rw [h1, Int.mul_assoc a.num, Int.mul_comm (b.den * b.den) a.den, ← Int.mul_assoc,
        Int.mul_assoc a.den b.den b.den, Int.mul_assoc a.num a.den (b.den * b.den)])
  le_refl := fun x => Quotient.inductionOn x (fun a => Int.le_refl _)
  le_trans := fun {x y z} => Quotient.inductionOn₃ x y z (fun a b c h1 h2 => by
    change lePre a b at h1; change lePre b c at h2; change lePre a c
    unfold lePre at h1 h2 ⊢
    have m1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
    have m2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_pos)
    rw [Int.mul_right_comm a.num b.den c.den, Int.mul_right_comm b.num a.den c.den] at m1
    rw [Int.mul_right_comm c.num b.den a.den] at m2
    exact int_mul_le_of_mul_pos b.den_pos (Int.le_trans m1 m2))
  le_antisymm := fun {x y} => Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    apply Quotient.sound; exact Int.le_antisymm h1 h2)
  le_total := fun x y => Quotient.inductionOn₂ x y (fun a b => Int.le_total _ _)
  add_le_add_left := fun {x y} => Quotient.inductionOn₂ x y (fun a b h1 z => Quotient.inductionOn z (fun c => by
    change lePre a b at h1; change lePre (addPre c a) (addPre c b)
    unfold lePre at h1
    unfold lePre addPre; dsimp only
    have hm : a.num * b.den * (c.den * c.den) ≤ b.num * a.den * (c.den * c.den) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos c.den_pos c.den_pos))
    have lhs : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
        c.num * (a.den * b.den * c.den) + a.num * b.den * (c.den * c.den) := by
      rw [Int.add_mul]
      have t1 : c.num * a.den * (c.den * b.den) = c.num * (a.den * b.den * c.den) := by
        rw [Int.mul_assoc c.num, Int.mul_comm c.den b.den, Int.mul_assoc a.den]
      have t2 : a.num * c.den * (c.den * b.den) = a.num * b.den * (c.den * c.den) := by
        rw [Int.mul_assoc a.num, ← Int.mul_assoc c.den c.den b.den, Int.mul_comm (c.den * c.den) b.den, ← Int.mul_assoc]
      rw [t1, t2]
    have rhs : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
        c.num * (a.den * b.den * c.den) + b.num * a.den * (c.den * c.den) := by
      rw [Int.add_mul]
      have t1 : c.num * b.den * (c.den * a.den) = c.num * (a.den * b.den * c.den) := by
        rw [Int.mul_assoc c.num, Int.mul_comm c.den a.den, ← Int.mul_assoc b.den, Int.mul_comm b.den a.den]
      have t2 : b.num * c.den * (c.den * a.den) = b.num * a.den * (c.den * c.den) := by
        rw [Int.mul_assoc b.num, ← Int.mul_assoc c.den c.den a.den, Int.mul_comm (c.den * c.den) a.den, ← Int.mul_assoc]
      rw [t1, t2]
    rw [lhs, rhs]; exact Int.add_le_add_left hm _))
  le_of_add_le_add_left := fun {x y z} => Quotient.inductionOn₃ x y z (fun a b c h1 => by
    change lePre (addPre c a) (addPre c b) at h1; change lePre a b
    unfold lePre addPre at h1; unfold lePre; dsimp only at h1
    have lhs : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
        c.num * (a.den * b.den * c.den) + a.num * b.den * (c.den * c.den) := by
      rw [Int.add_mul]
      have t1 : c.num * a.den * (c.den * b.den) = c.num * (a.den * b.den * c.den) := by
        rw [Int.mul_assoc c.num, Int.mul_comm c.den b.den, Int.mul_assoc a.den]
      have t2 : a.num * c.den * (c.den * b.den) = a.num * b.den * (c.den * c.den) := by
        rw [Int.mul_assoc a.num, ← Int.mul_assoc c.den c.den b.den, Int.mul_comm (c.den * c.den) b.den, ← Int.mul_assoc]
      rw [t1, t2]
    have rhs : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
        c.num * (a.den * b.den * c.den) + b.num * a.den * (c.den * c.den) := by
      rw [Int.add_mul]
      have t1 : c.num * b.den * (c.den * a.den) = c.num * (a.den * b.den * c.den) := by
        rw [Int.mul_assoc c.num, Int.mul_comm c.den a.den, ← Int.mul_assoc b.den, Int.mul_comm b.den a.den]
      have t2 : b.num * c.den * (c.den * a.den) = b.num * a.den * (c.den * c.den) := by
        rw [Int.mul_assoc b.num, ← Int.mul_assoc c.den c.den a.den, Int.mul_comm (c.den * c.den) a.den, ← Int.mul_assoc]
      rw [t1, t2]
    rw [lhs, rhs] at h1
    exact int_mul_le_of_mul_pos (Int.mul_pos c.den_pos c.den_pos) (Int.le_of_add_le_add_left h1))

end QVal

/-! ## Section 2: Algebraic Helpers & List Utilities -/

section Algebra

variable {α : Type} [O : OrderedAddVal α]

local infixl:65 " ⊞ " => OrderedAddVal.add
local infixl:65 " ⊟ " => OrderedAddVal.sub
local infix:50 " ≼ " => OrderedAddVal.le

theorem zero_add (a : α) : O.zero ⊞ a = a := by
  rw [O.add_comm, O.add_zero]

theorem add_le_add_right {a b : α} (h : a ≼ b) (c : α) : (a ⊞ c) ≼ (b ⊞ c) := by
  rw [O.add_comm a c, O.add_comm b c]
  exact O.add_le_add_left h c

theorem add_le_add {a b c d : α} (h1 : a ≼ b) (h2 : c ≼ d) : (a ⊞ c) ≼ (b ⊞ d) :=
  O.le_trans (add_le_add_right h1 c) (O.add_le_add_left h2 b)

theorem sub_le_iff {a b c : α} : (a ⊟ b) ≼ c ↔ a ≼ (c ⊞ b) := by
  constructor
  · intro h; have h1 := add_le_add_right h b; rwa [O.add_sub_cancel] at h1
  · intro h
    have h1 : ((a ⊟ b) ⊞ b) ≼ (c ⊞ b) := by rwa [O.add_sub_cancel]
    rw [O.add_comm (a ⊟ b) b, O.add_comm c b] at h1
    exact O.le_of_add_le_add_left h1

theorem le_sub_iff {a b c : α} : a ≼ (b ⊟ c) ↔ (a ⊞ c) ≼ b := by
  constructor
  · intro h; have h1 := add_le_add_right h c; rwa [O.add_sub_cancel] at h1
  · intro h
    have h1 : (a ⊞ c) ≼ ((b ⊟ c) ⊞ c) := by rwa [O.add_sub_cancel]
    rw [O.add_comm a c, O.add_comm (b ⊟ c) c] at h1
    exact O.le_of_add_le_add_left h1

theorem sub_le_sub_right {a b : α} (h : a ≼ b) (c : α) : (a ⊟ c) ≼ (b ⊟ c) := by
  rw [sub_le_iff, O.add_sub_cancel]; exact h

theorem sub_le_sub_left {a b : α} (h : a ≼ b) (c : α) : (c ⊟ b) ≼ (c ⊟ a) := by
  rw [sub_le_iff]
  have h1 : ((c ⊟ a) ⊞ a) ≼ ((c ⊟ a) ⊞ b) := O.add_le_add_left h (c ⊟ a)
  rwa [O.add_sub_cancel] at h1

theorem le_add_of_nonneg_right {a b : α} (hb : O.zero ≼ b) : a ≼ (a ⊞ b) := by
  have h := O.add_le_add_left hb a
  rwa [O.add_zero] at h

theorem sub_le_self_of_nonneg {a b : α} (hb : O.zero ≼ b) : (a ⊟ b) ≼ a := by
  rw [sub_le_iff]; exact le_add_of_nonneg_right hb

theorem sub_le_of_spread_le {x hi lo g : α} (hx : x ≼ hi) (hg : (hi ⊟ lo) ≼ g) : (x ⊟ g) ≼ lo := by
  rw [sub_le_iff]
  have h1 : hi ≼ (g ⊞ lo) := by rw [← sub_le_iff]; exact hg
  rw [O.add_comm] at h1
  exact O.le_trans hx h1

theorem spread_le_of_sub_le {hi lo g : α} (h : (hi ⊟ g) ≼ lo) : (hi ⊟ lo) ≼ g := by
  rw [sub_le_iff, O.add_comm]
  exact sub_le_iff.mp h

def listVal {m : Nat} (v : Fin m → α) : List (Fin m) → α
  | [] => O.zero
  | g :: rest => v g ⊞ listVal v rest

theorem listVal_nil {m : Nat} (v : Fin m → α) : listVal v [] = O.zero := rfl
theorem listVal_cons {m : Nat} (v : Fin m → α) (g : Fin m) (xs : List (Fin m)) :
    listVal v (g :: xs) = v g ⊞ listVal v xs := rfl

theorem listVal_append {m : Nat} (v : Fin m → α) (xs ys : List (Fin m)) :
    listVal v (xs ++ ys) = listVal v xs ⊞ listVal v ys := by
  induction xs with
  | nil => simp [listVal, zero_add]
  | cons a rest ih => simp only [List.cons_append, listVal, ih, O.add_assoc]

theorem listVal_nonneg {m : Nat} {v : Fin m → α} (hv : ∀ g, O.zero ≼ v g) (xs : List (Fin m)) :
    O.zero ≼ listVal v xs := by
  induction xs with
  | nil => exact O.le_refl O.zero
  | cons a rest ih =>
    unfold listVal
    have h := add_le_add (hv a) ih
    rwa [O.add_zero] at h

end Algebra

/-! ## Section 3: Counting, Indexing, `ceilLog2`, and `halveIter` -/

def countIn {m : Nat} (g : Fin m) : List (Fin m) → Nat
  | [] => 0
  | x :: rest => (if x = g then 1 else 0) + countIn g rest

theorem countIn_nil {m : Nat} (g : Fin m) : countIn g [] = 0 := rfl
theorem countIn_cons {m : Nat} (g x : Fin m) (xs : List (Fin m)) :
    countIn g (x :: xs) = (if x = g then 1 else 0) + countIn g xs := rfl

theorem countIn_append {m : Nat} (g : Fin m) (xs ys : List (Fin m)) :
    countIn g (xs ++ ys) = countIn g xs + countIn g ys := by
  induction xs with
  | nil => simp [countIn]
  | cons a rest ih => simp only [List.cons_append, countIn, ih]; omega

theorem mem_iff_countIn_pos {m : Nat} {g : Fin m} {xs : List (Fin m)} :
    g ∈ xs ↔ 0 < countIn g xs := by
  induction xs with
  | nil => simp [countIn]
  | cons a rest ih =>
    simp only [List.mem_cons, countIn]
    by_cases h : a = g
    · subst h; simp; omega
    · have hne : g ≠ a := fun h' => h h'.symm
      simp [h, hne, ih]

theorem nodup_of_countIn_le_one {m : Nat} {xs : List (Fin m)}
    (h : ∀ g, countIn g xs ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ih (fun g => by have := h g; rw [countIn_cons] at this; omega)⟩
    intro hmem
    have hpos := mem_iff_countIn_pos.mp hmem
    have ha := h a; rw [countIn_cons] at ha; simp at ha; omega

theorem countIn_le_one_of_nodup {m : Nat} {xs : List (Fin m)} (h : xs.Nodup) (g : Fin m) :
    countIn g xs ≤ 1 := by
  induction xs with
  | nil => simp [countIn]
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rw [countIn_cons]
    by_cases hag : a = g
    · subst hag
      have h0 : countIn a rest = 0 := by
        apply Classical.byContradiction; intro hne
        exact h.1 (mem_iff_countIn_pos.mpr (by omega))
      simp [h0]
    · simp [hag]; exact ih h.2

theorem list_take_drop_count {m : Nat} (xs : List (Fin m)) (t : Nat) (g : Fin m) :
    countIn g (xs.take t) + countIn g (xs.drop t) = countIn g xs := by
  rw [← countIn_append, List.take_append_drop]

theorem nodup_filter {A : Type} (p : A → Bool) {l : List A} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p a
    · exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

def sumNat : List Nat → Nat
  | [] => 0
  | x :: rest => x + sumNat rest

theorem sumNat_nil : sumNat [] = 0 := rfl
theorem sumNat_cons (x : Nat) (xs : List Nat) : sumNat (x :: xs) = x + sumNat xs := rfl

theorem sumNat_append (xs ys : List Nat) : sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons a rest ih => simp [sumNat, ih]; omega

theorem le_sumNat_of_mem {A : Type} {xs : List A} {x : A} (f : A → Nat) (hx : x ∈ xs) :
    f x ≤ sumNat (xs.map f) := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    cases hx with
    | head => simp [sumNat]
    | tail _ h => have := ih h; simp [sumNat]; omega

theorem sumNat_map_congr {A : Type} {xs : List A} {f g : A → Nat}
    (h : ∀ x ∈ xs, f x = g x) : sumNat (xs.map f) = sumNat (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumNat]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sumNat_map_const {A : Type} (xs : List A) (c : Nat) :
    sumNat (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp [sumNat]
  | cons _ rest ih => simp [sumNat, ih, Nat.succ_mul]; omega

def eraseOne {A : Type} [DecidableEq A] (a : A) : List A → List A
  | [] => []
  | x :: rest => if x = a then rest else x :: eraseOne a rest

theorem eraseOne_length_of_mem {A : Type} [DecidableEq A] {a : A} {xs : List A} (h : a ∈ xs) :
    (eraseOne a xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    unfold eraseOne
    by_cases hxa : x = a
    · subst hxa; simp
    · have hm : a ∈ rest := by cases h with | head => exact False.elim (hxa rfl) | tail _ hr => exact hr
      simp [hxa, ih hm]

theorem mem_eraseOne_iff {A : Type} [DecidableEq A] {a y : A} {xs : List A} (hnd : xs.Nodup) :
    y ∈ eraseOne a xs ↔ y ∈ xs ∧ y ≠ a := by
  induction xs with
  | nil => simp [eraseOne]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    unfold eraseOne
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, List.mem_cons]
      constructor
      · intro hy; exact ⟨Or.inr hy, fun h => hnd.1 (h ▸ hy)⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact False.elim (hne rfl)
        · exact hy
    · simp only [hxa, ↓reduceIte, List.mem_cons, ih hnd.2]
      constructor
      · rintro (rfl | ⟨hy, hne⟩)
        · exact ⟨Or.inl rfl, hxa⟩
        · exact ⟨Or.inr hy, hne⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hne⟩

theorem nodup_eraseOne {A : Type} [DecidableEq A] {a : A} {xs : List A} (hnd : xs.Nodup) :
    (eraseOne a xs).Nodup := by
  induction xs with
  | nil => simp [eraseOne]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    unfold eraseOne
    by_cases hxa : x = a
    · simp [hxa, hnd.2]
    · simp only [hxa, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hnd.1 ((mem_eraseOne_iff hnd.2).mp hm).1, ih hnd.2⟩

theorem sumNat_map_eraseOne {A : Type} [DecidableEq A] (f : A → Nat) {a : A} {xs : List A} (h : a ∈ xs) :
    sumNat ((eraseOne a xs).map f) + f a = sumNat (xs.map f) := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    unfold eraseOne
    by_cases hxa : x = a
    · subst hxa; simp [sumNat]; omega
    · have hm : a ∈ rest := by cases h with | head => exact False.elim (hxa rfl) | tail _ hr => exact hr
      simp only [hxa, ↓reduceIte, List.map_cons, sumNat]
      have := ih hm; omega

theorem sumNat_map_update_one {A : Type} [DecidableEq A] (xs : List A) (hnd : xs.Nodup)
    (i : A) (hi : i ∈ xs) (f g : A → Nat) (heq : ∀ x ∈ xs, x ≠ i → g x = f x) :
    sumNat (xs.map g) + f i = sumNat (xs.map f) + g i := by
  have hg := sumNat_map_eraseOne g hi
  have hf := sumNat_map_eraseOne f hi
  have hcongr : sumNat ((eraseOne i xs).map g) = sumNat ((eraseOne i xs).map f) := by
    apply sumNat_map_congr
    intro x hx
    have hmem := (mem_eraseOne_iff hnd).mp hx
    exact heq x hmem.1 hmem.2
  omega

theorem sumNat_map_update_two {A : Type} [DecidableEq A] (xs : List A) (hnd : xs.Nodup)
    (i j : A) (hi : i ∈ xs) (hj : j ∈ xs) (hij : i ≠ j) (f g : A → Nat)
    (heq : ∀ x ∈ xs, x ≠ i → x ≠ j → g x = f x) :
    sumNat (xs.map g) + (f i + f j) = sumNat (xs.map f) + (g i + g j) := by
  have hg1 := sumNat_map_eraseOne g hi
  have hf1 := sumNat_map_eraseOne f hi
  have hj' : j ∈ eraseOne i xs := (mem_eraseOne_iff hnd).mpr ⟨hj, Ne.symm hij⟩
  have hnd' : (eraseOne i xs).Nodup := nodup_eraseOne hnd
  have hg2 := sumNat_map_eraseOne g hj'
  have hf2 := sumNat_map_eraseOne f hj'
  have hcongr : sumNat ((eraseOne j (eraseOne i xs)).map g) = sumNat ((eraseOne j (eraseOne i xs)).map f) := by
    apply sumNat_map_congr
    intro x hx
    have h1 := (mem_eraseOne_iff hnd').mp hx
    have h2 := (mem_eraseOne_iff hnd).mp h1.1
    exact heq x h2.1 h2.2 h1.2
  omega

def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | k + 1 => (allFin k).map Fin.castSucc ++ [⟨k, Nat.lt_succ_self k⟩]

theorem allFin_length (n : Nat) : (allFin n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [allFin, ih]

theorem countIn_allFin (m : Nat) (g : Fin m) : countIn g (allFin m) = 1 := by
  induction m with
  | zero => exact Fin.elim0 g
  | succ k ih =>
    unfold allFin
    simp only [countIn_append, countIn_cons, countIn_nil, Nat.add_zero]
    have hmap : ∀ (L : List (Fin k)) (g : Fin (k + 1)),
        countIn g (L.map Fin.castSucc) = if h : g.val < k then countIn ⟨g.val, h⟩ L else 0 := by
      intro L g
      induction L with
      | nil => simp [countIn]
      | cons a rest ihr =>
        simp only [List.map_cons, countIn_cons, ihr]
        by_cases hgk : g.val < k
        · simp only [hgk, ↓reduceDIte]
          have hiff : a.castSucc = g ↔ a = ⟨g.val, hgk⟩ := by
            constructor <;> (intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this))
          by_cases he : a = ⟨g.val, hgk⟩
          · rw [hiff.mpr he, he]; simp
          · simp only [he, show a.castSucc ≠ g from fun h => he (hiff.mp h), ↓reduceIte]
        · simp only [hgk, ↓reduceDIte]
          have hne : a.castSucc ≠ g := by
            intro h; have hv := congrArg Fin.val h; simp at hv; have := a.isLt; omega
          simp only [hne, ↓reduceIte, Nat.zero_add]
    rw [hmap (allFin k) g]
    by_cases hgk : g.val < k
    · rw [dite_eq_left hgk, ih ⟨g.val, hgk⟩]
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ g := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · rw [dite_eq_right hgk]
      have heq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = g := Fin.ext (by dsimp only; have := g.isLt; omega)
      simp [heq]

theorem mem_allFin (n : Nat) (x : Fin n) : x ∈ allFin n :=
  mem_iff_countIn_pos.mpr (by rw [countIn_allFin]; omega)

theorem nodup_allFin (n : Nat) : (allFin n).Nodup :=
  nodup_of_countIn_le_one (fun g => by rw [countIn_allFin]; exact Nat.le_refl 1)

theorem countIn_eraseOne {m : Nat} (a g : Fin m) (B : List (Fin m)) (ha : a ∈ B) :
    countIn g (eraseOne a B) + (if a = g then 1 else 0) = countIn g B := by
  induction B with
  | nil => cases ha
  | cons x bs ihb =>
    unfold eraseOne
    by_cases hxa : x = a
    · subst hxa; simp [countIn_cons]; omega
    · have hm : a ∈ bs := by cases ha with | head => exact False.elim (hxa rfl) | tail _ h => exact h
      simp only [hxa, ↓reduceIte, countIn_cons]
      have hih := ihb hm
      omega

theorem length_le_m_of_count_le_one {m : Nat} (xs : List (Fin m)) (h : ∀ g, countIn g xs ≤ 1) :
    xs.length ≤ m := by
  have h1 : ∀ (L : List (Fin m)), L.Nodup → (∀ g, countIn g L ≤ countIn g (allFin m)) → L.length ≤ (allFin m).length := by
    intro L hL hle
    have haux : ∀ (A B : List (Fin m)), A.Nodup → (∀ g, countIn g A ≤ countIn g B) → A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a rest ih =>
        intro B hnd hcnt
        rw [List.nodup_cons] at hnd
        have ha_in : a ∈ B := by
          apply mem_iff_countIn_pos.mpr
          have := hcnt a; rw [countIn_cons] at this; simp at this; omega
        have hcnt' : ∀ g, countIn g rest ≤ countIn g (eraseOne a B) := by
          intro g
          have hc := hcnt g
          have he := countIn_eraseOne a g B ha_in
          rw [countIn_cons] at hc; omega
        have hlen_er := eraseOne_length_of_mem ha_in
        have hsub := ih (eraseOne a B) hnd.2 hcnt'
        simp only [List.length_cons]; omega
    exact haux L (allFin m) hL hle
  have hnd := nodup_of_countIn_le_one h
  have hle : ∀ g, countIn g xs ≤ countIn g (allFin m) := fun g => by rw [countIn_allFin]; exact h g
  have hlen := h1 xs hnd hle
  rwa [allFin_length] at hlen

def ceilLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + ceilLog2Aux fuel ((n + 1) / 2)

def ceilLog2 (n : Nat) : Nat := ceilLog2Aux n n

theorem ceilLog2Aux_eq {f1 f2 n : Nat} (hf1 : n ≤ f1) (hf2 : n ≤ f2) :
    ceilLog2Aux f1 n = ceilLog2Aux f2 n := by
  induction f1 generalizing f2 n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; cases f2 <;> rfl
  | succ r1 ih =>
    cases f2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      rfl
    | succ r2 =>
      unfold ceilLog2Aux
      by_cases h1 : n ≤ 1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        exact congrArg (1 + ·) (ih (by omega) (by omega))

theorem ceilLog2_eq_succ {n : Nat} (hn : 2 ≤ n) :
    ceilLog2 n = 1 + ceilLog2 ((n + 1) / 2) := by
  cases n with
  | zero => omega
  | succ k =>
    have h1 : ceilLog2 (k + 1) = if k + 1 ≤ 1 then 0 else 1 + ceilLog2Aux k ((k + 1 + 1) / 2) := rfl
    rw [h1]
    simp only [show ¬(k + 1 ≤ 1) by omega, ↓reduceIte]
    exact congrArg (1 + ·) (ceilLog2Aux_eq (f1 := k) (f2 := (k + 1 + 1) / 2) (n := (k + 1 + 1) / 2) (by omega) (Nat.le_refl _))

theorem ceilLog2_mono {a b : Nat} (hab : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  have aux : ∀ (fuel a b : Nat), b ≤ fuel → a ≤ b → ceilLog2 a ≤ ceilLog2 b := by
    intro fuel
    induction fuel with
    | zero =>
      intro a b hb ha
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; exact Nat.le_refl _
    | succ f ih =>
      intro a b hb ha
      by_cases ha1 : a ≤ 1
      · have hz : ceilLog2 a = 0 := by
          cases a with | zero => rfl | succ a' => cases a' with | zero => rfl | succ _ => omega
        rw [hz]; exact Nat.zero_le _
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        rw [ceilLog2_eq_succ ha2, ceilLog2_eq_succ hb2]
        have hstep := ih ((a + 1) / 2) ((b + 1) / 2) (by omega) (by omega)
        omega
  exact aux b a b (Nat.le_refl b) hab

def halveIter : Nat → Nat → Nat
  | 0, B => B
  | r + 1, B => halveIter r ((B + 1) / 2)

theorem halveIter_ceilLog2_le_one (m : Nat) : halveIter (ceilLog2 m) m ≤ 1 := by
  have aux : ∀ (fuel m : Nat), m ≤ fuel → halveIter (ceilLog2 m) m ≤ 1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact Nat.zero_le 1
    | succ f ih =>
      intro m hm
      by_cases h1 : m ≤ 1
      · have hz : ceilLog2 m = 0 := by
          cases m with | zero => rfl | succ m' => cases m' with | zero => rfl | succ _ => omega
        rw [hz]; exact h1
      · rw [ceilLog2_eq_succ (by omega)]
        have hs : 1 + ceilLog2 ((m + 1) / 2) = ceilLog2 ((m + 1) / 2) + 1 := by omega
        rw [hs]
        exact ih ((m + 1) / 2) (by omega)
  exact aux m m (Nat.le_refl m)

theorem powTwoMonotone {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

/-! ## Section 4: Valuation-Free Strict Oracle Interface -/

/-- A legally formed query bundle: duplicate-free list of goods in `Fin m`. -/
structure ValidBundle (m : Nat) where
  items : List (Fin m)
  nodup : items.Nodup

/-- **Valuation-FREE** raw binary comparison oracle: algorithms take ONLY this interface,
    enforcing by parametricity that they NEVER inspect any hidden valuation `v`. -/
structure RawOracle (m : Nat) (σ : Type) where
  raw : σ → ValidBundle m → ValidBundle m → (Bool × σ)

/-- Execution state carrying opaque adversary state, TRUE call count, and query/answer trace. -/
structure ExecState (m : Nat) (σ : Type) where
  adv : σ
  calls : Nat
  trace : List (List (Fin m) × List (Fin m) × Bool)

def initExecState {m : Nat} {σ : Type} (s0 : σ) : ExecState m σ :=
  { adv := s0, calls := 0, trace := [] }

/-- The ONLY oracle invocation primitive: requires `ValidBundle m`, increments `calls` by `+1`,
    and logs `(X.items, Y.items, ans)` to `trace`. -/
def queryRaw {m : Nat} {σ : Type} (orc : RawOracle m σ) (st : ExecState m σ)
    (X Y : ValidBundle m) : Bool × ExecState m σ :=
  let r := orc.raw st.adv X Y
  (r.1, { adv := r.2, calls := st.calls + 1, trace := st.trace ++ [(X.items, Y.items, r.1)] })

/-- Soundness predicate connecting an opaque `RawOracle` to a valuation `v : Fin m → α`:
    arbitrary stateful non-consistent adversarial tie-breaking is allowed. -/
def OracleSound {α : Type} [O : OrderedAddVal α] {m : Nat} {σ : Type}
    (v : Fin m → α) (orc : RawOracle m σ) : Prop :=
  (∀ s X Y, (orc.raw s X Y).1 = true → O.le (listVal v X.items) (listVal v Y.items)) ∧
  (∀ s X Y, (orc.raw s X Y).1 = false → O.le (listVal v Y.items) (listVal v X.items))

/-- Answer-stream replay oracle: answers queries strictly from a fixed `List Bool` history.
    Any algorithm built on `RawOracle` can be executed on `replayOracle`, proving that
    identical answer histories determine identical queries and outputs independently of `v`. -/
def replayOracle (m : Nat) : RawOracle m (List Bool) where
  raw
    | [], _, _ => (true, [])
    | b :: rest, _, _ => (b, rest)

/-- Certified `k`-witness EF1 predicate (`arXiv:2608.16109` §7) on a list of ordered bundles. -/
def IsCertifiedKWitnessEF1Alloc {α : Type} [O : OrderedAddVal α] {m : Nat}
    (v : Fin m → α) (k : Nat) (out : List (List (Fin m))) : Prop :=
  (∀ g : Fin m, sumNat (out.map (countIn g)) = 1) ∧
  (∀ B ∈ out, B.Nodup) ∧
  (∀ B ∈ out, ∀ C ∈ out, ∀ (idx : Nat) (h : idx < B.length), B.length - k ≤ idx →
    O.le (O.sub (listVal v B) (v (B[idx]'h))) (listVal v C))

/-! ## Section 5: Comparison Decision Trees for Lower Bounds (F1, F2, F3) -/

/-- Deterministic binary comparison decision tree outputting ordered bundles (general model
    allowing arbitrary overlapping query subsets `X, Y : Fin m → Bool`). -/
inductive OrderedAllocTree (n m : Nat) where
  | leaf (bundles : List (List (Fin m))) : OrderedAllocTree n m
  | query (X Y : Fin m → Bool) (yes no : OrderedAllocTree n m) : OrderedAllocTree n m

def orderedTreeDepth {n m : Nat} : OrderedAllocTree n m → Nat
  | .leaf _ => 0
  | .query _ _ yes no => 1 + max (orderedTreeDepth yes) (orderedTreeDepth no)

def orderedTreeLeaves {n m : Nat} : OrderedAllocTree n m → List (List (List (Fin m)))
  | .leaf B => [B]
  | .query _ _ yes no => orderedTreeLeaves yes ++ orderedTreeLeaves no

theorem orderedTreeLeaves_length_le_pow {n m : Nat} (T : OrderedAllocTree n m) :
    (orderedTreeLeaves T).length ≤ 2 ^ (orderedTreeDepth T) := by
  induction T with
  | leaf _ => simp [orderedTreeLeaves, orderedTreeDepth]
  | query _ _ yes no ihy ihn =>
    simp only [orderedTreeLeaves, List.length_append, orderedTreeDepth]
    have hl := Nat.le_trans ihy (powTwoMonotone (Nat.le_max_left (orderedTreeDepth yes) (orderedTreeDepth no)))
    have hr := Nat.le_trans ihn (powTwoMonotone (Nat.le_max_right (orderedTreeDepth yes) (orderedTreeDepth no)))
    rw [Nat.add_comm 1, Nat.pow_succ]
    omega

/-- Sum of a `Nat`-valued valuation `v : Fin m → Nat` over an indicator subset `S : Fin m → Bool`. -/
def subsetNatVal {m : Nat} (v : Fin m → Nat) (S : Fin m → Bool) : Nat :=
  sumNat ((allFin m).map (fun g => if S g then v g else 0))

/-- Evaluate `OrderedAllocTree` on `v : Fin m → Nat` under deterministic tie-breaking (`≤ → yes`). -/
def evalOrderedTree {n m : Nat} (v : Fin m → Nat) : OrderedAllocTree n m → List (List (Fin m))
  | .leaf B => B
  | .query X Y yes no =>
    if subsetNatVal v X ≤ subsetNatVal v Y then evalOrderedTree v yes else evalOrderedTree v no

theorem evalOrderedTree_mem_leaves {n m : Nat} (v : Fin m → Nat) (T : OrderedAllocTree n m) :
    evalOrderedTree v T ∈ orderedTreeLeaves T := by
  induction T with
  | leaf _ => simp [evalOrderedTree, orderedTreeLeaves]
  | query X Y yes no ihy ihn =>
    unfold evalOrderedTree orderedTreeLeaves
    by_cases h : subsetNatVal v X ≤ subsetNatVal v Y
    · rw [ite_eq_left h]; exact List.mem_append_left _ ihy
    · rw [ite_eq_right h]; exact List.mem_append_right _ ihn

/-- Also provide owner-function comparison tree for F1 (`BinaryBound` compatibility). -/
inductive AllocCompTree (n m : Nat) where
  | leaf (owner : Fin m → Fin n) : AllocCompTree n m
  | query (X Y : Fin m → Bool) (yes no : AllocCompTree n m) : AllocCompTree n m

def allocTreeDepth {n m : Nat} : AllocCompTree n m → Nat
  | .leaf _ => 0
  | .query _ _ yes no => 1 + max (allocTreeDepth yes) (allocTreeDepth no)

end EFXQuery
