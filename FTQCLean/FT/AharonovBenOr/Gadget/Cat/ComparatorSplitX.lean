import FTQCLean.FT.AharonovBenOr.Gadget.Cat.LocalCheckCopies

/-!
# X shifts between the two native comparison gates

A positive-controlled Toffoli followed by a negative-controlled Toffoli
implements equality only when both gates see the same inputs. This basis
calculation preserves the two surviving cat controls and the existing tape.
It does not include phase faults, nonlinear downstream controls or any
identification of a basis shift with a location in the full noisy factory.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies
namespace SplitX

structure Wires where
  left : Bool
  right : Bool
  tape : Bool
  deriving DecidableEq

/-- All X bits at a cut denote simultaneous shifts of these three wires. -/
def translate (s x : Wires) : Wires :=
  ⟨s.left ^^ x.left, s.right ^^ x.right, s.tape ^^ x.tape⟩

def positive (s : Wires) : Wires :=
  { s with tape := toffoliTarget s.left s.right s.tape }

def negative (s : Wires) : Wires :=
  { s with tape := toffoliTarget (!s.left) (!s.right) s.tape }

/-- Either control's negative polarity can be implemented by NOT before
and after the ordinary positive-controlled Toffoli. -/
def invertControls (s : Wires) : Wires :=
  { s with left := !s.left, right := !s.right }

theorem negative_eq_conjugated_positive (s : Wires) :
    negative s = invertControls (positive (invertControls s)) := by
  cases s with
  | mk l r t => cases l <;> cases r <;> rfl

/-- A packet of X shifts commutes with the polarity change. This moves a
packet across a NOT layer only, not across the comparator's active gate. -/
theorem translate_invertControls (s x : Wires) :
    translate (invertControls s) x = invertControls (translate s x) := by
  cases s with
  | mk l r t => cases x with
    | mk a b z => cases l <;> cases r <;> cases a <;> cases b <;> rfl

def compare (s : Wires) : Wires := negative (positive s)

theorem compare_tape (s : Wires) :
    (compare s).tape = compareTarget s.left s.right s.tape := rfl

def compareSplit (s x : Wires) : Wires := negative (translate (positive s) x)

/-- Toggle relative to the original scratch, excluding its own shift. -/
def sampledToggle (s x : Wires) : Bool :=
  if x.left then
    if x.right then false else s.left
  else if x.right then s.right else s.left == s.right

theorem compareSplit_eq (s x : Wires) :
    compareSplit s x =
      ⟨s.left ^^ x.left, s.right ^^ x.right, (s.tape ^^ x.tape) ^^ sampledToggle s x⟩ := by
  cases s with
  | mk l r t => cases x with
    | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> rfl

theorem compareSplit_control (s x : Wires) :
    (compareSplit s x).left = (translate s x).left ∧
      (compareSplit s x).right = (translate s x).right := ⟨rfl, rfl⟩

/-- A control shift has the same output controls at the three placements,
but moving it across either active gate can change the recorded target. -/
theorem compareSplit_tape_eq_late_iff (s x : Wires) :
    (compareSplit s x).tape = (translate (compare s) x).tape ↔
      ((!s.left && !s.right) = (!(s.left ^^ x.left) && !(s.right ^^ x.right))) := by
  cases s with
  | mk l r t => cases x with
    | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> decide

theorem compareSplit_tape_eq_early_iff (s x : Wires) :
    (compareSplit s x).tape = (compare (translate s x)).tape ↔
      ((s.left && s.right) = ((s.left ^^ x.left) && (s.right ^^ x.right))) := by
  cases s with
  | mk l r t => cases x with
    | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> decide

/-- For an initially equal pair and fresh tape, a single middle control
flip passes exactly on the word 11, and leaves unequal final controls.
A two-control middle flip without a tape fault never passes. -/
theorem compareSplit_equal_input (b a c : Bool) :
    (compareSplit ⟨b, b, false⟩ ⟨a, c, false⟩).tape =
      (if a && c then false else if a || c then b else true) := by
  rw [compareSplit_eq]
  cases b <;> cases a <;> cases c <;> rfl

/-- In a native comparison the scratch can be corrupted without changing
either final cat control, even when starting from a populated tape. -/
theorem compareSplit_tape_only (s : Wires) (z : Bool) :
    compareSplit s ⟨false, false, z⟩ = translate (compare s) ⟨false, false, z⟩ := by
  cases s with
  | mk l r t => cases l <;> cases r <;> cases t <;> cases z <;> rfl

/-- The order of the single-wire NOTs is explicit; the two wires are disjoint. -/
def invertLeft (s : Wires) : Wires := { s with left := !s.left }

def invertRight (s : Wires) : Wires := { s with right := !s.right }

/-- Insert a packet at one of the seven cuts of the six-gate realization.
An index beyond the terminal cut also means insertion after all gates. -/
def gateCut (s x : Wires) (k : Nat) : Wires :=
  let inject (i : Nat) (w : Wires) := if k = i then translate w x else w
  let w := positive (inject 0 s)
  let w := invertLeft (inject 1 w)
  let w := invertRight (inject 2 w)
  let w := positive (inject 3 w)
  let w := invertLeft (inject 4 w)
  let w := invertRight (inject 5 w)
  if k ≥ 6 then translate w x else w

theorem gateCut_early (s x : Wires) :
    gateCut s x 0 = compare (translate s x) := by
  cases s with
  | mk l r t => cases x with
    | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> rfl

theorem gateCut_middle (s x : Wires) (k : Nat) (h : 1 ≤ k ∧ k ≤ 3) :
    gateCut s x k = compareSplit s x := by
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl <;>
    cases s <;> cases x <;>
    rename_i l r t a b z <;>
    cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> rfl

theorem gateCut_late (s x : Wires) (k : Nat) (h : 4 ≤ k) :
    gateCut s x k = translate (compare s) x := by
  have hk : k = 4 ∨ k = 5 ∨ 6 ≤ k := by omega
  rcases hk with rfl | rfl | hk
  · cases s with
    | mk l r t => cases x with
      | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> rfl
  · cases s with
    | mk l r t => cases x with
      | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> rfl
  · have h₀ : k ≠ 0 := by omega
    have h₁ : k ≠ 1 := by omega
    have h₂ : k ≠ 2 := by omega
    have h₃ : k ≠ 3 := by omega
    have h₄ : k ≠ 4 := by omega
    have h₅ : k ≠ 5 := by omega
    simp only [gateCut, h₀, h₁, h₂, h₃, h₄, h₅, ite_false, hk, ite_true]
    cases s with
    | mk l r t => cases l <;> cases r <;> rfl

end SplitX
end FTQCLean.AharonovBenOr.CatLocalCheckCopies
