import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ComparatorSplitX

/-!
# Multiple location-supported X faults in a native comparator

Each packet is inserted after its own gate; the four one-wire NOTs
cannot insert a packet on the other control or the tape. This is a fixed
binary basis history, not a phase expansion or a model of readout.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.SplitX

structure NativeX where
  first : Wires
  notLeftBefore : Bool
  notRightBefore : Bool
  second : Wires
  notLeftAfter : Bool
  notRightAfter : Bool

def NativeX.eval (f : NativeX) (w : Wires) : Wires :=
  let w := translate (positive w) f.first
  let w := translate (invertLeft w) ⟨f.notLeftBefore, false, false⟩
  let w := translate (invertRight w) ⟨false, f.notRightBefore, false⟩
  let w := translate (positive w) f.second
  let w := translate (invertLeft w) ⟨f.notLeftAfter, false, false⟩
  translate (invertRight w) ⟨false, f.notRightAfter, false⟩

def NativeX.leftShift (f : NativeX) : Bool :=
  f.first.left ^^ f.notLeftBefore ^^ f.second.left ^^ f.notLeftAfter

def NativeX.rightShift (f : NativeX) : Bool :=
  f.first.right ^^ f.notRightBefore ^^ f.second.right ^^ f.notRightAfter

/-- Only relative control shifts between the active gates can distinguish
complementary cat inputs. Tape X shifts are common to both inputs. -/
def NativeX.leakBit (f : NativeX) : Bool :=
  f.first.left ^^ f.first.right ^^ f.notLeftBefore ^^ f.notRightBefore

theorem NativeX.eval_controls (f : NativeX) (w : Wires) :
    (f.eval w).left = (w.left ^^ f.leftShift) ∧
      (f.eval w).right = (w.right ^^ f.rightShift) := by
  rcases f with ⟨⟨a, b, t⟩, c, d, ⟨e, g, u⟩, h, i⟩
  rcases w with ⟨x, y, z⟩
  simp only [NativeX.eval, NativeX.leftShift, NativeX.rightShift,
    translate, positive, invertLeft, invertRight]
  constructor
  · cases x <;> cases a <;> cases c <;> cases e <;> cases h <;> rfl
  · cases y <;> cases b <;> cases d <;> cases g <;> cases i <;> rfl

/-- The second Toffoli sees the inter-gate errors; errors on later
NOTs do not change this tape. -/
theorem NativeX.eval_tape (f : NativeX) (w : Wires) :
    (f.eval w).tape =
      (w.tape ^^ f.first.tape ^^ f.second.tape ^^ (w.left && w.right) ^^
        (!(w.left ^^ f.first.left ^^ f.notLeftBefore) &&
          !(w.right ^^ f.first.right ^^ f.notRightBefore))) := by
  rcases f with ⟨⟨a, b, t⟩, c, d, ⟨e, g, u⟩, h, i⟩
  rcases w with ⟨x, y, z⟩
  simp only [NativeX.eval, translate, positive, invertLeft, invertRight, toffoliTarget]
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> cases d <;>
    cases t <;> cases u <;> rfl

theorem NativeX.eval_complement (f : NativeX) (w : Wires) :
    f.eval (invertControls w) =
      { invertControls (f.eval w) with tape := (f.eval w).tape ^^ f.leakBit } := by
  rcases f with ⟨⟨a, b, t⟩, c, d, ⟨e, g, u⟩, h, i⟩
  rcases w with ⟨x, y, z⟩
  simp only [NativeX.eval, NativeX.leakBit, translate, positive, invertLeft,
    invertRight, invertControls, Wires.mk.injEq, toffoliTarget]
  constructor
  · cases x <;> cases a <;> cases c <;> cases e <;> cases h <;> rfl
  · constructor
    · cases y <;> cases b <;> cases d <;> cases g <;> cases i <;> rfl
    · cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> cases d <;>
        cases t <;> cases u <;> rfl

theorem NativeX.tape_different_iff (f : NativeX) (w : Wires) :
    (f.eval (invertControls w)).tape ≠ (f.eval w).tape ↔ f.leakBit = true := by
  rw [f.eval_complement]
  change ((f.eval w).tape ^^ f.leakBit) ≠ (f.eval w).tape ↔ f.leakBit = true
  cases (f.eval w).tape <;> cases f.leakBit <;> decide

def NativeX.controlFlags (f : NativeX) : List Bool :=
  [f.first.left || f.first.right, f.notLeftBefore, f.notRightBefore,
    f.second.left || f.second.right, f.notLeftAfter, f.notRightAfter]

def NativeX.controlFaultCount (f : NativeX) : Nat :=
  (f.controlFlags.filter id).length

theorem NativeX.no_control_faults (f : NativeX) (h : f.controlFaultCount = 0) :
    f.leftShift = false ∧ f.rightShift = false ∧ f.leakBit = false := by
  have hn : true ∉ f.controlFlags := by
    intro ht
    have hm : true ∈ f.controlFlags.filter id := List.mem_filter.mpr ⟨ht, rfl⟩
    have hz : f.controlFlags.filter id = [] := List.length_eq_zero_iff.mp h
    simp [hz] at hm
  rcases f with ⟨⟨a, b, t⟩, c, d, ⟨e, g, u⟩, h, i⟩
  simp only [NativeX.controlFlags, List.mem_cons, List.not_mem_nil, or_false] at hn
  simp only [NativeX.leftShift, NativeX.rightShift, NativeX.leakBit]
  rename_i after
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> cases after <;>
    cases i <;> simp_all

def NativeX.outputChangeCount (f : NativeX) : Nat :=
  (if f.leftShift then 1 else 0) + (if f.rightShift then 1 else 0)

theorem NativeX.outputChangeCount_le (f : NativeX) :
    f.outputChangeCount ≤ 2 * f.controlFaultCount := by
  by_cases h : f.controlFaultCount = 0
  · obtain ⟨hl, hr, _⟩ := f.no_control_faults h
    simp [NativeX.outputChangeCount, hl, hr]
  · have hb : f.outputChangeCount ≤ 2 := by
      cases hl : f.leftShift <;> cases hr : f.rightShift <;>
        simp [NativeX.outputChangeCount, hl, hr]
    omega

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.SplitX
