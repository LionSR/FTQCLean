import FTQCLean.FT.AharonovBenOr.CatComparatorAddressed
import FTQCLean.FT.AharonovBenOr.CatComparatorNativeX

/-!
# Addressed difference of paired comparator records

These are fixed basis histories. A tape difference is kept at its actual
address, so two writes at the same address may cancel. A difference at
an earlier cut need not be an irrevocably recorded measurement.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed

open SplitX

variable {I : Type} [DecidableEq I]

def tapeX (w : Wires) (b : Bool) : Wires :=
  { w with tape := w.tape ^^ b }

theorem eval_tapeX (f : NativeX) (w : Wires) (b : Bool) :
    f.eval (tapeX w b) = tapeX (f.eval w) b := by
  have hc := f.eval_controls w
  have hd := f.eval_controls (tapeX w b)
  have ht := f.eval_tape w
  have hu := f.eval_tape (tapeX w b)
  cases he : f.eval (tapeX w b) with
  | mk l r t =>
    cases hg : f.eval w with
    | mk l' r' t' =>
      rw [he] at hd hu
      rw [hg] at hc ht
      simp only [tapeX, Wires.mk.injEq] at hd hu ⊢
      refine ⟨hd.1.trans hc.1.symm, hd.2.trans hc.2.symm, ?_⟩
      change t' = _ at ht
      rw [hu, ht]
      generalize w.tape = z
      generalize f.first.tape = x
      generalize f.second.tape = y
      generalize (w.left && w.right) = m
      generalize (!(w.left ^^ f.first.left ^^ f.notLeftBefore) &&
        !(w.right ^^ f.first.right ^^ f.notRightBefore)) = n
      cases z <;> cases b <;> cases x <;> cases y <;> cases m <;> cases n <;> rfl

theorem eval_complement_tapeX (f : NativeX) (w : Wires) (b : Bool) :
    f.eval (tapeX (invertControls w) b) =
      tapeX (invertControls (f.eval w)) (b ^^ f.leakBit) := by
  rw [eval_tapeX, f.eval_complement]
  cases f.eval w <;> simp only [tapeX, invertControls, Wires.mk.injEq, true_and]
  rename_i l r t
  cases t <;> cases b <;> cases f.leakBit <;> decide

structure NativeSlot (I : Type) where
  key : I × Nat
  faults : NativeX

def nativeStep (s : History.State I) (a : NativeSlot I) : History.State I :=
  putWires s a.key.1 a.key.2 (a.faults.eval (getWires s a.key.1 a.key.2))

def nativeRun (s : History.State I) (xs : List (NativeSlot I)) : History.State I :=
  xs.foldl nativeStep s

def paired (s : History.State I) (d : I × Nat → Bool) : History.State I :=
  ⟨fun i => !s.cat i, fun k => s.tape k ^^ d k⟩

def addLeak (d : I × Nat → Bool) (a : NativeSlot I) (k : I × Nat) : Bool :=
  if k = a.key then d k ^^ a.faults.leakBit else d k

theorem nativeStep_paired (s : History.State I) (d : I × Nat → Bool) (a : NativeSlot I) :
    nativeStep (paired s d) a = paired (nativeStep s a) (addLeak d a) := by
  have h : getWires (paired s d) a.key.1 a.key.2 =
      tapeX (invertControls (getWires s a.key.1 a.key.2)) (d a.key) := rfl
  unfold nativeStep
  rw [h, eval_complement_tapeX]
  simp only [putWires, paired, tapeX, invertControls]
  congr 1
  · funext i
    split <;> try rfl
    split <;> rfl
  · funext k
    by_cases hk : k = a.key
    · subst k
      simp [addLeak]
    · simp [addLeak, hk]

def leakLedger (d : I × Nat → Bool) (xs : List (NativeSlot I)) (k : I × Nat) : Bool :=
  (xs.foldl addLeak d) k

theorem nativeRun_paired (s : History.State I) (d : I × Nat → Bool) (xs : List (NativeSlot I)) :
    nativeRun (paired s d) xs = paired (nativeRun s xs) (leakLedger d xs) := by
  induction xs generalizing s d with
  | nil => rfl
  | cons a xs ih =>
    change nativeRun (nativeStep (paired s d) a) xs = _
    rw [nativeStep_paired, ih]
    rfl

theorem leakLedger_of_absent (d : I × Nat → Bool) (xs : List (NativeSlot I)) (k : I × Nat)
    (h : ∀ a ∈ xs, k ≠ a.key) : leakLedger d xs k = d k := by
  induction xs generalizing d with
  | nil => rfl
  | cons a xs ih =>
    change leakLedger (addLeak d a) xs k = _
    rw [ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp [addLeak, h a (List.mem_cons_self ..)]

theorem leakLedger_selected (d : I × Nat → Bool) (pre post : List (NativeSlot I))
    (a : NativeSlot I) (hp : ∀ b ∈ pre, a.key ≠ b.key)
    (hq : ∀ b ∈ post, a.key ≠ b.key) :
    leakLedger d (pre ++ a :: post) a.key = (d a.key ^^ a.faults.leakBit) := by
  simp only [leakLedger, List.foldl_append, List.foldl_cons]
  change leakLedger (addLeak (leakLedger d pre) a) post a.key = _
  rw [leakLedger_of_absent _ _ _ hq]
  simp only [addLeak, ite_true]
  rw [leakLedger_of_absent _ _ _ hp]

theorem nativeRun_tape_different_iff (s : History.State I) (xs : List (NativeSlot I))
    (k : I × Nat) :
    (nativeRun (paired s fun _ => false) xs).tape k ≠ (nativeRun s xs).tape k ↔
      leakLedger (fun _ => false) xs k = true := by
  rw [nativeRun_paired]
  change (((nativeRun s xs).tape k) ^^ leakLedger (fun _ => false) xs k) ≠
    (nativeRun s xs).tape k ↔ _
  cases (nativeRun s xs).tape k <;> cases leakLedger (fun _ => false) xs k <;> decide

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
