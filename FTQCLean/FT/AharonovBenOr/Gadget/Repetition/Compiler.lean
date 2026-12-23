/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Rectangle
import FTQCLean.FT.AharonovBenOr.Foundation.SupportedChannel
import FTQCLean.FT.AharonovBenOr.Foundation.BasisPartition

/-!
# Physical repetition compiler

The input, intermediate and output bases are actual tensor factors.
The only variable channel choices are at the leaves. The fixed wiring
makes a row of fanout outputs into one input of every private syndrome
processor. The following transpose puts one corrected wire of every
input into each transversal call. Neither operation copies quantum data.
-/

namespace FTQCLean.AharonovBenOr.Repetition

noncomputable section

open SupportedChannel

scoped instance labelsFinite (m r : ℕ) : Fintype (Labels m r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ r ih => exact inferInstanceAs (Fintype (Fin m → Labels m r))

scoped instance labelsDecEq (m r : ℕ) : DecidableEq (Labels m r) := by
  induction r with
  | zero => exact inferInstanceAs (DecidableEq Bool)
  | succ r ih => exact inferInstanceAs (DecidableEq (Fin m → Labels m r))

variable {m r : ℕ} {I O : Type}

/-- An adversary chooses the local channel at this particular occurrence.
The only constraint on a marked leaf is trace preservation. -/
abbrev Local :=
  ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O],
    (g : Gate I O) → (f : Bool) →
      SupportedChannel (fun x y => f = false → y = g x)

/-- A concrete implementation, including a clean choice on marked locations. -/
def quiet : Local :=
  fun {_ _} _ _ _ _ g _ => (compute g).weaken fun _ _ h _ => h

/-- An arbitrary complete family may be installed on a marked gate. -/
def onMark [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] (g : Gate I O)
    (K : KrausFamily (I → Bool) (O → Bool)) (h : K.IsTP) (f : Bool) :
    SupportedChannel (fun x y => f = false → y = g x) :=
  if hf : f = false then quiet g f
  else (arbitrary K h).weaken fun _ _ _ he => (hf he).elim

/-- The basis fanout is also realized by the coherent cat isometry. -/
def coherentFan (j : Fin m) : SupportedChannel (fun x y => y = fan m x) :=
  embed ⟨fan m, fun _ _ h => funext fun _ => congrFun h j⟩

abbrev Rows (I : Type) (m r : ℕ) := I × Fin m → Bundle m r (Fin m)
abbrev Votes (I : Type) (m r : ℕ) := I × Fin m → Bundle m r Unit

def splitRows (I : Type) (m r : ℕ) : Bundle m (r + 1) I ≃ Votes I m r where
  toFun x ij _ := x ij.1 ij.2
  invFun v i j := v (i, j) ()
  left_inv _ := rfl
  right_inv _ := rfl

def transposeBank (I : Type) (m r : ℕ) : Rows I m r ≃ Rows I m r where
  toFun u ij a := u (ij.1, a) ij.2
  invFun u ij a := u (ij.1, a) ij.2
  left_inv _ := rfl
  right_inv _ := rfl

def feed (I : Type) (m r : ℕ) : Votes I m r ≃ (Fin m → Bundle m r I) where
  toFun v j i := v (i, j) ()
  invFun w ij _ := w ij.2 ij.1
  left_inv _ := rfl
  right_inv _ := rfl

def columns (O : Type) (m r : ℕ) : Bundle m (r + 1) O ≃ (Fin m → Bundle m r O) where
  toFun y j o := y o j
  invFun w o j := w j o
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Devices (m r : ℕ) := Address (width m) r → Local

/-- The prefix of a physical location determines exactly one recursive call. -/
def sub (d : Devices m (r + 1)) (s : Slot m) : Devices m r :=
  fun a => d (index m s, a)

/-- Compilation from leaf devices only. Each internal operation is a
composition or tensor product of its children up to wire permutations. -/
def compile (m : ℕ) : (r : ℕ) → {I O : Type} → [Fintype I] → [DecidableEq I] →
    [Fintype O] → [DecidableEq O] → (e : I ↪ Fin m) → (g : Gate I O) →
    (F : Labels (width m) r) → Devices m r → SupportedChannel (Run m r e g F)
  | 0, _, _, _, _, _, _, _, g, F, d => d () g F
  | r + 1, I, O, _, _, _, _, e, g, F, d => by
    let A := parallel fun ij : I × Fin m =>
      compile m r (singletonAt ij.2) (fan m) (F (index m (.inl (e ij.1, ij.2))))
        (sub d (.inl (e ij.1, ij.2)))
    let B := parallel fun ij : I × Fin m =>
      compile m r (Function.Embedding.refl _) (correct ij.2)
        (F (index m (.inr (.inl (e ij.1, ij.2))))) (sub d (.inr (.inl (e ij.1, ij.2))))
    let C := parallel fun j : Fin m =>
      compile m r e g (F (index m (.inr (.inr j)))) (sub d (.inr (.inr j)))
    let U := A.rewire (splitRows I m r) (Equiv.refl _)
    let V := B.rewire (transposeBank I m r) (Equiv.refl _)
    let W := C.rewire (feed I m r) (columns O m r)
    refine (U.thenDo (V.thenDo W)).weaken ?_
    rintro x y ⟨u, hu, v, hv, hw⟩
    exact ⟨u, v, fun i j => hu (i, j), fun i j => hv (i, j), hw⟩

/-- A nonzero Kraus matrix element, on its own actual input, propagates
a sparse disagreement through the complete recursively compiled circuit. -/
theorem compile_close [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {k : ℕ} (hm : 4 * k < m) (e : I ↪ Fin m) (g : Gate I O)
    (F : Labels (width m) r) (d : Devices m r) (hf : Labels.Sparse k F)
    (a : (compile m r e g F d).channel.Index)
    (x : Bundle m r I) (y : Bundle m r O)
    (ha : (compile m r e g F d).channel.op a y x ≠ 0)
    (z : I → Bool) (hx : ∀ i, Labels.SparseDisagreement k (x i) (z i)) :
    ∀ o, Labels.SparseDisagreement k (y o) (g z o) :=
  ((compile m r e g F d).support a x y ha).close hm hf hx

end

end FTQCLean.AharonovBenOr.Repetition
