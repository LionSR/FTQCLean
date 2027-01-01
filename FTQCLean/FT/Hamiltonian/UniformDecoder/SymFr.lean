/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Hamiltonian.UniformDecoder.PauliB

/-!
# Lemma 15.7: the flips of the blocks of the decoder, in the basis of the circuit

The \*-decoder reads the run of the simulation after a change of basis (`QHam.decB`): a
Hadamard transform of three cells of every encoder of a preparation, and the disentangling of
the measured ancillas. A flip of cells and qubits after this change of basis is, before it, a
Pauli frame with explicit phases (`QHam.flFrame`): a flipped cell of the Hadamard transform
gives the sign of its value, a flipped cell of a measurement in the basis `Z` flips its measured
qubit, and a flipped cell of a measurement in the basis `X` gives the sign of its measured
qubit. No constant appears.

## Main statements

* `QHam.decB_shift`: the amplitude after the change of basis at a flipped configuration.
* `QHam.starFam_fl_eq`: the flips of the blocks of the \*-decoder are such flips.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.67).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The frame, before the change of basis of the decoder, of the flip of the cells `T` and of
the qubits `x` after it.** -/
noncomputable def flFrame (E : STower.Circuit Out) (σ : E.L → ℕ) (T : (ftW E σ).L → Bool)
    (x : (ftW E σ).Q → F2) : PFrame (ftW E σ).L (ftW E σ).Q where
  flip := fun l => if l ∈ prepCells E σ then false else T l
  cph := fun l b => if l ∈ prepCells E σ ∧ T l = true ∧ b = true then -1 else 1
  pauli := ⟨x + mCopy E σ T, mZ E σ T, 0⟩

/-- The cells of the block `i` of the \*-decoder flipped by the word `d`. -/
noncomputable def blkT (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (d : W7) : (ftW E σ).L → Bool :=
  Sum.elim (fun l => cellWord (liveCell E σ l.val) d) (fun _ => 0) i

/-- The qubits of the block `i` of the \*-decoder flipped by the word `d`. -/
noncomputable def blkX (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (d : W7) : (ftW E σ).Q → F2 :=
  Sum.elim (fun _ => 0) (fun q => qubWord (dataQub E σ q) d) i

/-- The flip of a block of the \*-decoder is the flip of its cells and of its qubits. -/
theorem starFam_fl_eq (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (d : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).fl i d p = (p.1 + blkT E σ i d, p.2 + blkX E σ i d) := by
  rcases i with l | q <;> simp [starFam, blkT, blkX, flCells, flQubs]

/-- The flips of a block do not touch the measured ancillas. -/
theorem blkX_ancQub (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (d : W7) (l : E.L) (j : Fin 7) :
    blkX E σ i d (ancQub E σ l j) = 0 := by
  rcases i with l' | q
  · rfl
  · change qubWord (dataQub E σ q) d (ancQub E σ l j) = 0
    exact sum_eq_zero fun j' _ => ite_eq_right_iff.mpr fun h =>
      absurd (congrArg Prod.fst h) Sum.inl_ne_inr

/-- **A flip after the Hadamard transform of the cells of `C`** is, before it, the flip off `C`
and the sign of the flipped cells of `C`. -/
theorem cellHad_shift {L Q : Type} [Fintype L] [DecidableEq L]
    (C : Finset L) (T : L → Bool) (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    cellHad C ξ (p.1 + T, p.2) =
      cellHad C (fun r => (∏ l ∈ C, if T l && r.1 l then (-1 : ℂ) else 1) *
        ξ (r.1 + fun l => if l ∈ C then false else T l, r.2)) p := by
  set T' : L → Bool := fun l => if l ∈ C then false else T l
  rw [cellHad_apply, cellHad_apply]
  refine congrArg _ (Fintype.sum_equiv (Equiv.addRight T') _ _ fun s => ?_)
  have hb : ∀ a b c : Bool, a = c + b ↔ a + b = c := by decide
  have hiff : (∀ l, l ∉ C → s l = (p.1 + T) l) ↔ ∀ l, l ∉ C → (s + T') l = p.1 l :=
    forall_congr' fun l => imp_congr_right fun hl => by
      simp only [Pi.add_apply, T', hl, ite_false]
      exact hb _ _ _
  have hTT : s + T' + T' = s := by
    rw [add_assoc, show T' + T' = 0 from funext fun l => BooleanRing.add_self _, add_zero]
  have hsg : cellSign C s (p.1 + T) =
      cellSign C (s + T') p.1 * ∏ l ∈ C, if T l && (s + T') l then (-1 : ℂ) else 1 := by
    have key : ∀ a b c : Bool, (if (a && (b + c)) = true then (-1 : ℂ) else 1) =
        (if (a && b) = true then -1 else 1) * (if (c && a) = true then -1 else 1) := by
      intro a b c
      rw [ite_neg_one_eq_sg, ite_neg_one_eq_sg, ite_neg_one_eq_sg, ← F2.sign_add]
      congr 1
      revert a b c
      decide
    have hsT : ∀ l ∈ C, (s + T') l = s l := fun l hl => by
      simp only [Pi.add_apply, T', hl, ite_true]
      cases s l <;> rfl
    rw [cellSign, cellSign, ← prod_mul_distrib]
    refine prod_congr rfl fun l hl => ?_
    rw [hsT l hl, Pi.add_apply]
    exact key _ _ _
  simp only [Equiv.coe_addRight, hTT]
  split_ifs with h1 h2 h2
  · exact (congrArg (· * ξ (s, p.2)) hsg).trans (mul_assoc _ _ _)
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- The Hadamard transform of cells commutes with a translation of the qubits. -/
theorem cellHad_add_snd {L Q : Type} [Fintype L] [DecidableEq L] (C : Finset L)
    (ξ : Cfg L Q → ℂ) (s : L → Bool) (y w : Q → F2) :
    cellHad C ξ (s, y + w) = cellHad C (fun r => ξ (r.1, r.2 + w)) (s, y) :=
  rfl

/-- A factor that depends only on the qubits comes out of the Hadamard transform of cells. -/
theorem cellHad_mul_snd {L Q : Type} [Fintype L] [DecidableEq L] (C : Finset L)
    (f : (Q → F2) → ℂ) (g : Cfg L Q → ℂ) (s : L → Bool) (y : Q → F2) :
    cellHad (Q := Q) C (fun r => f r.2 * g r) (s, y) = f y * cellHad C g (s, y) := by
  simp only [cellHad_apply]
  rw [mul_left_comm (f y), mul_sum _ _ (f y)]
  refine congrArg (_ * ·) (sum_congr rfl fun t _ => ?_)
  split_ifs
  · ring
  · rw [mul_zero]

/-- The phase of the frame `QHam.flFrame` is the sign of the flipped cells of `QHam.prepCells`. -/
theorem flFrame_ph (E : STower.Circuit Out) (σ : E.L → ℕ) (T : (ftW E σ).L → Bool)
    (x : (ftW E σ).Q → F2) (s : (ftW E σ).L → Bool) :
    (flFrame E σ T x).ph s = ∏ l ∈ prepCells E σ, if T l && s l then (-1 : ℂ) else 1 := by
  rw [PFrame.ph, ← Fintype.prod_ite_mem (prepCells E σ)]
  refine Fintype.prod_congr _ _ fun l => ?_
  simp only [flFrame]
  by_cases hl : l ∈ prepCells E σ <;> cases T l <;> cases s l <;> simp [hl]

/-- **The sign of the change of basis at a flipped configuration**, for a flip of qubits off the
measured ancillas of the measurements in the basis `X`: the sign at the configuration times the
sign of the `Z` bits of the flipped cells against the qubits. -/
theorem mSign_flFrame (E : STower.Circuit Out) (σ : E.L → ℕ) (T : (ftW E σ).L → Bool)
    (x : (ftW E σ).Q → F2)
    (hx : ∀ l i, measKind E l = some true → x (ancQub E σ l i) = 0)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    mSign E σ (p.1 + T, p.2 + x) =
      mSign E σ p * F2.sign ℂ (mZ E σ T ⬝ᵥ (p.2 + mCopy E σ p.1 + (x + mCopy E σ T))) := by
  rw [mSign_eq, mSign_eq, mZ_dotProduct, ← F2.sign_add, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun l _ => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hk : measKind E l = some true
  · simp only [hk, ↓reduceIte, Pi.add_apply, hx l i hk, mCopy_ancQub E σ _ hk, add_zero, bf_add]
    ring
  · simp [hk]

/-- **The amplitude after the change of basis of the decoder at a flipped configuration** is
the amplitude of the run moved by the frame `QHam.flFrame`, for a flip of qubits off the
measured ancillas of the measurements in the basis `X`. -/
theorem decB_shift (E : STower.Circuit Out) (σ : E.L → ℕ) (T : (ftW E σ).L → Bool)
    (x : (ftW E σ).Q → F2)
    (hx : ∀ l i, measKind E l = some true → x (ancQub E σ l i) = 0)
    (ξ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    decB E σ ξ (p.1 + T, p.2 + x) = decB E σ ((flFrame E σ T x).act ξ) p := by
  have hL : decB E σ ξ (p.1 + T, p.2 + x) = mSign E σ (p.1 + T, p.2 + x) *
      cellHad (prepCells E σ) ξ (p.1 + T, p.2 + mCopy E σ p.1 + (x + mCopy E σ T)) := by
    have e : p.2 + x + mCopy E σ (p.1 + T) = p.2 + mCopy E σ p.1 + (x + mCopy E σ T) := by
      rw [mCopy_add]
      abel
    change mSign E σ _ * cellHad (prepCells E σ) ξ (p.1 + T, p.2 + x + mCopy E σ (p.1 + T)) = _
    rw [e]
  have hR : decB E σ ((flFrame E σ T x).act ξ) p = mSign E σ p *
      cellHad (prepCells E σ) ((flFrame E σ T x).act ξ) (p.1, p.2 + mCopy E σ p.1) := rfl
  have hact : (flFrame E σ T x).act ξ = fun r =>
      F2.sign ℂ (mZ E σ T ⬝ᵥ (r.2 + (x + mCopy E σ T))) *
      ((∏ l ∈ prepCells E σ, if T l && r.1 l then (-1 : ℂ) else 1) *
        ξ (r.1 + fun l => if l ∈ prepCells E σ then false else T l,
          r.2 + (x + mCopy E σ T))) := by
    rw [PFrame.act_eq_mono]
    funext r
    have e1 : (flFrame E σ T x).pauli.phase.val = 0 := rfl
    have e2 : (-1 : ℂ) ^ ((flFrame E σ T x).pauli.z ⬝ᵥ (r.2 + (flFrame E σ T x).pauli.x)).val =
        F2.sign ℂ (mZ E σ T ⬝ᵥ (r.2 + (x + mCopy E σ T))) := rfl
    have e3 : r + ((flFrame E σ T x).flip, (flFrame E σ T x).pauli.x) =
        (r.1 + fun l => if l ∈ prepCells E σ then false else T l, r.2 + (x + mCopy E σ T)) :=
      rfl
    simp only [PFrame.mono, PFrame.shiftE, flFrame_ph, Equiv.coe_addRight, e1, e2, e3,
      pow_zero, one_mul]
    ring
  rw [hL, hR, hact, cellHad_add_snd, cellHad_shift _ T _ (p.1, p.2 + mCopy E σ p.1),
    mSign_flFrame E σ T x hx p,
    cellHad_mul_snd (prepCells E σ) fun y => F2.sign ℂ (mZ E σ T ⬝ᵥ (y + (x + mCopy E σ T)))]
  ring

/-- The ideal run in the basis of the decoder is the change of basis of the ideal run. -/
theorem runB0_eq_decB (E : STower.Circuit Out) (σ : E.L → ℕ) :
    runB0 E σ = decB E σ (runC (ftW E σ).prog (idealM (ftW E σ))) := by
  rw [runB0, runB]
  exact congrArg _ (runC_congr fun x _ => gSand_one (ftW E σ) x.1)

end QHam
