/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.WaitHistory.Vertex
import FTQCLean.FT.Threshold.Steane.WaitHistory.Readout

/-!
# Joint transcript law for an ordered program

The physical program depends only on the hardware history. Ownership is used in
the proof to compute a logical normalizer at each gate and a residual Pauli on
each resident bank. Neither can depend on the raw measurement randomness.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.CNOT
open Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.WaitHistory

variable {n : ℕ} (v : Fin n → Vertex) (own : Fin n → Bool → Bool)

def frames : (k : ℕ) → k ≤ n → Frames
  | 0, _ => 1
  | k+1, h => let i : Fin n := ⟨k,h⟩
              (v i).rest (own i) (frames k (Nat.le_of_succ_le h))

def noiseAt (i : Fin n) := (v i).noise (own i) (frames v own i.val i.isLt.le)

def coarseAt (i : Fin n) := (v i).gate.logical (noiseAt v own i)

def records : (k : ℕ) → k ≤ n → Type
  | 0, _ => Unit
  | k+1, h => records k (Nat.le_of_succ_le h) × (v ⟨k,h⟩).Raw

instance recordsFinite : (k : ℕ) → (h : k ≤ n) → Fintype (records v k h)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | k+1, h => @instFintypeProd _ _ (recordsFinite k (Nat.le_of_succ_le h)) inferInstance

noncomputable def physical : (k : ℕ) → (h : k ≤ n) → records v k h → EndPair
  | 0, _, _ => .id
  | k+1, h, (t,r) => ((v ⟨k,h⟩).branch r).comp (physical k (Nat.le_of_succ_le h) t)

noncomputable def amplitude : (k : ℕ) → (h : k ≤ n) → records v k h → ℂ
  | 0, _, _ => 1
  | k+1, h, (t,r) => amplitude k (Nat.le_of_succ_le h) t *
      (v ⟨k,h⟩).amp (frames v own k (Nat.le_of_succ_le h)) r

theorem amplitude_mass (k : ℕ) (h : k ≤ n) : ∑ r, Complex.normSq (amplitude v own k h r) = 1 := by
  induction k with
  | zero => change (∑ _ : Unit, Complex.normSq 1) = 1; simp
  | succ k ih => exact product_mass _ _ (ih (Nat.le_of_succ_le h)) ((v ⟨k,h⟩).mass _)

def logicalPrefix (k : ℕ) (h : k ≤ n) :=
  (List.finRange k).map fun j => coarseAt v own (j.castLE h)

private theorem snoc (gs : List Logical) (g : Logical) (d : State) :
    runLogic (gs ++ [g]) d = g.run (runLogic gs d) := by
  induction gs generalizing d with
  | nil => rfl
  | cons a gs ih => exact ih (a.run d)

theorem logical_encoded (gs : List Logical) {d : State} (hd : d ∈ Encoded) :
    runLogic gs d ∈ Encoded := by
  induction gs generalizing d with
  | nil => exact hd
  | cons g rest ih => exact ih (g.preserves hd)

theorem prefix_transfer (k : ℕ) (h : k ≤ n) (r : records v k h) {d : State} (hd : d ∈ Encoded) :
    physical v k h r d = amplitude v own k h r •
      applyPair (frames v own k h) (runLogic (logicalPrefix v own k h) d) := by
  induction k with
  | zero => change d = (1 : ℂ) • applyPair 1 d; rw [pair_one,one_smul]
  | succ k ih =>
    obtain ⟨t,r⟩ := r
    let i : Fin n := ⟨k,h⟩
    let le := Nat.le_of_succ_le h
    have step : logicalPrefix v own (k+1) h = logicalPrefix v own k le ++ [coarseAt v own i] := by
      simp only [logicalPrefix, List.finRange_succ_last, List.map_append, List.map_map,
        List.map_cons, List.map_nil]
      rfl
    change (v i).branch r (physical v k le t d) = _
    rw [ih le t, map_smul, Vertex.transfer _ _ _ _ (logical_encoded _ hd), smul_smul, step, snoc]
    rfl

variable {Ref Out : Type*} [Fintype Ref] [DecidableEq Out]

noncomputable def distribution (decode : Registers → Out) (d : Input Ref) (o : Out) : ℝ :=
  ∑ r : records v n le_rfl,
    readout (decode ∘ correctPair) (fun t => physical v n le_rfl r (d.ket t)) o

theorem distribution_eq (decode : Registers → Out) (d : Input Ref)
    (hr : ∀ b, Readable (frames v own n le_rfl b)) :
    distribution v decode d = logicalOut decode d ((List.finRange n).map (coarseAt v own)) := by
  let gs := logicalPrefix v own n le_rfl
  let P := frames v own n le_rfl
  have fix := corrected_readout decode (fun t => runLogic gs (d.ket t))
    (fun t => logical_encoded gs (d.encoded t)) (P false) (P true) (hr false) (hr true)
  funext o
  have each (r : records v n le_rfl) :
      readout (decode ∘ correctPair) (fun t => physical v n le_rfl r (d.ket t)) o =
        Complex.normSq (amplitude v own n le_rfl r) * logicalOut decode d gs o := by
    rw [logicalOut, ← fix o]
    simp only [readout, prefix_transfer v own _ _ r (d.encoded _), Pi.smul_apply,
      smul_eq_mul, Complex.normSq_mul, mul_sum, mul_ite, mul_zero]
    rfl
  simp only [distribution, each, ← sum_mul, amplitude_mass, one_mul]
  rfl

end Steane713.Syndrome.WaitHistory
