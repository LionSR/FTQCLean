/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.LocationFault

/-!
# Fault histories and their physical toric measurement branches

Each list entry is one charged physical location fault. Faults in a round are
grouped at their physical time slices. Earlier entries multiply on the left at
a tied location. This preserves the phase even if a description lists overlapping
insertions. The last record is a fresh perfect syndrome with no fault locations.
-/

open Finset Matrix

namespace Toric.Extraction

variable {L : ℕ}

def install (fs : List (Fault L)) : Insertions L :=
  fs.foldr (fun f h => f.insert.combine h) (quiet L)

theorem component_mul {ι : Type} [Fintype ι] (s : Sector) (P Q : Pauli ι) :
    s.component (P * Q) = s.component P + s.component Q := by cases s <;> rfl

private theorem component_prop (s : Sector) (d : Direction) (P : Pauli (Wire L)) :
    s.component (propagate d P) = act s d (s.component P) := by cases s <;> rfl

private theorem frame_combine (s : Sector) (h k : Insertions L) (ds : List Direction)
    (F P Q : Pauli (Wire L)) (hf : s.component F = s.component P + s.component Q) :
    s.component (frameAfter (h.combine k) ds F) =
      s.component (frameAfter h ds P) + s.component (frameAfter k ds Q) := by
  induction ds generalizing F P Q with
  | nil => exact hf
  | cons d ds ih =>
    apply ih
    simp only [Insertions.combine, component_mul, component_prop, hf, act_add]
    abel

theorem output_combine (s : Sector) (h k : Insertions L) :
    s.component (h.combine k).output = s.component h.output + s.component k.output := by
  have hf := frame_combine s h k schedule _ _ _ (component_mul s h.prepared k.prepared)
  simp only [Insertions.output, component_mul, component_data]
  change s.component (h.outputIdle * k.outputIdle) +
    data (s.component (frameAfter (h.combine k) schedule (h.prepared * k.prepared))) = _
  rw [component_mul, hf]
  change (_ + _) + (data (s.component h.finalFrame) + data (s.component k.finalFrame)) = _
  abel

/-- Classical record flips of simultaneous physical insertions add, even when
the underlying Pauli operators anticommute. -/
theorem flip_combine (h k : Insertions L) :
    (h.combine k).flip = h.flip + k.flip := by
  have hf (s : Sector) := frame_combine s h k schedule _ _ _ (component_mul s h.prepared k.prepared)
  funext a
  cases a with
  | inl v =>
    have e := congrFun (hf .z) (.inl (.inl v))
    change (h.readError (.inl v) + k.readError (.inl v)) +
      (h.combine k).finalFrame.z (.inl (.inl v)) = _
    change (h.combine k).finalFrame.z (.inl (.inl v)) = _ + _ at e
    rw [e]
    change (_ : F2) = (h.readError _ + _) + (k.readError _ + _)
    abel
  | inr v =>
    have e := congrFun (hf .x) (.inl (.inr v))
    change (h.readError (.inr v) + k.readError (.inr v)) +
      (h.combine k).finalFrame.x (.inl (.inr v)) = _
    change (h.combine k).finalFrame.x (.inl (.inr v)) = _ + _ at e
    rw [e]
    change (_ : F2) = (h.readError _ + _) + (k.readError _ + _)
    abel

/-- Physical data damage of simultaneous insertions is additive in each sector.
Individual factors may anticommute, so this theorem only forgets their global phases. -/
theorem install_output (s : Sector) (fs : List (Fault L)) :
    s.component (install fs).output = (fs.map fun f => s.component f.insert.output).sum := by
  induction fs with
  | nil => change s.component (quiet L).output = 0; rw [quiet_output]; cases s <;> rfl
  | cons f fs ih =>
    change s.component (f.insert.combine (install fs)).output = _
    rw [output_combine, ih]
    rfl

def evolved (hs : List (List (Fault L))) (E : Pauli (Edge L)) : Pauli (Edge L) :=
  hs.foldl (fun F fs => (install fs).output * F) E

def cost (hs : List (List (Fault L))) : ℕ := hs.flatten.length

/-- Actual deterministic records on an encoded input with Pauli `E`, ending in a
perfect syndrome of the final data frame. -/
def records (hL : 2 ≤ L) : List (List (Fault L)) → Pauli (Edge L) → List (Anc L → F2)
  | [], E => [Pauli.syndrome (checks hL) E]
  | fs :: rest, E => (Pauli.syndrome (checks hL) E + (install fs).flip) ::
      records hL rest ((install fs).output * E)

/-- Physical branch operator corresponding to an entire list of observed records. -/
noncomputable def memoryOperator : List (List (Fault L)) → List (Anc L → F2) →
    Matrix (Edge L → F2) (Edge L → F2) ℂ
  | [], [r] => dataOperator ((recordEquiv L).symm r)
  | [], _ => 0
  | _ :: _, [] => 0
  | fs :: rest, r :: rs => memoryOperator rest rs * faultyOperator (install fs) r

theorem one_round (hL : 2 ≤ L) (h : Insertions L) (r : Anc L → F2) (E : Pauli (Edge L))
    {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace) :
    faultyOperator h r *ᵥ (Pauli.toMatrix E *ᵥ ψ) =
      if r = Pauli.syndrome (checks hL) E + h.flip then
        readPhase (r + h.readError) h.finalFrame • (Pauli.toMatrix (h.output * E) *ᵥ ψ) else 0 := by
  have hr : record ((recordEquiv L).symm (r + h.flip)) = r + h.flip :=
    (recordEquiv L).apply_symm_apply _
  have he : r + h.flip = Pauli.syndrome (checks hL) E ↔
      r = Pauli.syndrome (checks hL) E + h.flip := by
    constructor <;> intro e
    · rw [← e, add_assoc, F2.vec_add_self, add_zero]
    · rw [e, add_assoc, F2.vec_add_self, add_zero]
  rw [faultyOperator_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    dataOperator_on_input_error hL _ E hψ, hr]
  simp only [he, map_mul, ← Matrix.mulVec_mulVec]
  split <;> simp

/-- On any encoded vector a history has a single possible record. On that branch
its action is the physically evolved data Pauli up to a unit-modulus scalar. -/
theorem memoryOperator_on_encoded (hL : 2 ≤ L) (hs : List (List (Fault L))) (E : Pauli (Edge L))
    (rs : List (Anc L → F2)) {ψ : (Edge L → F2) → ℂ}
    (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ memoryOperator hs rs *ᵥ (Pauli.toMatrix E *ᵥ ψ) =
      if rs = records hL hs E then c • (Pauli.toMatrix (evolved hs E) *ᵥ ψ) else 0 := by
  induction hs generalizing E rs with
  | nil =>
    refine ⟨1, norm_one, ?_⟩
    rcases rs with _ | ⟨r,_ | ⟨v,vs⟩⟩
    · simp [memoryOperator, records]
    · have hr : record ((recordEquiv L).symm r) = r := (recordEquiv L).apply_symm_apply _
      simpa [memoryOperator, records, evolved, hr] using
        (dataOperator_on_input_error hL ((recordEquiv L).symm r) E hψ)
    · simp [memoryOperator, records]
  | cons fs rest ih =>
    cases rs with
    | nil => exact ⟨1, norm_one, by simp [memoryOperator, records]⟩
    | cons r rs =>
      obtain ⟨c,hc,hm⟩ := ih ((install fs).output * E) rs
      let k := readPhase (r + (install fs).readError) (install fs).finalFrame
      refine ⟨k*c, by rw [norm_mul, hc, norm_readPhase, mul_one], ?_⟩
      rw [memoryOperator, ← Matrix.mulVec_mulVec, one_round hL _ _ _ hψ]
      simp only [records, List.cons.injEq]
      by_cases h : r = Pauli.syndrome (checks hL) E + (install fs).flip
      · rw [ite_eq_left h, Matrix.mulVec_smul, hm]
        by_cases hr : rs = records hL rest ((install fs).output * E) <;> simp [hr, h, k, smul_smul,
          evolved]
      · simp [h]

end Toric.Extraction
