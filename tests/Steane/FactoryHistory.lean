/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.HistoryReduction
/-! # Signed factory faults, rejected records, and physical fault ownership -/

open Matrix Finset Steane713 Steane713.Ancilla Steane713.Syndrome
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.Extraction
open Steane713.Ancilla.FactoryHistory

namespace FactoryHistoryRegression

private def flip (j : Wire) : Label := (Pi.single j 1,0)

private def fan : FactoryHistory.History where
  value t b := if t = .hadamard ∧ b = false then flip 6 else 0

private def row6 : Word := ![1,0,1,0,1,0,1]

/-- One original Hadamard location creates two four-wire X frames through the
encoder and verification CNOTs. This record is accepted. -/
theorem fanout : fan.charged = {.encode false (.hadamardOrWait 6)} ∧
    (candidate fan).x = row6 ∧ (verifierFrame fan).x = row6 ∧
    (candidate fan).support.card = 4 ∧ accepts row6 = true := by decide +kernel

/-- The propagated word is an X stabilizer on the known candidate. Its four
matrix columns must never be charged as four new physical faults. -/
theorem fanout_stabilizer : act (candidate fan) zeroKet = zeroKet := by
  have op : candidate fan = Pauli.ofX row6 := by decide +kernel
  have mem : row6 ∈ S := (accepts_iff _).mp fanout.2.2.2.2
  rw [op]
  funext x
  have eq := measured_pauli .bit (Pauli.ofX row6) zeroKet x
  change act (Pauli.ofX row6) zeroKet x = coefficient (Pauli.ofX row6) x * zeroKet (x-row6) at eq
  rw [eq]
  have iff : x - row6 ∈ S ↔ x ∈ S := by
    constructor
    · intro hx
      simpa using S.add_mem hx mem
    · exact fun hx => S.sub_mem hx mem
  simp only [coefficient, GenPauli.ofX_phase, ZMod.val_zero, pow_zero, GenPauli.ofX_z,
    zero_dotProduct, one_mul, zeroKet_apply]
  rw [propext iff]

private def mixed : FactoryHistory.History where
  value t b := match t with
    | .check 0 => flip 0
    | .read => if b then 0 else (0,Pi.single 0 1)
    | _ => 0
  phase t b := if t = .check 0 ∧ b = false then Pi.single 0 1 else 0

private def u : Word := Pi.single 0 1

/-- i(X ⊗ X) after the first verification CNOT and a subsequent candidate Z
wait yield iZX = -iXZ. Both CNOT factors still count as one address. -/
theorem signed_path : mixed.charged = {.check (.gate 0), .check (.readOrWait 0 false)} ∧
    candidate mixed = (⟨u,u,3⟩ : Pauli Wire) ∧ verifierFrame mixed = Pauli.X 0 := by
  decide +kernel

theorem signed_branch : output mixed u = scale • act (⟨u,u,3⟩ : Pauli Wire) zeroKet := by
  rw [output_eq, signed_path.2.1, weight, signed_path.2.2]
  simp [u, coefficient, zeroKet_apply]

theorem impossible_record : output mixed 0 = 0 := by
  have out : (0 : Word) - (verifierFrame mixed).x ∉ S := by
    rw [signed_path.2.2, ← accepts_iff]
    decide +kernel
  rw [output_eq, show weight mixed 0 = 0 from not_ne_iff.mp (mt (weight_ne_zero _ _).mp out),
    zero_smul]

private def reject : FactoryHistory.History where
  value t b := if t = .check 0 ∧ b = true then flip 0 else 0

theorem reject_frames : candidate reject = 1 ∧ verifierFrame reject = Pauli.X 0 ∧
    reject.charged = {.check (.gate 0)} := by decide +kernel

/-- Independent resident addresses can have perfectly correlated labels in a
single history. Both verifier records reject; neither raw ket vanishes. -/
theorem double_reject : firstAccepted u u = none ∧ (halfRecord (u,u,0,0)).port = true ∧
    product (output reject u) (output reject u) 0 = scale ^ 4 ∧ scale ^ 4 ≠ 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, pow_ne_zero _ scale_ne_zero⟩
  rw [output_eq, reject_frames.1, weight, reject_frames.2.1]
  have zero : (fun _ : Wire => (0 : F2)) ∈ S := S.zero_mem
  simp [u, coefficient, zeroKet_apply, product, act, pow_succ, zero, mul_assoc]

theorem switches_to_backup : firstAccepted u 0 = some true ∧
    weight reject u ≠ 0 ∧ weight 0 0 ≠ 0 := by
  refine ⟨by decide +kernel, (weight_ne_zero ..).2 ?_, (weight_ne_zero ..).2 ?_⟩
  · rw [reject_frames.2.1]
    simp [u]
  · rw [show verifierFrame (0 : FactoryHistory.History) = 1 from by decide +kernel]
    simp

private def both : HalfHistory := ⟨fun _ => reject,0,0⟩
private def raw : HalfRaw := (u,u,0,0)

/-- The backup is physically consumed on the exhausted raw transcript. Both
factory amplitudes and the measured spare amplitude multiply the data row. -/
theorem exhausted_consumption {d : Ket} (hd : d ∈ code.codeSpace) :
    both.run .bit raw d = (scale ^ 3 * (1 / 4)) • d ∧ scale ^ 3 * (1 / 4) ≠ 0 := by
  let g := compiled both.extraction both.words .bit both.half.backup
  have rows : pull g .bit both.half.backup raw = raw := by decide +kernel
  have chosen : measuredWord g .bit both.half.backup = 1 := by decide +kernel
  have spare : spareWord g both.half.backup = 1 := by decide +kernel
  have trueSector : both.half.report .bit 1 = report 0 := by decide +kernel
  have result : ((both.check .bit).exiting .bit 1) = 1 := by decide +kernel
  have vf (b : Bool) : both.half.detector b = (u,0) := by
    change detectorLabel reject = (u,0)
    simp [detectorLabel, reject_frames.2.1, u]
  have ver : verifier (u,0) u = scale := by
    have step := measured_pauli .bit (pauli (u,0)) zeroKet u
    change verifier (u,0) u = coefficient (pauli (u,0)) u * zeroKet (u-(pauli (u,0)).x) at step
    rw [step]
    simp [coefficient, pauli, xz, zeroKet_apply]
  have coeff : (both.check .bit).weight .bit 1 raw = scale ^ 3 * (1 / 4) := by
    change Extraction.amp both.half g .bit 1 raw = _
    unfold Extraction.amp Extraction.scalar
    rw [chosen, spare, rows, halfAmp, trueSector]
    simp [factor, vf, raw, ver, coefficient, zeroKet_apply]
    ring
  have transfer := both.transfer .bit raw 1 hd
  rw [result, coeff] at transfer
  exact ⟨by simpa only [act, map_one, one_mulVec] using transfer,
    mul_ne_zero (pow_ne_zero _ scale_ne_zero) (by norm_num)⟩

open ExRecWiring Steane713.Syndrome.Wiring Steane713.Syndrome.WaitHistory

private def circuit : Schedule (Fin 2) 1 where
  wire := ![.initial 0, .terminal 0]
  ports := ![.hadamard 0 1]
  input_iff := by decide +kernel
  output_iff := by decide +kernel

private def resident : Resident circuit where
  bank := fun _ => false
  exclusive := by decide +kernel
  placement i := by fin_cases i; rfl

private def clean : HalfHistory := ⟨0,0,0⟩

private def sample (hit : Bool) : LayoutHistory (Fin 2) 1 where
  gates := 0
  ec e p a := if hit ∧ e = 0 ∧ p = .first ∧ a = .bit then both else clean

private abbrev Site := Wiring.Site (Fin 2) 1

private def checkSite (b : Bool) : Site := .inl (0,.first,.bit,.factory b (.check (.gate 0)))

private def faults : Finset Site := {checkSite false,checkSite true}

private theorem sample_fixed (hit : Bool) : (sample hit).FixesCandidates := by
  have empty : candidate (0 : FactoryHistory.History) = 1 := by decide +kernel
  intro e p a b
  change act (candidate (((sample hit).ec e p a).attempts b)) zeroKet = zeroKet
  dsimp only [sample]
  split
  · change act (candidate reject) zeroKet = zeroKet
    simp only [reject_frames.1, act, map_one, one_mulVec]
  · change act (candidate 0) zeroKet = zeroKet
    simp only [empty, act, map_one, one_mulVec]

private theorem sample_path (hit : Bool) : (sample hit).path = if hit then faults else ∅ := by
  have empty : (0 : FactoryHistory.History).charged = ∅ := by decide +kernel
  ext loc
  simp only [LayoutHistory.path, mem_filter, mem_univ, true_and]
  cases loc with
  | inr g =>
    rcases g with ⟨i,j⟩
    cases hit <;> simp [LayoutHistory.hit, sample, faults, checkSite, GenPauli.support, pauli,
      xz, Symp.support]
  | inl g =>
    rcases g with ⟨e,p,a,t⟩
    change decide (t ∈ ((sample hit).ec e p a).charged) = true ↔ _
    rw [decide_eq_true_eq]
    dsimp only [sample]
    split
    · rename_i eq
      rcases eq with ⟨hh,rfl,rfl,rfl⟩
      subst hit
      rw [show both = HalfHistory.mk (fun _ => reject) 0 0 from rfl, factory_only_charges]
      cases t <;> simp [faults, checkSite, reject_frames.2.2]
      aesop
    · rename_i eq
      rw [show clean = HalfHistory.mk 0 0 0 from rfl, factory_only_charges]
      cases hit <;> simp_all [faults, checkSite]

private noncomputable def w (b : Bool) : ℝ := if b then 1 / 4 else 3 / 4

private noncomputable def law {R : Type*} [Fintype R] (d : Input R) :
    AdvNoise (fixedModel circuit resident decodeZ d) Bool where
  w := w
  w_nonneg b := by cases b <;> norm_num [w]
  w_sum := by norm_num [Fintype.sum_bool, w]
  path b := (sample b).path
  real b := ⟨sample b,sample_fixed b,Subset.rfl⟩
  rate _ := 1 / 2
  sum_superset_le A := by
    classical
    rw [sum_filter, Fintype.sum_bool, prod_const]
    simp only [sample_path, Bool.false_eq_true, ite_false, ite_true]
    by_cases emp : A = ∅
    · subst A; norm_num [w]
    have pos := card_pos.mpr (nonempty_of_ne_empty emp)
    by_cases inc : A ⊆ faults
    · have cap := (card_le_card inc).trans_eq (show faults.card = 2 by decide)
      have cases : A.card = 1 ∨ A.card = 2 := by omega
      rcases cases with h | h <;> norm_num [w, inc, emp, h]
    · simp [inc, emp]

/-- With probability 1/4 the same verifier gate on both attempts flips. Its
two original addresses flag the H rectangle, and the entire decoded law agrees. -/
theorem correlated_factory_readout {R : Type*} [Fintype R] (d : Input R) :
    let reduced := (fixedReduction circuit resident decodeZ d).reduce (law d)
    reduced.w true = 1 / 4 ∧ reduced.path true = {0} ∧ reduced.out = (law d).out := by
  have eq := fixed_one_level circuit resident decodeZ d (law d) (q := 1/2) (fun _ => le_rfl)
  refine ⟨rfl, (eq.2.1 true).trans ?_, eq.2.2.1⟩
  change bad circuit.wire (sample true).path = {0}
  rw [sample_path]
  decide +kernel

end FactoryHistoryRegression
