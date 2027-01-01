/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.PauliReduction
/-! # A candidate-changing encoder source and the unconditional one-level law -/

open Finset Matrix ExRecWiring Steane713 Steane713.Ancilla Steane713.Syndrome
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.WaitHistory Steane713.Syndrome.Wiring
open Steane713.Ancilla.FactoryHistory

namespace ConsumedCandidateRegression

private def u (j : Wire) : Word := Pi.single j 1

/-- Z on both outputs of the final candidate encoder CNOT, whose endpoints
are 3 and 0. Its action on the verified zero ket is a single Z on wire 4. -/
private def pairZ : FactoryHistory.History where
  value t b := if t = .encoder 8 ∧ b = false then (0,u 3 + u 0) else 0

private def source : Location := .encode false (.cnotOrWait 8 2)
private def primary : HalfHistory := ⟨fun b => if b then 0 else pairZ,0,0⟩

theorem remote_column : pairZ.charged = {source} ∧
    (candidate pairZ).support = {0,3} ∧ representativeOf (candidate pairZ) = Pauli.Z 4 ∧
    primary.half.backup = false ∧ primary.selectedWire = 4 ∧
    4 ∉ (EncoderLoc.cnotOrWait 8 2).sites := by decide +kernel

theorem same_ket : act (Pauli.Z 4) zeroKet = act (candidate pairZ) zeroKet := by
  rw [← remote_column.2.2.1]
  exact representative_action _

private def zz : Pauli Wire := Pauli.ofZ (u 3 + u 0)

private noncomputable def lastError : (EncoderLoc.cnotOrWait 8 2).Error :=
  ⟨Pauli.toMatrix zz,(Pauli.isSupportedOn_toMatrix zz).mono (by decide +kernel)⟩

/-- The native one-location QICLean Kraus operator from the original
verification theorem and the signed slot model agree at every verifier row. -/
theorem old_native_row (m : Word) :
    ((QIC.factory (.faulty source lastError)).kraus QuantumCircuit.KrausGate.ev
      (QIC.path _ m)).col (fun _ => ()) = output pairZ m := by
  rw [QIC.factory_kraus,QIC.record_path]
  change read m (couple univ (product (damagedEncoder (.cnotOrWait 8 2) lastError)
    (cnotLayer encoderGates (hadamards.col 0)))) = _
  have damaged : damagedEncoder (.cnotOrWait 8 2) lastError = act zz zeroKet := by
    rw [← encoder_ideal]
    rfl
  rw [damaged,encoder_ideal,output_eq,show candidate pairZ = zz from by decide +kernel]
  have det : verifierFrame pairZ = 1 := by decide +kernel
  rw [weight_eq,det,show act (1 : Pauli Wire) zeroKet = zeroKet by simp [act]]
  funext x
  have raw (v : Ket) : read m (couple univ (product v zeroKet)) x = v x * zeroKet (m+x) := by
    simp [Ancilla.read,couple,flipAt,product,cx,config,Pi.add_def]
  have coupleEq : zeroKet x * zeroKet (m+x) = zeroKet x * zeroKet m := by
    rw [← raw zeroKet,couple_ideal]
    rfl
  have diag := Extraction.measured_pauli .bit zz zeroKet x
  change act zz zeroKet x = Extraction.coefficient zz x * zeroKet (x-0) at diag
  rw [raw,diag,sub_zero,mul_assoc,coupleEq]
  change _ = zeroKet m * _
  rw [diag,sub_zero]
  ring

theorem old_accepts_changed :
    ∃ Q : Pauli Wire, Q.weight ≤ 1 ∧ output pairZ 0 = scale • act Q zeroKet := by
  let p := QIC.path (.faulty source lastError) 0
  have eq := old_native_row 0
  have row : output pairZ 0 = scale • act (candidate pairZ) zeroKet := by
    rw [output_eq,weight_eq,show verifierFrame pairZ = 1 from by decide +kernel]
    simp [act,zeroKet_apply]
  obtain ⟨Q,small,hq⟩ := qic_accepted_representative source lastError p
    (by rw [show QIC.record _ p = 0 from QIC.record_path _ 0]; decide +kernel)
    scale_ne_zero _ (eq.trans row)
  exact ⟨Q,small,eq.symm.trans hq⟩

private def word4 : Word := ![1,0,1,0,1,0,1]

theorem changed_candidate : act (candidate pairZ) zeroKet ≠ zeroKet := by
  intro eq
  have val := congrFun (same_ket.trans eq) word4
  have row := Extraction.measured_pauli .bit (Pauli.Z 4) zeroKet word4
  change act (Pauli.Z 4) zeroKet word4 =
    Extraction.coefficient (Pauli.Z 4) word4 * zeroKet (word4 - (0 : Word)) at row
  have mem : word4 ∈ S := (accepts_iff _).mp (by decide +kernel)
  rw [row] at val
  have factor : Extraction.coefficient (Pauli.Z 4) word4 = -1 := by
    simp [Extraction.coefficient, show word4 4 = 1 from rfl, show (1 : F2).val = 1 from rfl]
  rw [factor] at val
  have neg : -scale = scale := by simpa [zeroKet_apply, mem] using val
  exact scale_ne_zero (by linear_combination -neg / 2)

private def pulse : FactoryHistory.History where
  value t b := if t = .read ∧ b = false then (u 1,u 1) else 0
  phase t b := if t = .read ∧ b = false then Pi.single 1 1 else 0

private def reject : FactoryHistory.History where
  value t b := if t = .check 2 ∧ b = true then (u 2,0) else 0

private def yPrimary : HalfHistory := ⟨fun b => if b then 0 else pulse,0,0⟩
private def yBackup : HalfHistory := ⟨fun b => if b then pulse else reject,0,0⟩

private def residual : Axis → Pauli Wire
  | .bit => Pauli.Z 1
  | .phase => Pauli.X 1

theorem coupled_banks : yPrimary.half.backup = false ∧ yBackup.half.backup = true ∧
    ∀ (a : Axis) (h : HalfHistory), h ∈ [yPrimary, yBackup] →
      (h.normalCheck a).exiting a 1 = residual a ∧ (h.normalCheck a).word a 1 = u 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro a h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl <;> cases a <;> decide +kernel

/-- On either physical port, surviving records give the displaced syndrome and
the signed residual on the data. Such a record exists on every listed check. -/
theorem live_record (a : Axis) {h : HalfHistory} (hh : h ∈ [yPrimary, yBackup]) :
    ∃ r : HalfRaw, (h.normalCheck a).weight a 1 r ≠ 0 ∧ report r.2.2.1 = report (u 1) ∧
      ∀ d ∈ code.codeSpace, h.run a r d = (h.normalCheck a).weight a 1 r • act (residual a) d := by
  obtain ⟨out,word⟩ := coupled_banks.2.2 a h hh
  have mass := (h.normalCheck a).mass a 1
  have existsRow : ∃ r, (h.normalCheck a).weight a 1 r ≠ 0 := by
    by_contra! empty
    simp [empty] at mass
  obtain ⟨r,hr⟩ := existsRow
  refine ⟨r,hr,(normalized_report hr).trans (congrArg report word),?_⟩
  intro d hd
  simpa only [out, act, map_one, one_mulVec] using normalized_transfer h a r 1 hd

private def circuit : Schedule (Fin 2) 1 where
  wire := ![.initial 0,.terminal 0]
  ports := ![.hadamard 0 1]
  input_iff := by decide +kernel
  output_iff := by decide +kernel

private def resident : Resident circuit where
  bank := fun _ => false
  exclusive := by decide +kernel
  placement i := by fin_cases i; rfl

private def both : HalfHistory := ⟨fun _ => reject,0,0⟩
private def clean : HalfHistory := ⟨0,0,0⟩
private def early : Six
  | .first, .bit => yPrimary
  | _, _ => clean

/-- The same one-source EC is benign on an encoded input. On a distinct
incoming Z sector its output contains a genuine logical Z. The boundary
contract bounds the remaining syndrome and preserves this logical disturbance. -/
theorem incoming_sector : (normalizedEC early).out 1 = 1 ∧
    (normalizedEC early).out (Pauli.Z 0) = Pauli.ofZ DecoderBoundary.triple ∧
    (Pauli.ofZ DecoderBoundary.triple : Pauli Wire) ∈ code.normalizer ∧
    (Pauli.ofZ DecoderBoundary.triple : Pauli Wire).toSymp ∉ code.hat := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
  · rw [Steane713.code, CSSCode.ofZ_mem_normalizer_toStabCode_iff, css,
      CSSCode.ofWeaklySelfDual_C_X, LinearCode.dual_dual]
    have eq : report DecoderBoundary.triple = report 0 := by decide +kernel
    simpa only [add_zero] using (mem_translate _ _).mpr eq
  · rw [Steane713.code,CSSCode.mem_hat_toStabCode]
    rintro ⟨_,hz⟩
    have rejectWord : accepts DecoderBoundary.triple ≠ true := by decide +kernel
    exact rejectWord ((accepts_iff _).mpr hz)

private def sample (badRun : Bool) : LayoutHistory (Fin 2) 1 where
  gates := 0
  ec e p a := if e = 0 ∧ p = .first ∧ a = .bit then if badRun then both else primary else clean

private abbrev Site := Wiring.Site (Fin 2) 1
private def atFactory (b : Bool) (l : Location) : Site := .inl (0,.first,.bit,.factory b l)
private def hits : Bool → Finset Site
  | false => {atFactory false source}
  | true => {atFactory false (.check (.gate 2)),atFactory true (.check (.gate 2))}

private theorem sample_path (b : Bool) : (sample b).path = hits b := by
  have empty : (0 : FactoryHistory.History).charged = ∅ := by decide +kernel
  have rej : reject.charged = {.check (.gate 2)} := by decide +kernel
  ext loc
  simp only [LayoutHistory.path, mem_filter, mem_univ, true_and]
  cases loc with
  | inr g =>
    rcases g with ⟨i,j⟩
    cases b <;> simp [LayoutHistory.hit, sample, hits, atFactory, GenPauli.support, pauli,
      xz, Symp.support]
  | inl g =>
    rcases g with ⟨e,p,a,t⟩
    change decide (t ∈ ((sample b).ec e p a).charged) = true ↔ _
    rw [decide_eq_true_eq]
    dsimp only [sample]
    split
    · rename_i eq
      rcases eq with ⟨rfl,rfl,rfl⟩
      cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false, primary, both,
        factory_only_charges]
      · cases t <;> simp [hits,atFactory]
        split <;> simp_all [remote_column.1]
      · cases t <;> simp [hits,atFactory,rej]
        aesop
    · rw [show clean = HalfHistory.mk 0 0 0 from rfl,factory_only_charges]
      cases b <;> simp_all [hits,atFactory]

private noncomputable def w (b : Bool) : ℝ := if b then 1/4 else 3/4

/-- The single-location encoder history has mass 3/4; the two coincident
verifier faults have joint mass 1/4. They exhaust both resident attempts. -/
private noncomputable def law {R : Type*} [Fintype R] (d : Input R) :
    AdvNoise (allModel circuit resident decodeZ d) Bool where
  w := w
  w_nonneg b := by cases b <;> norm_num [w]
  w_sum := by norm_num [w,Fintype.sum_bool]
  path b := (sample b).path
  real b := ⟨sample b,Subset.rfl⟩
  rate _ := 3/4
  sum_superset_le A := by
    classical
    rw [sum_filter,Fintype.sum_bool,prod_const,sample_path,sample_path]
    by_cases emp : A = ∅
    · subst A; norm_num [w]
    have pos := card_pos.mpr (ne_empty_iff_nonempty.mp emp)
    by_cases first : A ⊆ hits false
    · have no : ¬ A ⊆ hits true := by
        intro inc
        have sub := subset_inter first inc
        rw [show hits false ∩ hits true = ∅ from by decide] at sub
        exact emp (subset_empty.mp sub)
      have cap := (card_le_card first).trans_eq (show (hits false).card = 1 by decide)
      have size : A.card = 1 := by omega
      norm_num [w, first,no,size]
    · by_cases last : A ⊆ hits true
      · have cap := (card_le_card last).trans_eq (show (hits true).card = 2 by decide)
        have sizes : A.card = 1 ∨ A.card = 2 := by omega
        rcases sizes with size | size <;> norm_num [w,first,last,size]
      · simp only [first,last,ite_false,add_zero]
        positivity

theorem decoded_history {R : Type*} [Fintype R] (d : Input R) :
    let reduced := (allReduction circuit resident decodeZ d).reduce (law d)
    reduced.w false = 3/4 ∧ reduced.w true = 1/4 ∧ reduced.path false = ∅ ∧
      reduced.path true = {0} ∧ reduced.out = (law d).out := by
  have eq := all_history circuit resident decodeZ d (law d) (q := 3/4) (fun _ => le_rfl)
  refine ⟨rfl,rfl,(eq.2.1 false).trans ?_,(eq.2.1 true).trans ?_,eq.2.2.1⟩ <;>
    change bad circuit.wire (sample _).path = _ <;> rw [sample_path] <;> decide +kernel

end ConsumedCandidateRegression
