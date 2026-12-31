/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FrameGadgets
import FTQCLean.Codes.Quantum.Distillation

/-!
# Fault tolerance of encoded magic-state distillation (Protocol 13.4)

This file formalizes the fault-tolerance argument after Protocol 13.4 of Gottesman's
Section 13.5.1, in the Pauli-frame model of `FTQCLean.FT.FrameGadgets`: magic-state distillation
run on blocks of the code `Q` used for fault tolerance, with fault-tolerant gadgets for `Q`.

## The model

`Q` has stabilizer space `V` (distance `2 t + 1`) and a logical operator `Z̄ ∈ N(S) \ S`. The
distillation code `D` (the 15-qubit code `QRM15` in the book) is a CSS code on `κ`; each qubit of
`D` is a block of `Q`, so a frame of the concatenated code is a family `E : κ → Symp ι F2`.

* **Steps 1–2** (one block per qubit of `D`): a non-fault-tolerant magic-state preparation `P`
  (exact when it has no fault: `P.out φ ∈ V`, i.e. the encoded magic state with no error),
  followed by a fault-tolerant EC gadget `Ec` (ECRP and ECCP). After the twirl of
  Section 13.5.2 the logical state of each block is the magic state or its `Z̄` image, so the
  block decodes, with as many errors as the EC gadget has faults, to `b • Z̄` for a bit `b`
  (hypothesis `htwirl`; `Distillation.piKron_twirlT_eq_sum` is the Hilbert-space statement).
* **Steps 3–7** (`PauliFrame.DistillGadget.IsEncodedDistill`): the fault-tolerant `Q`-gadgets
  simulate the logical circuit of Protocol 13.3 (Theorem 10.1 / GPP, GCP, MCP): if the blocks
  decode to the logical `Z̄` pattern `b` with `r_j` errors and the gadgets have `s` faults,
  `∑ r_j + s ≤ t`, the round accepts exactly when `b` has trivial `X` syndrome of `D`
  (`b ∈ C_X^⊥`, eqs. (13.23)–(13.26)), and an accepted output decodes with `∑ r_j + s` errors to
  the ideal magic state if `b ∈ C_Z` and to its `Z̄` image otherwise.

## Main results

* `PauliFrame.magic_block_good` (step 1 without fault): a block whose preparation has no fault
  carries no logical error after step 2 (`b = 0`), by uniqueness of decoding.
* **Protocol 13.4, faults in step 1 vs later steps** (`PauliFrame.protocol134_decodes`): if fewer
  than `d` magic preparations are faulty (any number of faults each) and steps 2–7 have at most
  `t` faults, an accepted output is at most as many errors away from the ideal encoded magic
  state as there are faults in steps 2–7, for every distillation code `D` of `Z`-distance `d`.
* `PauliFrame.protocol134_isPPP`, `PauliFrame.protocol134_isPCP`: with `t < d` (`t ≤ 2` for the
  15-qubit code) the encoded distillation satisfies PPP and PCP: one fault (or two, if `Q`
  corrects two errors) anywhere, including one in step 1 and one later, is tolerated.
* `PauliFrame.protocol134_qrm15_isPPP`, `PauliFrame.protocol134_qrm15_isPCP`: the 15-qubit code.
* `PauliFrame.idealDistill_isEncodedDistill`: the hypothesis on steps 3–7 is met by the ideal
  logical implementation, so it is consistent.
* `PauliFrame.encodedRound_combine`: an encoded round realizes one node `Distillation.combine` of
  the distillation tree of `FTQCLean.Codes.Quantum.Distillation`, and
  `PauliFrame.iterated_needs_faulty_preps` (step 8): `r` nested rounds output an accepted bad
  state only if at least `d ^ r` magic preparations of the first level are faulty.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 13.5.1 (Protocols 13.3 and 13.4, eqs. (13.20)–(13.26), the paragraphs after
Protocol 13.4, pp. 238–240), Section 13.5.2.
-/

open Finset

namespace PauliFrame

section Encoded

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}

/-- **A fault-free magic preparation leaves no logical error.** If the preparation is exact and
the EC gadget is fault tolerant, a block that decodes to `b • Z̄` within the correction radius has
`b = 0`: it also decodes to the trivial logical frame (ECCP), and decoding is unique. -/
theorem magic_block_good {Φec : Type*} (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {Zbar : Symp ι F2} (hZ : Zbar ∈ Symp.dual V) (hZV : Zbar ∉ V) {Ec : ECGadget ι Φec}
    (hEc : Ec.IsFTEC V t) {e : Symp ι F2} (he : e ∈ V) {φ : Φec} (hφ : Ec.faults φ ≤ t)
    {b : F2} (hb : Decodes V (Ec.faults φ) (Ec.out e φ) (b • Zbar)) : b = 0 := by
  have h0 : Decodes V t (Ec.out e φ) 0 :=
    hEc.eccp 0 e 0 φ (Symp.dual V).zero_mem ⟨0, by simp, by simpa using he⟩ (by omega)
  have hmem := Decodes.add_mem_of_decodes hV hd hb h0 ((Symp.dual V).smul_mem b hZ)
    (Symp.dual V).zero_mem (by omega)
  rcases F2.eq_zero_or_eq_one b with h | h
  · exact h
  · rw [h, one_smul, add_zero] at hmem
    exact absurd hmem hZV

/-- The fault-tolerant `Q`-gadgets of steps 3–7 of Protocol 13.4 on the `|κ|` blocks: the output
block after decoding the distillation code, the acceptance of the syndrome measurement of
step 6, and the number of faults. -/
structure DistillGadget (κ ι Ψ : Type*) [Fintype ι] where
  /-- The frame of the output block. -/
  out : (κ → Symp ι F2) → Ψ → Symp ι F2
  /-- The round is accepted. -/
  Accept : (κ → Symp ι F2) → Ψ → Prop
  /-- The number of faulty locations. -/
  faults : Ψ → ℕ

variable {κ Ψ : Type*} [Fintype κ]

/-- **Steps 3–7 of Protocol 13.4 are a fault-tolerant simulation of Protocol 13.3**: if the
blocks decode to the logical `Z̄` pattern `b` with `r_j` errors and the gadgets have `s` faults,
`∑ r_j + s ≤ t`, the round accepts exactly when `b ∈ C_X^⊥` (no `X` syndrome of `D`), and an
accepted output decodes with `∑ r_j + s` errors to the ideal magic state when `b ∈ C_Z` and to
its `Z̄` image otherwise (eqs. (13.23)–(13.26)). -/
def DistillGadget.IsEncodedDistill (G : DistillGadget κ ι Ψ) (D : CSSCode κ)
    (V : Submodule F2 (Symp ι F2)) (t : ℕ) (Zbar : Symp ι F2) : Prop :=
  ∀ (E : κ → Symp ι F2) (b : κ → F2) (r : κ → ℕ) (ψ : Ψ),
    (∀ j, Decodes V (r j) (E j) (b j • Zbar)) → ∑ j, r j + G.faults ψ ≤ t →
      (G.Accept E ψ ↔ b ∈ D.C_X.dual) ∧
        (G.Accept E ψ → (b ∈ D.C_Z → Decodes V (∑ j, r j + G.faults ψ) (G.out E ψ) 0) ∧
          (b ∉ D.C_Z → Decodes V (∑ j, r j + G.faults ψ) (G.out E ψ) Zbar))

/-- A branch of Protocol 13.4: the branches of the magic preparations (step 1), of the EC
gadgets (step 2) and of the gadgets of steps 3–7. -/
structure P134Faults (κ Φm Φec Ψ : Type*) where
  /-- The branch of the magic preparation of each block. -/
  prep : κ → Φm
  /-- The branch of the EC gadget of each block. -/
  ec : κ → Φec
  /-- The branch of the gadgets of steps 3–7. -/
  distill : Ψ

variable {Φm Φec : Type*}

/-- The blocks after steps 1–2. -/
def p134Blocks (P : PrepGadget ι Φm) (Ec : ECGadget ι Φec) (φ : P134Faults κ Φm Φec Ψ) :
    κ → Symp ι F2 :=
  fun j => Ec.out (P.out (φ.prep j)) (φ.ec j)

/-- **Protocol 13.4** as a preparation gadget for the encoded magic state: steps 1–2 on every
block, then steps 3–7, post-selected on acceptance. -/
def protocol134 (P : PrepGadget ι Φm) (Ec : ECGadget ι Φec) (G : DistillGadget κ ι Ψ) :
    PrepGadget ι {φ : P134Faults κ Φm Φec Ψ // G.Accept (p134Blocks P Ec φ) φ.distill} where
  out φ := G.out (p134Blocks P Ec φ.val) φ.val.distill
  faults φ := ∑ j, (P.faults (φ.val.prep j) + Ec.faults (φ.val.ec j)) + G.faults φ.val.distill

/-- The faults of steps 2–7. -/
def P134Faults.laterFaults (Ec : ECGadget ι Φec) (G : DistillGadget κ ι Ψ)
    (φ : P134Faults κ Φm Φec Ψ) : ℕ :=
  ∑ j, Ec.faults (φ.ec j) + G.faults φ.distill

/-- The blocks whose magic preparation (step 1) has a fault. -/
def P134Faults.faultyPreps (P : PrepGadget ι Φm) (φ : P134Faults κ Φm Φec Ψ) : Finset κ :=
  univ.filter fun j => P.faults (φ.prep j) ≠ 0

/-- **Protocol 13.4: faults in step 1 versus faults in the later steps** (Gottesman, p. 240).
Let `D` have `Z`-distance at least `d` (every undetected logical `Z` error of weight `< d` is a
stabilizer; `d = 3` for the 15-qubit code). If fewer than `d` magic preparations are faulty
(each with any number of faults: "only one or two magic states are bad, and the distillation
procedure will detect the error") and steps 2–7 have at most `t` faults ("all the steps except
for step 1 are built out of fault-tolerant gadgets for `Q`"), then an accepted output is at most
as many errors away from the ideal encoded magic state as there are faults in steps 2–7. -/
theorem protocol134_decodes (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {Zbar : Symp ι F2} (hZ : Zbar ∈ Symp.dual V) (hZV : Zbar ∉ V) {P : PrepGadget ι Φm}
    (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V) {Ec : ECGadget ι Φec} (hEc : Ec.IsFTEC V t)
    (htwirl : ∀ φm φec, Ec.faults φec ≤ t →
      ∃ b : F2, Decodes V (Ec.faults φec) (Ec.out (P.out φm) φec) (b • Zbar))
    {D : CSSCode κ} {G : DistillGadget κ ι Ψ} (hG : G.IsEncodedDistill D V t Zbar) {d : ℕ}
    (hD : D.ZDistGE d)
    (φ : {φ : P134Faults κ Φm Φec Ψ // G.Accept (p134Blocks P Ec φ) φ.distill})
    (hlate : φ.val.laterFaults Ec G ≤ t) (hbad : (φ.val.faultyPreps P).card < d) :
    Decodes V (φ.val.laterFaults Ec G) ((protocol134 P Ec G).out φ) 0 := by
  obtain ⟨φ, hacc⟩ := φ
  change ∑ j, Ec.faults (φ.ec j) + G.faults φ.distill ≤ t at hlate
  have hec : ∀ j, Ec.faults (φ.ec j) ≤ t := fun j =>
    le_trans (Finset.single_le_sum (f := fun j => Ec.faults (φ.ec j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (by omega)
  choose b hb using fun j => htwirl (φ.prep j) (φ.ec j) (hec j)
  have hb0 : ∀ j, P.faults (φ.prep j) = 0 → b j = 0 := fun j h0 =>
    magic_block_good hV hd hZ hZV hEc (hP _ h0) (hec j) (hb j)
  have hnorm : hammingNorm b < d := by
    refine lt_of_le_of_lt (Finset.card_le_card fun j hj => ?_) hbad
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P134Faults.faultyPreps] at hj ⊢
    exact fun h0 => hj (hb0 j h0)
  obtain ⟨hiff, hout⟩ := hG (p134Blocks P Ec φ) b (fun j => Ec.faults (φ.ec j)) φ.distill hb hlate
  have hbX : b ∈ D.C_X.dual := hiff.1 hacc
  exact (hout hacc).1 (hD b hbX hnorm)

/-- The number of faulty preparations is at most the number of their faults. -/
theorem P134Faults.card_faultyPreps_le (P : PrepGadget ι Φm) (φ : P134Faults κ Φm Φec Ψ) :
    (φ.faultyPreps P).card ≤ ∑ j, P.faults (φ.prep j) := by
  rw [P134Faults.faultyPreps, Finset.card_eq_sum_ones]
  calc ∑ _j ∈ univ.filter (fun j => P.faults (φ.prep j) ≠ 0), 1
      ≤ ∑ j ∈ univ.filter (fun j => P.faults (φ.prep j) ≠ 0), P.faults (φ.prep j) :=
        Finset.sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hj).2
    _ ≤ ∑ j, P.faults (φ.prep j) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- With at most `t < d` faults in total, the output is at most as many errors away from the
ideal encoded magic state as there are faults. -/
theorem protocol134_decodes_of_le (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {Zbar : Symp ι F2} (hZ : Zbar ∈ Symp.dual V) (hZV : Zbar ∉ V) {P : PrepGadget ι Φm}
    (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V) {Ec : ECGadget ι Φec} (hEc : Ec.IsFTEC V t)
    (htwirl : ∀ φm φec, Ec.faults φec ≤ t →
      ∃ b : F2, Decodes V (Ec.faults φec) (Ec.out (P.out φm) φec) (b • Zbar))
    {D : CSSCode κ} {G : DistillGadget κ ι Ψ} (hG : G.IsEncodedDistill D V t Zbar) {d : ℕ}
    (hD : D.ZDistGE d) (htd : t < d)
    (φ : {φ : P134Faults κ Φm Φec Ψ // G.Accept (p134Blocks P Ec φ) φ.distill})
    (hφ : (protocol134 P Ec G).faults φ ≤ t) :
    Decodes V ((protocol134 P Ec G).faults φ) ((protocol134 P Ec G).out φ) 0 := by
  have htot : (protocol134 P Ec G).faults φ =
      ∑ j, P.faults (φ.val.prep j) + φ.val.laterFaults Ec G := by
    change ∑ j, (P.faults (φ.val.prep j) + Ec.faults (φ.val.ec j)) + G.faults φ.val.distill = _
    rw [Finset.sum_add_distrib, P134Faults.laterFaults]
    ring
  have hcard := φ.val.card_faultyPreps_le P
  refine (protocol134_decodes hV hd hZ hZV hP hEc htwirl hG hD φ (by omega) (by omega)).mono ?_
  omega

/-- **PPP for encoded distillation.** -/
theorem protocol134_isPPP (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {Zbar : Symp ι F2} (hZ : Zbar ∈ Symp.dual V) (hZV : Zbar ∉ V) {P : PrepGadget ι Φm}
    (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V) {Ec : ECGadget ι Φec} (hEc : Ec.IsFTEC V t)
    (htwirl : ∀ φm φec, Ec.faults φec ≤ t →
      ∃ b : F2, Decodes V (Ec.faults φec) (Ec.out (P.out φm) φec) (b • Zbar))
    {D : CSSCode κ} {G : DistillGadget κ ι Ψ} (hG : G.IsEncodedDistill D V t Zbar) {d : ℕ}
    (hD : D.ZDistGE d) (htd : t < d) : (protocol134 P Ec G).IsPPP V t := fun φ hφ =>
  (protocol134_decodes_of_le hV hd hZ hZV hP hEc htwirl hG hD htd φ hφ).passesFilter hV
    (Symp.dual V).zero_mem

/-- **PCP for encoded distillation**: the output decodes to the ideal encoded magic state. -/
theorem protocol134_isPCP (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {Zbar : Symp ι F2} (hZ : Zbar ∈ Symp.dual V) (hZV : Zbar ∉ V) {P : PrepGadget ι Φm}
    (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V) {Ec : ECGadget ι Φec} (hEc : Ec.IsFTEC V t)
    (htwirl : ∀ φm φec, Ec.faults φec ≤ t →
      ∃ b : F2, Decodes V (Ec.faults φec) (Ec.out (P.out φm) φec) (b • Zbar))
    {D : CSSCode κ} {G : DistillGadget κ ι Ψ} (hG : G.IsEncodedDistill D V t Zbar) {d : ℕ}
    (hD : D.ZDistGE d) (htd : t < d) : (protocol134 P Ec G).IsPCP V t := fun φ hφ =>
  (protocol134_decodes_of_le hV hd hZ hZV hP hEc htwirl hG hD htd φ hφ).mono hφ

end Encoded

/-! ### The 15-qubit code and iterated distillation -/

section QRM15

/-- The 15-qubit code has `Z`-distance `3`: every undetected logical `Z` error of weight at most
two is a stabilizer. -/
theorem qrm15_zDistGE_three : QRM15.ZDistGE 3 := fun z hz hlt => by
  by_contra hz'
  have := QRM15.three_le_hammingNorm_logicalZ hz hz'
  omega

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ} {Φm Φec Ψ : Type*}

/-- **Protocol 13.4 with the 15-qubit code** (Gottesman, p. 240): if `Q` corrects `t ≤ 2` errors,
the encoded distillation satisfies PPP and PCP. -/
theorem protocol134_qrm15_isPPP (ht : t ≤ 2) (hV : V ≤ Symp.dual V)
    (hd : DistGE V (2 * t + 1)) {Zbar : Symp ι F2} (hZ : Zbar ∈ Symp.dual V) (hZV : Zbar ∉ V)
    {P : PrepGadget ι Φm} (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V) {Ec : ECGadget ι Φec}
    (hEc : Ec.IsFTEC V t)
    (htwirl : ∀ φm φec, Ec.faults φec ≤ t →
      ∃ b : F2, Decodes V (Ec.faults φec) (Ec.out (P.out φm) φec) (b • Zbar))
    {G : DistillGadget {x : Fin 4 → ZMod 2 // x ≠ 0} ι Ψ}
    (hG : G.IsEncodedDistill QRM15 V t Zbar) : (protocol134 P Ec G).IsPPP V t :=
  protocol134_isPPP hV hd hZ hZV hP hEc htwirl hG qrm15_zDistGE_three (by omega)

theorem protocol134_qrm15_isPCP (ht : t ≤ 2) (hV : V ≤ Symp.dual V)
    (hd : DistGE V (2 * t + 1)) {Zbar : Symp ι F2} (hZ : Zbar ∈ Symp.dual V) (hZV : Zbar ∉ V)
    {P : PrepGadget ι Φm} (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V) {Ec : ECGadget ι Φec}
    (hEc : Ec.IsFTEC V t)
    (htwirl : ∀ φm φec, Ec.faults φec ≤ t →
      ∃ b : F2, Decodes V (Ec.faults φec) (Ec.out (P.out φm) φec) (b • Zbar))
    {G : DistillGadget {x : Fin 4 → ZMod 2 // x ≠ 0} ι Ψ}
    (hG : G.IsEncodedDistill QRM15 V t Zbar) : (protocol134 P Ec G).IsPCP V t :=
  protocol134_isPCP hV hd hZ hZV hP hEc htwirl hG qrm15_zDistGE_three (by omega)

end QRM15

section Tree

open Distillation

variable {ι Ψ : Type*} {κ : Type} [Fintype ι] [Fintype κ] {V : Submodule F2 (Symp ι F2)}
  {t : ℕ}

/-- The logical outcome of an input block: bad when it carries the logical error `Z̄`. -/
def blockOutcome (b : F2) : Outcome := if b = 1 then .bad else .good

omit [Fintype κ] in
theorem badVec_blockOutcome (b : κ → F2) : badVec (fun j => blockOutcome (b j)) = b := by
  funext j
  simp only [badVec, blockOutcome]
  rcases F2.eq_zero_or_eq_one (b j) with h | h <;> simp [h]

/-- **An encoded round realizes one node of the distillation tree.** If the input blocks decode
to the logical `Z̄` pattern `b` and the round has few enough faults, the encoded round rejects
exactly when `Distillation.combine` rejects the inputs with outcomes `b`, and an accepted output
decodes to the ideal magic state when `combine` reports a good output and to its `Z̄` image when
it reports a bad one. -/
theorem encodedRound_combine {D : CSSCode κ} {Zbar : Symp ι F2} {G : DistillGadget κ ι Ψ}
    (hG : G.IsEncodedDistill D V t Zbar) {E : κ → Symp ι F2} {b : κ → F2} {r : κ → ℕ} {ψ : Ψ}
    (hE : ∀ j, Decodes V (r j) (E j) (b j • Zbar)) (hrs : ∑ j, r j + G.faults ψ ≤ t) :
    (¬ G.Accept E ψ ↔ combine D (fun j => blockOutcome (b j)) = .reject) ∧
      (combine D (fun j => blockOutcome (b j)) = .good →
        Decodes V (∑ j, r j + G.faults ψ) (G.out E ψ) 0) ∧
      (combine D (fun j => blockOutcome (b j)) = .bad →
        Decodes V (∑ j, r j + G.faults ψ) (G.out E ψ) Zbar) := by
  classical
  obtain ⟨hiff, hout⟩ := hG E b r ψ hE hrs
  have hnr : ¬ ∃ q, blockOutcome (b q) = Outcome.reject := by
    rintro ⟨q, hq⟩
    simp only [blockOutcome] at hq
    split_ifs at hq
  have hcomb : combine D (fun j => blockOutcome (b j)) =
      if b ∈ D.C_X.dual then (if b ∈ D.C_Z then .good else .bad) else .reject := by
    rw [combine, ite_eq_right hnr, badVec_blockOutcome]
  refine ⟨?_, fun hg => ?_, fun hb => ?_⟩
  · rw [hiff, hcomb]
    split_ifs with h1 h2 <;> simp [h1]
  · rw [hcomb] at hg
    split_ifs at hg with h1 h2
    exact (hout (hiff.2 h1)).1 h2
  · rw [hcomb] at hb
    split_ifs at hb with h1 h2
    exact (hout (hiff.2 h1)).2 h2

/-- **Step 8 of Protocol 13.4: iterated distillation.** If every bad input of the first level of
`r` nested rounds comes from a faulty magic preparation (`PauliFrame.magic_block_good`), an
accepted bad output needs at least `d ^ r` faulty preparations (for the 15-qubit code, `3 ^ r`:
"detecting up to eight erroneous magic states in the initial pool of `15²`"). -/
theorem iterated_needs_faulty_preps {D : CSSCode κ} {d : ℕ}
    (hd : ∀ z ∈ D.C_X.dual, z ∉ D.C_Z → d ≤ hammingNorm z) (r : ℕ)
    {bad faulty : (Fin r → κ) → Bool} (hbf : ∀ ℓ, bad ℓ = true → faulty ℓ = true)
    (h : treeStatus D r bad = .bad) : d ^ r ≤ #{ℓ | faulty ℓ = true} :=
  (pow_le_card_of_treeStatus_eq_bad D hd r bad h).trans
    (Finset.card_le_card fun ℓ hℓ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
      exact hbf ℓ hℓ)

end Tree

/-! ### The hypothesis on steps 3–7 can be met -/

section Ideal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {V : Submodule F2 (Symp ι F2)} {t : ℕ}

open Classical in
/-- The logical `Z̄` bit read from a block by the ideal decoder of radius `t`. -/
noncomputable def idealBit (V : Submodule F2 (Symp ι F2)) (t : ℕ) (Zbar e : Symp ι F2) : F2 :=
  if Decodes V t e Zbar then 1 else 0

theorem idealBit_eq (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1)) {Zbar : Symp ι F2}
    (hZ : Zbar ∈ Symp.dual V) (hZV : Zbar ∉ V) {e : Symp ι F2} {r : ℕ} (hr : r ≤ t) {b : F2}
    (h : Decodes V r e (b • Zbar)) : idealBit V t Zbar e = b := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [zero_smul] at h
    rw [idealBit, ite_eq_right]
    intro h'
    have := Decodes.add_mem_of_decodes hV hd h h' (Symp.dual V).zero_mem hZ (by omega)
    rw [zero_add] at this
    exact hZV this
  · rw [one_smul] at h
    rw [idealBit, ite_eq_left (h.mono hr)]

open Classical in
/-- **An ideal implementation of steps 3–7**: read the logical pattern with the ideal decoder,
accept when it has trivial `X` syndrome of `D`, and output the ideal magic state or its `Z̄`
image accordingly, with no faults. -/
noncomputable def idealDistill (D : CSSCode κ) (V : Submodule F2 (Symp ι F2)) (t : ℕ)
    (Zbar : Symp ι F2) : DistillGadget κ ι Unit where
  out E _ := if (fun j => idealBit V t Zbar (E j)) ∈ D.C_Z then 0 else Zbar
  Accept E _ := (fun j => idealBit V t Zbar (E j)) ∈ D.C_X.dual
  faults _ := 0

/-- The ideal implementation satisfies the hypothesis `DistillGadget.IsEncodedDistill`, so the
hypothesis on steps 3–7 is consistent. -/
theorem idealDistill_isEncodedDistill (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {Zbar : Symp ι F2} (hZ : Zbar ∈ Symp.dual V) (hZV : Zbar ∉ V) (D : CSSCode κ) :
    (idealDistill D V t Zbar).IsEncodedDistill D V t Zbar := by
  classical
  intro E b r ψ hE hrs
  have hr : ∀ j, r j ≤ t := fun j =>
    le_trans (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      (by simp only [idealDistill] at hrs; omega)
  have hbits : (fun j => idealBit V t Zbar (E j)) = b :=
    funext fun j => idealBit_eq hV hd hZ hZV (hr j) (hE j)
  have h0 : ∀ n, Decodes V n (0 : Symp ι F2) 0 := fun n => ⟨0, by simp, by simp⟩
  have hZ0 : ∀ n, Decodes V n Zbar Zbar := fun n =>
    ⟨0, by simp, by rw [add_zero, ZModModule.add_self]; exact V.zero_mem⟩
  refine ⟨by simp only [idealDistill, hbits], fun _ => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · simp only [idealDistill, hbits, ite_eq_left hb]
    exact h0 _
  · simp only [idealDistill, hbits, ite_eq_right hb]
    exact hZ0 _

end Ideal

end PauliFrame
