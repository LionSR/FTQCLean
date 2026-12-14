/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.KnillC4C6
import FTQCLean.FT.VerifiedCSSPrep
import FTQCLean.FT.AncillaFactory

/-!
# Knill's post-selected `C4/C6` scheme: error-detecting teleportation

Gottesman's Section 16.1 (titled only in the 2026 draft) on Knill's `C4/C6` scheme (Knill,
Nature 434, 39 (2005)): error correction by teleportation through an encoded Bell pair, used in
the *post-selected* mode, where a nontrivial syndrome rejects the run instead of being decoded.
The codes are in `FTQCLean.Codes.Quantum.KnillC4C6`.

## The model

The Pauli-frame model of `FTQCLean.FT.FrameGadgets` and `FTQCLean.FT.FTErrorCorrection`, for an
arbitrary stabilizer space `V` with `V ≤ V^⊥`:

* **Error-detecting teleportation** (`PauliFrame.edTeleport`) is Knill EC (`PauliFrame.knillEC`)
  without decoder (`PauliFrame.edTeleport_eq_knillEC`): the data block and the first block of an
  encoded Bell pair are measured transversally in the Bell basis, and the Bell record
  (`PauliFrame.edRecord`) is applied to the second block as a logical Pauli frame. The run is
  *accepted* (`PauliFrame.EDAccepts`) when the record lies in the normalizer, that is when its
  syndrome vanishes (`PauliFrame.edAccepts_iff_syn`); otherwise it is rejected.
* A two-block preparation is **Bell-bounded** up to `t` (`PauliFrame.TwoPrepGadget.IsBellBounded`)
  when, with `s ≤ t` faults, each output block is at most `s` errors away from the encoded Bell
  pair. This is the conclusion of PPP and PCP for codes of distance `2 t + 1`
  (`PauliFrame.TwoPrepGadget.isBellBounded_of_isPPP_of_isPCP`), but it makes sense for the
  error-detecting codes of Knill's scheme, whose distance is `t + 1`.
* **Ancilla preparation** (`PauliFrame.verifiedBellPrep`): Knill's encoded Bell pair is obtained
  "by preparing and verifying encoded `|++⟩|00⟩` in two encoded qubit pairs and applying an
  encoded `CNOT` from the first to the second" (Knill, p. 6). The verification is the two-level
  comparison of Gottesman's Figure 13.2 (`PauliFrame.twoLevelPrep`), with post-selection.
* **Probabilities.** Fault paths are sets of locations with a local stochastic law
  (`IsLocalStochastic`, rates at most `q`). On each fault path `Ψ` the gadget follows some branch
  whose faults lie in `Ψ` (`PostSelected.IsRealization`; the Pauli operators at the faulty
  locations are arbitrary). An attempt outputs `none` (rejected), `some true` (accepted and
  correct) or `some false` (accepted with an error) (`PostSelected.outcome`).

## Main results

* `PauliFrame.edTeleport_decodes` (**correctness of error-detecting teleportation**): if the code
  has distance at least `t + 1`, the Bell pair is Bell-bounded up to `t`, the input is `r` errors
  away from the logical frame `l` and `r + s ≤ t` for the `s` faults of the gadget, then an
  accepted run outputs the logical frame `l`, up to the errors of the second Bell block and of the
  correction (which the next error detection sees). In particular **one fault is never accepted
  with a logical error** for `C4` (`PauliFrame.c4_edTeleport_decodes`), and three faults are
  never accepted with a logical error for the level-2 code (`PauliFrame.c4c6_edTeleport_decodes`).
* `PauliFrame.edTeleport_rejects` (**error detection**): a nonzero error of weight less than `d`
  on the measured blocks is rejected when every nonzero normalizer element has weight at least
  `d`; for `C4` every single error is detected (`PauliFrame.c4_edTeleport_rejects`), for the
  level-2 code every error of weight at most `3` (`PauliFrame.c4c6_edTeleport_rejects`).
* `PauliFrame.edTeleport_accepts`: a fault-free run on a codeword is accepted.
* `PauliFrame.edTeleport_comp`: two consecutive teleportations; a logical error after both
  requires `t + 1` faults among the output-side faults of the first and all faults of the second.
* `PauliFrame.cssBellPrep_isBellBounded`, `PauliFrame.verifiedBellPrep_isBellBounded`,
  `PauliFrame.verifiedBellPrep_exists_faults_eq_zero`: the verified Bell pair is Bell-bounded for
  every CSS code and every `t`, and its fault-free branch is accepted;
  `PauliFrame.c4_verifiedBellPrep_isBellBounded` (**fault tolerance at level 1**, `t = 1`).
* `PostSelected.prob_le_of_le_card`, `PostSelected.prob_le_of_nonempty`,
  `PostSelected.isFactory_outcomeWeight`: an attempt in which a run with fewer than `d` faulty
  locations is never accepted with an error, and a fault-free run is accepted, rejects with
  probability at most `N q` and is accepted with an error with probability at most
  `N.choose d * q ^ d`; it is an ancilla factory in the sense of `AncillaFactory.IsFactory` with
  acceptance `1 - N q` and conditional error `N.choose d * q ^ d / (1 - N q)`.
* `PauliFrame.prob_edTeleport_logicalError_le`, `PauliFrame.prob_edTeleport_reject_le`,
  `PauliFrame.edTeleport_isFactory`: the located teleportation (input errors, Bell pair, Bell
  measurement, correction); `PauliFrame.c4_prob_edTeleport_logicalError_le` and
  `PauliFrame.c4_edTeleport_isFactory`: **error-detected teleportation with `C4` reduces errors
  quadratically**, the post-selected logical error being at most `N.choose 2 * q ^ 2`, with
  acceptance probability at least `1 - N q`; `PauliFrame.c4c6_prob_edTeleport_logicalError_le`:
  `N.choose 4 * q ^ 4` for the level-2 code (`PauliFrame.c4c6_edTeleport_isFactory`).
* `PostSelected.repeat_of_isFactory`, `PauliFrame.c4_edTeleport_repeat`: repeat until success;
  with `r` attempts the teleportation succeeds with probability at least `1 - (N q) ^ r` and
  delivers a logical error with probability at most `N.choose 2 * q ^ 2 / (1 - N q)`.

## Not formalized

Knill's level-2 decoding with correction of errors at known (flagged) pairs is formalized only as
the code property `KnillC6.eq_of_supported_pair_of_add_mem_dual`; the recursive preparation of
level-`l` Bell pairs through teleportation of sub-blocks, Bell-pair purification, the threshold
estimates (`3%`, extrapolated `6%`) and the resource counts of Knill's paper are not formalized.
The location accounting of the verified Bell pair is left abstract (a hypothesis `hB` bounding
its faults by its faulty locations), and is discharged for the ideal Bell pair with arbitrary
errors (`PauliFrame.TwoPrepGadget.idealWithError_faults_le_card`).

Sources: E. Knill, *Quantum computing with realistically noisy devices*, Nature 434, 39 (2005),
arXiv:quant-ph/0410199 (error-correcting teleportation, logical Bell state preparation and
postselected computing, pp. 5–7); D. Gottesman, *Surviving as a Quantum Computer in a Classical
World* (2026 draft), Section 16.1 (titled only), Section 12.4 (Knill error correction,
Theorem 12.6), Section 13.1.2 (Figure 13.2), Section 13.1.3 and Section 14.1 (local stochastic
noise, eq. (14.29)).
-/

open Finset

namespace PauliFrame

/-! ### Bell pairs within `s` errors -/

section BellBounded

variable {ι Φb : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)}

/-- A two-block preparation is **Bell-bounded** up to `t`: with `s ≤ t` faults, each output block
is at most `s` errors away from the encoded Bell pair `bellHat V`. -/
def TwoPrepGadget.IsBellBounded (Gb : TwoPrepGadget ι Φb) (V : Submodule F2 (Symp ι F2))
    (t : ℕ) : Prop :=
  ∀ φ, Gb.faults φ ≤ t → ∃ f₁ f₂ : Symp ι F2, Symp.weight f₁ ≤ Gb.faults φ ∧
    Symp.weight f₂ ≤ Gb.faults φ ∧ ((Gb.out φ).1 + f₁, (Gb.out φ).2 + f₂) ∈ bellHat V

theorem TwoPrepGadget.IsBellBounded.mono {Gb : TwoPrepGadget ι Φb} {t t' : ℕ}
    (h : Gb.IsBellBounded V t) (ht : t' ≤ t) : Gb.IsBellBounded V t' :=
  fun φ hφ => h φ (hφ.trans ht)

/-- PPP and PCP of a Bell-pair preparation for a code of distance `2 t + 1` (the hypotheses of
Theorem 12.6) make it Bell-bounded up to `t`. -/
theorem TwoPrepGadget.isBellBounded_of_isPPP_of_isPCP {Gb : TwoPrepGadget ι Φb} {t : ℕ}
    (hd : DistGE V (2 * t + 1)) (hP : Gb.IsPPP V t) (hC : Gb.IsPCP (bellHat V) t) :
    Gb.IsBellBounded V t :=
  fun φ hφ => Gb.exists_bellHat hd hP hC φ hφ

/-- The ideal Bell pair followed by arbitrary Pauli errors is Bell-bounded for every `t`. -/
theorem TwoPrepGadget.idealWithError_isBellBounded (V : Submodule F2 (Symp ι F2)) (t : ℕ) :
    (TwoPrepGadget.idealWithError ι).IsBellBounded V t := by
  intro φ _
  refine ⟨φ.1, φ.2, Nat.le_add_right _ _, Nat.le_add_left _ _, ?_⟩
  change (φ.1 + φ.1, φ.2 + φ.2) ∈ bellHat V
  rw [f2_add_self, f2_add_self]
  exact (bellHat V).zero_mem

/-- A fault-free branch of a Bell-bounded preparation is the exact encoded Bell pair. -/
theorem TwoPrepGadget.IsBellBounded.mem_bellHat {Gb : TwoPrepGadget ι Φb} {t : ℕ}
    (h : Gb.IsBellBounded V t) {φ : Φb} (hφ : Gb.faults φ = 0) : Gb.out φ ∈ bellHat V := by
  obtain ⟨f₁, f₂, h₁, h₂, hm⟩ := h φ (by omega)
  rw [hφ, Nat.le_zero, Symp.weight_eq_zero] at h₁ h₂
  rw [h₁, h₂, add_zero, add_zero] at hm
  exact hm

end BellBounded

/-! ### The verified Bell pair for CSS codes -/

section CSSBell

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CSSCode ι} {Φ₁ Φ₂ : Type*}

/-- **The CSS Bell pair from fault-bounded ancillas is Bell-bounded.** If the `|+̄⟩` and `|0̄⟩`
preparations are at most `s` errors away from their targets with `s ≤ t` faults, the Bell pair
made from them by a transversal `CNOT` is Bell-bounded up to `t`. No distance hypothesis is
needed, so this applies to error-detecting codes. -/
theorem cssBellPrep_isBellBounded {t : ℕ} {A₁ : PrepGadget ι Φ₁} {A₂ : PrepGadget ι Φ₂}
    (h₁ : A₁.IsFaultBounded (plusHat C) t) (h₂ : A₂.IsFaultBounded (zeroHat C) t) :
    (cssBellPrep A₁ A₂).IsBellBounded C.toStabCode.hat t := by
  intro φ hφ
  change A₁.faults φ.plus + A₂.faults φ.zero + gateCount φ.gate₁ φ.gate₂ ≤ t at hφ
  obtain ⟨f, hf, hm⟩ := h₁ φ.plus (by omega)
  obtain ⟨f', hf', hm'⟩ := h₂ φ.zero (by omega)
  rw [add_zero] at hm hm'
  have hmem := cnotFrame_mem_bellHat hm hm'
  rw [cnotFrame_add] at hmem
  have hg₁ := weight_le_gateCount_left φ.gate₁ φ.gate₂
  have hg₂ := weight_le_gateCount_right φ.gate₁ φ.gate₂
  refine ⟨(cnotFrame f f').1 + φ.gate₁, (cnotFrame f f').2 + φ.gate₂, ?_, ?_, ?_⟩
  · have h1 := Symp.weight_add_le (f + Symp.mk 0 (Symp.z f')) φ.gate₁
    have h2 := Symp.weight_add_le f (Symp.mk 0 (Symp.z f'))
    have h3 := weight_mk_zero_z_le f'
    change Symp.weight ((f + Symp.mk 0 (Symp.z f')) + φ.gate₁) ≤
      A₁.faults φ.plus + A₂.faults φ.zero + gateCount φ.gate₁ φ.gate₂
    omega
  · have h1 := Symp.weight_add_le (f' + Symp.mk (Symp.x f) 0) φ.gate₂
    have h2 := Symp.weight_add_le f' (Symp.mk (Symp.x f) 0)
    have h3 := weight_mk_x_zero_le f
    change Symp.weight ((f' + Symp.mk (Symp.x f) 0) + φ.gate₂) ≤
      A₁.faults φ.plus + A₂.faults φ.zero + gateCount φ.gate₁ φ.gate₂
    omega
  · have : (((cssBellPrep A₁ A₂).out φ).1 + ((cnotFrame f f').1 + φ.gate₁),
        ((cssBellPrep A₁ A₂).out φ).2 + ((cnotFrame f f').2 + φ.gate₂)) =
        (cnotFrame (A₁.out φ.plus) (A₂.out φ.zero) + cnotFrame f f') := by
      simp only [cssBellPrep]
      ext1 <;> simp only [Prod.fst_add, Prod.snd_add] <;> f2_abel
    rw [this]
    exact hmem

variable (C) in
/-- **Knill's verified encoded Bell pair** (Knill, p. 6): encoded `|+̄⟩` and `|0̄⟩` from
non-fault-tolerant encoders `E₁`, `E₂`, each verified by the two-level comparison of Figure 13.2
with post-selection, followed by a transversal `CNOT` from the first block to the second. -/
def verifiedBellPrep {Φe₁ Φe₂ : Type*} (E₁ : PrepGadget ι Φe₁) (E₂ : PrepGadget ι Φe₂) (t : ℕ) :=
  cssBellPrep (twoLevelPrep E₁ C.C_Z.dual C.C_Z t) (twoLevelPrep E₂ C.C_X C.C_X.dual t)

/-- **The verified Bell pair is Bell-bounded** for every CSS code and every `t`, if the encoders
are exact when fault-free. -/
theorem verifiedBellPrep_isBellBounded {Φe₁ Φe₂ : Type*} {E₁ : PrepGadget ι Φe₁}
    {E₂ : PrepGadget ι Φe₂} {t : ℕ} (hE₁ : ∀ φ, E₁.faults φ = 0 → E₁.out φ ∈ plusHat C)
    (hE₂ : ∀ φ, E₂.faults φ = 0 → E₂.out φ ∈ zeroHat C) :
    (verifiedBellPrep C E₁ E₂ t).IsBellBounded C.toStabCode.hat t :=
  cssBellPrep_isBellBounded (twoLevelPrep_isFaultBounded (A := C.C_Z.dual) (B := C.C_Z) hE₁)
    (twoLevelPrep_isFaultBounded (A := C.C_X) (B := C.C_X.dual) hE₂)

/-- **The verification does not reject a fault-free run**: if the encoders have fault-free
branches, the verified Bell pair has an accepted branch with no fault. -/
theorem verifiedBellPrep_exists_faults_eq_zero {Φe₁ Φe₂ : Type*} {E₁ : PrepGadget ι Φe₁}
    {E₂ : PrepGadget ι Φe₂} {t : ℕ} (hE₁ : ∀ φ, E₁.faults φ = 0 → E₁.out φ ∈ plusHat C)
    (hE₂ : ∀ φ, E₂.faults φ = 0 → E₂.out φ ∈ zeroHat C) {φ₁ : Φe₁} {φ₂ : Φe₂}
    (h₁ : E₁.faults φ₁ = 0) (h₂ : E₂.faults φ₂ = 0) :
    ∃ φ, (verifiedBellPrep C E₁ E₂ t).faults φ = 0 := by
  obtain ⟨a₁, ha₁⟩ := twoLevelPrep_accepts (A := C.C_Z.dual) (B := C.C_Z) (t := t) hE₁ h₁
  obtain ⟨a₂, ha₂⟩ := twoLevelPrep_accepts (A := C.C_X) (B := C.C_X.dual) (t := t) hE₂ h₂
  refine ⟨⟨⟨_, a₁⟩, ⟨_, a₂⟩, 0, 0⟩, ?_⟩
  change (twoLevelPrep E₁ C.C_Z.dual C.C_Z t).faults ⟨_, a₁⟩ +
    (twoLevelPrep E₂ C.C_X C.C_X.dual t).faults ⟨_, a₂⟩ + gateCount (0 : Symp ι F2) 0 = 0
  rw [ha₁, ha₂]
  simp [gateCount]

end CSSBell

/-! ### Error-detecting teleportation -/

section EDTeleport

variable {ι Φb κ : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)}

/-- The flip of the transversal Bell record caused by the faults of the Bell measurement. -/
def bellFlip (g : BellFaults ι) : Symp ι F2 :=
  Symp.mk (Symp.x g.gateAnc + g.flipX) (Symp.z g.gateData + g.flipZ)

omit [DecidableEq ι] in
theorem bellRecord_eq (e a : Symp ι F2) (g : BellFaults ι) :
    bellRecord e a g = e + a + bellFlip g := rfl

theorem weight_bellFlip_le (g : BellFaults ι) : Symp.weight (bellFlip g) ≤ g.count :=
  weight_bellFaults_le g

/-- The Bell record of an error-detecting teleportation of the input frame `e` (relative to the
record of the ideal run, `ρ₀`). -/
def edRecord (Gb : TwoPrepGadget ι Φb) (e : Symp ι F2) (φ : KnillECFaults V Φb) : Symp ι F2 :=
  (φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas

/-- **The run is accepted**: the Bell record lies in the normalizer, that is its syndrome
vanishes (`edAccepts_iff_syn`). Otherwise an error is detected and the run is rejected. -/
def EDAccepts (V : Submodule F2 (Symp ι F2)) (Gb : TwoPrepGadget ι Φb) (e : Symp ι F2)
    (φ : KnillECFaults V Φb) : Prop :=
  edRecord Gb e φ ∈ Symp.dual V

omit [DecidableEq ι] in
/-- Acceptance is the vanishing of the syndrome of the Bell record for any generators of `V`
(Knill: "the Bell measurement outcomes reveal the syndromes of the products of identical check
operators on the two blocks"). -/
theorem edAccepts_iff_syn {M : κ → Symp ι F2} (hM : Submodule.span F2 (Set.range M) = V)
    {Gb : TwoPrepGadget ι Φb} {e : Symp ι F2} {φ : KnillECFaults V Φb} :
    EDAccepts V Gb e φ ↔ syn M (edRecord Gb e φ) = 0 :=
  ⟨fun h => syn_eq_zero_of_mem_dual (generators_mem hM) h, mem_dual_of_syn_eq_zero hM⟩

/-- **Error-detecting teleportation** (Knill's error-correcting teleportation used with error
detection; Gottesman, Figure 12.13, Section 16.1): the data is teleported into the second block
of an encoded Bell pair, and the Bell record is applied to it as a logical Pauli frame. Its
faults are those of the Bell pair, of the Bell measurement and of the correction. -/
def edTeleport (V : Submodule F2 (Symp ι F2)) (Gb : TwoPrepGadget ι Φb) :
    ECGadget ι (KnillECFaults V Φb) where
  out e φ := (Gb.out φ.bell).2 + edRecord Gb e φ + (φ.ρ₀ : Symp ι F2) + φ.corr
  faults φ := Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr

/-- Error-detecting teleportation is Knill EC with the trivial decoder. -/
theorem edTeleport_eq_knillEC (M : κ → Symp ι F2) (Gb : TwoPrepGadget ι Φb) :
    edTeleport V Gb = knillEC V M (fun _ => 0) Gb := by
  simp only [edTeleport, knillEC, edRecord, add_zero]

/-- **Correctness of error-detecting teleportation.** Let the code have distance at least
`t + 1` and the Bell pair be Bell-bounded up to `t`. If the input is `r` errors away from the
logical frame `l` and `r + s ≤ t` for the `s` faults of the gadget, then an accepted run outputs
the logical frame `l` up to an error of weight at most the number of faults of the Bell pair and
of the correction. -/
theorem edTeleport_decodes (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (t + 1))
    {Gb : TwoPrepGadget ι Φb} (hGb : Gb.IsBellBounded V t) {r : ℕ} {e l : Symp ι F2}
    {φ : KnillECFaults V Φb} (hl : l ∈ Symp.dual V) (hdec : Decodes V r e l)
    (hrs : r + (edTeleport V Gb).faults φ ≤ t) (hacc : EDAccepts V Gb e φ) :
    Decodes V (Gb.faults φ.bell + Symp.weight φ.corr) ((edTeleport V Gb).out e φ) l := by
  change r + (Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr) ≤ t at hrs
  obtain ⟨f₁, f₂, hf₁, hf₂, hb₁, -, hb₁₂⟩ := hGb φ.bell (by omega)
  obtain ⟨f, hf, hm⟩ := hdec
  have hgb := weight_bellFlip_le φ.meas
  set a₁ := (Gb.out φ.bell).1
  set a₂ := (Gb.out φ.bell).2
  set g := bellFlip φ.meas
  set ρ := (φ.ρ₀ : Symp ι F2)
  have hρ : ρ ∈ Symp.dual V := φ.ρ₀.property
  change ρ + (e + a₁ + g) ∈ Symp.dual V at hacc
  have hw : f + f₁ + g ∈ V := by
    refine hd _ ?_ ?_
    · have : f + f₁ + g = (ρ + (e + a₁ + g)) + ρ + (e + f + l) + l + (a₁ + f₁) := by f2_abel
      rw [this]
      exact (Symp.dual V).add_mem ((Symp.dual V).add_mem ((Symp.dual V).add_mem
        ((Symp.dual V).add_mem hacc hρ) (hV hm)) hl) hb₁
    · have := Symp.weight_add_le (f + f₁) g
      have := Symp.weight_add_le f f₁
      omega
  refine ⟨f₂ + φ.corr, (Symp.weight_add_le _ _).trans (by omega), ?_⟩
  change a₂ + (ρ + (e + a₁ + g)) + ρ + φ.corr + (f₂ + φ.corr) + l ∈ V
  have : a₂ + (ρ + (e + a₁ + g)) + ρ + φ.corr + (f₂ + φ.corr) + l =
      (a₁ + f₁ + (a₂ + f₂)) + (e + f + l) + (f + f₁ + g) := by f2_abel
  rw [this]
  exact V.add_mem (V.add_mem hb₁₂ hm) hw

/-- **A fault-free run on a codeword is accepted**, and it teleports the codeword exactly. -/
theorem edTeleport_accepts {t : ℕ} {Gb : TwoPrepGadget ι Φb} (hGb : Gb.IsBellBounded V t)
    {e : Symp ι F2} {φ : KnillECFaults V Φb} (he : e ∈ Symp.dual V)
    (hφ : (edTeleport V Gb).faults φ = 0) : EDAccepts V Gb e φ := by
  change Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr = 0 at hφ
  have hb := hGb.mem_bellHat (φ := φ.bell) (by omega)
  have hg : bellFlip φ.meas = 0 := by
    have := weight_bellFlip_le φ.meas
    exact Symp.weight_eq_zero.1 (by omega)
  change (φ.ρ₀ : Symp ι F2) + (e + (Gb.out φ.bell).1 + bellFlip φ.meas) ∈ Symp.dual V
  rw [hg, add_zero]
  exact (Symp.dual V).add_mem φ.ρ₀.property ((Symp.dual V).add_mem he hb.1)

omit [DecidableEq ι] in
/-- **Error detection.** Suppose every nonzero normalizer element has weight at least `d` (the
code detects all errors of weight less than `d`). If the input is the logical frame `l` with an
error `f`, the first Bell block is a normalizer element `b` with an error `f₁`, and the total
error `f + f₁ + bellFlip` on the measured blocks is nonzero of weight less than `d`, the run is
rejected. -/
theorem edTeleport_rejects {d : ℕ} (hnd : ∀ v ∈ Symp.dual V, Symp.weight v < d → v = 0)
    {Gb : TwoPrepGadget ι Φb} {φ : KnillECFaults V Φb} {l b f f₁ : Symp ι F2}
    (hl : l ∈ Symp.dual V) (hb : b ∈ Symp.dual V) (ha : (Gb.out φ.bell).1 = b + f₁)
    (hne : f + f₁ + bellFlip φ.meas ≠ 0) (hw : Symp.weight (f + f₁ + bellFlip φ.meas) < d) :
    ¬ EDAccepts V Gb (l + f) φ := by
  intro hacc
  change (φ.ρ₀ : Symp ι F2) + (l + f + (Gb.out φ.bell).1 + bellFlip φ.meas) ∈ Symp.dual V
    at hacc
  rw [ha] at hacc
  refine hne (hnd _ ?_ hw)
  have : f + f₁ + bellFlip φ.meas =
      ((φ.ρ₀ : Symp ι F2) + (l + f + (b + f₁) + bellFlip φ.meas)) + φ.ρ₀ + l + b := by f2_abel
  rw [this]
  exact (Symp.dual V).add_mem
    ((Symp.dual V).add_mem ((Symp.dual V).add_mem hacc φ.ρ₀.property) hl) hb

/-- **Two consecutive error-detecting teleportations** (an extended rectangle): if the input is
`r` errors away from `l`, both runs are accepted, the first gadget has `s₁` faults with
`r + s₁ ≤ t`, and the output-side faults `s₁'` of the first gadget (Bell pair and correction)
and the `s₂` faults of the second satisfy `s₁' + s₂ ≤ t`, the final output is the logical frame
`l` up to the output-side errors of the second gadget. -/
theorem edTeleport_comp (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (t + 1))
    {Gb Gb' : TwoPrepGadget ι Φb} (hGb : Gb.IsBellBounded V t) (hGb' : Gb'.IsBellBounded V t)
    {r : ℕ} {e l : Symp ι F2} {φ φ' : KnillECFaults V Φb} (hl : l ∈ Symp.dual V)
    (hdec : Decodes V r e l) (hrs : r + (edTeleport V Gb).faults φ ≤ t)
    (hrs' : Gb.faults φ.bell + Symp.weight φ.corr + (edTeleport V Gb').faults φ' ≤ t)
    (hacc : EDAccepts V Gb e φ) (hacc' : EDAccepts V Gb' ((edTeleport V Gb).out e φ) φ') :
    Decodes V (Gb'.faults φ'.bell + Symp.weight φ'.corr)
      ((edTeleport V Gb').out ((edTeleport V Gb).out e φ) φ') l :=
  edTeleport_decodes hV hd hGb' hl (edTeleport_decodes hV hd hGb hl hdec hrs hacc) hrs' hacc'

end EDTeleport

end PauliFrame

/-! ### Post-selected attempts: acceptance and conditional error -/

namespace PostSelected

variable {Loc Φ : Type*} [Fintype Loc] [DecidableEq Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ}
  {q : ℝ}

/-- A **realization** of the fault paths: on the fault path `Ψ` the gadget follows the branch
`real Ψ`, whose faulty locations `supp (real Ψ)` lie in `Ψ` (the Pauli operators at the faulty
locations are arbitrary). -/
def IsRealization (supp : Φ → Finset Loc) (real : Finset Loc → Φ) : Prop :=
  ∀ Ψ, supp (real Ψ) ⊆ Ψ

/-- **An event that needs `d` faulty locations has probability at most `N.choose d * q ^ d`**
(`N` locations, local stochastic noise with rates at most `q`; Gottesman, eq. (14.29)). -/
theorem prob_le_of_le_card (h : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q)
    {supp : Φ → Finset Loc} {real : Finset Loc → Φ} (hreal : IsRealization supp real)
    (E : Φ → Prop) [DecidablePred E] {d : ℕ} (hd : 0 < d) (hE : ∀ φ, E φ → d ≤ #(supp φ)) :
    ∑ Ψ with E (real Ψ), w Ψ ≤ (Fintype.card Loc).choose d * q ^ d := by
  have h1 := h.sum_card_inter_le univ (d - 1) (fun l _ => hq l)
  rw [Nat.sub_add_cancel hd, card_univ] at h1
  refine le_trans ?_ h1
  refine sum_le_sum_of_subset_of_nonneg (fun Ψ hΨ => ?_) (fun Ψ _ _ => h.nonneg Ψ)
  rw [mem_filter] at hΨ ⊢
  refine ⟨mem_univ _, ?_⟩
  rw [inter_univ]
  have := (hE _ hΨ.2).trans (card_le_card (hreal Ψ))
  omega

/-- **An event that needs a faulty location has probability at most `N q`.** -/
theorem prob_le_of_nonempty (h : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q)
    {supp : Φ → Finset Loc} {real : Finset Loc → Φ} (hreal : IsRealization supp real)
    (E : Φ → Prop) [DecidablePred E] (hE : ∀ φ, E φ → (supp φ).Nonempty) :
    ∑ Ψ with E (real Ψ), w Ψ ≤ Fintype.card Loc * q := by
  calc ∑ Ψ with E (real Ψ), w Ψ ≤ ∑ Ψ with Ψ.Nonempty, w Ψ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Ψ hΨ => ?_) (fun Ψ _ _ => h.nonneg Ψ)
        rw [mem_filter] at hΨ ⊢
        exact ⟨mem_univ _, (hE _ hΨ.2).mono (hreal Ψ)⟩
    _ ≤ ∑ l, p l := h.sum_nonempty_le
    _ ≤ ∑ _l : Loc, q := sum_le_sum fun l _ => hq l
    _ = Fintype.card Loc * q := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The outcome of an attempt in the branch `φ`: `none` when it is rejected, `some true` when it
is accepted and correct, `some false` when it is accepted with an error. -/
def outcome (Rej Good : Φ → Prop) [DecidablePred Rej] [DecidablePred Good] (φ : Φ) :
    AncillaFactory.Outcome :=
  if Rej φ then none else some (decide (Good φ))

/-- The law of the outcome of an attempt. -/
def outcomeWeight (w : Finset Loc → ℝ) (real : Finset Loc → Φ) (Rej Good : Φ → Prop)
    [DecidablePred Rej] [DecidablePred Good] (o : AncillaFactory.Outcome) : ℝ :=
  ∑ Ψ with outcome Rej Good (real Ψ) = o, w Ψ

/-- **Post-selected attempts are ancilla factories.** If every rejected branch has a faulty
location and every branch accepted with an error has at least `d ≥ 1` faulty locations, then an
attempt under local stochastic noise with rates at most `q`, on `N` locations with `N q < 1`, is
a factory (`AncillaFactory.IsFactory`) with acceptance probability at least `1 - N q` and
conditional error at most `N.choose d * q ^ d / (1 - N q)`. -/
theorem isFactory_outcomeWeight (h : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    {supp : Φ → Finset Loc} {real : Finset Loc → Φ} (hreal : IsRealization supp real)
    {Rej Good : Φ → Prop} [DecidablePred Rej] [DecidablePred Good] {d : ℕ} (hd : 0 < d)
    (hRej : ∀ φ, Rej φ → (supp φ).Nonempty) (hBad : ∀ φ, ¬ Rej φ → ¬ Good φ → d ≤ #(supp φ))
    (hNq : Fintype.card Loc * q < 1) :
    AncillaFactory.IsFactory (outcomeWeight w real Rej Good) (1 - Fintype.card Loc * q)
      ((Fintype.card Loc).choose d * q ^ d / (1 - Fintype.card Loc * q)) := by
  set N := Fintype.card Loc
  have hnone : outcomeWeight w real Rej Good none = ∑ Ψ with Rej (real Ψ), w Ψ := by
    refine sum_congr (filter_congr fun Ψ _ => ?_) fun _ _ => rfl
    unfold outcome
    split_ifs with hr <;> simp [hr]
  have hfalse : outcomeWeight w real Rej Good (some false) =
      ∑ Ψ with (¬ Rej (real Ψ) ∧ ¬ Good (real Ψ)), w Ψ := by
    refine sum_congr (filter_congr fun Ψ _ => ?_) fun _ _ => rfl
    unfold outcome
    split_ifs with hr <;> simp [hr]
  have hsum : ∑ o, outcomeWeight w real Rej Good o = 1 := by
    unfold outcomeWeight
    rw [sum_fiberwise univ (fun Ψ => outcome Rej Good (real Ψ)) w, h.sum_eq_one]
  have hrej : outcomeWeight w real Rej Good none ≤ N * q := by
    rw [hnone]
    exact prob_le_of_nonempty h hq hreal _ hRej
  have hbad : outcomeWeight w real Rej Good (some false) ≤ N.choose d * q ^ d := by
    rw [hfalse]
    exact prob_le_of_le_card h hq hreal _ hd fun φ (hφ : ¬ Rej φ ∧ ¬ Good φ) => hBad φ hφ.1 hφ.2
  have hacc : outcomeWeight w real Rej Good (some true) +
      outcomeWeight w real Rej Good (some false) = 1 - outcomeWeight w real Rej Good none := by
    rw [← hsum, Fintype.sum_option, Fintype.sum_bool]
    ring
  have ha : 0 < 1 - (N : ℝ) * q := by linarith
  have hB : 0 ≤ (N.choose d : ℝ) * q ^ d := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 d)
  refine ⟨fun o => sum_nonneg fun Ψ _ => h.nonneg Ψ, hsum, by linarith, ?_⟩
  rw [hacc]
  calc outcomeWeight w real Rej Good (some false) ≤ N.choose d * q ^ d := hbad
    _ = N.choose d * q ^ d / (1 - N * q) * (1 - N * q) := by field_simp
    _ ≤ N.choose d * q ^ d / (1 - N * q) * (1 - outcomeWeight w real Rej Good none) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hB ha.le)

/-- **Repeat until success** with independent identical post-selected attempts: with `r`
attempts the protocol delivers with probability at least `1 - (1 - a) ^ r`, and delivers a bad
output with probability at most `ε` (`AncillaFactory.prob_succeeds_ge`,
`AncillaFactory.prob_deliversBad_le'`). -/
theorem repeat_of_isFactory {P : AncillaFactory.Outcome → ℝ} {a ε : ℝ}
    (hP : AncillaFactory.IsFactory P a ε) (hε : 0 ≤ ε) (r : ℕ) :
    1 - (1 - a) ^ r ≤
        ∑ ω with AncillaFactory.Succeeds ω, AncillaFactory.runWeight (fun _ : Fin r => P) ω ∧
      ∑ ω with AncillaFactory.DeliversBad ω, AncillaFactory.runWeight (fun _ : Fin r => P) ω ≤
        ε :=
  ⟨AncillaFactory.prob_succeeds_ge fun _ => hP,
    AncillaFactory.prob_deliversBad_le' (fun _ => hP) hε⟩

end PostSelected

namespace PauliFrame

/-! ### The located error-detecting teleportation -/

section Located

variable {ι Φb LocB : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)}

/-- The faulty locations of a transversal Bell measurement: the `CNOT` on qubit `i` (first
summand), the `Z` measurement of ancilla qubit `i` (second) and the `X` measurement of data
qubit `i` (third). -/
def BellFaults.supp (g : BellFaults ι) : Finset (ι ⊕ ι ⊕ ι) :=
  (Symp.support g.gateData ∪ Symp.support g.gateAnc).disjSum
    ((univ.filter fun i => g.flipX i ≠ 0).disjSum (univ.filter fun i => g.flipZ i ≠ 0))

theorem BellFaults.card_supp (g : BellFaults ι) : #g.supp = g.count := by
  simp only [BellFaults.supp, card_disjSum, BellFaults.count, gateCount, hammingNorm]
  ring

/-- The locations of an extended rectangle of error-detecting teleportation: the input errors
(one location per data qubit), the locations `LocB` of the Bell-pair preparation, the Bell
measurement and the correction (one location per output qubit). -/
abbrev EDLoc (ι LocB : Type*) := ι ⊕ LocB ⊕ (ι ⊕ ι ⊕ ι) ⊕ ι

/-- The faulty locations of a branch `(f, φ)`: the input error `f` and the branch `φ` of the
teleportation, given the faulty locations `suppB` of the Bell-pair branches. -/
def edSupp (suppB : Φb → Finset LocB) (b : Symp ι F2 × KnillECFaults V Φb) :
    Finset (EDLoc ι LocB) :=
  (Symp.support b.1).disjSum ((suppB b.2.bell).disjSum
    (b.2.meas.supp.disjSum (Symp.support b.2.corr)))

theorem card_edSupp (suppB : Φb → Finset LocB) (b : Symp ι F2 × KnillECFaults V Φb) :
    #(edSupp suppB b) =
      Symp.weight b.1 + #(suppB b.2.bell) + b.2.meas.count + Symp.weight b.2.corr := by
  simp only [edSupp, card_disjSum, BellFaults.card_supp, Symp.weight]
  ring

/-- **An accepted logical error**: with the input `l + f`, the run is accepted but its output is
not the logical frame `l` up to the errors of its output side. -/
def EDLogicalError (V : Submodule F2 (Symp ι F2)) (Gb : TwoPrepGadget ι Φb) (l : Symp ι F2)
    (b : Symp ι F2 × KnillECFaults V Φb) : Prop :=
  EDAccepts V Gb (l + b.1) b.2 ∧
    ¬ Decodes V (Gb.faults b.2.bell + Symp.weight b.2.corr) ((edTeleport V Gb).out (l + b.1) b.2) l

/-- The run on the input `l + f` is rejected. -/
def EDRejected (V : Submodule F2 (Symp ι F2)) (Gb : TwoPrepGadget ι Φb) (l : Symp ι F2)
    (b : Symp ι F2 × KnillECFaults V Φb) : Prop :=
  ¬ EDAccepts V Gb (l + b.1) b.2

/-- The output of the run on the input `l + f` is the logical frame `l` up to the errors of its
output side. -/
def EDCorrect (V : Submodule F2 (Symp ι F2)) (Gb : TwoPrepGadget ι Φb) (l : Symp ι F2)
    (b : Symp ι F2 × KnillECFaults V Φb) : Prop :=
  Decodes V (Gb.faults b.2.bell + Symp.weight b.2.corr) ((edTeleport V Gb).out (l + b.1) b.2) l

/-- An accepted logical error needs `t + 1` faulty locations. -/
theorem le_card_edSupp_of_logicalError (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (t + 1))
    {Gb : TwoPrepGadget ι Φb} (hGb : Gb.IsBellBounded V t) {suppB : Φb → Finset LocB}
    (hB : ∀ φ, Gb.faults φ ≤ #(suppB φ)) {l : Symp ι F2} (hl : l ∈ Symp.dual V)
    {b : Symp ι F2 × KnillECFaults V Φb} (h : EDLogicalError V Gb l b) :
    t + 1 ≤ #(edSupp suppB b) := by
  by_contra hlt
  rw [card_edSupp] at hlt
  have := hB b.2.bell
  refine h.2 (edTeleport_decodes hV hd hGb hl ⟨b.1, le_rfl, ?_⟩ ?_ h.1)
  · rw [show l + b.1 + b.1 + l = 0 by f2_abel]
    exact V.zero_mem
  · change Symp.weight b.1 + (Gb.faults b.2.bell + b.2.meas.count + Symp.weight b.2.corr) ≤ t
    omega

/-- A rejected run has a faulty location. -/
theorem edSupp_nonempty_of_not_accepts {t : ℕ} {Gb : TwoPrepGadget ι Φb}
    (hGb : Gb.IsBellBounded V t) {suppB : Φb → Finset LocB}
    (hB : ∀ φ, Gb.faults φ ≤ #(suppB φ)) {l : Symp ι F2} (hl : l ∈ Symp.dual V)
    {b : Symp ι F2 × KnillECFaults V Φb} (h : ¬ EDAccepts V Gb (l + b.1) b.2) :
    (edSupp suppB b).Nonempty := by
  rw [← card_pos, card_edSupp]
  by_contra h0
  have := hB b.2.bell
  have hb1 : b.1 = 0 := Symp.weight_eq_zero.1 (by omega)
  refine h (edTeleport_accepts hGb ?_ ?_)
  · rw [hb1, add_zero]
    exact hl
  · change Gb.faults b.2.bell + b.2.meas.count + Symp.weight b.2.corr = 0
    omega

variable [Fintype LocB] [DecidableEq LocB] {w : Finset (EDLoc ι LocB) → ℝ}
  {p : EDLoc ι LocB → ℝ} {q : ℝ}

/-- **The post-selected logical error of error-detecting teleportation is of order
`q ^ (t + 1)`**: under local stochastic noise with rates at most `q` on the `N` locations of the
extended rectangle, the probability that the run is accepted with a logical error is at most
`N.choose (t + 1) * q ^ (t + 1)`. -/
theorem prob_edTeleport_logicalError_le (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (t + 1))
    {Gb : TwoPrepGadget ι Φb} (hGb : Gb.IsBellBounded V t) {suppB : Φb → Finset LocB}
    (hB : ∀ φ, Gb.faults φ ≤ #(suppB φ)) {l : Symp ι F2} (hl : l ∈ Symp.dual V)
    (h : IsLocalStochastic w p) (hq : ∀ x, p x ≤ q)
    {real : Finset (EDLoc ι LocB) → Symp ι F2 × KnillECFaults V Φb}
    (hreal : PostSelected.IsRealization (edSupp suppB) real)
    [DecidablePred (EDLogicalError V Gb l)] :
    ∑ Ψ with EDLogicalError V Gb l (real Ψ), w Ψ ≤
      (Fintype.card (EDLoc ι LocB)).choose (t + 1) * q ^ (t + 1) :=
  PostSelected.prob_le_of_le_card h hq hreal _ (Nat.succ_pos t)
    fun _ hb => le_card_edSupp_of_logicalError hV hd hGb hB hl hb

/-- **The rejection probability of error-detecting teleportation is at most `N q`**, so the run
is accepted with probability at least `1 - N q`. -/
theorem prob_edTeleport_reject_le {t : ℕ} {Gb : TwoPrepGadget ι Φb}
    (hGb : Gb.IsBellBounded V t) {suppB : Φb → Finset LocB}
    (hB : ∀ φ, Gb.faults φ ≤ #(suppB φ)) {l : Symp ι F2} (hl : l ∈ Symp.dual V)
    (h : IsLocalStochastic w p) (hq : ∀ x, p x ≤ q)
    {real : Finset (EDLoc ι LocB) → Symp ι F2 × KnillECFaults V Φb}
    (hreal : PostSelected.IsRealization (edSupp suppB) real)
    [DecidablePred (EDRejected V Gb l)] :
    ∑ Ψ with EDRejected V Gb l (real Ψ), w Ψ ≤ Fintype.card (EDLoc ι LocB) * q :=
  PostSelected.prob_le_of_nonempty h hq hreal (EDRejected V Gb l)
    fun _ hb => edSupp_nonempty_of_not_accepts hGb hB hl hb

/-- **Error-detecting teleportation is a post-selected factory**: acceptance probability at least
`1 - N q` and conditional logical error at most `N.choose (t + 1) * q ^ (t + 1) / (1 - N q)`. -/
theorem edTeleport_isFactory (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (t + 1))
    {Gb : TwoPrepGadget ι Φb} (hGb : Gb.IsBellBounded V t) {suppB : Φb → Finset LocB}
    (hB : ∀ φ, Gb.faults φ ≤ #(suppB φ)) {l : Symp ι F2} (hl : l ∈ Symp.dual V)
    (h : IsLocalStochastic w p) (hq : ∀ x, p x ≤ q) (hq0 : 0 ≤ q)
    {real : Finset (EDLoc ι LocB) → Symp ι F2 × KnillECFaults V Φb}
    (hreal : PostSelected.IsRealization (edSupp suppB) real)
    (hNq : Fintype.card (EDLoc ι LocB) * q < 1) [DecidablePred (EDRejected V Gb l)]
    [DecidablePred (EDCorrect V Gb l)] :
    AncillaFactory.IsFactory (PostSelected.outcomeWeight w real (EDRejected V Gb l)
        (EDCorrect V Gb l))
      (1 - Fintype.card (EDLoc ι LocB) * q)
      ((Fintype.card (EDLoc ι LocB)).choose (t + 1) * q ^ (t + 1) /
        (1 - Fintype.card (EDLoc ι LocB) * q)) :=
  PostSelected.isFactory_outcomeWeight h hq hq0 hreal (Nat.succ_pos t)
    (fun _ hb => edSupp_nonempty_of_not_accepts hGb hB hl hb)
    (fun _ hacc hbad => le_card_edSupp_of_logicalError hV hd hGb hB hl
      ⟨not_not.1 hacc, hbad⟩) hNq

omit [DecidableEq ι] in
/-- The ideal Bell pair with arbitrary errors, located on the qubits of its two blocks, has at
most as many faults as faulty locations. -/
theorem TwoPrepGadget.idealWithError_faults_le_card (φ : Symp ι F2 × Symp ι F2) :
    (TwoPrepGadget.idealWithError ι).faults φ ≤
      #((Symp.support φ.1).disjSum (Symp.support φ.2)) := by
  rw [card_disjSum]
  rfl

end Located

/-! ### Knill's codes -/

section Knill

/-- `C4` has distance `2`. -/
theorem c4_distGE : DistGE Code422.code.hat 2 :=
  StabCode.distGE_iff_frame.1 Code422.distGE_code

/-- `C6` has distance `2`. -/
theorem c6_distGE : DistGE KnillC6.code.hat 2 :=
  StabCode.distGE_iff_frame.1 (StabCode.le_distance_iff.1 KnillC6.distance_code.ge)

/-- The level-2 code has distance `4`. -/
theorem c4c6_distGE : DistGE KnillC4C6.code.hat 4 :=
  StabCode.distGE_iff_frame.1 (StabCode.le_distance_iff.1 KnillC4C6.distance_code.ge)

variable {Φb : Type*}

/-- **Error-detecting teleportation with `C4`: one fault is never accepted with a logical
error.** With a Bell pair Bell-bounded up to `1`, if the input is `r` errors away from `l` and
`r` plus the faults of the gadget is at most `1`, an accepted run outputs `l` up to the errors of
its output side. -/
theorem c4_edTeleport_decodes {Gb : TwoPrepGadget (Fin 4) Φb}
    (hGb : Gb.IsBellBounded Code422.code.hat 1) {r : ℕ} {e l : Symp (Fin 4) F2}
    {φ : KnillECFaults Code422.code.hat Φb} (hl : l ∈ Symp.dual Code422.code.hat)
    (hdec : Decodes Code422.code.hat r e l)
    (hrs : r + (edTeleport Code422.code.hat Gb).faults φ ≤ 1)
    (hacc : EDAccepts Code422.code.hat Gb e φ) :
    Decodes Code422.code.hat (Gb.faults φ.bell + Symp.weight φ.corr)
      ((edTeleport Code422.code.hat Gb).out e φ) l :=
  edTeleport_decodes Code422.code.hat_le_dual c4_distGE hGb hl hdec hrs hacc

/-- **`C4` detects every single error on the measured blocks**: if the total error on the data,
the first Bell block and the Bell record is a nonzero single-qubit error, the run is
rejected. -/
theorem c4_edTeleport_rejects {Gb : TwoPrepGadget (Fin 4) Φb}
    {φ : KnillECFaults Code422.code.hat Φb} {l b f f₁ : Symp (Fin 4) F2}
    (hl : l ∈ Symp.dual Code422.code.hat) (hb : b ∈ Symp.dual Code422.code.hat)
    (ha : (Gb.out φ.bell).1 = b + f₁) (hne : f + f₁ + bellFlip φ.meas ≠ 0)
    (hw : Symp.weight (f + f₁ + bellFlip φ.meas) ≤ 1) :
    ¬ EDAccepts Code422.code.hat Gb (l + f) φ :=
  edTeleport_rejects (d := 2) (fun _ hv hw => KnillC4.eq_zero_of_mem_dual_of_weight_lt hv hw)
    hl hb ha hne (by omega)

/-- **Knill's level-1 Bell pair is fault tolerant** (`C4`, `t = 1`): the encoded Bell pair from
verified `|+̄+̄⟩` and `|0̄0̄⟩` (four-qubit cat states) and a transversal `CNOT` is, after
post-selection, at most `s` errors per block away from the encoded Bell pair when `s ≤ 1`. -/
theorem c4_verifiedBellPrep_isBellBounded {Φe₁ Φe₂ : Type*} {E₁ : PrepGadget (Fin 4) Φe₁}
    {E₂ : PrepGadget (Fin 4) Φe₂} (hE₁ : ∀ φ, E₁.faults φ = 0 → E₁.out φ ∈ plusHat Code422.css)
    (hE₂ : ∀ φ, E₂.faults φ = 0 → E₂.out φ ∈ zeroHat Code422.css) :
    (verifiedBellPrep Code422.css E₁ E₂ 1).IsBellBounded Code422.code.hat 1 :=
  verifiedBellPrep_isBellBounded hE₁ hE₂

/-- **Error-detecting teleportation with the level-2 code: three faults are never accepted with a
logical error.** -/
theorem c4c6_edTeleport_decodes {Gb : TwoPrepGadget (Fin 3 × Fin 4) Φb}
    (hGb : Gb.IsBellBounded KnillC4C6.code.hat 3) {r : ℕ} {e l : Symp (Fin 3 × Fin 4) F2}
    {φ : KnillECFaults KnillC4C6.code.hat Φb} (hl : l ∈ Symp.dual KnillC4C6.code.hat)
    (hdec : Decodes KnillC4C6.code.hat r e l)
    (hrs : r + (edTeleport KnillC4C6.code.hat Gb).faults φ ≤ 3)
    (hacc : EDAccepts KnillC4C6.code.hat Gb e φ) :
    Decodes KnillC4C6.code.hat (Gb.faults φ.bell + Symp.weight φ.corr)
      ((edTeleport KnillC4C6.code.hat Gb).out e φ) l :=
  edTeleport_decodes KnillC4C6.code.hat_le_dual c4c6_distGE hGb hl hdec hrs hacc

/-- **The level-2 code detects every error of weight at most `3` on the measured blocks.** -/
theorem c4c6_edTeleport_rejects {Gb : TwoPrepGadget (Fin 3 × Fin 4) Φb}
    {φ : KnillECFaults KnillC4C6.code.hat Φb} {l b f f₁ : Symp (Fin 3 × Fin 4) F2}
    (hl : l ∈ Symp.dual KnillC4C6.code.hat) (hb : b ∈ Symp.dual KnillC4C6.code.hat)
    (ha : (Gb.out φ.bell).1 = b + f₁) (hne : f + f₁ + bellFlip φ.meas ≠ 0)
    (hw : Symp.weight (f + f₁ + bellFlip φ.meas) ≤ 3) :
    ¬ EDAccepts KnillC4C6.code.hat Gb (l + f) φ :=
  edTeleport_rejects (d := 4)
    (fun _ hv hw => KnillC4C6.eq_zero_of_mem_dual_of_weight_lt hv hw) hl hb ha hne (by omega)

/-- The verified Bell pair of the level-2 code is Bell-bounded up to `3`. -/
theorem c4c6_verifiedBellPrep_isBellBounded {Φe₁ Φe₂ : Type*}
    {E₁ : PrepGadget (Fin 3 × Fin 4) Φe₁} {E₂ : PrepGadget (Fin 3 × Fin 4) Φe₂}
    (hE₁ : ∀ φ, E₁.faults φ = 0 → E₁.out φ ∈ plusHat KnillC4C6.css)
    (hE₂ : ∀ φ, E₂.faults φ = 0 → E₂.out φ ∈ zeroHat KnillC4C6.css) :
    (verifiedBellPrep KnillC4C6.css E₁ E₂ 3).IsBellBounded KnillC4C6.code.hat 3 :=
  verifiedBellPrep_isBellBounded hE₁ hE₂

variable {LocB : Type*} [Fintype LocB] [DecidableEq LocB]

/-- **Error-detected teleportation with `C4` reduces errors quadratically**: under local
stochastic noise with rates at most `q` on the `N` locations of the extended rectangle, the
probability of an accepted logical error is at most `N.choose 2 * q ^ 2`. -/
theorem c4_prob_edTeleport_logicalError_le {Gb : TwoPrepGadget (Fin 4) Φb}
    (hGb : Gb.IsBellBounded Code422.code.hat 1) {suppB : Φb → Finset LocB}
    (hB : ∀ φ, Gb.faults φ ≤ #(suppB φ)) {l : Symp (Fin 4) F2}
    (hl : l ∈ Symp.dual Code422.code.hat) {w : Finset (EDLoc (Fin 4) LocB) → ℝ}
    {p : EDLoc (Fin 4) LocB → ℝ} {q : ℝ} (h : IsLocalStochastic w p) (hq : ∀ x, p x ≤ q)
    {real : Finset (EDLoc (Fin 4) LocB) → Symp (Fin 4) F2 × KnillECFaults Code422.code.hat Φb}
    (hreal : PostSelected.IsRealization (edSupp suppB) real)
    [DecidablePred (EDLogicalError Code422.code.hat Gb l)] :
    ∑ Ψ with EDLogicalError Code422.code.hat Gb l (real Ψ), w Ψ ≤
      (Fintype.card (EDLoc (Fin 4) LocB)).choose 2 * q ^ 2 :=
  prob_edTeleport_logicalError_le Code422.code.hat_le_dual c4_distGE hGb hB hl h hq hreal

/-- **Post-selected error-detecting teleportation with `C4` as a factory**: acceptance
probability at least `1 - N q` and conditional logical error at most
`N.choose 2 * q ^ 2 / (1 - N q)`. -/
theorem c4_edTeleport_isFactory {Gb : TwoPrepGadget (Fin 4) Φb}
    (hGb : Gb.IsBellBounded Code422.code.hat 1) {suppB : Φb → Finset LocB}
    (hB : ∀ φ, Gb.faults φ ≤ #(suppB φ)) {l : Symp (Fin 4) F2}
    (hl : l ∈ Symp.dual Code422.code.hat) {w : Finset (EDLoc (Fin 4) LocB) → ℝ}
    {p : EDLoc (Fin 4) LocB → ℝ} {q : ℝ} (h : IsLocalStochastic w p) (hq : ∀ x, p x ≤ q)
    (hq0 : 0 ≤ q)
    {real : Finset (EDLoc (Fin 4) LocB) → Symp (Fin 4) F2 × KnillECFaults Code422.code.hat Φb}
    (hreal : PostSelected.IsRealization (edSupp suppB) real)
    (hNq : Fintype.card (EDLoc (Fin 4) LocB) * q < 1)
    [DecidablePred (EDRejected Code422.code.hat Gb l)]
    [DecidablePred (EDCorrect Code422.code.hat Gb l)] :
    AncillaFactory.IsFactory (PostSelected.outcomeWeight w real
        (EDRejected Code422.code.hat Gb l) (EDCorrect Code422.code.hat Gb l))
      (1 - Fintype.card (EDLoc (Fin 4) LocB) * q)
      ((Fintype.card (EDLoc (Fin 4) LocB)).choose 2 * q ^ 2 /
        (1 - Fintype.card (EDLoc (Fin 4) LocB) * q)) :=
  edTeleport_isFactory Code422.code.hat_le_dual c4_distGE hGb hB hl h hq hq0 hreal hNq

set_option synthInstance.maxSize 512 in
/-- **Error-detected teleportation with the level-2 code**: the probability of an accepted
logical error is at most `N.choose 4 * q ^ 4`. -/
theorem c4c6_prob_edTeleport_logicalError_le {Gb : TwoPrepGadget (Fin 3 × Fin 4) Φb}
    (hGb : Gb.IsBellBounded KnillC4C6.code.hat 3) {suppB : Φb → Finset LocB}
    (hB : ∀ φ, Gb.faults φ ≤ #(suppB φ)) {l : Symp (Fin 3 × Fin 4) F2}
    (hl : l ∈ Symp.dual KnillC4C6.code.hat) {w : Finset (EDLoc (Fin 3 × Fin 4) LocB) → ℝ}
    {p : EDLoc (Fin 3 × Fin 4) LocB → ℝ} {q : ℝ} (h : IsLocalStochastic w p)
    (hq : ∀ x, p x ≤ q)
    {real : Finset (EDLoc (Fin 3 × Fin 4) LocB) →
      Symp (Fin 3 × Fin 4) F2 × KnillECFaults KnillC4C6.code.hat Φb}
    (hreal : PostSelected.IsRealization (edSupp suppB) real)
    [DecidablePred (EDLogicalError KnillC4C6.code.hat Gb l)] :
    ∑ Ψ with EDLogicalError KnillC4C6.code.hat Gb l (real Ψ), w Ψ ≤
      (Fintype.card (EDLoc (Fin 3 × Fin 4) LocB)).choose 4 * q ^ 4 :=
  prob_edTeleport_logicalError_le KnillC4C6.code.hat_le_dual c4c6_distGE hGb hB hl h hq hreal

set_option synthInstance.maxSize 512 in
/-- **Post-selected error-detecting teleportation with the level-2 code as a factory**:
acceptance probability at least `1 - N q` and conditional logical error at most
`N.choose 4 * q ^ 4 / (1 - N q)`. -/
theorem c4c6_edTeleport_isFactory {Gb : TwoPrepGadget (Fin 3 × Fin 4) Φb}
    (hGb : Gb.IsBellBounded KnillC4C6.code.hat 3) {suppB : Φb → Finset LocB}
    (hB : ∀ φ, Gb.faults φ ≤ #(suppB φ)) {l : Symp (Fin 3 × Fin 4) F2}
    (hl : l ∈ Symp.dual KnillC4C6.code.hat) {w : Finset (EDLoc (Fin 3 × Fin 4) LocB) → ℝ}
    {p : EDLoc (Fin 3 × Fin 4) LocB → ℝ} {q : ℝ} (h : IsLocalStochastic w p)
    (hq : ∀ x, p x ≤ q) (hq0 : 0 ≤ q)
    {real : Finset (EDLoc (Fin 3 × Fin 4) LocB) →
      Symp (Fin 3 × Fin 4) F2 × KnillECFaults KnillC4C6.code.hat Φb}
    (hreal : PostSelected.IsRealization (edSupp suppB) real)
    (hNq : Fintype.card (EDLoc (Fin 3 × Fin 4) LocB) * q < 1)
    [DecidablePred (EDRejected KnillC4C6.code.hat Gb l)]
    [DecidablePred (EDCorrect KnillC4C6.code.hat Gb l)] :
    AncillaFactory.IsFactory (PostSelected.outcomeWeight w real
        (EDRejected KnillC4C6.code.hat Gb l) (EDCorrect KnillC4C6.code.hat Gb l))
      (1 - Fintype.card (EDLoc (Fin 3 × Fin 4) LocB) * q)
      ((Fintype.card (EDLoc (Fin 3 × Fin 4) LocB)).choose 4 * q ^ 4 /
        (1 - Fintype.card (EDLoc (Fin 3 × Fin 4) LocB) * q)) :=
  edTeleport_isFactory KnillC4C6.code.hat_le_dual c4c6_distGE hGb hB hl h hq hq0 hreal hNq

/-- **Repeated post-selected error-detecting teleportation with `C4`**: with `r` independent
attempts, some attempt is accepted with probability at least `1 - (N q) ^ r`, and the first
accepted attempt carries a logical error with probability at most
`N.choose 2 * q ^ 2 / (1 - N q)`: post-selection costs a factor `1 / (1 - N q)` in the logical
error rate and keeps it quadratic in `q`. -/
theorem c4_edTeleport_repeat {Gb : TwoPrepGadget (Fin 4) Φb}
    (hGb : Gb.IsBellBounded Code422.code.hat 1) {suppB : Φb → Finset LocB}
    (hB : ∀ φ, Gb.faults φ ≤ #(suppB φ)) {l : Symp (Fin 4) F2}
    (hl : l ∈ Symp.dual Code422.code.hat) {w : Finset (EDLoc (Fin 4) LocB) → ℝ}
    {p : EDLoc (Fin 4) LocB → ℝ} {q : ℝ} (h : IsLocalStochastic w p) (hq : ∀ x, p x ≤ q)
    (hq0 : 0 ≤ q)
    {real : Finset (EDLoc (Fin 4) LocB) → Symp (Fin 4) F2 × KnillECFaults Code422.code.hat Φb}
    (hreal : PostSelected.IsRealization (edSupp suppB) real)
    (hNq : Fintype.card (EDLoc (Fin 4) LocB) * q < 1)
    [DecidablePred (EDRejected Code422.code.hat Gb l)]
    [DecidablePred (EDCorrect Code422.code.hat Gb l)] (r : ℕ) :
    1 - (Fintype.card (EDLoc (Fin 4) LocB) * q) ^ r ≤
        ∑ ω with AncillaFactory.Succeeds ω, AncillaFactory.runWeight
          (fun _ : Fin r => PostSelected.outcomeWeight w real
            (EDRejected Code422.code.hat Gb l) (EDCorrect Code422.code.hat Gb l)) ω ∧
      ∑ ω with AncillaFactory.DeliversBad ω, AncillaFactory.runWeight
          (fun _ : Fin r => PostSelected.outcomeWeight w real
            (EDRejected Code422.code.hat Gb l) (EDCorrect Code422.code.hat Gb l)) ω ≤
        (Fintype.card (EDLoc (Fin 4) LocB)).choose 2 * q ^ 2 /
          (1 - Fintype.card (EDLoc (Fin 4) LocB) * q) := by
  have hF := c4_edTeleport_isFactory hGb hB hl h hq hq0 hreal hNq
  have hε : 0 ≤ ((Fintype.card (EDLoc (Fin 4) LocB)).choose 2 : ℝ) * q ^ 2 /
      (1 - Fintype.card (EDLoc (Fin 4) LocB) * q) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 2)) (by linarith)
  have := PostSelected.repeat_of_isFactory hF hε r
  rwa [sub_sub_cancel] at this

end Knill

end PauliFrame
