/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.VerifiableSharing

/-!
# Verifiable quantum secret sharing: the verification of the dealer

`FTQCLean.Crypto.VerifiableSharing` proves the coding-theoretic core of the verifiable quantum
secret sharing (VQSS) of Crépeau, Gottesman and Smith: the doubly encoded sharing corrects the
errors of `t` cheaters, hides the secret and lets the honest players reconstruct it. This file
formalizes the soundness of the **verification phase** against a cheating dealer, at the
algebraic level, in the Pauli frame, and for the computational-basis check on arbitrary quantum
states.

**The check.** The dealer distributes, besides the sharing to be verified (data shares `x`), an
ancilla sharing `a` of `|0⟩` (respectively `|+⟩` for the phase check). The players draw a
uniformly random coefficient `r ∈ F`, apply the transversal map `|x, a⟩ ↦ |x, a + r x⟩` (each
player on his own two shares), measure the ancilla shares in the computational basis and broadcast
the outcomes. The check passes if the broadcast word is a codeword of the classical code `C`; the
cheaters may broadcast arbitrary values for their own sites, so the check passes exactly when
`a + r x` agrees with a codeword on the honest sites `H` (`VQSS.AgreesOn`).

**Soundness** (`VQSS.eq_of_agreesOn_add_smul`, `VQSS.card_agreesOn_add_smul_le_one`). If `x` does
not agree with a codeword on the honest sites, then for every ancilla at most one coefficient
`r` passes: if `r ≠ s` both pass, `(r - s) x` and hence `x` agree with a codeword. With `m`
independent ancillas the dealer passes for at most one of the `|F|^m` coefficient vectors
(`VQSS.card_forall_agreesOn_le_one`). An honest dealer always passes
(`VQSS.agreesOn_add_smul_of_mem`). Agreement on the honest sites means being a codeword plus an
error supported on the cheaters' sites (`VQSS.agreesOn_iff_exists_add`), and the codeword is
unique when no nonzero codeword vanishes on the honest sites (`VQSS.AgreesOn.existsUnique`).

**Both checks in the Pauli frame** (`VQSS.card_pass_both_le`). In the frame picture the dealer's
sharing is an ideal sharing shifted by a bit-flip frame `eX` and a phase frame `eZ`; the
computational-basis check sees `eX` and the Fourier-basis check sees `eZ`
(`VQSS.agreesOn_add_mem_iff`). If either frame is inconsistent on the honest sites, at most `|F|`
of the `|F|²` coefficient pairs let both checks pass.

**Quantum states** (`VQSS.average_check_bad_le`, `VQSS.average_allChecks_bad_le`). For every
joint state of the data, the ancillas and the environment of the dealer and the cheaters (who may
hold purifications), averaged over the coefficient, the probability that the check passes while
the data (in the computational basis) does not agree with a codeword on the honest sites is at
most `1/|F|` (`|F|^{-m}` with `m` checks) times the probability that it does not agree: either
the dealer is caught, or the shares are consistent with a codeword up to errors on the cheaters'
sites. The checks are diagonal in the computational basis (`VQSS.sum_re_trace_bad_pass_le`), so
the classical counting applies branch by branch.

**The doubly encoded sharing** (`VQSS.doubled_caught_or_consistent`). On the `n²` sites of the
doubly encoded sharing, with the cheaters `B` controlling their blocks and their columns, the
dealer is caught for all but one coefficient unless its word is a codeword plus an error
supported on `QCode.rowsCols B B`, the error set corrected by `QCode.corrects_doubled`.

Left out: the quantum analysis of the phase check together with the computational-basis check
(the transversal operation of the phase check shifts the data by the ancilla's computational
value, so a cheating ancilla can disturb the bit frame; Crépeau-Gottesman-Smith order and
cross-check the ancillas), and the simulation-based security of the full VQSS protocol. The
quantum statement here is for one basis; the two-basis statement is at the level of the Pauli
frame.

Sources:
* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138, Section 3 (the VQSS protocol and its verification).
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.3
  (title only).

## Main definitions

* `VQSS.AgreesOn C H x`: `x` agrees with a codeword of `C` on the sites `H`.
* `VQSS.diagProj`, `VQSS.Registers`, `VQSS.CheckPasses`, `VQSS.BadData`, `VQSS.AllChecksPass`.

## Main statements

* `VQSS.eq_of_agreesOn_add_smul`, `VQSS.card_agreesOn_add_smul_le_one`,
  `VQSS.card_forall_agreesOn_le_one`, `VQSS.agreesOn_add_smul_of_mem`,
  `VQSS.agreesOn_iff_exists_add`, `VQSS.AgreesOn.existsUnique`.
* `VQSS.card_pass_both_le`: both checks in the Pauli frame.
* `VQSS.sum_re_trace_bad_pass_le`, `VQSS.average_check_bad_le`, `VQSS.average_allChecks_bad_le`.
* `VQSS.doubled_caught_or_consistent`.
-/

open Finset Matrix
open scoped ComplexOrder

namespace VQSS

variable {F : Type} [Field F]

/-! ### Agreement with a codeword on the honest players -/

section Agreement

variable {ι : Type}

/-- The share vector `x` **agrees with a codeword of `C` on the honest sites `H`**: there is a
codeword equal to `x` at every site of `H`. The sites outside `H` (those held by cheaters) are
unconstrained. -/
def AgreesOn (C : Submodule F (ι → F)) (H : Finset ι) (x : ι → F) : Prop :=
  ∃ y ∈ C, ∀ i ∈ H, x i = y i

/-- A codeword agrees with a codeword. -/
theorem agreesOn_of_mem {C : Submodule F (ι → F)} (H : Finset ι) {x : ι → F} (hx : x ∈ C) :
    AgreesOn C H x :=
  ⟨x, hx, fun _ _ => rfl⟩

/-- Agreement is preserved by linear combinations. -/
theorem AgreesOn.add_smul {C : Submodule F (ι → F)} {H : Finset ι} {x a : ι → F}
    (ha : AgreesOn C H a) (hx : AgreesOn C H x) (r : F) : AgreesOn C H (a + r • x) := by
  obtain ⟨y, hy, hxy⟩ := hx
  obtain ⟨b, hb, hab⟩ := ha
  exact ⟨b + r • y, C.add_mem hb (C.smul_mem r hy), fun i hi => by
    simp [hxy i hi, hab i hi]⟩

/-- **The algebraic core of the verification** (Crépeau-Gottesman-Smith 2002). If the share
vector `x` does not agree with any codeword on the honest sites, then for every ancilla vector
`a` at most one coefficient `r` makes `a + r x` agree with a codeword on the honest sites. -/
theorem eq_of_agreesOn_add_smul {C : Submodule F (ι → F)} {H : Finset ι} {x a : ι → F}
    (hx : ¬ AgreesOn C H x) {r s : F} (hr : AgreesOn C H (a + r • x))
    (hs : AgreesOn C H (a + s • x)) : r = s := by
  by_contra hrs
  obtain ⟨y, hy, hay⟩ := hr
  obtain ⟨z, hz, haz⟩ := hs
  have hsub : r - s ≠ 0 := sub_ne_zero.2 hrs
  refine hx ⟨(r - s)⁻¹ • (y - z), C.smul_mem _ (C.sub_mem hy hz), fun i hi => ?_⟩
  have h1 := hay i hi
  have h2 := haz i hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [← h1, ← h2]
  field_simp
  ring

/-- **Soundness of one random check**: a dealer whose share vector does not agree with a
codeword on the honest sites passes the check `a + r x ∈ C` (with any ancilla `a` of its choice
and any lies of the cheaters about their own sites) for at most one of the `|F|` coefficients
`r`. -/
theorem card_agreesOn_add_smul_le_one [Fintype F] {C : Submodule F (ι → F)} {H : Finset ι}
    {x : ι → F} (hx : ¬ AgreesOn C H x) (a : ι → F)
    [DecidablePred fun r : F => AgreesOn C H (a + r • x)] :
    #{r : F | AgreesOn C H (a + r • x)} ≤ 1 :=
  Finset.card_le_one.2 fun _ hr _ hs => eq_of_agreesOn_add_smul hx (mem_filter.1 hr).2
    (mem_filter.1 hs).2

/-- **Soundness of `m` independent checks**: with `m` ancilla vectors `a j` and independent
uniformly random coefficients `r j`, a dealer whose share vector does not agree with a codeword on
the honest sites passes all the checks for at most one of the `|F|^m` coefficient vectors. -/
theorem card_forall_agreesOn_le_one [Fintype F] {C : Submodule F (ι → F)} {H : Finset ι}
    {x : ι → F} (hx : ¬ AgreesOn C H x) {m : ℕ} (a : Fin m → ι → F)
    [DecidablePred fun r : Fin m → F => ∀ j, AgreesOn C H (a j + r j • x)] :
    #{r : Fin m → F | ∀ j, AgreesOn C H (a j + r j • x)} ≤ 1 :=
  Finset.card_le_one.2 fun _ hr _ hs => funext fun j =>
    eq_of_agreesOn_add_smul hx ((mem_filter.1 hr).2 j) ((mem_filter.1 hs).2 j)

/-- **Completeness**: an honest dealer (share vector and ancilla codewords) passes the check for
every coefficient. -/
theorem agreesOn_add_smul_of_mem {C : Submodule F (ι → F)} (H : Finset ι) {x a : ι → F}
    (hx : x ∈ C) (ha : a ∈ C) (r : F) : AgreesOn C H (a + r • x) :=
  agreesOn_of_mem H (C.add_mem ha (C.smul_mem r hx))

/-- **Uniqueness of the consistent codeword**: if no nonzero codeword vanishes on the honest sites
(the code has distance larger than the number of cheating sites), the codeword agreeing with `x`
on the honest sites is unique. -/
theorem AgreesOn.existsUnique {C : Submodule F (ι → F)} {H : Finset ι}
    (hC : ∀ y ∈ C, (∀ i ∈ H, y i = 0) → y = 0) {x : ι → F} (hx : AgreesOn C H x) :
    ∃! y, y ∈ C ∧ ∀ i ∈ H, x i = y i := by
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨y, ⟨hy, hxy⟩, fun z ⟨hz, hxz⟩ => ?_⟩
  have := hC (z - y) (C.sub_mem hz hy) fun i hi => by
    rw [Pi.sub_apply, ← hxz i hi, ← hxy i hi, sub_self]
  exact sub_eq_zero.1 this

/-- **Consistency up to errors on the cheaters**: `x` agrees with a codeword on the honest sites
exactly when it is a codeword plus an error supported on the sites of the cheaters. -/
theorem agreesOn_iff_exists_add {C : Submodule F (ι → F)} {H : Finset ι} {x : ι → F} :
    AgreesOn C H x ↔ ∃ y ∈ C, ∃ e : ι → F, (∀ i ∈ H, e i = 0) ∧ x = y + e := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, hy, x - y, fun i hi => by rw [Pi.sub_apply, hxy i hi, sub_self], by abel⟩
  · rintro ⟨y, hy, e, he, rfl⟩
    exact ⟨y, hy, fun i hi => by rw [Pi.add_apply, he i hi, add_zero]⟩

/-- Shifting by a codeword does not change the agreement: in the frame picture, the dealer's
classical word is an ideal codeword shifted by the error frame `e`, and the check sees only `e`. -/
theorem agreesOn_add_mem_iff {C : Submodule F (ι → F)} {H : Finset ι} {c : ι → F} (hc : c ∈ C)
    (e : ι → F) : AgreesOn C H (c + e) ↔ AgreesOn C H e := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y - c, C.sub_mem hy hc, fun i hi => by
      rw [Pi.sub_apply, ← hxy i hi, Pi.add_apply]
      abel⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨c + y, C.add_mem hc hy, fun i hi => by rw [Pi.add_apply, Pi.add_apply, hxy i hi]⟩

end Agreement

/-! ### Both checks in the Pauli frame -/

section Frame

variable {ι : Type}

/-- **Soundness of the verification in the Pauli frame** (Crépeau-Gottesman-Smith 2002). The
dealer's sharing is an ideal sharing shifted by a bit-flip frame `eX` (seen by the
computational-basis check against the code `CX` with an ancilla `aX` and coefficient `r`) and a
phase frame `eZ` (seen by the Fourier-basis check against the code `CZ` with an ancilla `aZ` and
coefficient `s`). If one of the frames does not agree with a codeword on the honest sites, then
at most `|F|` of the `|F|²` coefficient pairs `(r, s)` let both checks pass: the dealer is caught
with probability at least `1 - 1/|F|`, whatever the ancillas and the lies of the cheaters. -/
theorem card_pass_both_le [Fintype F] {CX CZ : Submodule F (ι → F)}
    {H : Finset ι} {eX eZ : ι → F} (hbad : ¬ AgreesOn CX H eX ∨ ¬ AgreesOn CZ H eZ)
    (aX aZ : ι → F)
    [DecidablePred fun p : F × F => AgreesOn CX H (aX + p.1 • eX) ∧ AgreesOn CZ H (aZ + p.2 • eZ)] :
    #{p : F × F | AgreesOn CX H (aX + p.1 • eX) ∧ AgreesOn CZ H (aZ + p.2 • eZ)} ≤
      Fintype.card F := by
  classical
  rcases hbad with hX | hZ
  · calc #{p : F × F | AgreesOn CX H (aX + p.1 • eX) ∧ AgreesOn CZ H (aZ + p.2 • eZ)}
        ≤ #((univ.filter fun r : F => AgreesOn CX H (aX + r • eX)) ×ˢ (univ : Finset F)) := by
          refine card_le_card fun p hp => ?_
          rw [mem_filter] at hp
          exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hp.2.1⟩, mem_univ _⟩
      _ ≤ 1 * Fintype.card F := by
          rw [card_product, card_univ]
          exact Nat.mul_le_mul_right _ (card_agreesOn_add_smul_le_one hX aX)
      _ = Fintype.card F := one_mul _
  · calc #{p : F × F | AgreesOn CX H (aX + p.1 • eX) ∧ AgreesOn CZ H (aZ + p.2 • eZ)}
        ≤ #((univ : Finset F) ×ˢ (univ.filter fun s : F => AgreesOn CZ H (aZ + s • eZ))) := by
          refine card_le_card fun p hp => ?_
          rw [mem_filter] at hp
          exact mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hp.2.2⟩⟩
      _ ≤ Fintype.card F * 1 := by
          rw [card_product, card_univ]
          exact Nat.mul_le_mul_left _ (card_agreesOn_add_smul_le_one hZ aZ)
      _ = Fintype.card F := mul_one _

end Frame

/-! ### The verification on quantum states -/

section Quantum

/-- The projector onto the computational-basis states satisfying `P`. -/
noncomputable def diagProj {Ω : Type} [DecidableEq Ω] (P : Ω → Prop) [DecidablePred P] :
    Matrix Ω Ω ℂ :=
  diagonal fun ω => if P ω then 1 else 0

/-- The probability that `P` holds after the projection onto `Q`, in a computational basis. -/
theorem trace_diagProj_mul_conj {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P Q : Ω → Prop)
    [DecidablePred P] [DecidablePred Q] (ρ : Matrix Ω Ω ℂ) :
    (diagProj P * (diagProj Q * ρ * diagProj Q)).trace =
      ∑ ω, if P ω ∧ Q ω then ρ ω ω else 0 := by
  simp only [diagProj, Matrix.trace, Matrix.diag, diagonal_mul, mul_diagonal]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ]

/-- **A check passing on at most `K` coefficients.** If on every basis state with inconsistent data
(`bad`) at most `K` coefficients `r` pass, then for every state `ρ` the total over `r` of the
probability that the check passes and the data is inconsistent is at most `K` times the
probability that the data is inconsistent. -/
theorem sum_re_trace_bad_pass_le_mul {Ω R : Type} [Fintype Ω] [DecidableEq Ω] [Fintype R]
    (bad : Ω → Prop) [DecidablePred bad] (pass : R → Ω → Prop) [∀ r, DecidablePred (pass r)]
    (K : ℕ) (hsound : ∀ ω, bad ω → #{r | pass r ω} ≤ K) {ρ : Matrix Ω Ω ℂ} (hρ : ρ.PosSemidef) :
    ∑ r, (diagProj bad * (diagProj (pass r) * ρ * diagProj (pass r))).trace.re ≤
      K * (diagProj bad * ρ).trace.re := by
  classical
  have hdiag : ∀ ω, 0 ≤ (ρ ω ω).re := fun ω => by
    have := hρ.diag_nonneg (i := ω)
    exact (Complex.nonneg_iff.1 this).1
  have hrhs : (diagProj bad * ρ).trace.re = ∑ ω, if bad ω then (ρ ω ω).re else 0 := by
    simp only [diagProj, Matrix.trace, Matrix.diag, diagonal_mul, Complex.re_sum]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  simp only [trace_diagProj_mul_conj, Complex.re_sum, hrhs, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_le_sum fun ω _ => ?_
  by_cases hb : bad ω
  · simp only [hb, true_and, ↓reduceIte]
    calc ∑ r, (if pass r ω then ρ ω ω else 0).re
        = #{r | pass r ω} * (ρ ω ω).re := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          refine sum_congr rfl fun r _ => ?_
          split_ifs <;> simp
      _ ≤ K * (ρ ω ω).re := by
          refine mul_le_mul_of_nonneg_right ?_ (hdiag ω)
          exact_mod_cast hsound ω hb
  · simp [hb]

/-- **The quantum check is as sound as the classical one.** Let the checks be diagonal in a
computational basis of the registers `Ω` (data, ancillas, and the environment of the dealer and
the cheaters), let `pass r` be the passing event of the check with the random coefficient `r`,
and suppose that on every basis state with inconsistent data (`bad`) at most one coefficient
passes. Then for every state `ρ`, the total over the coefficients of the probability that the
check passes and the data is inconsistent is at most the probability that the data is
inconsistent: averaged over `r`, the dealer with inconsistent data passes with probability at most
`1/|R|`. -/
theorem sum_re_trace_bad_pass_le {Ω R : Type} [Fintype Ω] [DecidableEq Ω] [Fintype R]
    (bad : Ω → Prop) [DecidablePred bad] (pass : R → Ω → Prop) [∀ r, DecidablePred (pass r)]
    (hsound : ∀ ω, bad ω → #{r | pass r ω} ≤ 1) {ρ : Matrix Ω Ω ℂ} (hρ : ρ.PosSemidef) :
    ∑ r, (diagProj bad * (diagProj (pass r) * ρ * diagProj (pass r))).trace.re ≤
      (diagProj bad * ρ).trace.re := by
  simpa using sum_re_trace_bad_pass_le_mul bad pass 1 hsound hρ

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [Fintype F]
  [DecidableEq F]

/-- The registers of one check: the data shares, the ancilla shares (both in the computational
basis of the `n` players' `F`-valued qudits) and the environment `E` of the dealer and of the
cheaters, who may hold purifications. -/
abbrev Registers (F ι E : Type) : Type := ((ι → F) × (ι → F)) × E

/-- The check with coefficient `r` passes on the basis state `ω`: the players apply the
transversal map `|x, a⟩ ↦ |x, a + r x⟩`, measure the ancilla in the computational basis and
broadcast the outcome, and the broadcast word (with arbitrary values at the cheaters' sites) is a
codeword. -/
def CheckPasses (C : Submodule F (ι → F)) (H : Finset ι) (r : F) (ω : Registers F ι E) : Prop :=
  AgreesOn C H (ω.1.2 + r • ω.1.1)

/-- The data is inconsistent: it does not agree with any codeword on the honest sites. -/
def BadData (C : Submodule F (ι → F)) (H : Finset ι) (ω : Registers F ι E) : Prop :=
  ¬ AgreesOn C H ω.1.1

open Classical in
/-- **Soundness of the dealer verification of VQSS** (Crépeau-Gottesman-Smith 2002, the check
against an ancilla sharing in the computational basis). For every joint state `ρ` of the data,
the ancilla and the environment prepared by a cheating dealer, averaged over the uniformly random
coefficient `r`, the probability that the check passes while the data does not agree with a
codeword on the honest sites is at most `1/|F|` times the probability that the data is
inconsistent: either the dealer is caught, or the shares are consistent with a codeword up to
errors on the cheaters' sites. -/
theorem average_check_bad_le (C : Submodule F (ι → F)) (H : Finset ι)
    {ρ : Matrix (Registers F ι E) (Registers F ι E) ℂ} (hρ : ρ.PosSemidef) :
    (Fintype.card F : ℝ)⁻¹ * ∑ r : F, (diagProj (BadData C H) *
        (diagProj (CheckPasses C H r) * ρ * diagProj (CheckPasses C H r))).trace.re ≤
      (Fintype.card F : ℝ)⁻¹ * (diagProj (BadData C H) * ρ).trace.re := by
  refine mul_le_mul_of_nonneg_left (sum_re_trace_bad_pass_le _ _ (fun ω hω => ?_) hρ)
    (by positivity)
  exact card_agreesOn_add_smul_le_one hω ω.1.2

/-- The registers of `m` checks: the data shares, `m` ancilla sharings and the environment. -/
abbrev Registers' (F ι E : Type) (m : ℕ) : Type := ((ι → F) × (Fin m → ι → F)) × E

/-- All `m` checks pass, with the coefficients `r j`. -/
def AllChecksPass {m : ℕ} (C : Submodule F (ι → F)) (H : Finset ι) (r : Fin m → F)
    (ω : Registers' F ι E m) : Prop :=
  ∀ j, AgreesOn C H (ω.1.2 j + r j • ω.1.1)

open Classical in
/-- **Soundness amplification**: with `m` ancilla sharings and independent coefficients, the
probability that a dealer with inconsistent data passes all checks is at most `|F|^{-m}` times
the probability that the data is inconsistent. -/
theorem average_allChecks_bad_le {m : ℕ} (C : Submodule F (ι → F)) (H : Finset ι)
    {ρ : Matrix (Registers' F ι E m) (Registers' F ι E m) ℂ} (hρ : ρ.PosSemidef) :
    ((Fintype.card F : ℝ) ^ m)⁻¹ * ∑ r : Fin m → F,
        (diagProj (fun ω : Registers' F ι E m => ¬ AgreesOn C H ω.1.1) *
          (diagProj (AllChecksPass C H r) * ρ * diagProj (AllChecksPass C H r))).trace.re ≤
      ((Fintype.card F : ℝ) ^ m)⁻¹ *
        (diagProj (fun ω : Registers' F ι E m => ¬ AgreesOn C H ω.1.1) * ρ).trace.re := by
  refine mul_le_mul_of_nonneg_left (sum_re_trace_bad_pass_le _ _ (fun ω hω => ?_) hρ)
    (by positivity)
  convert card_forall_agreesOn_le_one hω ω.1.2 using 3
  exact Iff.rfl

omit [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
/-- **Completeness**: if the data and the ancilla are sharings (codewords), the check passes. -/
theorem checkPasses_of_mem {C : Submodule F (ι → F)} (H : Finset ι) (r : F)
    {ω : Registers F ι E} (hx : ω.1.1 ∈ C) (ha : ω.1.2 ∈ C) : CheckPasses C H r ω :=
  agreesOn_add_smul_of_mem H hx ha r

end Quantum

/-! ### The doubly encoded sharing -/

section Doubled

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype F]

open QCode Classical in
/-- **Verification of a doubly encoded sharing** (Crépeau-Gottesman-Smith 2002). The sites
`⟨i, j⟩` of the doubly encoded sharing carry share `j` of the re-sharing of share `i`; the
cheaters `B` control their own blocks (the re-sharings of their shares) and the shares they hold
(their columns). For any classical code `C₂` on the sites, a dealer whose word does not agree
with a codeword of `C₂` outside the blocks and the columns of the cheaters passes the check for
at most one coefficient; when the word does agree, it is a codeword plus an error supported on
`rowsCols B B`, which is the error set corrected by `QCode.corrects_doubled` when `|B| ≤ t`. -/
theorem doubled_caught_or_consistent (C₂ : Submodule F ((Σ _ : ι, ι) → F)) (B : Finset ι)
    (x a : (Σ _ : ι, ι) → F) :
    #{r : F | AgreesOn C₂ (rowsCols B B)ᶜ (a + r • x)} ≤ 1 ∨
      ∃ y ∈ C₂, ∃ e : (Σ _ : ι, ι) → F, (∀ q ∉ rowsCols B B, e q = 0) ∧ x = y + e := by
  classical
  by_cases hx : AgreesOn C₂ (rowsCols B B)ᶜ x
  · right
    obtain ⟨y, hy, e, he, hxe⟩ := agreesOn_iff_exists_add.1 hx
    exact ⟨y, hy, e, fun q hq => he q (mem_compl.2 hq), hxe⟩
  · left
    convert card_agreesOn_add_smul_le_one hx a

end Doubled

end VQSS
