/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.VerifiableSharingTwoBasis

/-!
# Verifiable quantum secret sharing: amplified two-basis verification

`FTQCLean.Crypto.VerifiableSharingTwoBasis` proves the soundness of one round of the two-basis
verification of the verifiable quantum secret sharing (VQSS) of Crépeau, Gottesman and Smith,
with one bit-check ancilla and one phase-check ancilla, for arbitrary quantum states: error
`2/|F|`. This file proves **soundness amplification**: with `m` bit-check ancillas and `k`
phase-check ancillas the error is `|F|^{-m} + |F|^{-k}` (`2/|F|^k` for `m = k`).

**Why the ancillas are checked in parallel** (informal remark, not formalized). Repeating the
one-round protocol sequentially on the same data does not amplify: a dealer with consistent data
and a single inconsistent phase-check ancilla in the last round passes the earlier rounds with
certainty; the last bit check misses the inconsistent ancilla with probability `1/|F|`, and the
last phase check then shifts the data by it. The amplified protocol therefore bit-checks the
data **together with all** phase-check ancillas, with independent random coefficients, before
any phase check is applied.

**The protocol** (`VQSS.RegistersK`, `VQSS.afterRounds`). The dealer distributes the data shares
`x`, the shares of `k` phase-check ancillas `b₁, …, b_k` (one vector on `Fin k × ι`,
`VQSS.ancRow`) and of `m` bit-check ancillas `a₁, …, a_m`, and keeps an environment `E` with
the cheaters.
1. **`m` bit checks** (`VQSS.MultiBitPasses`): for every `j`, with independent uniformly random
   coefficients `(r_j, r_{j1}, …, r_{jk})`, the transversal map
   `a_j ↦ a_j + r_j x + ∑ₗ r_{jl} bₗ` (`VQSS.ancCombo`), measurement of `a_j`, broadcast; each
   broadcast word must agree with a codeword of `CX` on the honest sites.
2. **`k` phase checks**: with independent uniformly random `s₁, …, s_k`, the transversal map
   `x ↦ x - ∑ₗ sₗ bₗ` (`VQSS.multiPhaseShift`), Fourier-basis measurement of all `bₗ`; each
   outcome row must agree with a codeword of `CZ` (`VQSS.fourierPassProjK`).

**Bit frame** (`VQSS.average_afterRounds_bad_le`). If `x` or some `bₗ` does not agree with a
codeword, a bit check passes for at most `|F|^k` of its `|F|^{k+1}` coefficient tuples
(`VQSS.card_agreesOn_add_smul_add_ancCombo_le`: fixing all but the coefficient of an
inconsistent vector leaves at most one choice), so all `m` pass for at most `(|F|^k)^m` choices
(`VQSS.card_forall_agreesOn_add_smul_add_ancCombo_le`). If all of them agree, so does
`x - ∑ₗ sₗ bₗ` (`VQSS.AgreesOn.sub_ancCombo`). Averaged over the coefficients, the probability
that all checks pass and the final data is inconsistent with `CX` is at most `|F|^{-m}` times
the probability that the data or a phase-check ancilla was inconsistent.

**Phase frame** (`VQSS.sum_fourierBadK_phaseChecks_le`, `VQSS.average_afterRounds_fourierBad_le`).
In the Fourier frame (`VQSS.fourierFrameK`) the phase checks are `b̂ₗ ↦ b̂ₗ + sₗ x̂`
(`VQSS.fourierFrameK_mul_submatrix_multiPhaseShift`), `k` independent computational-basis checks
of the unchanged phase frame of the data: at most one of the `|F|^k` vectors `s` passes when
`x̂` is inconsistent with `CZ`. The bit checks act before them and only lower the weight.

**Both** (`VQSS.average_afterRounds_bad_or_fourierBad_le`,
`VQSS.average_afterRounds_bad_or_fourierBad_le_two`): for every state of trace one, the
probability that all checks pass while the final data is inconsistent in either frame is at most
`|F|^{-m} + |F|^{-k}`. An honest dealer passes every bit check
(`VQSS.multiBitPasses_of_mem`); nontrivial characters exist over prime fields
(`VQSS.stdAddChar_ne_one`).

**The bit-check ancillas need no phase check in this schedule.** In the Fourier frame a bit check
maps `x̂ ↦ x̂ - r_j â_j`, so an inconsistent phase frame of `a_j` could spoil the phase frame of
the data. But the phase checks come **after** the bit checks and test the phase frame of the
final data, so this disturbance is caught; the bit-check ancillas are measured and discarded.
In the reverse schedule (phase checks first) the bit-check ancillas would have to be
phase-checked together with the data, the Fourier dual of the joint bit check here; that
schedule is not formalized.

Restrictions. The consistency notion is agreement with a codeword on the honest sites, in each
frame separately (`VQSS.AgreesOn`). The full interleaved CGS schedule (each player sharing and
verifying the shares of the others, two-level sharing) and the simulation-based security of VQSS
are not formalized.

Sources:
* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138, Section 3.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.3
  (title only).

## Main definitions

* `VQSS.ancRow`, `VQSS.ancCombo`: many ancillas.
* `VQSS.RegistersK`, `VQSS.MultiBitPasses`, `VQSS.multiPhaseShift`, `VQSS.onPhaseAncillas`,
  `VQSS.afterRounds`: the amplified protocol.
* `VQSS.liftShift`, `VQSS.fourierFrameK`, `VQSS.fourierShiftK`, `VQSS.fourierPassProjK`,
  `VQSS.fourierBadDataK`: its Fourier frame.

## Main statements

* `VQSS.card_agreesOn_add_smul_add_ancCombo_le`,
  `VQSS.card_forall_agreesOn_add_smul_add_ancCombo_le`.
* `VQSS.average_afterRounds_bad_le`, `VQSS.average_afterRounds_fourierBad_le`.
* `VQSS.average_afterRounds_bad_or_fourierBad_le`: error `|F|^{-m} + |F|^{-k}`.
* `VQSS.average_afterRounds_bad_or_fourierBad_le_two`: error `2/|F|^k`.
-/

open Finset Matrix
open scoped ComplexOrder Kronecker

namespace VQSS

variable {F : Type} [Field F]

/-! ### Linear algebra of many ancillas -/

section Algebra

variable {ι : Type} {k : ℕ}

/-- Row `l` of the shares of `k` ancilla sharings, stored as one vector on `Fin k × ι`. -/
def ancRow (b : Fin k × ι → F) (l : Fin k) : ι → F := fun i => b (l, i)

/-- The linear combination `∑ₗ cₗ bₗ` of the ancilla sharings. -/
def ancCombo (b : Fin k × ι → F) (c : Fin k → F) : ι → F := ∑ l, c l • ancRow b l

theorem AgreesOn.add {C : Submodule F (ι → F)} {H : Finset ι} {x y : ι → F}
    (hx : AgreesOn C H x) (hy : AgreesOn C H y) : AgreesOn C H (x + y) := by
  simpa using hx.add_smul hy 1

theorem AgreesOn.smul {C : Submodule F (ι → F)} {H : Finset ι} {x : ι → F}
    (hx : AgreesOn C H x) (c : F) : AgreesOn C H (c • x) := by
  simpa using (agreesOn_of_mem H C.zero_mem).add_smul hx c

/-- Combinations of ancillas that agree with codewords agree with a codeword. -/
theorem agreesOn_ancCombo {C : Submodule F (ι → F)} {H : Finset ι} {b : Fin k × ι → F}
    (hb : ∀ l, AgreesOn C H (ancRow b l)) (c : Fin k → F) : AgreesOn C H (ancCombo b c) :=
  Finset.sum_induction _ (AgreesOn C H) (fun _ _ hu hv => hu.add hv)
    (agreesOn_of_mem H C.zero_mem) fun l _ => (hb l).smul (c l)

/-- The transversal operation of the phase checks preserves agreement when the data and all the
ancillas agree with codewords. -/
theorem AgreesOn.sub_ancCombo {C : Submodule F (ι → F)} {H : Finset ι} {x : ι → F}
    {b : Fin k × ι → F} (hx : AgreesOn C H x) (hb : ∀ l, AgreesOn C H (ancRow b l))
    (s : Fin k → F) : AgreesOn C H (x - ancCombo b s) := by
  rw [sub_eq_add_neg, ← neg_one_smul F (ancCombo b s)]
  exact hx.add_smul (agreesOn_ancCombo hb s) (-1)

theorem ancCombo_eq_update (b : Fin k × ι → F) (c : Fin k → F) (l : Fin k) :
    ancCombo b c = ancCombo b (Function.update c l 0) + c l • ancRow b l := by
  classical
  simp only [ancCombo]
  rw [Fintype.sum_eq_add_sum_compl l, Fintype.sum_eq_add_sum_compl l (fun j =>
    Function.update c l 0 j • ancRow b j), Function.update_self, zero_smul, zero_add,
    add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (by simpa using hj)]

open Classical in
/-- **Soundness of one bit check against many ancillas.** If the data `x` or one of the `k`
phase-check ancillas `bₗ` does not agree with a codeword on the honest sites, then for every
bit-check ancilla `a` at most `|F|^k` of the `|F|^{k+1}` coefficient tuples `(r, r₁, …, r_k)`
make `a + r x + ∑ₗ rₗ bₗ` agree with a codeword. -/
theorem card_agreesOn_add_smul_add_ancCombo_le [Fintype F] {C : Submodule F (ι → F)}
    {H : Finset ι} {x : ι → F} {b : Fin k × ι → F}
    (hbad : ¬ AgreesOn C H x ∨ ∃ l, ¬ AgreesOn C H (ancRow b l)) (a : ι → F) :
    #{c : F × (Fin k → F) | AgreesOn C H (a + c.1 • x + ancCombo b c.2)} ≤
      Fintype.card F ^ k := by
  rcases hbad with hx | ⟨l, hl⟩
  · calc _ ≤ #(univ : Finset (Fin k → F)) := by
          refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => mem_coe.2 (mem_univ _)) ?_
          intro c hc c' hc' h
          have hc1 := (mem_filter.1 hc).2
          have hc2 := (mem_filter.1 hc').2
          rw [add_right_comm] at hc1 hc2
          rw [show c'.2 = c.2 from h.symm] at hc2
          exact Prod.ext (eq_of_agreesOn_add_smul hx hc1 hc2) h
      _ = _ := by simp
  · calc _ ≤ #(univ : Finset (Fin k → F)) := by
          refine Finset.card_le_card_of_injOn (fun c => Function.update c.2 l c.1)
            (fun _ _ => mem_coe.2 (mem_univ _)) ?_
          intro c hc c' hc' h
          have h1 : c.1 = c'.1 := by simpa using congrFun h l
          have h0 : Function.update c.2 l 0 = Function.update c'.2 l 0 := by
            funext j
            by_cases hj : j = l
            · subst hj
              simp
            · have := congrFun h j
              simp only [Function.update_of_ne hj] at this ⊢
              exact this
          have hc1 := (mem_filter.1 hc).2
          have hc2 := (mem_filter.1 hc').2
          rw [ancCombo_eq_update b c.2 l, ← add_assoc] at hc1
          rw [ancCombo_eq_update b c'.2 l, ← add_assoc, ← h0, ← h1] at hc2
          have h2 : c.2 l = c'.2 l := eq_of_agreesOn_add_smul hl hc1 hc2
          refine Prod.ext h1 (funext fun j => ?_)
          by_cases hj : j = l
          · subst hj
            exact h2
          · simpa [Function.update_of_ne hj] using congrFun h0 j
      _ = _ := by simp

open Classical in
/-- **Soundness amplification of `m` independent bit checks**: with `m` bit-check ancillas and
independent coefficient tuples, a dealer whose data or phase-check ancillas do not agree with
codewords on the honest sites passes all the checks for at most `(|F|^k)^m` of the
`(|F|^{k+1})^m` coefficient choices. -/
theorem card_forall_agreesOn_add_smul_add_ancCombo_le [Fintype F] {m : ℕ}
    {C : Submodule F (ι → F)} {H : Finset ι} {x : ι → F} {b : Fin k × ι → F}
    (hbad : ¬ AgreesOn C H x ∨ ∃ l, ¬ AgreesOn C H (ancRow b l)) (a : Fin m → ι → F) :
    #{r : Fin m → F × (Fin k → F) |
        ∀ j, AgreesOn C H (a j + (r j).1 • x + ancCombo b (r j).2)} ≤
      (Fintype.card F ^ k) ^ m := by
  have h : ({r : Fin m → F × (Fin k → F) |
      ∀ j, AgreesOn C H (a j + (r j).1 • x + ancCombo b (r j).2)} : Finset _) =
      Fintype.piFinset fun j =>
        ({c : F × (Fin k → F) | AgreesOn C H (a j + c.1 • x + ancCombo b c.2)} : Finset _) := by
    ext r
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset]
  calc ∏ j, #({c : F × (Fin k → F) | AgreesOn C H (a j + c.1 • x + ancCombo b c.2)} :
        Finset _)
      ≤ ∏ _j : Fin m, Fintype.card F ^ k :=
        Finset.prod_le_prod fun j _ => card_agreesOn_add_smul_add_ancCombo_le hbad (a j)
    _ = _ := by simp

end Algebra

/-! ### The rounds of checks on quantum states -/

section Rounds

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [Fintype F]
  [DecidableEq F] {m k : ℕ}

/-- The registers of the amplified verification: the data shares `x` and the shares of `k`
phase-check ancillas (one vector on `Fin k × ι`), then the shares of `m` bit-check ancillas and
the environment `E` of the dealer and of the cheaters. -/
abbrev RegistersK (F ι E : Type) (m k : ℕ) : Type :=
  ((ι → F) × (Fin k × ι → F)) × ((Fin m → ι → F) × E)

/-- **The `m` bit checks** with coefficient tuples `r j = (r_j, r_{j1}, …, r_{jk})` pass on the
basis state `ω`: for every `j` the players apply `|x, b, a_j⟩ ↦ |x, b, a_j + r_j x + ∑ₗ r_{jl} bₗ⟩`,
measure `a_j` in the computational basis and broadcast; every broadcast word must be a codeword
(the cheaters may lie about their sites). The phase-check ancillas are bit-checked together with
the data. -/
def MultiBitPasses (C : Submodule F (ι → F)) (H : Finset ι) (r : Fin m → F × (Fin k → F))
    (ω : RegistersK F ι E m k) : Prop :=
  ∀ j, AgreesOn C H (ω.2.1 j + (r j).1 • ω.1.1 + ancCombo ω.1.2 (r j).2)

/-- **The transversal operations of the `k` phase checks** with coefficients `s`:
`|x, b⟩ ↦ |x - ∑ₗ sₗ bₗ, b⟩`. -/
def multiPhaseShift (s : Fin k → F) : RegistersK F ι E m k ≃ RegistersK F ι E m k where
  toFun ω := ((ω.1.1 - ancCombo ω.1.2 s, ω.1.2), ω.2)
  invFun ω := ((ω.1.1 + ancCombo ω.1.2 s, ω.1.2), ω.2)
  left_inv ω := by simp
  right_inv ω := by simp

/-- A measurement projector acting on the `k` phase-check ancillas only. -/
noncomputable def onPhaseAncillas (P : Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ) :
    Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ :=
  ((1 : Matrix (ι → F) (ι → F) ℂ) ⊗ₖ P) ⊗ₖ
    (1 : Matrix ((Fin m → ι → F) × E) ((Fin m → ι → F) × E) ℂ)

open Classical in
/-- **The state after the amplified verification**, unnormalized: the projection on the passing
outcomes of the `m` bit checks, the transversal operations of the `k` phase checks, and the
projection `P` on the passing outcomes of the measurement of the phase-check ancillas. -/
noncomputable def afterRounds (C : Submodule F (ι → F)) (H : Finset ι)
    (P : Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ) (r : Fin m → F × (Fin k → F))
    (s : Fin k → F) (ρ : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ) :
    Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ :=
  onPhaseAncillas P * ((diagProj (MultiBitPasses C H r) * ρ *
    diagProj (MultiBitPasses C H r)).submatrix (multiPhaseShift s).symm
      (multiPhaseShift s).symm) * onPhaseAncillas P

omit [Field F] [DecidableEq ι] [Fintype E] [Fintype F] in
theorem conjTranspose_onPhaseAncillas {P : Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ}
    (hP : Pᴴ = P) : (onPhaseAncillas (E := E) (m := m) P)ᴴ = onPhaseAncillas P := by
  simp only [onPhaseAncillas, conjTranspose_kronecker, conjTranspose_one, hP]

omit [Field F] in
theorem onPhaseAncillas_mul_self {P : Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ}
    (hPP : P * P = P) :
    onPhaseAncillas (E := E) (m := m) P * onPhaseAncillas P = onPhaseAncillas P := by
  simp only [onPhaseAncillas, ← mul_kronecker_mul, Matrix.mul_one, hPP]

omit [Field F] in
theorem diagProj_data_mul_onPhaseAncillas (Q : (ι → F) → Prop) [DecidablePred Q]
    (P : Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ) :
    diagProj (fun ω : RegistersK F ι E m k => Q ω.1.1) * onPhaseAncillas P =
      onPhaseAncillas P * diagProj (fun ω : RegistersK F ι E m k => Q ω.1.1) := by
  ext ⟨⟨x, b⟩, ⟨a, e⟩⟩ ⟨⟨x', b'⟩, ⟨a', e'⟩⟩
  simp only [diagProj, diagonal_mul, mul_diagonal, onPhaseAncillas, kroneckerMap_apply,
    one_apply]
  by_cases hx : x = x'
  · subst hx
    ring
  · simp [hx]

open Classical in
/-- **Bit-frame soundness of the amplified verification of VQSS.** Let a cheating dealer prepare
**any** joint state `ρ` of the data shares, `k` phase-check ancillas, `m` bit-check ancillas and
the environment it shares with the cheaters. The players run `m` bit checks, each with an
independent uniformly random tuple of `k + 1` coefficients on the data and the phase-check
ancillas, then the `k` phase checks with independent uniformly random coefficients `s`, whose
transversal operation shifts the data by `-∑ₗ sₗ bₗ`, then measure the phase-check ancillas
with any projector `P`. Averaged over all coefficients, the probability that all checks pass and
the **final** data does not agree with a codeword of `C` on the honest sites is at most
`|F|^{-m}` times the probability that the data or a phase-check ancilla did not agree
initially. -/
theorem average_afterRounds_bad_le (C : Submodule F (ι → F)) (H : Finset ι)
    {P : Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    {ρ : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ} (hρ : ρ.PosSemidef) :
    (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
        ∑ r : Fin m → F × (Fin k → F), ∑ s : Fin k → F,
          (diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn C H ω.1.1) *
            afterRounds C H P r s ρ).trace.re ≤
      ((Fintype.card F : ℝ) ^ m)⁻¹ * (diagProj (fun ω : RegistersK F ι E m k =>
        ¬ AgreesOn C H ω.1.1 ∨ ∃ l, ¬ AgreesOn C H (ancRow ω.1.2 l)) * ρ).trace.re := by
  set bad : RegistersK F ι E m k → Prop := fun ω =>
    ¬ AgreesOn C H ω.1.1 ∨ ∃ l, ¬ AgreesOn C H (ancRow ω.1.2 l)
  set σ : (Fin m → F × (Fin k → F)) → Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ :=
    fun r => diagProj (MultiBitPasses C H r) * ρ * diagProj (MultiBitPasses C H r)
  have hσ : ∀ r, (σ r).PosSemidef := fun r => posSemidef_diagProj_mul_mul _ hρ
  have hterm : ∀ r s, (diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn C H ω.1.1) *
      afterRounds C H P r s ρ).trace.re ≤ (diagProj bad * σ r).trace.re := by
    intro r s
    calc (diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn C H ω.1.1) *
          afterRounds C H P r s ρ).trace.re
        ≤ (diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn C H ω.1.1) *
            (σ r).submatrix (multiPhaseShift s).symm (multiPhaseShift s).symm).trace.re :=
          re_trace_mul_conj_proj_le (conjTranspose_diagProj _) (diagProj_mul_self _)
            (conjTranspose_onPhaseAncillas hP) (onPhaseAncillas_mul_self hPP)
            (diagProj_data_mul_onPhaseAncillas (fun x => ¬ AgreesOn C H x) P)
            ((hσ r).submatrix _)
      _ = (diagProj (fun ω => ¬ AgreesOn C H (multiPhaseShift s ω).1.1) * σ r).trace.re := by
          rw [trace_diagProj_mul_submatrix]
      _ ≤ (diagProj bad * σ r).trace.re := by
          refine re_trace_diagProj_mul_mono (fun ω hω => ?_) (hσ r)
          by_contra h
          simp only [bad, not_or, not_exists, not_not] at h
          exact hω (h.1.sub_ancCombo h.2 s)
  have hcount : ∀ ω, bad ω → #{r : Fin m → F × (Fin k → F) | MultiBitPasses C H r ω} ≤
      (Fintype.card F ^ k) ^ m :=
    fun ω hω => by
      convert card_forall_agreesOn_add_smul_add_ancCombo_le hω ω.2.1 using 3
      exact Iff.rfl
  have hsum := sum_re_trace_bad_pass_le_mul bad (MultiBitPasses C H) _ hcount hρ
  have hF : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  calc (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
        ∑ r : Fin m → F × (Fin k → F), ∑ s : Fin k → F,
          (diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn C H ω.1.1) *
            afterRounds C H P r s ρ).trace.re
      ≤ (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
          ∑ r : Fin m → F × (Fin k → F), ∑ _s : Fin k → F, (diagProj bad * σ r).trace.re :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => sum_le_sum fun s _ => hterm r s)
          (by positivity)
    _ = (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
          ((Fintype.card F : ℝ) ^ k *
            ∑ r : Fin m → F × (Fin k → F), (diagProj bad * σ r).trace.re) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
        push_cast
        rfl
    _ ≤ (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
          ((Fintype.card F : ℝ) ^ k *
            ((((Fintype.card F ^ k) ^ m : ℕ) : ℝ) * (diagProj bad * ρ).trace.re)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity))
          (by positivity)
    _ = ((Fintype.card F : ℝ) ^ m)⁻¹ * (diagProj bad * ρ).trace.re := by
        push_cast
        field_simp
        ring

end Rounds

/-! ### The Fourier frame of the rounds -/

section FourierRounds

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [Fintype F]
  [DecidableEq F] {m k : ℕ}

/-- The vector `(l, i) ↦ sₗ yᵢ`: `s` times the phase frame `y` of the data, on every ancilla. -/
def liftShift (s : Fin k → F) (y : ι → F) : Fin k × ι → F := fun p => s p.1 * y p.2

omit [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem dotProduct_ancCombo (y : ι → F) (b : Fin k × ι → F) (s : Fin k → F) :
    y ⬝ᵥ ancCombo b s = liftShift s y ⬝ᵥ b := by
  simp only [dotProduct, ancCombo, ancRow, liftShift, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
theorem ancRow_add_liftShift (c : Fin k × ι → F) (s : Fin k → F) (y : ι → F) (l : Fin k) :
    ancRow (c + liftShift s y) l = ancRow c l + s l • y :=
  rfl

/-- The change to the Fourier frame of the data and of the phase-check ancillas. -/
noncomputable def fourierFrameK (ψ : AddChar F ℂ) :
    Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ :=
  (fourierMat ψ ⊗ₖ fourierMat ψ) ⊗ₖ
    (1 : Matrix ((Fin m → ι → F) × E) ((Fin m → ι → F) × E) ℂ)

theorem fourierFrameK_mul_conjTranspose {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    fourierFrameK (ι := ι) (E := E) (m := m) (k := k) ψ * (fourierFrameK ψ)ᴴ = 1 := by
  simp only [fourierFrameK, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    fourierMat_mul_conjTranspose hψ, Matrix.mul_one, one_kronecker_one]

/-- **The phase checks in the Fourier frame**: `|x, b⟩ ↦ |x - ∑ₗ sₗ bₗ, b⟩` is, in the Fourier
frame, `|x̂, b̂⟩ ↦ |x̂, b̂ + s ⊗ x̂⟩`: each ancilla receives `sₗ` times the phase frame of the
data, which is unchanged. -/
def fourierShiftK (s : Fin k → F) : RegistersK F ι E m k ≃ RegistersK F ι E m k where
  toFun ω := ((ω.1.1, ω.1.2 + liftShift s ω.1.1), ω.2)
  invFun ω := ((ω.1.1, ω.1.2 - liftShift s ω.1.1), ω.2)
  left_inv ω := by simp
  right_inv ω := by simp

omit [Fintype E] in
theorem fourierFrameK_apply_multiPhaseShift (ψ : AddChar F ℂ) (s : Fin k → F)
    (ω' ω : RegistersK F ι E m k) :
    fourierFrameK ψ ω' (multiPhaseShift s ω) =
      fourierFrameK ψ ((fourierShiftK s).symm ω') ω := by
  obtain ⟨⟨y, c⟩, q⟩ := ω'
  obtain ⟨⟨x, b⟩, q'⟩ := ω
  simp only [fourierFrameK, kroneckerMap_apply, fourierMat, multiPhaseShift, fourierShiftK,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  have h : ψ (y ⬝ᵥ (x - ancCombo b s)) * ψ (c ⬝ᵥ b) =
      ψ (y ⬝ᵥ x) * ψ ((c - liftShift s y) ⬝ᵥ b) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    rw [dotProduct_sub, sub_dotProduct, dotProduct_ancCombo]
    ring
  linear_combination BellPair.amp (ι → F) * BellPair.amp (Fin k × ι → F) *
    (1 : Matrix ((Fin m → ι → F) × E) ((Fin m → ι → F) × E) ℂ) q q' * h

theorem fourierFrameK_mul_submatrix_multiPhaseShift (ψ : AddChar F ℂ) (s : Fin k → F)
    (Y : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ) :
    fourierFrameK ψ * Y.submatrix (multiPhaseShift s).symm (multiPhaseShift s).symm *
        (fourierFrameK ψ)ᴴ =
      (fourierFrameK ψ * Y * (fourierFrameK ψ)ᴴ).submatrix (fourierShiftK s).symm
        (fourierShiftK s).symm := by
  ext i j
  simp only [mul_apply, submatrix_apply, conjTranspose_apply]
  rw [← (multiPhaseShift s).sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← (multiPhaseShift s).sum_comp]
  simp only [Equiv.symm_apply_apply, fourierFrameK_apply_multiPhaseShift]

open Classical in
/-- The projector of the `k` phase checks: the Fourier-basis outcomes of the phase-check
ancillas all of whose rows agree with a codeword of `C` on the honest sites. -/
noncomputable def fourierPassProjK (ψ : AddChar F ℂ) (C : Submodule F (ι → F)) (H : Finset ι) :
    Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ :=
  (fourierMat ψ)ᴴ * diagProj (fun c : Fin k × ι → F => ∀ l, AgreesOn C H (ancRow c l)) *
    fourierMat ψ

open Classical in
/-- The projector onto data whose **phase frame** is inconsistent with `C` on the honest
sites. -/
noncomputable def fourierBadDataK (ψ : AddChar F ℂ) (C : Submodule F (ι → F)) (H : Finset ι) :
    Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ :=
  (fourierFrameK ψ)ᴴ * diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn C H ω.1.1) *
    fourierFrameK ψ

omit [Field F] [DecidableEq ι] [Fintype F] [Fintype E] in
theorem diagProj_ancillas_eq_kronecker (Q : (Fin k × ι → F) → Prop) [DecidablePred Q]
    [DecidablePred fun ω : RegistersK F ι E m k => Q ω.1.2] :
    diagProj (fun ω : RegistersK F ι E m k => Q ω.1.2) =
      ((1 : Matrix (ι → F) (ι → F) ℂ) ⊗ₖ diagProj Q) ⊗ₖ
        (1 : Matrix ((Fin m → ι → F) × E) ((Fin m → ι → F) × E) ℂ) := by
  ext ⟨⟨x, b⟩, q⟩ ⟨⟨x', b'⟩, q'⟩
  simp only [diagProj, diagonal_apply, kroneckerMap_apply, one_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hb : b = b' <;> by_cases hq : q = q' <;> simp [hx, hb, hq]

open Classical in
theorem onPhaseAncillas_fourierPassProjK {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (C : Submodule F (ι → F)) (H : Finset ι) :
    onPhaseAncillas (E := E) (m := m) (fourierPassProjK (k := k) ψ C H) =
      (fourierFrameK ψ)ᴴ * diagProj (fun ω : RegistersK F ι E m k =>
        ∀ l, AgreesOn C H (ancRow ω.1.2 l)) * fourierFrameK ψ := by
  rw [diagProj_ancillas_eq_kronecker (fun c : Fin k × ι → F => ∀ l, AgreesOn C H (ancRow c l))]
  simp only [fourierFrameK, onPhaseAncillas, fourierPassProjK, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, conjTranspose_fourierMat_mul hψ]

open Classical in
theorem conjTranspose_fourierPassProjK (ψ : AddChar F ℂ) (C : Submodule F (ι → F))
    (H : Finset ι) : (fourierPassProjK (k := k) ψ C H)ᴴ = fourierPassProjK ψ C H := by
  simp only [fourierPassProjK, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_diagProj, Matrix.mul_assoc]

open Classical in
theorem fourierPassProjK_mul_self {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (C : Submodule F (ι → F))
    (H : Finset ι) :
    fourierPassProjK (k := k) ψ C H * fourierPassProjK ψ C H = fourierPassProjK ψ C H := by
  have h1 : fourierMat (ι := Fin k × ι) ψ * (fourierMat ψ)ᴴ = 1 :=
    fourierMat_mul_conjTranspose hψ
  simp only [fourierPassProjK, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fourierMat ψ) (fourierMat ψ)ᴴ, h1, Matrix.one_mul,
    ← Matrix.mul_assoc (diagProj _), diagProj_mul_self]

open Classical in
/-- **Phase-frame soundness of `k` phase checks.** For **any** state `σ` entering the phase
checks, summed over the `|F|^k` coefficient vectors `s`, the probability that all phase checks
pass while the data is inconsistent in the Fourier basis is at most the probability of that
inconsistency: averaged over `s`, at most `|F|^{-k}` times it. -/
theorem sum_fourierBadK_phaseChecks_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (C : Submodule F (ι → F)) (H : Finset ι)
    {σ : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ} (hσ : σ.PosSemidef) :
    ∑ s : Fin k → F, (fourierBadDataK ψ C H * (onPhaseAncillas (fourierPassProjK ψ C H) *
        σ.submatrix (multiPhaseShift s).symm (multiPhaseShift s).symm *
        onPhaseAncillas (fourierPassProjK ψ C H))).trace.re ≤
      (fourierBadDataK ψ C H * σ).trace.re := by
  set T : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ := fourierFrameK ψ
  have hT : T * Tᴴ = 1 := fourierFrameK_mul_conjTranspose hψ
  set σ' := T * σ * Tᴴ
  have hσ' : σ'.PosSemidef := hσ.mul_mul_conjTranspose_same T
  set bad : RegistersK F ι E m k → Prop := fun ω => ¬ AgreesOn C H ω.1.1
  set pass : (Fin k → F) → RegistersK F ι E m k → Prop := fun s ω =>
    ∀ l, AgreesOn C H (ancRow ω.1.2 l + s l • ω.1.1)
  have hterm : ∀ s : Fin k → F, (fourierBadDataK ψ C H *
      (onPhaseAncillas (fourierPassProjK ψ C H) *
        σ.submatrix (multiPhaseShift s).symm (multiPhaseShift s).symm *
        onPhaseAncillas (fourierPassProjK ψ C H))).trace =
      (diagProj bad * (diagProj (pass s) * σ' * diagProj (pass s))).trace := by
    intro s
    rw [onPhaseAncillas_fourierPassProjK hψ, fourierBadDataK, trace_conj_unitary hT,
      fourierFrameK_mul_submatrix_multiPhaseShift, trace_diagProj_mul_conj,
      trace_diagProj_mul_conj]
    conv_lhs => rw [← (fourierShiftK s).sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [submatrix_apply, Equiv.symm_apply_apply]
    exact if_congr Iff.rfl rfl rfl
  simp only [hterm]
  refine le_trans (sum_re_trace_bad_pass_le bad pass
    (fun ω hω => ?_) hσ') (le_of_eq ?_)
  · convert card_forall_agreesOn_le_one hω (fun l => ancRow ω.1.2 l) using 3
  congr 1
  calc (diagProj bad * (T * σ * Tᴴ)).trace = ((diagProj bad * T * σ) * Tᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Tᴴ * (diagProj bad * T * σ)).trace := trace_mul_comm _ _
    _ = (Tᴴ * diagProj bad * T * σ).trace := by simp only [Matrix.mul_assoc]

open Classical in
/-- **Phase-frame soundness of the amplified verification of VQSS.** With the `k` phase checks
measuring the Fourier-basis outcomes of their ancillas against the code `CZ`, averaged over all
coefficients, the probability that all checks pass while the final data is inconsistent with
`CZ` in the Fourier basis is at most `|F|^{-k}`, for every state `ρ` of the dealer and the
cheaters. -/
theorem average_afterRounds_fourierBad_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {ρ : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ} (hρ : ρ.PosSemidef) :
    (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
        ∑ r : Fin m → F × (Fin k → F), ∑ s : Fin k → F,
          (fourierBadDataK ψ CZ H * afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ).trace.re ≤
      ((Fintype.card F : ℝ) ^ k)⁻¹ * ρ.trace.re := by
  set T : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ := fourierFrameK ψ
  have hT : T * Tᴴ = 1 := fourierFrameK_mul_conjTranspose hψ
  set σ : (Fin m → F × (Fin k → F)) → Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ :=
    fun r => diagProj (MultiBitPasses CX H r) * ρ * diagProj (MultiBitPasses CX H r)
  have hσ : ∀ r, (σ r).PosSemidef := fun r => posSemidef_diagProj_mul_mul _ hρ
  have hr : ∀ r, ∑ s : Fin k → F, (fourierBadDataK ψ CZ H *
      afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ).trace.re ≤ ρ.trace.re := by
    intro r
    calc ∑ s : Fin k → F, (fourierBadDataK ψ CZ H *
          afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ).trace.re
        ≤ (fourierBadDataK ψ CZ H * σ r).trace.re :=
          sum_fourierBadK_phaseChecks_le hψ CZ H (hσ r)
      _ = (diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn CZ H ω.1.1) *
            (T * σ r * Tᴴ)).trace.re := by
          rw [fourierBadDataK]
          congr 1
          calc (Tᴴ * diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn CZ H ω.1.1) * T *
                σ r).trace
              = (Tᴴ * (diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn CZ H ω.1.1) * T *
                σ r)).trace := by simp only [Matrix.mul_assoc]
            _ = ((diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn CZ H ω.1.1) * T *
                σ r) * Tᴴ).trace := trace_mul_comm _ _
            _ = _ := by simp only [Matrix.mul_assoc]
      _ ≤ (T * σ r * Tᴴ).trace.re :=
          re_trace_diagProj_mul_le _ ((hσ r).mul_mul_conjTranspose_same T)
      _ = (σ r).trace.re := by
          rw [trace_mul_comm, ← Matrix.mul_assoc, (mul_eq_one_comm.1 hT), Matrix.one_mul]
      _ ≤ ρ.trace.re := re_trace_diagProj_mul_mul_le _ hρ
  have hF : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  calc (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
        ∑ r : Fin m → F × (Fin k → F), ∑ s : Fin k → F,
          (fourierBadDataK ψ CZ H * afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ).trace.re
      ≤ (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
          ∑ _r : Fin m → F × (Fin k → F), ρ.trace.re :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => hr r) (by positivity)
    _ = ((Fintype.card F : ℝ) ^ k)⁻¹ * ρ.trace.re := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

open Classical in
/-- **Soundness amplification of the two-basis verification of VQSS** (Crépeau-Gottesman-Smith
2002, Section 3). A cheating dealer prepares any joint state `ρ` (trace one) of the data, `k`
phase-check ancillas, `m` bit-check ancillas and the environment it shares with the cheaters.
The players run `m` bit checks against `CX` (each on the data **and** all phase-check ancillas,
with independent random coefficients) and then `k` phase checks against `CZ` (Fourier-basis
measurement of the phase-check ancillas). Averaged over all coefficients, the probability that
**all checks pass and the final data is inconsistent in either frame** is at most
`|F|^{-m} + |F|^{-k}`; with `m = k`, at most `2 / |F|^k`. -/
theorem average_afterRounds_bad_or_fourierBad_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {ρ : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
        ∑ r : Fin m → F × (Fin k → F), ∑ s : Fin k → F,
          ((diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn CX H ω.1.1) *
              afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ).trace.re +
            (fourierBadDataK ψ CZ H *
              afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ).trace.re) ≤
      ((Fintype.card F : ℝ) ^ m)⁻¹ + ((Fintype.card F : ℝ) ^ k)⁻¹ := by
  have h1 := average_afterRounds_bad_le CX H (conjTranspose_fourierPassProjK ψ CZ H)
    (fourierPassProjK_mul_self hψ CZ H) hρ
  have h2 := average_afterRounds_fourierBad_le hψ CX CZ H hρ
  have h3 : (diagProj (fun ω : RegistersK F ι E m k =>
      ¬ AgreesOn CX H ω.1.1 ∨ ∃ l, ¬ AgreesOn CX H (ancRow ω.1.2 l)) * ρ).trace.re ≤
      ρ.trace.re :=
    re_trace_diagProj_mul_le _ hρ
  rw [htr, Complex.one_re] at h2 h3
  simp only [Finset.sum_add_distrib, mul_add]
  have hF : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ m)⁻¹ := by positivity
  calc _ ≤ ((Fintype.card F : ℝ) ^ m)⁻¹ * 1 + ((Fintype.card F : ℝ) ^ k)⁻¹ * 1 := by
        refine add_le_add (h1.trans ?_) h2
        exact mul_le_mul_of_nonneg_left h3 hF
    _ = _ := by ring

open Classical in
/-- With as many bit checks as phase checks, the error is at most `2 / |F|^k`. -/
theorem average_afterRounds_bad_or_fourierBad_le_two {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {ρ : Matrix (RegistersK F ι E k k) (RegistersK F ι E k k) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (((Fintype.card F : ℝ) ^ (k + 1)) ^ k * (Fintype.card F : ℝ) ^ k)⁻¹ *
        ∑ r : Fin k → F × (Fin k → F), ∑ s : Fin k → F,
          ((diagProj (fun ω : RegistersK F ι E k k => ¬ AgreesOn CX H ω.1.1) *
              afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ).trace.re +
            (fourierBadDataK ψ CZ H *
              afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ).trace.re) ≤
      2 / (Fintype.card F : ℝ) ^ k := by
  refine (average_afterRounds_bad_or_fourierBad_le hψ CX CZ H hρ htr).trans (le_of_eq ?_)
  ring

omit [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
/-- **Completeness**: an honest dealer (data and all ancillas codewords of `C`) passes every bit
check, and the phase checks keep the data a codeword. -/
theorem multiBitPasses_of_mem {C : Submodule F (ι → F)} (H : Finset ι)
    (r : Fin m → F × (Fin k → F)) {ω : RegistersK F ι E m k} (hx : ω.1.1 ∈ C)
    (hb : ∀ l, ancRow ω.1.2 l ∈ C) (ha : ∀ j, ω.2.1 j ∈ C) : MultiBitPasses C H r ω := by
  intro j
  refine ((agreesOn_of_mem H (ha j)).add_smul (agreesOn_of_mem H hx) (r j).1).add ?_
  exact agreesOn_ancCombo (fun l => agreesOn_of_mem H (hb l)) _

end FourierRounds

end VQSS
