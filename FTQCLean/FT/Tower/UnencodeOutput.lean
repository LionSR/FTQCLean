/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeBad
import FTQCLean.FT.Tower.ZInputFault
import FTQCLean.FT.ConstantOverheadSectorSum

/-!
# The output of preparation and unencoding

After preparation and unencoding (`Gadgets.Unenc.lev`), the output qubits carry a Pauli error. In
the frame semantics of the tower it is the error `Frag.outFrame 0 F` at the output qubits,
corrected by the Pauli frame that the classical processing reads from the record (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 449–502; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`,
Lemma 5). This file defines that residual error relative to a tracking rule, states the soundness
of unencoding as a property (`Gadgets.Unenc.IsUnencodingSound`), and derives from it the output
statement and the hypothesis `CircuitMemory.AncillaQuality` of the gate stages.

Outside the logical failure event the residual is not zero in general: a good preparation may
leave a logical error that acts trivially on the prepared state, such as `Z̄` on `|0̄⟩`, which no
record reveals and which the unencoding carries to the output qubits. Soundness therefore asks that
the residual, a full Pauli error with `X` and `Z` part, be supported in the bad region (in both
parts, `CircuitMemory.sympRegion`) modulo a stabilizer space `S` of Pauli errors, the form in which
the consumer of the output uses it. For an ancilla pair the consumer
(`CircuitMemory.AncillaQuality`) takes the stabilizer space `Sp` of the pair on both blocks at once,
read in the coordinates `CircuitMemory.pairSymp` of a pair of Pauli errors; it may contain logical
operators of each block such as `Z̄ ⊗ Z̄` and `X̄ ⊗ X̄` on the encoded Bell pair.

## Main definitions

* `FTQCLean.Tower.OutCirc.residual`: the output error relative to a tracking rule `fr`, for the
  ideal record `s`: the error at the output qubits plus `fr (s + flip F) + fr s`.
* `FTQCLean.Tower.OutCirc.stabTerm`: the same for an input error `v` without faults.
* `FTQCLean.Tower.Gadgets.Unenc.IsUnencodingSound`: outside the failure event, the residual is
  supported in the bad region modulo `S`.

## Main statements

* `FTQCLean.Tower.OutCirc.stabTerm_add`, `FTQCLean.Tower.OutCirc.stabTerm_mem_of_zAt`: the
  residual of a sum of input errors, and the reduction of a stabilizer hypothesis on the residuals
  of `Z`-type input errors to single-qubit `Z` errors.
* `FTQCLean.Tower.Gadgets.Unenc.prob_fail_le`: under local stochastic faults of rate `p`, the
  probability of the logical failure event at level `n` is at most
  `|C₀| p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)` (`t ≥ 1`, `C(A, t + 1) p ^ t ≤ 1`).
* `FTQCLean.Tower.Gadgets.Unenc.unencode_output_of_sound`: for a sound unencoding, the bad region
  is local stochastic of rate `2 |U| p`, the logical failure probability is at most
  `|C₀| p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)`, and outside the failure event the residual is
  supported in the bad region modulo `S`.
* `FTQCLean.Tower.Gadgets.Unenc.ancillaQuality_of_sound`: for an ancilla pair, the hypothesis
  `CircuitMemory.AncillaQuality` of the gate stages on pairs of Pauli errors, modulo the subspace
  `Sp` for whose preimage under `CircuitMemory.pairSymp` unencoding is sound, at rate
  `√(2 |U| p)` (the doubled region of both parts).

**Scope restriction (unencoding semantics):** the statements of this file take soundness as the
property `Gadgets.Unenc.IsUnencodingSound`; it is proved for the tracking rule of every level in
`FT/Tower/UnencodeSoundLevel.lean`, under the hypotheses recorded in
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset SmallSetFlip CircuitMemory

namespace FTQCLean.Tower

noncomputable section

namespace OutCirc

variable {Out O : Type} (X : OutCirc Out O)

/-- **The residual output error** relative to a tracking rule `fr` (the Pauli frame of the output
qubits that the classical processing reads from the record): with faults `F` and ideal record
`s`, the error at the output qubits, corrected by the frame read from the noisy record
`s + flip F`, relative to the frame of the ideal record `s`. -/
def residual (fr : (X.circ.Loc → F2) → Symp O F2) (F : X.circ.Loc → Symp X.circ.Q F2)
    (s : X.circ.Loc → F2) : Symp O F2 :=
  Symp.comap X.out (X.circ.frag.outFrame 0 F) + fr (s + X.circ.frag.flip F) + fr s

/-- **The residual of an input error** `v` without faults, relative to the tracking rule `fr`, at
the ideal record `r`. For an input error of `Z` type it is a stabilizer of the output on the
branch `r` when the tracking rule is correct (`Frag.toMatrix_cliffordAut_conj_branch`). -/
def stabTerm (fr : (X.circ.Loc → F2) → Symp O F2) (v : Symp X.circ.Q F2)
    (r : X.circ.Loc → F2) : Symp O F2 :=
  Symp.comap X.out (X.circ.frag.outFrame v 0) + fr (r + X.circ.frag.flipIn v 0) + fr r

theorem stabTerm_zero (fr : (X.circ.Loc → F2) → Symp O F2) (r : X.circ.Loc → F2) :
    X.stabTerm fr 0 r = 0 := by
  have h0 : X.circ.frag.outFrame 0 0 = 0 := by
    have h := X.circ.frag.outFrame_add 0 0 0 0
    rw [add_zero, add_zero] at h
    exact add_eq_left.mp h.symm
  rw [stabTerm, h0, Frag.flipIn_zero, Frag.flip_zero, add_zero, map_zero, zero_add]
  exact ZModModule.add_self _

/-- **The residual of a sum of input errors** (a cocycle relation): the residual of `v + v'` at
the record `r` is the residual of `v` at the record shifted by the flip of `v'`, plus the residual
of `v'` at `r`. -/
theorem stabTerm_add (fr : (X.circ.Loc → F2) → Symp O F2) (v v' : Symp X.circ.Q F2)
    (r : X.circ.Loc → F2) :
    X.stabTerm fr (v + v') r =
      X.stabTerm fr v (r + X.circ.frag.flipIn v' 0) + X.stabTerm fr v' r := by
  have h1 : X.circ.frag.outFrame (v + v') 0 =
      X.circ.frag.outFrame v 0 + X.circ.frag.outFrame v' 0 := by
    rw [← Frag.outFrame_add, add_zero]
  have h2 : X.circ.frag.flipIn (v + v') 0 = X.circ.frag.flipIn v 0 + X.circ.frag.flipIn v' 0 := by
    rw [← Frag.flipIn_add, add_zero]
  rw [stabTerm, stabTerm, stabTerm, h1, h2, map_add,
    show r + (X.circ.frag.flipIn v 0 + X.circ.frag.flipIn v' 0) =
      r + X.circ.frag.flipIn v' 0 + X.circ.frag.flipIn v 0 by abel]
  have key : ∀ b c d e a : Symp O F2, b + c + d + e = b + d + a + (c + a + e) := by
    intro b c d e a
    rw [show b + d + a + (c + a + e) = b + c + d + e + (a + a) by abel,
      ZModModule.add_self, add_zero]
  exact key _ _ _ _ _

/-- **The residual of an input error that is one fault**: if the input error `v` gives the same
final error and the same flip as the faults `F`, its residual is the residual of `F`. -/
theorem stabTerm_eq_residual (fr : (X.circ.Loc → F2) → Symp O F2) {v : Symp X.circ.Q F2}
    {F : X.circ.Loc → Symp X.circ.Q F2}
    (hout : X.circ.frag.outFrame v 0 = X.circ.frag.outFrame 0 F)
    (hflip : X.circ.frag.flipIn v 0 = X.circ.frag.flip F) (r : X.circ.Loc → F2) :
    X.stabTerm fr v r = X.residual fr F r := by
  rw [stabTerm, residual, hout, hflip]

/-- **The residuals of `Z`-type input errors from those of single-qubit `Z` errors**: if the
residual of `zAt q` lies in `S` at every record of positive probability, for every qubit `q`, so
does the residual of every input error of `Z` type (`stabTerm_add`, and the invariance of the
record law under the flip of a `Z`-type input error, `Frag.recLaw_add_flipIn`). -/
theorem stabTerm_mem_of_zAt {fr : (X.circ.Loc → F2) → Symp O F2} {S : Submodule F2 (Symp O F2)}
    (h : ∀ q r, X.circ.frag.recLaw r ≠ 0 → X.stabTerm fr (zAt q) r ∈ S)
    {v : Symp X.circ.Q F2} (hv : Symp.x v = 0) {r : X.circ.Loc → F2}
    (hr : X.circ.frag.recLaw r ≠ 0) : X.stabTerm fr v r ∈ S := by
  classical
  rw [eq_sum_zAt hv]
  generalize (univ.filter fun q => Symp.z v q = 1) = s
  induction s using Finset.induction_on generalizing r with
  | empty => rw [sum_empty, stabTerm_zero]; exact S.zero_mem
  | insert a s ha ih =>
    have hx : Symp.x (∑ q ∈ s, zAt q) = 0 := by rw [map_sum]; simp
    rw [sum_insert ha, stabTerm_add]
    exact S.add_mem (h a _ (by rwa [Frag.recLaw_add_flipIn _ hx])) (ih hr)

end OutCirc

/-- A vector supported in the empty set modulo `S` lies in `S`. -/
theorem _root_.SmallSetFlip.IsSupportedMod.mem_of_empty {ι : Type*} {S : Submodule F2 (ι → F2)}
    {x : ι → F2} (h : IsSupportedMod S x ∅) : x ∈ S := by
  obtain ⟨y, hy, hP⟩ := h
  have h0 : x + y = 0 := funext fun q => by
    by_contra hq
    exact notMem_empty q (hP q hq)
  rw [eq_neg_of_add_eq_zero_left h0]
  exact S.neg_mem hy

namespace Gadgets.Unenc

variable {G : Gadgets} (t : ℕ) (U : G.Unenc) {Out O : Type} [Fintype O] [DecidableEq O]
  (X : OutCirc Out O)

/-- **Soundness of unencoding** (the semantic half of link 7; Gottesman `1310.2984v3`, Section 6,
lines 449–502; FGL `1808.03821`, Lemma 5), for a circuit with output qubits `X`, a tracking rule
`fr`, a bad region `reg` and a failure event `fail` of the fault paths: for every fault path `Φ`
outside the failure event and faults `F` on it, at every ideal record of positive probability, the
residual (a Pauli error with `X` and `Z` part) is supported in the bad region of `Φ`, in both
parts, modulo the space `S` of Pauli errors. -/
def IsUnencodingSound (fr : (X.circ.Loc → F2) → Symp O F2)
    (reg : Finset X.circ.Loc → Finset O) (fail : Finset X.circ.Loc → Prop)
    (S : Submodule F2 (Symp O F2)) : Prop :=
  ∀ (Φ : Finset X.circ.Loc) (F : X.circ.Loc → Symp X.circ.Q F2), X.circ.frag.Adm Φ F →
    ¬ fail Φ → ∀ s, X.circ.frag.recLaw s ≠ 0 →
      IsSupportedMod S (X.residual fr F s) (sympRegion (reg Φ))

variable {t U X}

omit [Fintype O] [DecidableEq O] in
/-- A larger region. -/
theorem IsUnencodingSound.mono {fr : (X.circ.Loc → F2) → Symp O F2}
    {reg reg' : Finset X.circ.Loc → Finset O} {fail : Finset X.circ.Loc → Prop}
    {S : Submodule F2 (Symp O F2)}
    (h : IsUnencodingSound X fr reg fail S) (hreg : ∀ Φ, reg Φ ⊆ reg' Φ) :
    IsUnencodingSound X fr reg' fail S := by
  intro Φ F hF hfail s hs
  obtain ⟨x, hx, hP⟩ := h Φ F hF hfail s hs
  exact ⟨x, hx, fun q hq => sympRegion_mono (hreg Φ) (hP q hq)⟩

variable (t U X)

/-- **The logical failure probability of preparation and unencoding**: under faults with a local
stochastic law of rate `p` on the circuit of level `n`, the probability that some location of the
logical circuit is effectively faulty after `n` level reductions is at most
`|C₀| p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)`, for `t ≥ 1` and `C(A, t + 1) p ^ t ≤ 1` with
`A = G.exRecBound` (Gottesman, Theorem 14.6 with eq. (14.49); AGP `quant-ph/0504218`, §5). -/
theorem prob_fail_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (n : ℕ)
    {F : Ω → Finset (U.lev X n).circ.Loc} {p : ℝ} (hp : 0 ≤ p) (hF : IsLocalStochasticSet w F p)
    (ht : 1 ≤ t) (hc : G.levelRatio t p ≤ 1) :
    ∑ ω with U.fail t X n (F ω), w ω ≤
      Fintype.card X.circ.Loc * (p * G.levelRatio t p ^ (2 ^ n - 1)) := by
  classical
  set 𝒮 : BadFamily (U.lev X n).circ.Loc := univ.biUnion (U.failFam t X n) with h𝒮
  calc ∑ ω with U.fail t X n (F ω), w ω
      ≤ ∑ ω ∈ 𝒮.biUnion (fun S => univ.filter fun ω => S ⊆ F ω), w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hw0 ω
        obtain ⟨L, hL⟩ := exists_not_avoiding_failFam t n (F ω) (mem_filter.1 hω).2
        obtain ⟨W, hW, hWF⟩ := (BadFamily.not_avoiding_iff _ _).1 hL
        exact mem_biUnion.2 ⟨W, mem_biUnion.2 ⟨L, mem_univ _, hW⟩,
          mem_filter.2 ⟨mem_univ _, hWF⟩⟩
    _ ≤ ∑ S ∈ 𝒮, ∑ ω with S ⊆ F ω, w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ S ∈ 𝒮, ∏ _ ∈ S, p := sum_le_sum fun S _ => by rw [prod_const]; exact hF S
    _ ≤ ∑ L, (U.failFam t X n L).enumerator fun _ => p :=
        BadFamily.enumerator_biUnion_le _ _ fun _ => hp
    _ ≤ ∑ _L : X.circ.Loc, p * G.levelRatio t p ^ (2 ^ n - 1) :=
        sum_le_sum fun L _ => U.enumerator_failFam_le t X ht n L hp hc
    _ = Fintype.card X.circ.Loc * (p * G.levelRatio t p ^ (2 ^ n - 1)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

/-- **The output of preparation and unencoding, from soundness** (Gottesman `1310.2984v3`,
Section 6, lines 449–502; FGL `1808.03821`, Lemma 5). Let the fault paths `Φ ω` of the circuit of
level `n` have a local stochastic law of rate `p ≥ 0` on a finite probability space `(Ω, w)`,
with faults `F ω` on them, and let `t ≥ 1` and `C(A, t + 1) p ^ t ≤ 1/2`, `A = G.exRecBound`.
Then

* the bad region of the unencoding gadget is local stochastic of rate `2 |U| p`, `|U|` the number
  of locations of the decoding gadget, independently of `n`;
* the logical failure event has probability at most `|C₀| p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)`;
* if unencoding is sound for the tracking rule `fr`, outside that event, for every ideal record
  of positive probability, the residual is supported in the bad region, in both parts, modulo
  `S`. -/
theorem unencode_output_of_sound (n : ℕ) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) {Φ : Ω → Finset (U.lev X n).circ.Loc}
    {F : Ω → (U.lev X n).circ.Loc → Symp (U.lev X n).circ.Q F2}
    (hadm : ∀ ω, (U.lev X n).circ.frag.Adm (Φ ω) (F ω)) {p : ℝ} (hp : 0 ≤ p)
    (hΦ : IsLocalStochasticSet w Φ p) (ht : 1 ≤ t) (hc : G.levelRatio t p ≤ 1 / 2)
    {fr : ((U.lev X n).circ.Loc → F2) → Symp O F2} {S : Submodule F2 (Symp O F2)}
    (hsound : IsUnencodingSound (U.lev X n) fr (U.region t X n) (U.fail t X n) S) :
    IsLocalStochasticSet w (fun ω => (U.unencodeGadget t X n).region (Φ ω))
        (2 * Fintype.card U.frag.Loc * p) ∧
      ∑ ω with U.fail t X n (Φ ω), w ω ≤
        Fintype.card X.circ.Loc * (p * G.levelRatio t p ^ (2 ^ n - 1)) ∧
      ∀ ω, ¬ U.fail t X n (Φ ω) → ∀ s, (U.lev X n).circ.frag.recLaw s ≠ 0 →
        IsSupportedMod S ((U.lev X n).residual fr (F ω) s)
          (sympRegion ((U.unencodeGadget t X n).region (Φ ω))) :=
  ⟨(U.unencodeGadget t X n).isLocalStochasticSet_region hw0 hp hΦ
      fun o => U.enumerator_regFam_le_two_mul t X n o hp hc,
    U.prob_fail_le t X hw0 n hp hΦ ht (hc.trans (by norm_num)),
    fun ω hfail _ hs => (hsound.mono (U.region_subset t X n)) (Φ ω) (F ω) (hadm ω) hfail _ hs⟩

open Classical in
/-- **A jointly prepared and unencoded ancilla pair satisfies `AncillaQuality`** (the hypothesis
of the gate stages, link 7 of the constant-overhead chain; Gottesman `1310.2984v3`, Section 6,
lines 449–502; FGL `1808.03821`, Lemma 5). The output qubits are the two blocks `Q ⊕ Q` of the
pair; on a finite probability space `(Ω, w)` the fault paths `Φ ω` have a local stochastic law of
rate `p ≥ 0`, with faults `F ω` on them and ideal records `s ω`, and records of probability zero
have weight zero. If unencoding is sound modulo the preimage under `CircuitMemory.pairSymp` of a
subspace `Sp` of the pairs of Pauli errors of the two blocks (the stabilizer subspace of the ideal
pair, which may contain logical operators of each block, such as `Z̄ ⊗ Z̄` and `X̄ ⊗ X̄` for the
encoded Bell pair of Gottesman Section 6, lines 441–449), the residual of the pair, read by
`pairSymp`, satisfies `AncillaQuality` modulo `Sp` with the region `CircuitMemory.pairRegion` of
the bad region (both parts of every qubit of it), rate `√(2 |U| p)` for `2 |U| p ≤ 1` and failure
probability `|C₀| p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)`, for `t ≥ 1` and
`C(A, t + 1) p ^ t ≤ 1/2`. -/
theorem ancillaQuality_of_sound {Q : Type} [Fintype Q] [DecidableEq Q] {X : OutCirc Out (Q ⊕ Q)}
    (n : ℕ) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    {Φ : Ω → Finset (U.lev X n).circ.Loc}
    {F : Ω → (U.lev X n).circ.Loc → Symp (U.lev X n).circ.Q F2}
    {s : Ω → (U.lev X n).circ.Loc → F2}
    (hadm : ∀ ω, (U.lev X n).circ.frag.Adm (Φ ω) (F ω))
    (hs0 : ∀ ω, (U.lev X n).circ.frag.recLaw (s ω) = 0 → w ω = 0) {p : ℝ} (hp : 0 ≤ p)
    (hΦ : IsLocalStochasticSet w Φ p) (ht : 1 ≤ t) (hc : G.levelRatio t p ≤ 1 / 2)
    (hp1 : 2 * Fintype.card U.frag.Loc * p ≤ 1)
    {fr : ((U.lev X n).circ.Loc → F2) → Symp (Q ⊕ Q) F2}
    {Sp : Submodule F2 ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)}
    (hsound : IsUnencodingSound (U.lev X n) fr (U.region t X n) (U.fail t X n)
      (Sp.comap (pairSymp (Q := Q)).toLinearMap)) :
    CircuitMemory.AncillaQuality w Sp (fun ω => pairSymp ((U.lev X n).residual fr (F ω) (s ω)))
      (fun ω => pairRegion ((U.unencodeGadget t X n).region (Φ ω)))
      (Real.sqrt (2 * Fintype.card U.frag.Loc * p))
      (Fintype.card X.circ.Loc * (p * G.levelRatio t p ^ (2 ^ n - 1))) where
  region := ((U.unencodeGadget t X n).isLocalStochasticSet_region hw0 hp hΦ
      fun o => U.enumerator_regFam_le_two_mul t X n o hp hc).pairRegion hw0 (by positivity) hp1
  fail_le := by
    refine le_trans ?_ (U.prob_fail_le t X hw0 n hp hΦ ht (hc.trans (by norm_num)))
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun ω _ => ?_
    by_cases h2 : U.fail t X n (Φ ω)
    · split_ifs <;> simp [hw0 ω]
    · by_cases hr : (U.lev X n).circ.frag.recLaw (s ω) = 0
      · simp [hs0 ω hr]
      · have h1 := isSupportedMod_pairSymp
          ((hsound.mono (U.region_subset t X n)) (Φ ω) (F ω) (hadm ω) h2 (s ω) hr)
        simp [h1, h2]

end Gadgets.Unenc

end

end FTQCLean.Tower
