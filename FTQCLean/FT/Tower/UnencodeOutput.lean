/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeBad

/-!
# The output of preparation and unencoding

After the level-`n` compilation of a logical circuit `C₀` and the unencoding of the blocks of its
designated output qubits (`Gadgets.Unenc.prepUnenc`), the output qubits carry a Pauli error. In the
frame semantics of the tower it is the error `Frag.outFrame 0 F` at the output qubits, corrected
by the Pauli frame that the classical processing reads from the record (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 449–502; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`,
Lemma 5). This file defines that residual error relative to a tracking rule, the logical failure
event of the preparation (some location of `C₀` effectively faulty after `n` level reductions)
with its probability, and states the soundness of unencoding as a property
(`Gadgets.Unenc.IsUnencodingSound`) from which the output statement follows.

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.outErr`: the error at the output qubits.
* `FTQCLean.Tower.Gadgets.Unenc.residual`: the output error relative to a tracking rule `fr`, for
  the ideal record `s`: `outErr F + fr (s + flip F) + fr s`.
* `FTQCLean.Tower.Gadgets.Unenc.prepFaults`: the faults of the preparation part of a fault path.
* `FTQCLean.Tower.Gadgets.Unenc.IsUnencodingSound`: outside the logical failure event, the
  residual vanishes at every output qubit outside the bad region.

## Main statements

* `FTQCLean.Tower.Gadgets.prob_effFaults_nonempty_le`: under local stochastic faults of rate `p`,
  the probability that some location of `C₀` is effectively faulty after `n` level reductions is
  at most `|C₀| p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)` (`t ≥ 1`, `C(A, t + 1) p ^ t ≤ 1`).
* `FTQCLean.Tower.Gadgets.Unenc.unencode_output_of_sound`: for a sound unencoding, the bad region
  is local stochastic of rate `2 |U| p`, the logical failure probability is at most
  `|C₀| p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)`, and outside the failure event the residual is
  supported in the bad region.

**Scope restriction (unencoding semantics):** the soundness of unencoding
(`IsUnencodingSound`) is a hypothesis, not proved: it needs a decoding gadget that begins with
error correction of its block, the frame theorem of the tower for circuits whose inputs are
encoded blocks rather than fresh preparations (extended rectangles straddling the end of the
preparation and the boundaries between levels of the unencoder), and a tracking rule for the
unencoder. Recorded in `docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset SmallSetFlip

namespace FTQCLean.Tower

noncomputable section

namespace Gadgets

variable (G : Gadgets) {Out : Type} (t : ℕ)

/-- **The logical failure probability of the tower as an event**: under faults with a local
stochastic law of rate `p` on `G.compile^[n] C₀`, the probability that some location of `C₀` is
effectively faulty after `n` level reductions is at most
`|C₀| p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)`, for `t ≥ 1` and `C(A, t + 1) p ^ t ≤ 1` with
`A = G.exRecBound` (Gottesman, Theorem 14.6 with eq. (14.49); AGP `quant-ph/0504218`, §5). No
independence is used: the effectively faulty locations have disjoint witnesses in their bad
families (`Gadgets.exists_disjoint_badTree`). -/
theorem prob_effFaults_nonempty_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (C₀ : Circ Out) (n : ℕ) {F : Ω → Finset (G.compile^[n] C₀).Loc} {p : ℝ} (hp : 0 ≤ p)
    (hF : IsLocalStochasticSet w F p) (ht : 1 ≤ t) (hc : G.levelRatio t p ≤ 1) :
    ∑ ω with (G.effFaults t n C₀ (F ω)).Nonempty, w ω ≤
      Fintype.card C₀.Loc * (p * G.levelRatio t p ^ (2 ^ n - 1)) := by
  classical
  set 𝒮 : BadFamily (G.compile^[n] C₀).Loc := univ.biUnion (G.badTree t n C₀) with h𝒮
  calc ∑ ω with (G.effFaults t n C₀ (F ω)).Nonempty, w ω
      ≤ ∑ ω ∈ 𝒮.biUnion (fun S => univ.filter fun ω => S ⊆ F ω), w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hw0 ω
        obtain ⟨L, hL⟩ := (mem_filter.1 hω).2
        obtain ⟨W, hW, -⟩ := G.exists_disjoint_badTree t n C₀ (F ω)
        exact mem_biUnion.2 ⟨W L, mem_biUnion.2 ⟨L, mem_univ _, (hW L hL).1⟩,
          mem_filter.2 ⟨mem_univ _, (hW L hL).2⟩⟩
    _ ≤ ∑ S ∈ 𝒮, ∑ ω with S ⊆ F ω, w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ S ∈ 𝒮, ∏ _ ∈ S, p := sum_le_sum fun S _ => by rw [prod_const]; exact hF S
    _ ≤ ∑ L, (G.badTree t n C₀ L).enumerator fun _ => p :=
        BadFamily.enumerator_biUnion_le _ _ fun _ => hp
    _ ≤ ∑ _L : C₀.Loc, p * G.levelRatio t p ^ (2 ^ n - 1) :=
        sum_le_sum fun L _ => G.enumerator_badTree_le_two_pow t ht hp hc n C₀ L
    _ = Fintype.card C₀.Loc * (p * G.levelRatio t p ^ (2 ^ n - 1)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

end Gadgets

/-- The marginal on the left summand of a random set with a local stochastic law is local
stochastic with the same rate. -/
theorem isLocalStochasticSet_preimage_inl {Ω α β : Type*} [Fintype Ω] [DecidableEq α]
    [DecidableEq β] {w : Ω → ℝ} {F : Ω → Finset (α ⊕ β)} {p : ℝ}
    (hF : IsLocalStochasticSet w F p) :
    IsLocalStochasticSet w (fun ω => (F ω).preimage Sum.inl Sum.inl_injective.injOn) p := by
  intro A
  have h := hF (A.map Function.Embedding.inl)
  rw [card_map] at h
  refine le_trans (le_of_eq (sum_congr (filter_congr fun ω _ => ?_) fun _ _ => rfl)) h
  simp only [subset_iff, mem_preimage, mem_map, Function.Embedding.inl_apply]
  constructor
  · rintro hA _ ⟨a, ha, rfl⟩
    exact hA ha
  · exact fun hA a ha => hA ⟨a, ha, rfl⟩

namespace Gadgets.Unenc

variable {G : Gadgets} {Out : Type} (t : ℕ) (U : G.Unenc) (C₀ : Circ Out) {O : Type} [Fintype O]
  [DecidableEq O] (oq : O ↪ C₀.Q) (n : ℕ)

/-- The qubits of preparation and unencoding at level `n`. -/
abbrev PQ (X : Type) : Type := (G.compile^[n] C₀).Q ⊕ X × (U.unencoder n).Q

/-- **The error at the output qubits** of preparation and unencoding with faults `F`: the Pauli
error at the end of the fragment (`Frag.outFrame`) read at the qubit `prepUnencOut o` of every
designated output qubit `o`. -/
def outErr (F : (U.prepUnenc C₀ oq n).Loc → Symp (U.PQ C₀ n O) F2) : Symp O F2 :=
  Symp.mk (fun o => Symp.x ((U.prepUnenc C₀ oq n).outFrame 0 F) (U.prepUnencOut C₀ oq n o))
    (fun o => Symp.z ((U.prepUnenc C₀ oq n).outFrame 0 F) (U.prepUnencOut C₀ oq n o))

/-- **The residual output error** relative to a tracking rule `fr` (the Pauli frame of the output
qubits that the classical processing reads from the record): with faults `F` and ideal record
`s`, the error `outErr F`, corrected by the frame read from the noisy record `s + flip F`,
relative to the frame of the ideal record `s`. -/
def residual (fr : ((U.prepUnenc C₀ oq n).Loc → F2) → Symp O F2)
    (F : (U.prepUnenc C₀ oq n).Loc → Symp (U.PQ C₀ n O) F2)
    (s : (U.prepUnenc C₀ oq n).Loc → F2) :
    Symp O F2 :=
  U.outErr C₀ oq n F + fr (s + (U.prepUnenc C₀ oq n).flip F) + fr s

theorem outErr_zero : U.outErr C₀ oq n 0 = 0 := by
  have h : (U.prepUnenc C₀ oq n).outFrame 0 0 = 0 := by
    have h2 := (U.prepUnenc C₀ oq n).outFrame_add 0 0 0 0
    rw [add_zero, add_zero] at h2
    exact add_eq_left.mp h2.symm
  rw [outErr, h]
  funext i
  rcases i with o | o <;> simp [Symp.mk]

/-- Without faults the residual vanishes. -/
theorem residual_zero (fr : ((U.prepUnenc C₀ oq n).Loc → F2) → Symp O F2)
    (s : (U.prepUnenc C₀ oq n).Loc → F2) : U.residual C₀ oq n fr 0 s = 0 := by
  rw [residual, outErr_zero, Frag.flip_zero, add_zero, zero_add, F2.vec_add_self]

/-- The faults of the preparation part `G.compile^[n] C₀` of a fault path of preparation and
unencoding. -/
def prepFaults (Φ : Finset (U.prepUnenc C₀ oq n).Loc) : Finset (G.compile^[n] C₀).Loc :=
  Φ.preimage Sum.inl Sum.inl_injective.injOn

/-- **Soundness of unencoding** (the semantic half of link 7; Gottesman `1310.2984v3`,
Section 6, lines 449–502; FGL `1808.03821`, Lemma 5): for every fault path `Φ` and faults `F` on
it, if no location of `C₀` is effectively faulty after `n` level reductions of the preparation
part, then for every ideal record `s` of positive probability the residual relative to the
tracking rule `fr` vanishes at every output qubit outside the bad region of `Φ`. This is a
property, not a theorem of the library (see the module docstring). -/
def IsUnencodingSound (fr : ((U.prepUnenc C₀ oq n).Loc → F2) → Symp O F2) : Prop :=
  ∀ (Φ : Finset (U.prepUnenc C₀ oq n).Loc)
    (F : (U.prepUnenc C₀ oq n).Loc → Symp (U.PQ C₀ n O) F2),
    (U.prepUnenc C₀ oq n).Adm Φ F → ¬ (G.effFaults t n C₀ (U.prepFaults C₀ oq n Φ)).Nonempty →
    ∀ s, (U.prepUnenc C₀ oq n).recLaw s ≠ 0 →
      ∀ o ∉ (U.unencodeGadget t C₀ oq n).region Φ,
        Symp.x (U.residual C₀ oq n fr F s) o = 0 ∧ Symp.z (U.residual C₀ oq n fr F s) o = 0

/-- **The output of preparation and unencoding, from soundness** (Gottesman `1310.2984v3`,
Section 6, lines 449–502; FGL `1808.03821`, Lemma 5). Let the fault paths `Φ ω` of preparation
and unencoding at level `n` have a local stochastic law of rate `p ≥ 0` on a finite probability
space `(Ω, w)`, with faults `F ω` on them, and let `t ≥ 1` and `C(A, t + 1) p ^ t ≤ 1/2`,
`A = G.exRecBound`. Then

* the bad region is local stochastic of rate `2 |U| p`, `|U|` the number of locations of the
  decoding gadget, independently of `n`;
* the logical failure event (some location of `C₀` effectively faulty) has probability at most
  `|C₀| p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)`;
* if unencoding is sound for the tracking rule `fr`, outside that event the residual vanishes,
  for every ideal record of positive probability, at every output qubit outside the bad region.

**Scope restriction (unencoding semantics):** soundness is the hypothesis `hsound`; see the
module docstring. -/
theorem unencode_output_of_sound {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    {Φ : Ω → Finset (U.prepUnenc C₀ oq n).Loc}
    {F : Ω → (U.prepUnenc C₀ oq n).Loc → Symp (U.PQ C₀ n O) F2}
    (hadm : ∀ ω, (U.prepUnenc C₀ oq n).Adm (Φ ω) (F ω)) {p : ℝ} (hp : 0 ≤ p)
    (hΦ : IsLocalStochasticSet w Φ p) (ht : 1 ≤ t) (hc : G.levelRatio t p ≤ 1 / 2)
    {fr : ((U.prepUnenc C₀ oq n).Loc → F2) → Symp O F2}
    (hsound : U.IsUnencodingSound t C₀ oq n fr) :
    IsLocalStochasticSet w (fun ω => (U.unencodeGadget t C₀ oq n).region (Φ ω))
        (2 * Fintype.card U.frag.Loc * p) ∧
      ∑ ω with (G.effFaults t n C₀ (U.prepFaults C₀ oq n (Φ ω))).Nonempty, w ω ≤
        Fintype.card C₀.Loc * (p * G.levelRatio t p ^ (2 ^ n - 1)) ∧
      ∀ ω, ¬ (G.effFaults t n C₀ (U.prepFaults C₀ oq n (Φ ω))).Nonempty →
        ∀ s, (U.prepUnenc C₀ oq n).recLaw s ≠ 0 →
          ∀ o ∉ (U.unencodeGadget t C₀ oq n).region (Φ ω),
            Symp.x (U.residual C₀ oq n fr (F ω) s) o = 0 ∧
              Symp.z (U.residual C₀ oq n fr (F ω) s) o = 0 :=
  ⟨(U.unencodeGadget t C₀ oq n).isLocalStochasticSet_region hw0 hp hΦ
      (U.enumerator_bad_unencodeGadget_le t C₀ oq hp hc n),
    G.prob_effFaults_nonempty_le t hw0 C₀ n hp (isLocalStochasticSet_preimage_inl hΦ) ht
      (hc.trans (by norm_num)),
    fun ω hfail s hs o ho => hsound (Φ ω) (F ω) (hadm ω) hfail s hs o ho⟩

end Gadgets.Unenc

end

end FTQCLean.Tower
