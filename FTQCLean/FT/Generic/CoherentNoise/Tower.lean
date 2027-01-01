/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Protocol
import FTQCLean.FT.Generic.CoherentNoise.Decoder
import FTQCLean.FT.Hamiltonian.Coherent.WaitTower

/-!
# Lemma 15.7 for a general protocol: the rates, and every level of the concatenation

Gottesman, Section 15.8.3, Lemma 15.7 and eqs. (15.91)-(15.96). The circuits over the alphabet of
a kit of gadgets, fault tolerant for a code correcting `t` errors, are simulated level by level:
the level `k + 1` is the circuit compiled from the level `k`. This file proves the bounds of the
lemma for one level and concatenates the decoders and the bounds.

With `A` the largest number of locations of an extended rectangle, a family of fault-path
operators of the simulation that is locally bounded with the rate `p`, `(1 + 4 p) ^ A ≤ 2`, is
decoded into a family of the simulated circuit that is locally bounded with the rate
`C(A, t + 1) (4 p) ^ (t + 1) (1 + 4 p) ^ A`.

**Book erratum:** the book has the rate `C(A, t + 1) (2 e p) ^ (t + 1)`, eq. (15.66). Its proof
uses eq. (15.72), which is false for truncated extended rectangles
(`NonMarkovianLevel.badness_not_local`). The rate here has the same exponent `t + 1` and another
constant.

## Main definitions

* `Kit.recSize`: a bound on the number of locations of an extended rectangle.
* `Kit.lev`: the level `k` of the simulation of a circuit.
* `Kit.badTow`: the bad locations of the circuit for a fault path of the level `k`.
* `Kit.cohThreshold`: the threshold rate.

## Main statements

* `Kit.isSpanFamily_oneLevel`: **Lemma 15.7 for one level of any fault-tolerant protocol.**
* `Kit.exists_towDec`: one decoder for the level `k`, for all fault paths.
* `Kit.isLocallyBounded_badTow`: the rate of the level `k`.
* `Kit.isSpanFamily_tower`: **Lemma 15.7 for every level of the concatenation.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312), eqs. (15.59)-(15.96).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Inhabited Lb]

/-! ### The rate of one level -/

section Rate

variable (K : Kit A' A W Sc Rb) {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  [DecidableEq Out] (C : ACircuit A' n B M Out)

/-- **A bound on the number of locations of an extended rectangle** of a protocol made from the
kit: at most `amax` blocks with an EC gadget before and after the gadget; at least `t + 1`. -/
def recSize (t : ℕ) : ℕ := max (2 * K.amax * (K.ne + 2) + K.glen) (t + 1)

omit [Inhabited Lb] in
/-- **The bounds of Lemma 15.7 for one level** (Gottesman, eqs. (15.64)-(15.66), corrected): the
sums of the operators over the fault paths with the same bad locations are locally bounded with
the rate `C(A, t + 1) (4 p) ^ (t + 1) (1 + 4 p) ^ A`. -/
theorem isLocallyBounded_bad (t : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (Fin (K.nc C + 2)) → E} {p : ℝ} (hp : 0 ≤ p)
    (hsmall : (1 + 4 * p) ^ K.recSize t ≤ 2) (hW : IsLocallyBounded Wt fun _ => p) :
    IsLocallyBounded (fun Ω => ∑ F' with (K.level C).bad t F' = Ω, Wt F')
      fun _ => truncRate (K.recSize t) t p := by
  have h1 := isLocallyBounded_image (K.ce C) hp hW (n := 1) fun b =>
    card_le_one.2 fun x hx y hy => (K.ce C).injective
      ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  rw [pow_one, add_sub_cancel_left] at h1
  have hA := C.layout.card_exRec_le_of_card_blk (Le := Fin (K.ne + 2)) (Lg := Fin K.glen)
    (m := K.amax) fun j => by
      change #(univ.map (C.prog.pos j)) ≤ _
      rw [card_map, card_univ, Fintype.card_fin]
      exact K.ar_le _
  rw [Fintype.card_fin, Fintype.card_fin] at hA
  have h2 := DagExRec.Wiring.isLocallyBounded_bad (t := t) hp h1
    (fun j => (hA j _).trans (le_max_left _ (t + 1))) hsmall
  have e : (fun Ω => ∑ F' with (K.level C).bad t F' = Ω, Wt F') =
      levelWeight (C.layout.W.bad t) (AddMonoidHom.id E)
        (levelWeight (fun Φ : Finset _ => Φ.image (K.ce C)) (AddMonoidHom.id E) Wt) := by
    funext Ω
    simp only [levelWeight, AddMonoidHom.id_apply]
    rw [← BitTower.sum_filter_comp_eq]
    refine sum_congr (filter_congr fun F' _ => ?_) fun _ _ => rfl
    rw [← map_eq_image]
    rfl
  rw [e]
  exact h2

end Rate

/-! ### The threshold rate -/

/-- **The threshold rate** of the protocol of a kit for families of fault-path operators:
`min (1 / (8 A)) (c ^ (-1 / t))`, `A = Kit.recSize`, `c = 2 C(A, t + 1) 4 ^ (t + 1)`. -/
noncomputable def cohThreshold (K : Kit A' A W Sc Rb) (t : ℕ) : ℝ :=
  min (1 / (8 * K.recSize t)) (thresholdRate (truncConst (K.recSize t) t) t)

omit [Inhabited Lb] in
theorem recSize_pos (K : Kit A' A W Sc Rb) (t : ℕ) : 0 < K.recSize t :=
  (Nat.succ_pos t).trans_le (le_max_right _ _)

omit [Inhabited Lb] in
theorem truncConst_recSize_pos (K : Kit A' A W Sc Rb) (t : ℕ) : 0 < truncConst (K.recSize t) t :=
  truncConst_pos (le_max_right _ _)

omit [Inhabited Lb] in
/-- **The threshold is positive.** -/
theorem cohThreshold_pos (K : Kit A' A W Sc Rb) (t : ℕ) : 0 < K.cohThreshold t := by
  have h : (0 : ℝ) < K.recSize t := Nat.cast_pos.2 (K.recSize_pos t)
  exact lt_min (by positivity) (thresholdRate_pos (K.truncConst_recSize_pos t))

omit [Inhabited Lb] in
theorem one_add_pow_recSize_le_two (K : Kit A' A W Sc Rb) {t : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (h : p ≤ K.cohThreshold t) : (1 + 4 * p) ^ K.recSize t ≤ 2 := by
  have h1 : (1 : ℝ) ≤ K.recSize t := Nat.one_le_cast.2 (K.recSize_pos t)
  have h2 := h.trans (min_le_left _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  exact one_add_pow_le_two _ (by positivity) (by nlinarith) (by nlinarith)

/-! ### The levels of the simulation -/

section Tower

variable [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type} [DecidableEq Out]

/-- **The level `k` of the simulation of a circuit** (Gottesman, Section 14.1): the level `k + 1`
is the circuit compiled from the level `k`. -/
noncomputable def lev (K : Kit A A W Sc Rb) (s : KSpec A Out) : ℕ → KSpec A Out
  | 0 => s
  | k + 1 => K.ftSpec (lev K s k)

/-- The levels are those of the protocol of the kit. -/
theorem lev_eq_level [Fintype Out] (K : Kit A A W Sc Rb) {t : ℕ} (hK : K.IsFT t)
    (s : KSpec A Out) :
    ∀ k, K.lev s k = (K.protocol hK).toConcatProtocol.level s k
  | 0 => rfl
  | k + 1 => (congrArg K.ftSpec (lev_eq_level K hK s k)).trans
      ((K.protocol hK).toConcatProtocol.level_succ s k).symm

/-- **The bad locations of the circuit for a fault path of the level `k`** of its simulation:
Procedure 14.1 at every level. -/
noncomputable def badTow (K : Kit A A W Sc Rb) (t : ℕ) (s : KSpec A Out) :
    ∀ k, Finset (Fin ((K.lev s k).n + 2)) → Finset (Fin (s.n + 2))
  | 0, Φ => Φ
  | k + 1, Φ => badTow K t s k ((K.level (K.lev s k).circ).bad t Φ)

/-- **One decoder for the level `k` of the simulation, for all fault paths** (Lemma 15.7 and
eq. (15.94)): it preserves the inner product and the readout, and maps the fault runs of the level
`k` on `Φ` to fault runs of the circuit on the bad locations of `Φ`. -/
theorem exists_towDec {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t) (s : KSpec A Out) :
    ∀ k, ∃ (J : Type) (_ : Fintype J)
      (Dec : ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb)) × J → ℂ)),
      IsSpanDecoder (K.lev s k).circ.runSpan s.circ.runSpan (K.badTow t s k)
        (K.lev s k).circ.readR s.circ.readR J Dec
  | 0 => ⟨Unit, inferInstance, idDec _, IsSpanDecoder.refl _ _⟩
  | k + 1 => by
    obtain ⟨J, hJ, Dec, hDec⟩ := exists_towDec hK s k
    exact ⟨_, _, _, (isSpanDecoder_runDec (C := (K.lev s k).circ) hK).comp hDec⟩

omit [Inhabited Lb] in
/-- **The rates of the levels** (Gottesman, eqs. (15.91)-(15.96)): for a family of operators of
the level `k` that is locally bounded with the rate `p ≤ p_T`, the sums over the fault paths with
the same bad locations of the circuit are locally bounded with the rate
`p_th (p / p_th) ^ ((t + 1) ^ k)`. -/
theorem isLocallyBounded_badTow (K : Kit A A W Sc Rb) {t : ℕ} (ht : 1 ≤ t) (s : KSpec A Out)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) (Wt : Finset (Fin ((K.lev s k).n + 2)) → E) (p : ℝ), 0 ≤ p →
      p ≤ K.cohThreshold t → IsLocallyBounded Wt (fun _ => p) →
        IsLocallyBounded (fun Ω => ∑ Φ with K.badTow t s k Φ = Ω, Wt Φ)
          fun _ => towerRate (truncConst (K.recSize t) t) t p k
  | 0, Wt, p, _, _, hW => by
    have h : (fun Ω => ∑ Φ with K.badTow t s 0 Φ = Ω, Wt Φ) = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset (Fin (s.n + 2)) => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, towerRate_zero (K.truncConst_recSize_pos t)]
    exact hW
  | k + 1, Wt, p, hp, hle, hW => by
    have hc := K.truncConst_recSize_pos t
    have hs := K.one_add_pow_recSize_le_two hp hle
    have h1 := IsLocallyBounded.mono_const
      (isLocallyBounded_bad K (K.lev s k).circ t hp hs hW) (truncRate_nonneg _ _ hp)
      (truncRate_le (t := t) hp hs)
    have hp' : 0 ≤ truncConst (K.recSize t) t * p ^ (t + 1) := by positivity
    have hle' : truncConst (K.recSize t) t * p ^ (t + 1) ≤ K.cohThreshold t := by
      refine (mul_pow_le_self hc (r := t + 1) (by omega) hp ?_).trans hle
      rw [Nat.add_sub_cancel]
      exact hle.trans (min_le_right _ _)
    have h2 := isLocallyBounded_badTow K ht s k _ _ hp' hle' h1
    rw [BitTower.towerRate_eq_iterate' t hc ht,
      ← Function.iterate_succ_apply (fun q => _ * q ^ (t + 1)),
      ← BitTower.towerRate_eq_iterate' t hc ht] at h2
    have e : (fun Ω => ∑ Φ with K.badTow t s (k + 1) Φ = Ω, Wt Φ) = fun Ω =>
        ∑ Ψ with K.badTow t s k Ψ = Ω,
          ∑ F' with (K.level (K.lev s k).circ).bad t F' = Ψ, Wt F' :=
      funext fun Ω => BitTower.sum_filter_comp_eq _ (K.badTow t s k) Wt Ω
    rw [e]
    exact h2

end Tower

/-! ### Lemma 15.7 -/

section Family

variable {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Lemma 15.7 for one level of any fault-tolerant protocol** (Gottesman, Section 15.8.3). Let
the gadgets of a kit be fault tolerant for a code correcting `t` errors (Definition 10.5), let `W`
be a family of fault-path operators of the circuit compiled from `C`, locally bounded with the
rate `p`, and `(1 + 4 p) ^ A ≤ 2`. Then the decoded family is a family of fault-path operators of
`C`, locally bounded with the rate `C(A, t + 1) (4 p) ^ (t + 1) (1 + 4 p) ^ A`. The decoder
`runDec` depends on the circuit alone. -/
theorem isSpanFamily_oneLevel {K : Kit A' A W Sc Rb} {n : ℕ} {B M Out : Type} [Fintype B]
    [DecidableEq B] [DecidableEq Out] {C : ACircuit A' n B M Out} {t : ℕ} (hK : K.IsFT t)
    {Wt : Finset (Fin (K.nc C + 2)) → H₀ →L[ℂ] StateSp ((K.compile C).Rec × (B × W → Lb)) H}
    {p : ℝ} (hp : 0 ≤ p) (hsmall : (1 + 4 * p) ^ K.recSize t ≤ 2)
    (hW : IsSpanFamily (K.compile C).runSpan Wt p) :
    IsSpanFamily C.runSpan (spanFam (isSpanDecoder_runDec (C := C) hK) Wt)
      (truncRate (K.recSize t) t p) :=
  (isSpanDecoder_runDec hK).isSpanFamily hW.mem (isLocallyBounded_bad K C t hp hsmall hW.bound)

variable [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type} [DecidableEq Out]

omit [Inhabited Lb] in
/-- **Lemma 15.7 for every level of the concatenation** (Gottesman, Section 15.8.3,
eqs. (15.91)-(15.96)), for a decoder of the level `k` given by `Kit.exists_towDec`: the decoded
family of a family of fault-path operators of the level `k` with the rate `p ≤ p_T` is a family of
fault-path operators of the circuit with the rate `p_th (p / p_th) ^ ((t + 1) ^ k)`. -/
theorem isSpanFamily_tower {K : Kit A A W Sc Rb} {t : ℕ} (ht : 1 ≤ t) {s : KSpec A Out} {k : ℕ}
    {J : Type} [Fintype J] {Dec : ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb) → ℂ) →ₗ[ℂ]
      ((s.circ.Rec × (s.B → Lb)) × J → ℂ)}
    (hDec : IsSpanDecoder (K.lev s k).circ.runSpan s.circ.runSpan (K.badTow t s k)
      (K.lev s k).circ.readR s.circ.readR J Dec)
    {Wt : Finset (Fin ((K.lev s k).n + 2)) →
      H₀ →L[ℂ] StateSp ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb)) H}
    {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ K.cohThreshold t)
    (hW : IsSpanFamily (K.lev s k).circ.runSpan Wt p) :
    IsSpanFamily s.circ.runSpan (spanFam hDec Wt)
      (towerRate (truncConst (K.recSize t) t) t p k) :=
  hDec.isSpanFamily hW.mem (isLocallyBounded_badTow K ht s k Wt p hp hle hW.bound)

end Family

end Kit

end HilbertMB
