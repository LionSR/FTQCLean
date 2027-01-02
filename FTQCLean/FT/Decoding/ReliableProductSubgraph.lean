/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Fold.JointLayers
import FTQCLean.FT.Decoding.MergedChecks

/-!
# Matchable reliable-product decoding subgraphs and reduced syndrome rounds

Cain et al., arXiv:2505.13587v2, Appendix *Proof details*:
* Lemma *reliable initialization*,
* Lemma *completeness of the subgraph*,
* Lemma *matchable decoding subgraph*, and
* Lemma *Reduced number of syndrome rounds* (`lemma:fewer_se`).

Given a transversal Clifford circuit in sector form (`AFT.SectorCircuit`, covering both one Pauli
sector of transversal CNOT circuits and the full virtual sector `C.sector` of a joint-frame
transversal Clifford circuit with CNOT, fold-`H`, and fold-`S` layers in
`FT/AlgorithmicFT/Fold/JointLayers.lean`), a final block-support vector `a : β → F2` of a reliable
logical Pauli product propagates backward through the transversal layers via
`backProp S a : Fin (S.T + 2) → β → F2`:
* `backProp S a (Fin.last (S.T + 1)) b = if S.measBlk b then a b else 0`,
* `backProp S a n.castSucc = (S.lay n)ᵀ *ᵥ backProp S a n.succ`.

The **reliable-product decoding subgraph** restricts the detectors of `S` to the active checks
`S.subChecks a = { d : S.Det // S.backProp a d.1 d.2.1 ≠ 0 }` along the backward support.

## Main results

* `AFT.SectorCircuit.backProp_zero_of_reliable` (**Lemma *reliable initialization***): for every
  reliable output parity `c` and logical index `ℓ`, the backward-propagated support vanishes on
  every frame block at time `0`, so every check in the subgraph is an active deterministic detector
  (`AFT.SectorCircuit.active_of_backProp_ne_zero`).
* `AFT.SectorCircuit.check_mulVec_final_eq_sum_subChecks` and
  `AFT.SectorCircuit.dist_le_card_of_subChecks_eq_zero` (**Lemma *completeness of the subgraph***):
  any fault configuration that triggers no check in the reliable-product subgraph and flips the
  logical product touches at least `d` distinct qubit positions inside the subgraph (hence has
  weight at least `d`; in physical qubit positions for fold-Clifford circuits, `d ≤ 2 · #Q`).
* `AFT.SectorCircuit.card_subEnds_le_two` (**Lemma *matchable decoding subgraph***): when check
  column weight is at most `2` and every layer has column weight at most `2`, every error mechanism
  triggers **at most two** checks in the decoding subgraph. For a readout error `(s, cb, j)`, if
  `K ≤ 2` checks at time `s + 1` in the subgraph read `(s, cb, j)`, then the backward recurrence
  makes `(s, cb, j)` belong to the subgraph iff `K` is odd, so the total incidence is
  `(K % 2) + K ≤ 2` for all `K ∈ {0, 1, 2}`.
* `AFT.SectorCircuit.card_filter_mem_subEnds_le_seven`: when check row weight is at most `4` and
  every layer has row weight at most `2`, every check in the subgraph has degree at most `7`
  (`≤ 4` data errors and `≤ 3` measurement errors).
* `AFT.SectorCircuit.mergedDegree_subEnds_le_five_mul_add_seven` (**Lemma *Reduced number of
  syndrome rounds***, `lemma:fewer_se`): removing any set `R` of stabilizer measurements whose
  adjacent clusters have size at most `r` yields merged checks of degree at most `5 r + 7` and
  preserves edge degree at most `2`.
* `AFT.surfaceSector_reliableProductSubgraph` and `AFT.FoldCode.surface_reliableProductSubgraph`:
  unconditional instantiations for surface-code transversal CNOT circuits and for surface-code
  joint-frame transversal Clifford circuits (`surfaceFoldCode m`) built from arbitrary lists of
  transversal CNOT, fold-`H`, and fold-`S` layers.
-/

open Finset Matrix

namespace AFT

namespace SectorCircuit

variable {β ι κ Lg : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] (S : SectorCircuit β ι κ Lg)

/-! ### Backward propagation of a reliable logical product -/

/-- Auxiliary backward recursion from the final time `S.T + 1` down by `k` steps. -/
def backPropAux (a : β → F2) : ℕ → β → F2
  | 0 => fun b => if S.measBlk b then a b else 0
  | k + 1 => (S.lay (S.T - k))ᵀ *ᵥ backPropAux a k

/-- Backward-propagated block support of a final logical product `a : β → F2` at time
`t : Fin (S.T + 2)`. -/
def backProp (a : β → F2) (t : Fin (S.T + 2)) : β → F2 :=
  S.backPropAux a (S.T + 1 - t.val)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem backProp_last (a : β → F2) (b : β) :
    S.backProp a (Fin.last (S.T + 1)) b = if S.measBlk b then a b else 0 := by
  simp [backProp, backPropAux]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem backProp_castSucc (a : β → F2) (n : Fin (S.T + 1)) :
    S.backProp a n.castSucc = (S.lay n.val)ᵀ *ᵥ S.backProp a n.succ := by
  have h1 : S.T + 1 - n.castSucc.val = (S.T + 1 - n.succ.val) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]; omega
  have h2 : S.T - (S.T + 1 - n.succ.val) = n.val := by
    simp only [Fin.val_succ]; omega
  rw [backProp, h1, backPropAux, h2]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem sum_backProp_mul_prop (a : β → F2) (c : β) :
    ∀ (m : ℕ) (hm : m < S.T + 2),
      ∑ b, S.backProp a ⟨m, hm⟩ b * S.prop m b c = S.backProp a ⟨0, Nat.zero_lt_succ _⟩ c
  | 0, _ => by
    simp only [prop, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb; simp [hb]
    · intro hc; exact absurd (mem_univ c) hc
  | m + 1, hm => by
    have hm1 : m < S.T + 1 := by omega
    have hstep : S.backProp a ⟨m, by omega⟩ = (S.lay m)ᵀ *ᵥ S.backProp a ⟨m + 1, hm⟩ :=
      S.backProp_castSucc a ⟨m, hm1⟩
    calc ∑ b, S.backProp a ⟨m + 1, hm⟩ b * S.prop (m + 1) b c
        = ∑ b, S.backProp a ⟨m + 1, hm⟩ b * ∑ b', S.lay m b b' * S.prop m b' c := by
            simp only [prop, Matrix.mul_apply]
      _ = ∑ b', (∑ b, (S.lay m)ᵀ b' b * S.backProp a ⟨m + 1, hm⟩ b) * S.prop m b' c := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [Matrix.transpose_apply]; ring
      _ = ∑ b', S.backProp a ⟨m, by omega⟩ b' * S.prop m b' c := by
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [hstep]; rfl
      _ = S.backProp a ⟨0, Nat.zero_lt_succ _⟩ c := sum_backProp_mul_prop a c m (by omega)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem backProp_zero (a : β → F2) (c : β) :
    S.backProp a ⟨0, Nat.zero_lt_succ _⟩ c =
      ∑ b, (if S.measBlk b then a b else 0) * S.prop (S.T + 1) b c := by
  rw [← S.sum_backProp_mul_prop a c (S.T + 1) (Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hlast : (⟨S.T + 1, Nat.lt_succ_self _⟩ : Fin (S.T + 2)) = Fin.last (S.T + 1) := rfl
  rw [hlast, S.backProp_last]

omit [DecidableEq Lg] in
/-- **Lemma *reliable initialization*** (Cain et al., arXiv:2505.13587v2): for any reliable
output parity `c` of the sector record model and linearly independent logical representatives,
the backward-propagated block support of `c(·, ℓ)` vanishes on every frame block at time `0`. -/
theorem backProp_zero_of_reliable (hind : LinearIndependent F2 fun ℓ => S.logical ℓ)
    (c : S.recordModel.ReliableParity) (ℓ : Lg) (b : β) (hb : S.frameBlk b = true) :
    S.backProp (fun b' => c.val (b', ℓ)) ⟨0, Nat.zero_lt_succ _⟩ b = 0 := by
  set cf : {b : β // S.frameBlk b = true} := ⟨b, hb⟩
  have hzero : ∑ ℓ', (∑ b', (if S.measBlk b' then c.val (b', ℓ') else 0) *
      S.prop (S.T + 1) b' cf) • S.logical ℓ' = 0 := by
    funext q
    have h1 : c.val ⬝ᵥ (S.recordModel.frameLogical *ᵥ Pi.single (cf, q) 1) = 0 := by
      rw [dotProduct_mulVec, c.property, zero_dotProduct]
    refine Eq.trans ?_ h1
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, frameLogical_single]
    refine Finset.sum_congr rfl fun b' _ => ?_
    split_ifs <;> ring
  rw [S.backProp_zero]
  exact (Fintype.linearIndependent_iff.1 hind) _ hzero ℓ

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
/-- Whenever the backward-propagated support vanishes on frame blocks at time `0`, every
`(t, b)` in the support corresponds to an active deterministic detector. -/
theorem active_of_backProp_ne_zero {a : β → F2}
    (hinit : ∀ b, S.frameBlk b = true → S.backProp a ⟨0, Nat.zero_lt_succ _⟩ b = 0)
    (t : Fin (S.T + 2)) (b : β) (hw : S.backProp a t b ≠ 0) : S.active t b := by
  refine ⟨fun ht0 => ?_, fun htT => ?_⟩
  · cases hfb : S.frameBlk b
    · rfl
    · have ht : t = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext ht0
      subst ht
      exact absurd (hinit b hfb) hw
  · cases hmb : S.measBlk b
    · have ht : t = Fin.last (S.T + 1) := Fin.ext htT
      subst ht
      rw [S.backProp_last, hmb] at hw
      exact absurd rfl hw
    · rfl

/-! ### The reliable-product decoding subgraph -/

/-- The checks (vertices) of the decoding subgraph of the logical product `a`: detectors
`(t, b, j)` whose block `b` lies in the backward-propagated support at time `t`. -/
abbrev subChecks (a : β → F2) : Type _ :=
  { d : S.Det // S.backProp a d.1 d.2.1 ≠ 0 }

/-- The checks of the decoding subgraph triggered by a single error mechanism `μ`. -/
def subEnds (a : β → F2) (μ : S.Mech) : Finset (S.subChecks a) :=
  univ.filter fun d => S.recordModel.problem.H d.val μ ≠ 0

/-! ### Lemma *completeness of the subgraph* -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem sum_backProp_mul_xErr (a : β → F2) (f : S.Mech → F2) (q : ι) :
    ∀ (m : ℕ) (hm : m < S.T + 2),
      ∑ b, S.backProp a ⟨m, hm⟩ b * S.xErr f m b q =
        ∑ t : Fin (m + 1), ∑ b, S.backProp a ⟨t.val, by omega⟩ b * S.dataErr f t.val b q
  | 0, _ => by
    simp [xErr]
  | m + 1, hm => by
    have hm1 : m < S.T + 1 := by omega
    have hstep : S.backProp a ⟨m, by omega⟩ = (S.lay m)ᵀ *ᵥ S.backProp a ⟨m + 1, hm⟩ :=
      S.backProp_castSucc a ⟨m, hm1⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← sum_backProp_mul_xErr a f q m (by omega)]
    have hlay_x : ∑ b, S.backProp a ⟨m + 1, hm⟩ b * (S.lay m * S.xErr f m) b q =
        ∑ b', S.backProp a ⟨m, by omega⟩ b' * S.xErr f m b' q := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [hstep]
      change ∑ b, S.backProp a ⟨m + 1, hm⟩ b * (S.lay m b b' * S.xErr f m b' q) =
        (∑ b, (S.lay m)ᵀ b' b * S.backProp a ⟨m + 1, hm⟩ b) * S.xErr f m b' q
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.transpose_apply]; ring
    simp only [xErr, Matrix.add_apply, mul_add, Finset.sum_add_distrib, hlay_x]

/-- **Telescoping syndrome identity on the decoding subgraph**: weighting the sector detectors
by `backProp S a` cancels every readout error identically and recovers the code syndrome of
the summed final error `q ↦ ∑ b, (if S.measBlk b then a b else 0) * S.xErr f (S.T + 1) b q`. -/
theorem check_mulVec_final_eq_sum_subChecks {a : β → F2}
    (hinit : ∀ b, S.frameBlk b = true → S.backProp a ⟨0, Nat.zero_lt_succ _⟩ b = 0)
    (f : S.Mech → F2) (j : κ) :
    (S.check *ᵥ fun q => ∑ b, (if S.measBlk b then a b else 0) * S.xErr f (S.T + 1) b q) j =
      ∑ t : Fin (S.T + 2), ∑ b, S.backProp a t b * (S.recordModel.problem.H *ᵥ f) (t, b, j) := by
  have hterm : ∀ (t : Fin (S.T + 2)) (b : β),
      S.backProp a t b * (S.recordModel.problem.H *ᵥ f) (t, b, j) =
        S.backProp a t b * S.syn (S.dataErr f t) b j +
          S.backProp a t b * S.roErr f t b j +
          S.backProp a t b *
            (if t.val = 0 then 0 else S.lay (t.val - 1) * S.roErr f (t.val - 1)) b j := by
    intro t b
    by_cases hw : S.backProp a t b = 0
    · simp [hw]
    · have ha := S.active_of_backProp_ne_zero hinit t b hw
      rw [S.problem_H_mulVec_apply, ite_eq_left ha]
      simp only [Matrix.add_apply, mul_add]
  simp_rw [hterm, Finset.sum_add_distrib]
  -- readout terms cancel identically over `F₂`
  have hro1 : ∑ t : Fin (S.T + 2), ∑ b, S.backProp a t b * S.roErr f t b j =
      ∑ n : Fin (S.T + 1), ∑ b, S.backProp a n.castSucc b * S.roErr f n b j := by
    rw [Fin.sum_univ_castSucc]
    have hlast : S.roErr f (S.T + 1) = 0 := by funext b' j'; simp [roErr]
    simp [Fin.val_last, hlast]
  have hro2 : ∑ t : Fin (S.T + 2), ∑ b, S.backProp a t b *
        (if t.val = 0 then 0 else S.lay (t.val - 1) * S.roErr f (t.val - 1)) b j =
      ∑ n : Fin (S.T + 1), ∑ b, S.backProp a n.castSucc b * S.roErr f n b j := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hstep := S.backProp_castSucc a n
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [hstep]
    change ∑ b, S.backProp a n.succ b * (S.lay n b b' * S.roErr f n b' j) =
      (∑ b, (S.lay n)ᵀ b' b * S.backProp a n.succ b) * S.roErr f n b' j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.transpose_apply]; ring
  rw [hro1, hro2, add_assoc, ZModModule.add_self, add_zero]
  -- remaining data-error sum equals `S.check *ᵥ final`
  have hfinal : ∀ q, ∑ b, (if S.measBlk b then a b else 0) * S.xErr f (S.T + 1) b q =
      ∑ t : Fin (S.T + 2), ∑ b, S.backProp a t b * S.dataErr f t b q := by
    intro q
    have h := S.sum_backProp_mul_xErr a f q (S.T + 1) (Nat.lt_succ_self _)
    have hlhs : ∑ b, S.backProp a ⟨S.T + 1, Nat.lt_succ_self _⟩ b * S.xErr f (S.T + 1) b q =
        ∑ b, (if S.measBlk b then a b else 0) * S.xErr f (S.T + 1) b q :=
      Finset.sum_congr rfl fun b _ => by
        have hlast : (⟨S.T + 1, Nat.lt_succ_self _⟩ : Fin (S.T + 2)) = Fin.last (S.T + 1) := rfl
        rw [hlast, S.backProp_last]
    rw [← hlhs, h]
  simp_rw [hfinal, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [syn, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- **Lemma *completeness of the subgraph*** (Cain et al., arXiv:2505.13587v2): if a fault
configuration `f` triggers no check in the decoding subgraph of a reliable logical product `a`
and flips the logical product on index `ℓ`, then the data faults of `f` **inside the subgraph**
touch at least `d` distinct qubit positions. -/
theorem dist_le_card_of_subChecks_eq_zero {d : ℕ}
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    {a : β → F2}
    (hinit : ∀ b, S.frameBlk b = true → S.backProp a ⟨0, Nat.zero_lt_succ _⟩ b = 0)
    (ℓ : Lg) (f : S.Mech → F2)
    (hsub : ∀ d' : S.subChecks a, (S.recordModel.problem.H *ᵥ f) d'.val = 0)
    (hflip : ∑ b, a b * (S.recordModel.out *ᵥ S.faultFun f) (b, ℓ) ≠ 0)
    (Q : Finset ι)
    (hQ : ∀ (t : Fin (S.T + 2)) (b : β) (q : ι),
      S.backProp a t b ≠ 0 → f (.inl (t, b, q)) ≠ 0 → q ∈ Q) : d ≤ #Q := by
  set x : ι → F2 := fun q => ∑ b, (if S.measBlk b then a b else 0) * S.xErr f (S.T + 1) b q
  have hsyn : S.check *ᵥ x = 0 := by
    funext j
    rw [Pi.zero_apply, S.check_mulVec_final_eq_sum_subChecks hinit f j]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hw : S.backProp a t b = 0
    · simp [hw]
    · rw [hsub ⟨(t, b, j), hw⟩, mul_zero]
  have hlog : S.logical ℓ ⬝ᵥ x ≠ 0 := by
    have heq : S.logical ℓ ⬝ᵥ x = ∑ b, a b * (S.recordModel.out *ᵥ S.faultFun f) (b, ℓ) := by
      simp only [x, dotProduct, out_mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp only [faultFun, Sum.elim_inr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      · simp
    rwa [heq]
  have hsupp : ∀ q, x q ≠ 0 → q ∈ Q := by
    intro q hxq
    have hsum := S.sum_backProp_mul_xErr a f q (S.T + 1) (Nat.lt_succ_self _)
    have hxeq : x q = ∑ t : Fin (S.T + 2), ∑ b, S.backProp a t b * S.dataErr f t b q := by
      have hlhs : ∑ b, S.backProp a ⟨S.T + 1, Nat.lt_succ_self _⟩ b * S.xErr f (S.T + 1) b q =
          x q :=
        Finset.sum_congr rfl fun b _ => by
          have hlast : (⟨S.T + 1, Nat.lt_succ_self _⟩ : Fin (S.T + 2)) = Fin.last (S.T + 1) := rfl
          rw [hlast, S.backProp_last]
      rw [← hlhs, hsum]
    rw [hxeq] at hxq
    by_contra hqQ
    apply hxq
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hw : S.backProp a t b = 0
    · simp [hw]
    · have hf0 : f (.inl (t, b, q)) = 0 := by
        by_contra hne
        exact hqQ (hQ t b q hw hne)
      simp [dataErr, t.isLt, hf0]
  exact (hdist x hsyn ℓ hlog).trans
    (Finset.card_le_card fun q hq => hsupp q (Finset.mem_filter.1 hq).2)

/-- Fault-weight form of subgraph completeness: every subgraph-undetected fault configuration
flipping the reliable logical product has weight at least `d`. -/
theorem dist_le_hammingNorm_of_subChecks_eq_zero {d : ℕ}
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    {a : β → F2}
    (hinit : ∀ b, S.frameBlk b = true → S.backProp a ⟨0, Nat.zero_lt_succ _⟩ b = 0)
    (ℓ : Lg) (f : S.Mech → F2)
    (hsub : ∀ d' : S.subChecks a, (S.recordModel.problem.H *ᵥ f) d'.val = 0)
    (hflip : ∑ b, a b * (S.recordModel.out *ᵥ S.faultFun f) (b, ℓ) ≠ 0) :
    d ≤ hammingNorm f := by
  let suppF : Finset S.Mech := univ.filter fun μ => f μ ≠ 0
  let Q : Finset ι := suppF.biUnion fun μ =>
    match μ with
    | .inl (_, _, q) => {q}
    | .inr _ => ∅
  have hQcard : #Q ≤ hammingNorm f := by
    calc #Q ≤ ∑ μ ∈ suppF, #(match μ with | .inl (_, _, q) => ({q} : Finset ι) | .inr _ => ∅) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _μ ∈ suppF, 1 := Finset.sum_le_sum fun μ _ => by rcases μ with ⟨_, _, q⟩ | _ <;> simp
      _ = hammingNorm f := by simp [suppF, hammingNorm]
  refine (S.dist_le_card_of_subChecks_eq_zero hdist hinit ℓ f hsub hflip Q ?_).trans hQcard
  intro t b q _ hfq
  exact Finset.mem_biUnion.2 ⟨.inl (t, b, q), Finset.mem_filter.2 ⟨mem_univ _, hfq⟩, by simp⟩

/-! ### Lemma *matchable decoding subgraph* (edge degree ≤ 2) and check degree ≤ 7 -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
private theorem backProp_castSucc_eq_card_mod_two (a : β → F2) (s : Fin (S.T + 1)) (cb : β) :
    S.backProp a s.castSucc cb =
      ((univ.filter fun b : β => S.lay s.val b cb ≠ 0 ∧ S.backProp a s.succ b ≠ 0).card : F2) := by
  rw [S.backProp_castSucc, Matrix.mulVec, dotProduct]
  have hterm : ∀ b : β, (S.lay s.val)ᵀ cb b * S.backProp a s.succ b =
      if S.lay s.val b cb ≠ 0 ∧ S.backProp a s.succ b ≠ 0 then (1 : F2) else 0 := by
    intro b
    simp only [Matrix.transpose_apply]
    rcases F2.eq_zero_or_eq_one (S.lay s.val b cb) with h1 | h1 <;>
      rcases F2.eq_zero_or_eq_one (S.backProp a s.succ b) with h2 | h2 <;>
      simp [h1, h2]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Lemma *matchable decoding subgraph*** (Cain et al., arXiv:2505.13587v2): when checks have
column weight at most `2` and every transversal layer has column weight at most `2`, every error
mechanism triggers **at most two** checks in the reliable-product decoding subgraph. -/
theorem card_subEnds_le_two (hcol : S.check.ColWeightLe 2)
    (hlc : ∀ n, (S.layer n).ColWeightLe 2) (a : β → F2) (μ : S.Mech) :
    #(S.subEnds a μ) ≤ 2 := by
  rcases μ with ⟨u, cb, q⟩ | ⟨s, cb, j⟩
  · -- Data fault `(u, cb, q)`: injects into `{j | S.check j q ≠ 0}`, of size `≤ 2`.
    refine (Finset.card_le_card_of_injOn (fun d : S.subChecks a => d.val.2.2)
      (t := univ.filter fun j : κ => S.check j q ≠ 0) ?_ ?_).trans (hcol q)
    · intro d hd
      have hH : S.recordModel.problem.H d.val (.inl (u, cb, q)) ≠ 0 := (Finset.mem_filter.1 hd).2
      rcases S.H_ne_zero_cases d.val _ hH with ⟨q', hq', he⟩ | ⟨_, -, he⟩ | ⟨_, _, -, -, he⟩
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
        obtain ⟨_, _, rfl⟩ := he
        exact Finset.mem_filter.2 ⟨mem_univ _, hq'⟩
      · exact absurd he (by simp)
      · exact absurd he (by simp)
    · intro d₁ hd₁ d₂ hd₂ hj
      have h1 : S.recordModel.problem.H d₁.val (.inl (u, cb, q)) ≠ 0 := (Finset.mem_filter.1 hd₁).2
      have h2 : S.recordModel.problem.H d₂.val (.inl (u, cb, q)) ≠ 0 := (Finset.mem_filter.1 hd₂).2
      have heq : ∀ d : S.subChecks a, S.recordModel.problem.H d.val (.inl (u, cb, q)) ≠ 0 →
          d.val.1 = u ∧ d.val.2.1 = cb := by
        intro d hd
        rcases S.H_ne_zero_cases d.val _ hd with ⟨_, -, he⟩ | ⟨_, -, he⟩ | ⟨_, _, -, -, he⟩
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
          exact ⟨he.1.symm, he.2.1.symm⟩
        · exact absurd he (by simp)
        · exact absurd he (by simp)
      obtain ⟨ht1, hb1⟩ := heq d₁ h1
      obtain ⟨ht2, hb2⟩ := heq d₂ h2
      exact Subtype.ext (Prod.ext (ht1.trans ht2.symm) (Prod.ext (hb1.trans hb2.symm) hj))
  · -- Readout fault `(s, cb, j)`: splits into checks at time `s.castSucc` (size ≤ 1, present only
    -- if `backProp a s.castSucc cb ≠ 0`) and checks at time `s.succ` (size ≤ #B₁ ≤ 2), with
    -- `backProp a s.castSucc cb = (#B₁ : F2)` forcing total size ≤ 2 in all cases `#B₁ ∈ {0,1,2}`.
    set B₁ : Finset β := univ.filter fun b => S.lay s b cb ≠ 0 ∧ S.backProp a s.succ b ≠ 0
    have hB₁_le : #B₁ ≤ 2 := by
      refine (Finset.card_le_card (t := univ.filter fun b => S.lay s b cb ≠ 0) fun b hb => ?_).trans
        (S.card_lay_col_le (by omega) hlc s cb)
      exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hb).2.1⟩
    have hparity := S.backProp_castSucc_eq_card_mod_two a s cb
    set S1 : Finset (S.subChecks a) := (S.subEnds a (.inr (s, cb, j))).filter
      fun d => d.val.1 = s.castSucc
    set S2 : Finset (S.subChecks a) := (S.subEnds a (.inr (s, cb, j))).filter
      fun d => d.val.1 = s.succ
    have hsub : S.subEnds a (.inr (s, cb, j)) ⊆ S1 ∪ S2 := by
      intro d hd
      have hH : S.recordModel.problem.H d.val (.inr (s, cb, j)) ≠ 0 := (Finset.mem_filter.1 hd).2
      rcases S.H_ne_zero_cases d.val _ hH with ⟨_, -, he⟩ | ⟨s', hs', he⟩ | ⟨s', c', hs', -, he⟩
      · exact absurd he (by simp)
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, _, _⟩ := he
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hd, Fin.ext hs'.symm⟩)
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, _, _⟩ := he
        exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hd, Fin.ext (by simp only [Fin.val_succ]; omega)⟩)
    have hS1_le : #S1 ≤ if S.backProp a s.castSucc cb ≠ 0 then 1 else 0 := by
      split_ifs with hw
      · refine Finset.card_le_one.2 fun d₁ hd₁ d₂ hd₂ => ?_
        obtain ⟨he₁, ht₁⟩ := Finset.mem_filter.1 hd₁
        obtain ⟨he₂, ht₂⟩ := Finset.mem_filter.1 hd₂
        have huniq : ∀ d : S.subChecks a, d ∈ S.subEnds a (.inr (s, cb, j)) →
            d.val.1 = s.castSucc → d.val = (s.castSucc, cb, j) := by
          intro d hd ht
          have hH : S.recordModel.problem.H d.val (.inr (s, cb, j)) ≠ 0 :=
            (Finset.mem_filter.1 hd).2
          rcases S.H_ne_zero_cases d.val _ hH with ⟨_, -, he⟩ | ⟨s', -, he⟩ | ⟨s', _, hs', -, he⟩
          · exact absurd he (by simp)
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
            exact Prod.ext ht (Prod.ext he.2.1.symm he.2.2.symm)
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, _, _⟩ := he
            have : (d.val.1 : ℕ) = s.val := congrArg Fin.val ht
            omega
        exact Subtype.ext ((huniq d₁ he₁ ht₁).trans (huniq d₂ he₂ ht₂).symm)
      · push Not at hw
        have hempty : S1 = ∅ := by
          ext d
          simp only [S1, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hd ht
          have hH : S.recordModel.problem.H d.val (.inr (s, cb, j)) ≠ 0 :=
            (Finset.mem_filter.1 hd).2
          rcases S.H_ne_zero_cases d.val _ hH with ⟨_, -, he⟩ | ⟨_, -, he⟩ | ⟨s', _, hs', -, he⟩
          · exact absurd he (by simp)
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
            have hprop := d.property
            rw [ht, ← he.2.1] at hprop
            exact hprop hw
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, _, _⟩ := he
            have : (d.val.1 : ℕ) = s.val := congrArg Fin.val ht
            omega
        simp [hempty]
    have hS2_le : #S2 ≤ #B₁ := by
      refine Finset.card_le_card_of_injOn (fun d : S.subChecks a => d.val.2.1) ?_ ?_
      · intro d hd
        obtain ⟨he, ht⟩ := Finset.mem_filter.1 hd
        have hH : S.recordModel.problem.H d.val (.inr (s, cb, j)) ≠ 0 := (Finset.mem_filter.1 he).2
        rcases S.H_ne_zero_cases d.val _ hH with ⟨_, -, heq⟩ | ⟨s', hs', heq⟩ |
            ⟨s', c', _, hc', heq⟩
        · exact absurd heq (by simp)
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, _, _⟩ := heq
          have : (d.val.1 : ℕ) = s.val + 1 := congrArg Fin.val ht
          omega
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, _⟩ := heq
          have hw : S.backProp a s.succ d.val.2.1 ≠ 0 := ht ▸ d.property
          exact Finset.mem_filter.2 ⟨mem_univ _, hc', hw⟩
      · intro d₁ hd₁ d₂ hd₂ hb
        obtain ⟨he₁, ht₁⟩ := Finset.mem_filter.1 hd₁
        obtain ⟨he₂, ht₂⟩ := Finset.mem_filter.1 hd₂
        have hj : ∀ d : S.subChecks a, d ∈ S.subEnds a (.inr (s, cb, j)) → d.val.2.2 = j := by
          intro d hd
          have hH : S.recordModel.problem.H d.val (.inr (s, cb, j)) ≠ 0 :=
            (Finset.mem_filter.1 hd).2
          rcases S.H_ne_zero_cases d.val _ hH with ⟨_, -, heq⟩ | ⟨_, -, heq⟩ |
              ⟨_, _, -, -, heq⟩
          · exact absurd heq (by simp)
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at heq; exact heq.2.2.symm
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at heq; exact heq.2.2.symm
        exact Subtype.ext (Prod.ext (ht₁.trans ht₂.symm)
          (Prod.ext hb ((hj d₁ he₁).trans (hj d₂ he₂).symm)))
    have htotal : #(S.subEnds a (.inr (s, cb, j))) ≤
        (if S.backProp a s.castSucc cb ≠ 0 then 1 else 0) + #B₁ :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add hS1_le hS2_le))
    have hcases : #B₁ = 0 ∨ #B₁ = 1 ∨ #B₁ = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have h0' : S.backProp a s.castSucc cb = 0 := by rw [hparity, h0]; rfl
      rw [h0, h0'] at htotal
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at htotal
      omega
    · rw [h1] at htotal
      split_ifs at htotal <;> omega
    · have h0' : S.backProp a s.castSucc cb = 0 := by rw [hparity, h2]; rfl
      rw [h2, h0'] at htotal
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at htotal
      omega

/-- **Check degree at most seven** (Cain et al., arXiv:2505.13587v2, proof of `lemma:fewer_se`):
when checks have row weight at most `4` and every transversal layer has row weight at most `2`,
every check in the reliable-product decoding subgraph is triggered by at most `7` error mechanisms
(at most `4` data errors and at most `3` measurement errors). -/
theorem card_filter_mem_subEnds_le_seven (hrow : S.check.RowWeightLe 4)
    (hlr : ∀ n, (S.layer n).RowWeightLe 2) (a : β → F2) (d : S.subChecks a) :
    #{μ : S.Mech | d ∈ S.subEnds a μ} ≤ 7 := by
  have heq : #{μ : S.Mech | d ∈ S.subEnds a μ} =
      hammingNorm (S.recordModel.problem.H.row d.val) := by
    rw [hammingNorm]
    congr 1
    ext μ
    simp only [subEnds, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.row_apply]
    exact ⟨fun h => Finset.mem_filter.2 ⟨mem_univ _, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
  rw [heq]
  exact (S.hammingNorm_row_le (a := 2) (by omega) hrow hlr d.val).trans (by norm_num)

open scoped Classical in
/-- **Lemma *Reduced number of syndrome rounds*** (Cain et al., arXiv:2505.13587v2,
`lemma:fewer_se`), derived directly from the transversal circuit: for checks of row weight `≤ 4`,
column weight `≤ 2`, and transversal layers of row and column weight `≤ 2`, removing any set `R`
of stabilizer measurements whose adjacent clusters at merged check `C` have size `≤ r` gives
merged check degree `≤ 5 r + 7` and preserves edge degree `≤ 2`. -/
theorem mergedDegree_subEnds_le_five_mul_add_seven (hrow : S.check.RowWeightLe 4)
    (hcol : S.check.ColWeightLe 2) (hlr : ∀ n, (S.layer n).RowWeightLe 2)
    (hlc : ∀ n, (S.layer n).ColWeightLe 2) (a : β → F2) (R : Finset S.Mech) {r : ℕ}
    (C : (DecodingMerge.mergeGraph (S.subEnds a) R).ConnectedComponent)
    (hr : #{i ∈ R | C ∈ DecodingMerge.mergedEnds (S.subEnds a) R i} ≤ r) :
    DecodingMerge.mergedDegree (S.subEnds a) R C ≤ 5 * r + 7 ∧
      ∀ μ, #(DecodingMerge.mergedEnds (S.subEnds a) R μ) ≤ 2 :=
  ⟨DecodingMerge.mergedDegree_le_five_mul_add_seven (S.subEnds a) R
      (S.card_subEnds_le_two hcol hlc a)
      (fun d => by convert S.card_filter_mem_subEnds_le_seven hrow hlr a d) C hr,
    DecodingMerge.card_mergedEnds_le (S.subEnds a) R (S.card_subEnds_le_two hcol hlc a)⟩

end SectorCircuit

/-! ### Surface-code transversal circuit instantiations -/

/-- The single `Z` logical of the surface code is linearly independent. -/
theorem surfaceCodeZLog_linearIndependent (m : ℕ) :
    LinearIndependent F2 fun (_ : Unit) => surfaceCodeZLog m := by
  rw [Fintype.linearIndependent_iff]
  intro g hg u
  rw [Fintype.sum_unique] at hg
  cases u
  rcases smul_eq_zero.1 hg with h0 | h0
  · exact h0
  · exact absurd h0 (surfaceCodeZLog_ne_zero m)

open scoped Classical in
/-- **Cain et al. (arXiv:2505.13587v2) for surface-code transversal sector circuits**:
for `surfaceSector m B T layer plusBlk zMeasBlk` with any layers of row and column weight `≤ 2`
(transversal CNOT layers among them) and any reliable output parity `c`, the reliable-product
decoding subgraph satisfies:
1. reliable initialization (`backProp` vanishes on frame blocks at time `0`),
2. subgraph completeness (every subgraph-undetected fault flipping `c` has weight `≥ m + 1`),
3. matchability (edge degree `≤ 2`),
4. check degree `≤ 7`, and
5. reduced syndrome rounds (`lemma:fewer_se`: merged degree `≤ 5 r + 7`, merged edge degree
   `≤ 2`). -/
theorem surfaceSector_reliableProductSubgraph {m B T : ℕ}
    (layer : Fin T → Matrix (Fin B) (Fin B) F2) (plusBlk zMeasBlk : Fin B → Bool)
    (hlr : ∀ n, (layer n).RowWeightLe 2) (hlc : ∀ n, (layer n).ColWeightLe 2)
    (c : (surfaceSector m B T layer plusBlk zMeasBlk).recordModel.ReliableParity) :
    let S := surfaceSector m B T layer plusBlk zMeasBlk
    let a : Fin B → F2 := fun b => c.val (b, ())
    (∀ b, S.frameBlk b = true → S.backProp a ⟨0, Nat.zero_lt_succ _⟩ b = 0) ∧
    (∀ f : S.Mech → F2,
      (∀ d : S.subChecks a, (S.recordModel.problem.H *ᵥ f) d.val = 0) →
      (∑ b, a b * (S.recordModel.out *ᵥ S.faultFun f) (b, ()) ≠ 0) →
      m + 1 ≤ hammingNorm f) ∧
    (∀ μ, #(S.subEnds a μ) ≤ 2) ∧
    (∀ d : S.subChecks a, #{μ | d ∈ S.subEnds a μ} ≤ 7) ∧
    (∀ (R : Finset S.Mech) (r : ℕ)
      (C : (DecodingMerge.mergeGraph (S.subEnds a) R).ConnectedComponent),
      #{i ∈ R | C ∈ DecodingMerge.mergedEnds (S.subEnds a) R i} ≤ r →
      DecodingMerge.mergedDegree (S.subEnds a) R C ≤ 5 * r + 7 ∧
        ∀ μ, #(DecodingMerge.mergedEnds (S.subEnds a) R μ) ≤ 2) := by
  intro S a
  have hinit : ∀ b, S.frameBlk b = true → S.backProp a ⟨0, Nat.zero_lt_succ _⟩ b = 0 :=
    S.backProp_zero_of_reliable (surfaceCodeZLog_linearIndependent m) c ()
  refine ⟨hinit, ?_,
    S.card_subEnds_le_two (colWeightLe_surfaceCodeHZ m) hlc a,
    S.card_filter_mem_subEnds_le_seven (rowWeightLe_surfaceCodeHZ m) hlr a,
    fun R r C hr => S.mergedDegree_subEnds_le_five_mul_add_seven
      (rowWeightLe_surfaceCodeHZ m) (colWeightLe_surfaceCodeHZ m) hlr hlc a R C hr⟩
  intro f hsub hflip
  exact S.dist_le_hammingNorm_of_subChecks_eq_zero
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m hx hl)
    hinit () f hsub hflip

namespace FoldCode

open scoped Classical in
/-- **Cain et al. (arXiv:2505.13587v2) for full surface-code transversal Clifford circuits**:
for `C = (surfaceFoldCode m).circuit ls pb xb` built from **any** list `ls` of transversal CNOT,
fold-`H`, and fold-`S` layers, and any reliable output parity `c` of its virtual sector circuit
`S = C.sector` (whose detectors, fault flips, outputs, and frame logicals coincide with the
physical circuit `C.ops`), the reliable-product decoding subgraph satisfies:
1. reliable initialization (`backProp` vanishes on frame virtual blocks at time `0`),
2. subgraph completeness (every subgraph-undetected fault flipping `c` has weight `≥ m + 1`),
3. matchability (edge degree `≤ 2` for every fault mechanism),
4. check degree `≤ 7` (at most `4` data errors and `3` measurement errors per check), and
5. reduced syndrome rounds (`lemma:fewer_se`: removing any set `R` of stabilizer measurements in
   clusters of size `≤ r` gives merged check degree `≤ 5 r + 7` and merged edge degree `≤ 2`),
with no degree or layer hypothesis left. -/
theorem surface_reliableProductSubgraph {m B : ℕ} (ls : List (JLayer B))
    (pb xb : Fin B → Bool)
    (c : ((surfaceFoldCode m).circuit ls pb xb).sector.recordModel.ReliableParity) :
    let S := ((surfaceFoldCode m).circuit ls pb xb).sector
    let a : Fin B × Bool → F2 := fun b => c.val (b, ())
    (∀ b, S.frameBlk b = true → S.backProp a ⟨0, Nat.zero_lt_succ _⟩ b = 0) ∧
    (∀ f : S.Mech → F2,
      (∀ d : S.subChecks a, (S.recordModel.problem.H *ᵥ f) d.val = 0) →
      (∑ b, a b * (S.recordModel.out *ᵥ S.faultFun f) (b, ()) ≠ 0) →
      m + 1 ≤ hammingNorm f) ∧
    (∀ μ, #(S.subEnds a μ) ≤ 2) ∧
    (∀ d : S.subChecks a, #{μ | d ∈ S.subEnds a μ} ≤ 7) ∧
    (∀ (R : Finset S.Mech) (r : ℕ)
      (C : (DecodingMerge.mergeGraph (S.subEnds a) R).ConnectedComponent),
      #{i ∈ R | C ∈ DecodingMerge.mergedEnds (S.subEnds a) R i} ≤ r →
      DecodingMerge.mergedDegree (S.subEnds a) R C ≤ 5 * r + 7 ∧
        ∀ μ, #(DecodingMerge.mergedEnds (S.subEnds a) R μ) ≤ 2) := by
  intro S a
  have hrow : S.check.RowWeightLe 4 := rowWeightLe_surfaceCodeHZ m
  have hcol : S.check.ColWeightLe 2 := colWeightLe_surfaceCodeHZ m
  have hlr : ∀ n, (S.layer n).RowWeightLe 2 :=
    circuit_rowWeightLe (Q := surfaceFoldCode m) (pb := pb) (xb := xb)
  have hlc : ∀ n, (S.layer n).ColWeightLe 2 :=
    circuit_colWeightLe (Q := surfaceFoldCode m) (pb := pb) (xb := xb)
  have hinit : ∀ b, S.frameBlk b = true → S.backProp a ⟨0, Nat.zero_lt_succ _⟩ b = 0 :=
    S.backProp_zero_of_reliable (surfaceCodeZLog_linearIndependent m) c ()
  refine ⟨hinit, ?_,
    S.card_subEnds_le_two hcol hlc a,
    S.card_filter_mem_subEnds_le_seven hrow hlr a,
    fun R r C hr => S.mergedDegree_subEnds_le_five_mul_add_seven hrow hcol hlr hlc a R C hr⟩
  intro f hsub hflip
  exact S.dist_le_hammingNorm_of_subChecks_eq_zero
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m hx hl)
    hinit () f hsub hflip

end FoldCode

end AFT
