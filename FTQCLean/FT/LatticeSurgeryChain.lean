/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgerySmoothMergeSplit
import FTQCLean.FT.LatticeSurgerySmoothSplit

/-!
# GHZ states of a chain of planar patches on the physical qubits

Horsman, Fowler, Devitt and Van Meter, *Surface code quantum computing by lattice surgery*
(arXiv:1111.4022, §5.2, Experiment 1): splitting a `|+̄⟩` patch gives a logical Bell state, and
"subsequent splittings will produce higher-dimensional GHZ states". At the level of logical
blocks this is `LatticeSurgery.smoothChain_ket_zero`. This file proves it on the physical qubits
of the patches and of the seam ancillas, by composing the smooth merge and split of
`FTQCLean.FT.LatticeSurgerySmoothMergeSplit` (an instance of `stripMerge_split_Z`) along a chain.

The chain of `r + 1` patches lives on `ChainQubit ι r = ((ι ⊕ ι) ⊕ ⋯) ⊕ ι`. Step `r` merges the
last patch of the chain with a fresh patch prepared in `|+̄⟩` along a smooth seam of `n` ancillas
in `|+⟩`, measures the `n + 1` new `Z` checks (outcomes `t`) and reads the ancillas in the `X`
basis (outcome `s`). Its data parts are `Z` on the right column of the last patch (`chainLast`)
and on the left column of the fresh one.

* `LatticeSurgery.chainMergeSplit`: **one step on the physical qubits.** The step takes
  `chainState τ r ⊗ |+̄⟩ ⊗ |+⟩^{⊗n}` to `c (Z(f(s)) chainState τ (r + 1)) ⊗ H|s⟩`, with an explicit
  scalar `c`, the `Z` frame `f(s)` of the prefix sums of `s`, and `τ r = ∑_j t_j`. Here
  `chainState τ (r + 1)` is the projection of `chainState τ r ⊗ |+̄⟩` onto the outcome `τ r` of
  `Z̄_r Z̄_{r+1}`.
* `LatticeSurgery.chainState_eq`: **the chain state is a GHZ state**:
  `chainState τ r = 2^{-(r+1)/2} (|0̄, M 0, …, M (r-1)⟩ + |1̄, 1 + M 0, …, 1 + M (r-1)⟩)` with
  `M j = τ 0 + ⋯ + τ j` (`chainCum`), for any patch whose two logical `Z` strings act on the
  encoded basis states as `Z̄`.
* `LatticeSurgery.surfaceChainState_eq`, `LatticeSurgery.surfaceChainMergeSplit`: the instance on
  `surfaceCode m` patches with seams of `m` ancillas: after the frame `Z(f(s))` of each step is
  undone, the state of the `r + 1` patches is `2^{-r/2}` times the GHZ state
  `(chainBlock (fun _ => (surfaceLogicalBlock m).dual) M r).ket 0` of
  `LatticeSurgery.surfaceSmoothChain_ket_zero`.

**Scope restriction (one patch added per step):** the chain grows by merging its last patch with
a fresh `|+̄⟩` patch and splitting again, the `Z̄_r Z̄_{r+1}` measurement of the smooth split read
forwards; the source splits one large patch, which is the same sequence of seam measurements read
backwards (`docs/paper-gaps/horsman_merge_logical_level.tex`). Faults are not modelled.
-/

open Finset Matrix

namespace LatticeSurgery

open CSSCode AncillaMeas

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A vector on the last patch of a chain of `r + 1` patches, as a vector on the chain (zero on
the other patches). -/
def chainLast (v : ι → F2) : (r : ℕ) → ChainQubit ι r → F2
  | 0 => v
  | _ + 1 => Sum.elim 0 v

omit [Fintype ι] [DecidableEq ι] in
/-- `chainLast` is additive. -/
theorem sum_chainLast {n : ℕ} (f : Fin n → ι → F2) :
    ∀ r, ∑ j, chainLast (f j) r = chainLast (∑ j, f j) r
  | 0 => rfl
  | r + 1 => by
    funext q
    change (∑ j, Sum.elim (0 : ChainQubit ι r → F2) (f j)) q =
      Sum.elim (0 : ChainQubit ι r → F2) (∑ j, f j) q
    rcases q with q | q <;> simp [Finset.sum_apply]

/-- `Z(u ⊕ v)` acts factorwise on a product state. -/
theorem toMatrix_ofZ_sumElim_mulVec_tensorSum {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] (u : κ₁ → F2) (v : κ₂ → F2) (ψ : (κ₁ → F2) → ℂ)
    (φ : (κ₂ → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ (Sum.elim u v)) *ᵥ tensorSum ψ φ =
      tensorSum (Pauli.toMatrix (Pauli.ofZ u) *ᵥ ψ) (Pauli.toMatrix (Pauli.ofZ v) *ᵥ φ) := by
  rw [← blockPauli_ofZ_ofZ, toMatrix_blockPauli_mulVec_tensorSum]

private theorem neg_one_pow_val_add' (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 by decide, show (1 : F2).val = 1 from rfl]

/-- The measurement of `P` on an eigenvector with eigenvalue `(-1)^e`: the outcome `e` keeps
it, the other outcome has amplitude zero. -/
theorem measProj_mulVec_of_eigenvector {κ : Type*} [Fintype κ] [DecidableEq κ] (P : Pauli κ)
    (e b : F2) {v : (κ → F2) → ℂ} (h : Pauli.toMatrix P *ᵥ v = (-1 : ℂ) ^ e.val • v) :
    Pauli.measProj P b *ᵥ v = if e = b then v else 0 := by
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  have h0 : (0 : F2).val = 0 := rfl
  have h1 : (1 : F2).val = 1 := rfl
  have h10 : (1 : F2) ≠ 0 := by decide
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one e with rfl | rfl
  · rw [Pauli.signed_zero, h, h0, pow_zero, one_smul, ite_eq_left rfl]; module
  · rw [Pauli.signed_zero, h, h1, pow_one, neg_one_smul, add_neg_cancel, smul_zero]
    simp [h10]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, h, h0, pow_zero, one_smul,
      add_neg_cancel, smul_zero]
    simp [h10.symm]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, h, h1, pow_one, neg_one_smul,
      neg_neg, ite_eq_left rfl]; module

variable (B : LogicalBlock ι) (zR zL : ι → F2)

/-- The offset of the last patch of the chain in `chainKet B M r a`: `0` for one patch, `M (r - 1)`
otherwise. -/
def chainPrev (M : ℕ → F2) : ℕ → F2
  | 0 => 0
  | r + 1 => M r

/-- `Z̄_R` of the last patch on the product states of the chain. -/
theorem ofZ_chainLast_mulVec_chainKet
    (hR : ∀ a, Pauli.toMatrix (Pauli.ofZ zR) *ᵥ B.ket a = (-1 : ℂ) ^ a.val • B.ket a)
    (M : ℕ → F2) : ∀ (r : ℕ) (a : F2),
    Pauli.toMatrix (Pauli.ofZ (chainLast zR r)) *ᵥ chainKet (fun _ => B) M r a =
      (-1 : ℂ) ^ (a + chainPrev M r).val • chainKet (fun _ => B) M r a
  | 0, a => by rw [chainPrev, add_zero]; exact hR a
  | r + 1, a => by
    change Pauli.toMatrix (Pauli.ofZ (Sum.elim 0 zR)) *ᵥ
        tensorSum (chainKet (fun _ => B) M r a) (B.ket (a + M r)) =
      (-1 : ℂ) ^ (a + M r).val • tensorSum (chainKet (fun _ => B) M r a) (B.ket (a + M r))
    rw [toMatrix_ofZ_sumElim_mulVec_tensorSum, GenPauli.ofZ_zero, map_one, Matrix.one_mulVec,
      hR, tensorSum_smul_right]

/-- One step on the two branches: projecting `d (K 0 + K 1) ⊗ c (|0̄⟩ + |1̄⟩)` onto the outcome
`q` of an operator with eigenvalue `(-1)^{a + p + b}` on `K a ⊗ |b̄⟩` keeps `K a ⊗ |a + p + q⟩`. -/
theorem measProj_tensorSum_plus {κ : Type} [Fintype κ] [DecidableEq κ] (P : Pauli (κ ⊕ ι))
    (K : F2 → (κ → F2) → ℂ) (p q : F2)
    (h : ∀ a b, Pauli.toMatrix P *ᵥ tensorSum (K a) (B.ket b) =
      (-1 : ℂ) ^ (a + p + b).val • tensorSum (K a) (B.ket b)) (c d : ℂ) :
    Pauli.measProj P q *ᵥ tensorSum (d • (K 0 + K 1)) (c • (B.ket 0 + B.ket 1)) =
      (d * c) • (tensorSum (K 0) (B.ket (0 + (p + q))) +
        tensorSum (K 1) (B.ket (1 + (p + q)))) := by
  simp only [tensorSum_smul_left, tensorSum_smul_right, tensorSum_add_left,
    tensorSum_add_right, Matrix.mulVec_smul, Matrix.mulVec_add,
    measProj_mulVec_of_eigenvector _ _ _ (h _ _)]
  rcases F2.eq_zero_or_eq_one p with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one q with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 by decide] <;> module

/-- **The state of the chain after `r` steps** (Horsman et al., arXiv:1111.4022, §5.2), with the
frames of the splits undone: one patch in `|+̄⟩`, and step `r` projects the chain with a fresh
`|+̄⟩` patch onto the outcome `τ r` of `Z̄_r Z̄_{r+1}` (right column of the last patch, left
column of the fresh one). -/
noncomputable def chainState (τ : ℕ → F2) : (r : ℕ) → (ChainQubit ι r → F2) → ℂ
  | 0 => B.ketX 0
  | r + 1 => Pauli.measProj (Pauli.ofZ (Sum.elim (chainLast zR r) zL)) (τ r) *ᵥ
      tensorSum (chainState τ r) (B.ketX 0)

/-- The cumulative outcomes `M j = τ 0 + ⋯ + τ j`. -/
def chainCum (τ : ℕ → F2) (j : ℕ) : F2 := ∑ i ∈ Finset.range (j + 1), τ i

/-- The recursion of the cumulative outcomes. -/
theorem chainCum_eq (τ : ℕ → F2) (r : ℕ) : chainCum τ r = chainPrev (chainCum τ) r + τ r := by
  cases r with
  | zero => simp [chainCum, chainPrev]
  | succ r => simp [chainCum, chainPrev, Finset.sum_range_succ _ (r + 1)]

/-- **The chain state is a GHZ state** (Horsman et al., arXiv:1111.4022, §5.2, Experiment 1:
"subsequent splittings will produce higher-dimensional GHZ states"): if both logical `Z`
strings `Z(z_R)`, `Z(z_L)` act on `|ā⟩` as `(-1)^a`, then
`chainState τ r = 2^{-(r+1)/2} (|0̄, M 0, …⟩ + |1̄, 1 + M 0, …⟩)`, `M = chainCum τ`. -/
theorem chainState_eq
    (hR : ∀ a, Pauli.toMatrix (Pauli.ofZ zR) *ᵥ B.ket a = (-1 : ℂ) ^ a.val • B.ket a)
    (hL : ∀ a, Pauli.toMatrix (Pauli.ofZ zL) *ᵥ B.ket a = (-1 : ℂ) ^ a.val • B.ket a)
    (τ : ℕ → F2) : ∀ r, chainState B zR zL τ r =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (r + 1) •
        (chainKet (fun _ => B) (chainCum τ) r 0 + chainKet (fun _ => B) (chainCum τ) r 1)
  | 0 => by
    change B.ketX 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 1 • (B.ket 0 + B.ket 1)
    rw [pow_one, LogicalBlock.ketX, show (0 : F2).val = 0 from rfl, pow_zero, one_smul]
  | r + 1 => by
    have heig : ∀ a b : F2, Pauli.toMatrix (Pauli.ofZ (Sum.elim (chainLast zR r) zL)) *ᵥ
        tensorSum (chainKet (fun _ => B) (chainCum τ) r a) (B.ket b) =
        (-1 : ℂ) ^ (a + chainPrev (chainCum τ) r + b).val •
          tensorSum (chainKet (fun _ => B) (chainCum τ) r a) (B.ket b) := by
      intro a b
      rw [toMatrix_ofZ_sumElim_mulVec_tensorSum, ofZ_chainLast_mulVec_chainKet B zR hR, hL,
        tensorSum_smul_left, tensorSum_smul_right, smul_smul, ← neg_one_pow_val_add']
    have hK : ∀ a, chainKet (fun _ => B) (chainCum τ) (r + 1) a =
        tensorSum (chainKet (fun _ => B) (chainCum τ) r a)
          (B.ket (a + (chainPrev (chainCum τ) r + τ r))) := fun a => by
      rw [← chainCum_eq]; rfl
    have hX : B.ketX 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (B.ket 0 + B.ket 1) := by
      rw [LogicalBlock.ketX, show (0 : F2).val = 0 from rfl, pow_zero, one_smul]
    change Pauli.measProj (Pauli.ofZ (Sum.elim (chainLast zR r) zL)) (τ r) *ᵥ
        tensorSum (chainState B zR zL τ r) (B.ketX 0) = _
    rw [chainState_eq hR hL τ r, hX, measProj_tensorSum_plus B _ _ _ _ heig, ← hK, ← hK,
      pow_succ _ (r + 1)]
    rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The data parts of the seam checks sum to `Z̄_R` of the chain's last patch and `Z̄_L`. -/
theorem sum_sumElim_chainLast {n : ℕ} (dR dL : Fin (n + 1) → ι → F2) (r : ℕ) :
    ∑ j, (Sum.elim (chainLast (dR j) r) (dL j) : ChainQubit ι r ⊕ ι → F2) =
      Sum.elim (chainLast (∑ j, dR j) r) (∑ j, dL j) := by
  funext q
  rcases q with q | q
  · simp only [Finset.sum_apply, Sum.elim_inl]
    rw [← sum_chainLast, Finset.sum_apply]
  · simp [Finset.sum_apply]

/-- **One merge and split of the chain on the physical qubits** (Horsman et al.,
arXiv:1111.4022, §3 and §5.2; Litinski, arXiv:1808.02892, §2). The seam checks are
`Z(d_R j)` on the last patch, `Z(d_L j)` on the fresh patch and the strip check `stripAnc n j`
on the `n` seam ancillas, with `∑ d_R = z_R`, `∑ d_L = z_L`. Measuring them with outcomes `t` on
`chainState τ r ⊗ |+̄⟩ ⊗ |+⟩^{⊗n}` and reading the ancillas in the `X` basis with outcome `s`
gives `2^{-n} (-1)^{∑ P_s(j) t_j} (Z(f(s)) chainState τ (r + 1)) ⊗ H|s⟩` when `τ r = ∑ t`. -/
theorem chainMergeSplit {n : ℕ} (dR dL : Fin (n + 1) → ι → F2) (hdR : ∑ j, dR j = zR)
    (hdL : ∑ j, dL j = zL) (τ : ℕ → F2) (r : ℕ) (t : Fin (n + 1) → F2) (s : Fin n → F2)
    (hτ : τ r = ∑ j, t j) :
    (Clifford.transversalH ((ChainQubit ι r ⊕ ι) ⊕ Fin n) * seamProj Sum.inr s *
        (Clifford.transversalH ((ChainQubit ι r ⊕ ι) ⊕ Fin n))ᴴ) *ᵥ
        (AncillaMeas.synProj (fun j => Pauli.ofZ (Sum.elim
          (Sum.elim (chainLast (dR j) r) (dL j)) (stripAnc n j))) t *ᵥ
          joint (tensorSum (chainState B zR zL τ r) (B.ketX 0))
            (Clifford.transversalH (Fin n) *ᵥ ancKet 0)) =
      ((1 / 2 : ℂ) ^ (n + 1) * 2 * (-1 : ℂ) ^ (∑ j, seamPrefix n s j * t j).val) •
        joint (Pauli.toMatrix (Pauli.ofZ (∑ j, seamPrefix n s j •
            (Sum.elim (chainLast (dR j) r) (dL j) : ChainQubit ι r ⊕ ι → F2))) *ᵥ
          chainState B zR zL τ (r + 1))
          (Clifford.transversalH (Fin n) *ᵥ ancKet s) := by
  have h := stripMerge_split_Z n (fun j => Sum.elim (chainLast (dR j) r) (dL j)) t s
    (tensorSum (chainState B zR zL τ r) (B.ketX 0))
  rw [sum_sumElim_chainLast, hdR, hdL, ← hτ] at h
  exact h

end Generic

section Surface

private local instance instFintypeSurfaceQubitChain (m : ℕ) : Fintype (SurfaceQubit m) :=
  inferInstanceAs (Fintype ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)))

private local instance instDecidableEqSurfaceQubitChain (m : ℕ) :
    DecidableEq (SurfaceQubit m) :=
  inferInstanceAs (DecidableEq ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)))

/-- For a CSS block, every logical `Z` representative `Z(z)` (`z ⊥ C_X`, `x̄ ⬝ z = 1`) acts on
`|ā⟩` as `(-1)^a`. -/
theorem ofCSS_ofZ_mulVec_ket {κ : Type*} [Fintype κ] [DecidableEq κ] (C : CSSCode κ)
    (xLog zLog : κ → F2) (hx : xLog ∈ C.C_Z.dual) (hz : zLog ∈ C.C_X.dual)
    (hdot : xLog ⬝ᵥ zLog = 1) {z : κ → F2} (hz' : z ∈ C.C_X.dual) (hd : xLog ⬝ᵥ z = 1)
    (a : F2) :
    Pauli.toMatrix (Pauli.ofZ z) *ᵥ (LogicalBlock.ofCSS C xLog zLog hx hz hdot).ket a =
      (-1 : ℂ) ^ a.val • (LogicalBlock.ofCSS C xLog zLog hx hz hdot).ket a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [LogicalBlock.ket_zero]
    change Pauli.toMatrix (Pauli.ofZ z) *ᵥ
        (((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ • C.cosetState 0) = _
    rw [Matrix.mulVec_smul, C.toMatrix_ofZ_mulVec_cosetState hz' 0, dotProduct_zero,
      show (0 : F2).val = 0 from rfl, pow_zero, one_smul, one_smul]
    rfl
  · rw [LogicalBlock.ofCSS_ket_one, Matrix.mulVec_smul,
      C.toMatrix_ofZ_mulVec_cosetState hz' xLog, dotProduct_comm, hd, smul_comm]

/-- `Z̄_R` (right column) on the encoded basis states of `surfaceCode m`. -/
theorem surface_ofZ_right_mulVec_ket (m : ℕ) (a : F2) :
    Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) *ᵥ (surfaceLogicalBlock m).ket a =
      (-1 : ℂ) ^ a.val • (surfaceLogicalBlock m).ket a :=
  ofCSS_ofZ_mulVec_ket _ _ _ _ _ _ (surfaceZLogRight_mem_dual_C_X m)
    (surfaceXLog_dotProduct_surfaceZLogRight m) a

/-- `Z̄_L` (left column) on the encoded basis states of `surfaceCode m`. -/
theorem surface_ofZ_left_mulVec_ket (m : ℕ) (a : F2) :
    Pauli.toMatrix (Pauli.ofZ (surfaceZLogLeft m)) *ᵥ (surfaceLogicalBlock m).ket a =
      (-1 : ℂ) ^ a.val • (surfaceLogicalBlock m).ket a :=
  ofCSS_ofZ_mulVec_ket _ _ _ _ _ _ (surfaceZLogLeft_mem_dual_C_X m)
    (surfaceXLog_dotProduct_surfaceZLogLeft m) a

/-- The seam data parts along a column sum to the whole column. -/
theorem sum_colVec_single (m : ℕ) (c : Fin (m + 1)) :
    ∑ j : Fin (m + 1), colVec m c (Pi.single j 1) = colVec m c (fun _ => 1) := by
  funext q
  rcases q with ⟨r, c'⟩ | q
  · by_cases h : c' = c <;> simp [colVec, Finset.sum_apply, h, Pi.single_apply]
  · simp [colVec, Finset.sum_apply]

/-- **GHZ states of `r + 1` planar patches on the physical qubits** (Horsman et al.,
arXiv:1111.4022, §5.2, Experiment 1): for `surfaceCode m` patches the chain state is `2^{-r/2}`
times the encoded GHZ state of `surfaceSmoothChain_ket_zero`. -/
theorem surfaceChainState_eq (m : ℕ) (τ : ℕ → F2) (r : ℕ) :
    chainState (surfaceLogicalBlock m) (surfaceZLogRight m) (surfaceZLogLeft m) τ r =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ r •
        (chainBlock (fun _ => (surfaceLogicalBlock m).dual) (chainCum τ) r).ket 0 := by
  rw [chainState_eq _ _ _ (surface_ofZ_right_mulVec_ket m) (surface_ofZ_left_mulVec_ket m),
    surfaceSmoothChain_ket_zero, smul_smul, pow_succ]

/-- **Successive smooth splits on the physical qubits of planar patches** (Horsman et al.,
arXiv:1111.4022, §5.2, Experiment 1). Step `r` of the chain of `surfaceCode m` patches, with
seams of `m` ancillas: the physical output is the explicit scalar times the frame `Z(f(s))`
applied to `2^{-(r+1)/2}` times the encoded GHZ state of `r + 2` patches, `GHZ_{r+2}` with
the cumulative outcomes, tensored with the ancillas in `H|s⟩`. -/
theorem surfaceChainMergeSplit (m : ℕ) (τ : ℕ → F2) (r : ℕ) (t : Fin (m + 1) → F2)
    (s : Fin m → F2) (hτ : τ r = ∑ j, t j) :
    (Clifford.transversalH ((ChainQubit (SurfaceQubit m) r ⊕ SurfaceQubit m) ⊕ Fin m) *
        seamProj Sum.inr s *
        (Clifford.transversalH ((ChainQubit (SurfaceQubit m) r ⊕ SurfaceQubit m) ⊕ Fin m))ᴴ) *ᵥ
        (AncillaMeas.synProj (fun j => Pauli.ofZ (Sum.elim
          (Sum.elim (chainLast (colVec m (Fin.last m) (Pi.single j 1)) r)
            (colVec m 0 (Pi.single j 1))) (stripAnc m j))) t *ᵥ
          joint (tensorSum
              (chainState (surfaceLogicalBlock m) (surfaceZLogRight m) (surfaceZLogLeft m) τ r)
              (surfaceLogicalBlock m).ketPlus)
            (Clifford.transversalH (Fin m) *ᵥ ancKet 0)) =
      ((1 / 2 : ℂ) ^ (m + 1) * 2 * (-1 : ℂ) ^ (∑ j, seamPrefix m s j * t j).val) •
        joint (Pauli.toMatrix (Pauli.ofZ (∑ j, seamPrefix m s j •
            (Sum.elim (chainLast (colVec m (Fin.last m) (Pi.single j 1)) r)
              (colVec m 0 (Pi.single j 1)) :
              ChainQubit (SurfaceQubit m) r ⊕ SurfaceQubit m → F2))) *ᵥ
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (r + 1) •
            (chainBlock (fun _ => (surfaceLogicalBlock m).dual) (chainCum τ) (r + 1)).ket 0))
          (Clifford.transversalH (Fin m) *ᵥ ancKet s) := by
  rw [← surfaceChainState_eq]
  refine chainMergeSplit _ _ _ _ _ ?_ ?_ τ r t s hτ
  · rw [sum_colVec_single, colVec_last_const, one_smul]
  · rw [sum_colVec_single, colVec_zero_const, one_smul]

end Surface

end LatticeSurgery
