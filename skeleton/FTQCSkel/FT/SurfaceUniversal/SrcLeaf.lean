/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.SrcSource
import FTQCLean.FT.SurfaceFactoryDelivery

/-!
# The leaf of a factory: a raw state grown to a full patch

Section 17.3.5 starts a factory from raw states: a small patch prepared in the state, grown to
the full distance by merges with fresh qubits (Section 17.3.4). This file makes the growth a
`PatchSource` with explicit slots and records.

* `StageSlot k`, `StageRec k`: the fault slots and the records of stage `k` of linear growth
  (two merges, each with `X` and `Z` faults over `k + 2` rounds, reports and perfect readouts).
* `leafStage`: the stages with minimum-weight decoders, read off a fault set and a record of
  all `K` stages; `leafVec`: the grown state of the raw state `(rect 1 1).magic α β`.
* `leafSource`: the normalized grown state as a source of `patchState (K + 1) v` when the raw
  amplitudes `α`, `β` encode `v` on the full patch, with weight `injWeight 0 p` (independent of
  `K`, `SurfaceGrowth.linear_witnessed`).

**Restriction (phenomenological noise, perfect last round):** the raw patch is prepared exactly
and every fault is a data or report fault of the growth rounds; each merge ends with a perfect
readout. The normalization of `leafVec` is taken for each fault set (`leafNorm`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.4 (growing a patch) and 17.3.5 (raw magic states).
-/

open Finset Matrix
open LatticeSurgery.Seam.Persistent (shift)

namespace CodeGrowth.Code

variable {P : Type} [Fintype P] [DecidableEq P] {QX QZ : Type} [Fintype QX] [DecidableEq QX]
  [Fintype QZ] (C : Code P QX QZ)

/-- The encoded `|0̄⟩` vanishes at the support of `X̄`. -/
theorem ket0_xL : C.ket0 C.xL = 0 := by
  rw [C.apply_eq_of_mem C.ket0_mem C.zph_zL_ket0]
  have h : C.zL ⬝ᵥ C.xL = 1 := by rw [dotProduct_comm]; exact C.cross
  exact ite_eq_right fun h' => one_ne_zero (h.symm.trans h'.2)

/-- **The encoded magic state vanishes only for vanishing amplitudes**: its values at `0` and
at `X̄` are `α` and `β` times the nonzero value of `|0̄⟩` at `0`. -/
theorem magic_ne_zero {α β : ℂ} (h : (α, β) ≠ (0, 0)) : C.magic α β ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0
  have h2 := congrFun h0 C.xL
  simp only [magic, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift_mulVec_apply, zero_add,
    C.ket0_xL, F2.vec_add_self, Pi.zero_apply, mul_zero, add_zero] at h1 h2
  rw [(mul_eq_zero.mp h1).resolve_right C.ket0_zero_ne,
    (mul_eq_zero.mp h2).resolve_right C.ket0_zero_ne] at h
  exact h rfl

end CodeGrowth.Code

namespace SurfaceComputation

open SurfaceGrowth CodeGrowth SurfaceDelivery LatticeSurgery

/-- The fault slots of stage `k` of linear growth: `X` and `Z` faults of the first merge (to
the `(k + 2) × (k + 1)` patch) and of the second merge (to the `(k + 2) × (k + 2)` patch). -/
abbrev StageSlot (k : ℕ) : Type :=
  FrameDem.Fault (RQ (k + 2) (k + 1)) (RZ (k + 2) (k + 1)) (k + 1) ⊕
    FrameDem.Fault (RQ (k + 2) (k + 1)) (RX (k + 2) (k + 1)) (k + 1) ⊕
    FrameDem.Fault (RQ (k + 2) (k + 2)) (RZ (k + 2) (k + 2)) (k + 1) ⊕
    FrameDem.Fault (RQ (k + 2) (k + 2)) (RX (k + 2) (k + 2)) (k + 1)

/-- The records of one merge of growth onto the `a × b` patch over `T + 1` rounds: the reports
of the `Z` and `X` checks in every round and the perfect readouts. -/
abbrev MergeRec (a b T : ℕ) : Type :=
  (Fin (T + 1) → RZ a b → F2) × (Fin (T + 1) → RX a b → F2) × (RZ a b → F2) × (RX a b → F2)

/-- The records of a merge are finitely many. -/
instance (a b T : ℕ) : Fintype (MergeRec a b T) := by
  unfold MergeRec
  infer_instance

/-- The records of stage `k` of linear growth: those of its two merges. -/
abbrev StageRec (k : ℕ) : Type :=
  MergeRec (k + 2) (k + 1) (k + 1) × MergeRec (k + 2) (k + 2) (k + 1)

open Classical in
/-- Equality of the records of a stage is decidable. -/
noncomputable instance (k : ℕ) : DecidableEq (StageRec k) := Classical.decEq _

open Classical in
/-- Equality of the fault slots of a stage is decidable. -/
noncomputable instance (k : ℕ) : DecidableEq (StageSlot k) := Classical.decEq _

/-- The fault slots of the growth over `K` stages. -/
abbrev LeafSlot (K : ℕ) : Type := Σ k : Fin K, StageSlot k.val

/-- The records of the growth over `K` stages. -/
abbrev LeafRec (K : ℕ) : Type := (k : Fin K) → StageRec k.val

/-- The records of the growth are finitely many. -/
instance (K : ℕ) : Fintype (LeafRec K) := Pi.instFintype

open Classical in
/-- Equality of the records of the growth is decidable. -/
noncomputable instance (K : ℕ) : DecidableEq (LeafRec K) := Classical.decEq _

/-- The faulty slots of stage `k` among a set of faulty slots of the growth. -/
noncomputable def stageFaults {K : ℕ} (k : Fin K) (F : Finset (LeafSlot K)) :
    Finset (StageSlot k.val) :=
  univ.filter fun s => (⟨k, s⟩ : LeafSlot K) ∈ F

/-- **Stage `k` of the growth over `K` stages**, with minimum-weight decoders: its fault
locations and records are read off the fault set and the record of the whole growth (no fault
and zero records for `k ≥ K`, a stage that is never run). -/
noncomputable def leafStage (K k : ℕ) :
    Stage (Finset (LeafSlot K) × LeafRec K) (k + 1) (k + 2) (k + 1) (by omega) :=
  if h : k < K then
    Stage.minWeight (by omega)
      (fun θ => univ.filter fun s => Sum.inl s ∈ stageFaults ⟨k, h⟩ θ.1)
      (fun θ => univ.filter fun s => Sum.inr (Sum.inl s) ∈ stageFaults ⟨k, h⟩ θ.1)
      (fun θ => univ.filter fun s => Sum.inr (Sum.inr (Sum.inl s)) ∈ stageFaults ⟨k, h⟩ θ.1)
      (fun θ => univ.filter fun s => Sum.inr (Sum.inr (Sum.inr s)) ∈ stageFaults ⟨k, h⟩ θ.1)
      (fun θ => (θ.2 ⟨k, h⟩).1.1) (fun θ => (θ.2 ⟨k, h⟩).1.2.1)
      (fun θ => (θ.2 ⟨k, h⟩).1.2.2.1) (fun θ => (θ.2 ⟨k, h⟩).1.2.2.2)
      (fun θ => (θ.2 ⟨k, h⟩).2.1) (fun θ => (θ.2 ⟨k, h⟩).2.2.1)
      (fun θ => (θ.2 ⟨k, h⟩).2.2.2.1) (fun θ => (θ.2 ⟨k, h⟩).2.2.2.2)
  else
    Stage.minWeight (by omega) (fun _ => ∅) (fun _ => ∅) (fun _ => ∅) (fun _ => ∅)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0)

/-- The linear growth over `K` stages read off a fault set and a record. -/
noncomputable def leafGrowth (K : ℕ) : NoisyGrowth (Finset (LeafSlot K) × LeafRec K) :=
  NoisyGrowth.linear (leafStage K)

/-- **The grown raw state**: the raw state `(rect 1 1).magic α β` grown by `K` noisy stages to
the `(K + 1) × (K + 1)` patch, for the faulty slots `F` and the record `r`. -/
noncomputable def leafVec (K : ℕ) (α β : ℂ) (F : Finset (LeafSlot K)) (r : LeafRec K) :
    (SurfaceQubit (K + 1) → F2) → ℂ :=
  (leafGrowth K).op K (F, r) *ᵥ (rect 1 1).magic α β

/-- The total squared norm of the grown states for the faulty slots `F`. -/
noncomputable def leafNorm (K : ℕ) (α β : ℂ) (F : Finset (LeafSlot K)) : ℝ :=
  ∑ r, vecNormSq (leafVec K α β F r)

-- SKEL unit=g17.src_leaf size=L route=each merge complete over its records (sum_vecNormSq_prep)
/-- **The growth is a complete instrument up to a positive mass**: the total squared norm of
the grown states does not vanish, for any fault set, as soon as the raw state does not. -/
theorem leafNorm_pos (K : ℕ) {α β : ℂ} (hαβ : (α, β) ≠ (0, 0)) (F : Finset (LeafSlot K)) :
    0 < leafNorm K α β F := by
  sorry

-- SKEL unit=g17.src_leaf size=M route=last merge: perfect readouts, consistent frames
/-- **The grown states are code states**: every merge ends with perfect readouts of both check
types and the corrections of consistent decoders. -/
theorem leafVec_mem (K : ℕ) (α β : ℂ) (F : Finset (LeafSlot K)) (r : LeafRec K) :
    leafVec K α β F r ∈ (surfaceCode (K + 1)).toStabCode.codeSpace := by
  sorry

-- SKEL unit=g17.src_leaf size=M route=SurfaceGrowth.linear_witnessed with Renc = ∅, N₀ = 0
/-- **A bad growth is witnessed** with weight `injWeight 0 p`, independent of `K`. -/
theorem leaf_witnessed (K : ℕ) (α β : ℂ) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) :
    Witnessed (fun θ : Finset (LeafSlot K) × LeafRec K => θ.1) (fun _ => p) Finset.univ
      ((leafGrowth K).Bad K (fun _ => (rect 1 1).magic α β) α β) (injWeight 0 p) := by
  sorry

/-- **Every encoded state of the full patch is a magic vector of the rectangular patch**:
amplitudes `α`, `β` with `(rect m m).magic α β = patchState m v`. -/
theorem exists_rect_magic_eq (m : ℕ) (v : F2 → ℂ) :
    ∃ α β : ℂ, (rect m m).magic α β = patchState m v := by
  set C := rect m m
  have hli : LinearIndependent ℂ ![C.ket0, shift C.xL *ᵥ C.ket0] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_contra hne
    exact C.magic_ne_zero (fun h => hne (Prod.mk.inj h)) hst
  have hle : Submodule.span ℂ (Set.range ![C.ket0, shift C.xL *ᵥ C.ket0]) ≤
      (surfaceCode m).toStabCode.codeSpace := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact rect_space_le C.ket0_mem
    · exact rect_space_le (C.shift_xL_mem C.ket0_mem)
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [StabCode.finrank_codeSpace, numLogical_surfaceCode, finrank_span_eq_card hli]
    simp)
  have hmem := patchState_mem m v
  rw [← heq, Matrix.range_cons_cons_empty] at hmem
  obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.mp hmem
  exact ⟨α, β, h⟩

/-- The amplitudes encoding a unit vector are not both zero. -/
theorem rect_magic_ne_zero {m : ℕ} {v : F2 → ℂ} (hv : vecNormSq v = 1) {α β : ℂ}
    (h : (rect m m).magic α β = patchState m v) : (α, β) ≠ (0, 0) := by
  intro hαβ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hαβ
  have h0 : patchState m v = 0 := by
    rw [← h]
    simp [Code.magic]
  have hv0 : v = 0 := by
    funext a
    have := congrArg (fun ψ => star ((surfaceLogicalBlock m).ket a) ⬝ᵥ ψ) h0
    simpa [patchState, dotProduct_sum, dotProduct_smul,
      (surfaceLogicalBlock m).star_ket_dotProduct] using this
  rw [hv0, vecNormSq_zero] at hv
  exact zero_ne_one hv

/-- **The leaf source**: the grown raw state, normalized, as a source of `patchState (K + 1) v`
when the raw amplitudes `α`, `β` encode `v` on the full patch. It fails when the grown state is
not a multiple of the target. -/
noncomputable def leafSource (K : ℕ) (v : F2 → ℂ) (hv : vecNormSq v = 1) (α β : ℂ)
    (hαβ : (rect (K + 1) (K + 1)).magic α β = patchState (K + 1) v) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) :
    PatchSource (K + 1) v p (injWeight 0 p) where
  Slot := LeafSlot K
  Rec := LeafRec K
  out F r := (((Real.sqrt (leafNorm K α β F) : ℝ) : ℂ)⁻¹) • leafVec K α β F r
  complete F := by
    have hpos := leafNorm_pos K (rect_magic_ne_zero hv hαβ) F
    simp_rw [vecNormSq_smul, Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt hpos.le, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (a := leafNorm K α β F) hpos.ne'
  mem F r := Submodule.smul_mem _ _ (leafVec_mem K α β F r)
  fails := (leafGrowth K).Bad K (fun _ => (rect 1 1).magic α β) α β
  witnessed := leaf_witnessed K α β hp hr
  law F r h := by
    obtain ⟨c, hc⟩ := not_not.mp h
    refine ⟨((Real.sqrt (leafNorm K α β F) : ℝ) : ℂ)⁻¹ * c, ?_⟩
    change _ • ((leafGrowth K).op K (F, r) *ᵥ (rect 1 1).magic α β) = _
    rw [hc]
    exact (smul_smul _ _ ((rect (K + 1) (K + 1)).magic α β)).trans (congrArg _ hαβ)

end SurfaceComputation
