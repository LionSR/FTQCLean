/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.CoolingSchedule
import FTQCLean.FT.ExRec.HilbertMemoryECBase

/-!
# The layers of a circuit with a pool of cooled registers (Section 15.4.3)

The circuit of `FTQCLean.FT.Assumptions.CoolingSchedule` in time steps. In the first `P` time steps
there are only the registers, which wait and are cooled: "We prepare ancillas at the beginning of
the computation" (Gottesman, Section 15.4.3). Then the wires arrive, and in every later time step
there is a layer of gates on the wires and the registers. After every layer the noise `K` acts on
every qubit that is present (`NonUnitalQubit.noisyRun`).

## Main definitions

* `NonUnitalQubit.PoolQ`, `NonUnitalQubit.poolLayers`: the qubits of the registers, and the layers
  of the first `P` time steps.
* `NonUnitalQubit.coolLayers`: the layers of the later time steps.
* `NonUnitalQubit.withPool`: the state of the wires together with that of the registers.
* `NonUnitalQubit.poolOut`: the outcome distribution of a readout of the wires.

## Main statements

* `NonUnitalQubit.isLayer_poolLayers`, `NonUnitalQubit.isLayer_coolLayers`: the gates of a layer
  have disjoint supports.
* `NonUnitalQubit.map_noisyRun_cooling`: **the circuit in time steps is the product of the channels
  of its locations**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 10.1.1, 15.4.3.
-/

open Matrix Finset FreshAncilla IndependentNoise NonUnital WaitingAncillas HilbertMB
open HilbertMB.SteaneCh (liftI OffImg liftI_one)
open HilbertMB.MemEC (liftI_liftI)
open BravyiKoenig (IsLayer layerMat)
open scoped Kronecker

namespace NonUnitalQubit

/-! ### Channels of some of the qubits -/

section Place

variable {ι C D : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] (κ : C ↪ ι)

/-- The placed channel depends on the channel only. -/
theorem map_placeFam_congr {F G : KrausFamily (C → ZMod 2) (C → ZMod 2)} (h : F.map = G.map) :
    (placeFam κ F).map = (placeFam κ G).map := by
  rw [map_placeFam, map_placeFam, h]

omit [DecidableEq C] in
theorem map_placeFam_one : (placeFam κ (KrausFamily.single 1)).map = LinearMap.id := by
  have h : placeFam κ (KrausFamily.single 1) = KrausFamily.single (1 : Op ι) :=
    congrArg KrausFamily.single (liftI_one κ)
  rw [h, map_single_one]

omit [DecidableEq D] in
theorem placeFam_placeFam (κ' : D ↪ C) (F : KrausFamily (D → ZMod 2) (D → ZMod 2)) :
    placeFam κ (placeFam κ' F) = placeFam (κ'.trans κ) F :=
  congrArg (KrausFamily.mk F.Index) (funext fun i => liftI_liftI κ.injective (F.op i))

/-- The product of placed channels. -/
theorem prod_map_placeFam : ∀ Fs : List (KrausFamily (C → ZMod 2) (C → ZMod 2)),
    (Fs.map fun F => ((placeFam κ F).map : Module.End ℂ (Op ι))).prod =
      (placeFam κ (seqFam Fs)).map
  | [] => (map_placeFam_one κ).symm
  | F :: Fs => by
    rw [List.map_cons, List.prod_cons, prod_map_placeFam Fs]
    exact (map_placeFam_comp κ F (seqFam Fs)).symm

/-- A placed gate with its noise is the placed channel of the gate on its own qubits. -/
theorem map_gateNoise_placeGate (K : KrausFamily (ZMod 2) (ZMod 2))
    (U : Matrix.unitaryGroup (C → ZMod 2) ℂ) :
    (gateNoise K (placeGate κ U)).map = (placeFam κ (noisyRun K [U.val])).map := by
  have h := map_placeFam_noisyRun κ K [U]
  rw [List.reverse_singleton, List.map_singleton, List.map_singleton, List.prod_singleton] at h
  exact h.symm

end Place

section Pool

variable {W : Type} [Fintype W] [DecidableEq W] {N L : ℕ}

/-- The qubits of the registers. -/
abbrev PoolQ (W : Type) (N L : ℕ) : Type := W × Fin (N + 1) × CIdx L

/-- The registers among all qubits. -/
def poolInr (W : Type) (N L : ℕ) : PoolQ W N L ↪ CoolQ W N L := ⟨Sum.inr, Sum.inr_injective⟩

/-! ### The state of the wires and of the registers -/

/-- The configurations of the wires and of the registers. -/
def poolEquiv (W : Type) (N L : ℕ) :
    (CoolQ W N L → ZMod 2) ≃ (W → ZMod 2) × (PoolQ W N L → ZMod 2) :=
  Equiv.sumArrowEquivProdArrow W (PoolQ W N L) (ZMod 2)

/-- **The state `ρ` of the wires together with the state `σ` of the registers.** -/
def withPool (ρ : Op W) (σ : Op (PoolQ W N L)) : Op (CoolQ W N L) :=
  (ρ ⊗ₖ σ).submatrix (poolEquiv W N L) (poolEquiv W N L)

/-- **The outcome distribution** of a readout of the wires in the computational basis, for a
function `rd` of the results. -/
def poolOut {Out : Type} [DecidableEq Out] (rd : (W → ZMod 2) → Out) (ρ : Op (CoolQ W N L))
    (o : Out) : ℝ :=
  ∑ x with rd (fun w => x (Sum.inl w)) = o, (ρ x x).re

/-- A channel of the registers acts on the state of the registers. -/
theorem map_placeFam_withPool
    (F : KrausFamily (PoolQ W N L → ZMod 2) (PoolQ W N L → ZMod 2)) (ρ : Op W)
    (σ : Op (PoolQ W N L)) :
    (placeFam (poolInr W N L) F).map (withPool ρ σ) = withPool ρ (F.map σ) := by
  have hop : ∀ i, (placeFam (poolInr W N L) F).op i =
      ((1 : Op W) ⊗ₖ F.op i).submatrix (poolEquiv W N L) (poolEquiv W N L) := by
    intro i
    ext x y
    rw [submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
    change (if OffImg Sum.inr x y then F.op i (x ∘ Sum.inr) (y ∘ Sum.inr) else 0) =
      (if (fun w => x (Sum.inl w)) = fun w => y (Sum.inl w) then 1 else 0) *
        F.op i (x ∘ Sum.inr) (y ∘ Sum.inr)
    have h : OffImg Sum.inr x y ↔ (fun w => x (Sum.inl w)) = fun w => y (Sum.inl w) :=
      ⟨fun h => funext fun w => h (Sum.inl w) fun _ => Sum.inr_ne_inl, fun h => by
        rintro (w | q) hb
        · exact congrFun h w
        · exact absurd rfl (hb q)⟩
    rw [if_congr h rfl rfl, ite_mul, one_mul, zero_mul]
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  have h1 : ∀ i : F.Index, (placeFam (poolInr W N L) F).op i * withPool ρ σ *
      ((placeFam (poolInr W N L) F).op i)ᴴ =
        (ρ ⊗ₖ (F.op i * σ * (F.op i)ᴴ)).submatrix (poolEquiv W N L) (poolEquiv W N L) := by
    intro i
    rw [hop i, withPool, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  refine (sum_congr rfl fun (i : F.Index) _ => h1 i).trans ?_
  ext x y
  refine (Matrix.sum_apply x y univ _).trans ?_
  exact ((congrArg (ρ (poolEquiv W N L x).1 (poolEquiv W N L y).1 * ·)
    (Matrix.sum_apply _ _ univ _)).trans (mul_sum _ _ _)).symm

/-! ### The layers -/

variable {m : ℕ} (P T : ℕ) (S : Fin m → Finset W) (τ : Fin m → ℕ)
  (lg : Fin m → BravyiKoenig.Gate (CoolQ W N L))
  (u : ℕ → Matrix.unitaryGroup (Bits L) ℂ)

/-- The qubits of the register `p` of the wire `v` among the registers. -/
def poolEmb (v : W) (p : Fin (N + 1)) : CIdx L ↪ PoolQ W N L :=
  ⟨fun c => (v, p, c), fun c c' h => by simpa using h⟩

/-- **The gate of the register `p` of the wire `v` in the time step `t`**, on the registers. -/
noncomputable def poolGate (e : W × Fin (N + 1) × ℕ) : BravyiKoenig.Gate (PoolQ W N L) :=
  placeGate (poolEmb e.1 e.2.1) (u ((e.2.2 + (N - e.2.1)) % (N + 1)))

/-- The operations of the first `P` time steps. -/
noncomputable def poolOps : List (W × Fin (N + 1) × ℕ) :=
  ((coolOps P T S τ : List (CoolE W N m)).filter fun e =>
    !decide (P ≤ elTime τ e)).filterMap Sum.getRight?

/-- **The layers of the first `P` time steps**, on the registers. -/
noncomputable def poolLayers : List (List (BravyiKoenig.Gate (PoolQ W N L))) :=
  (List.range P).map (layerAt (poolGate u) (fun e => e.2.2) (poolOps P T S τ))

/-- **The layers of the later time steps.** -/
noncomputable def coolLayers : List (List (BravyiKoenig.Gate (CoolQ W N L))) :=
  (List.range (T - P)).map (layerAt (elGate lg u) (fun e => elTime τ e - P)
    ((coolOps P T S τ).filter fun e => decide (P ≤ elTime τ e)))

variable {P T S τ lg u}

omit [Fintype W] [DecidableEq W] in
/-- The operations of the first `P` time steps are steps of the registers. -/
theorem map_inr_poolOps (h0 : ∀ j, P ≤ τ j) :
    ((coolOps P T S τ : List (CoolE W N m)).filter fun e => !decide (P ≤ elTime τ e)) =
      (poolOps P T S τ).map Sum.inr := by
  have key : ∀ l : List (CoolE W N m), (∀ e ∈ l, ∃ y, e = Sum.inr y) →
      l = (l.filterMap Sum.getRight?).map Sum.inr := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons e l ih =>
      intro h
      obtain ⟨y, rfl⟩ := h e List.mem_cons_self
      rw [List.filterMap_cons_some (f := Sum.getRight?) (b := y) rfl, List.map_cons,
        ← ih fun e he => h e (List.mem_cons_of_mem _ he)]
  refine key _ fun e he => ?_
  have h := (List.mem_filter.1 he).2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases e with j | y
  · exact absurd (h0 j) h
  · exact ⟨y, rfl⟩

theorem supp_regGate (e : W × Fin (N + 1) × ℕ) :
    (regGate u e.1 e.2.1 e.2.2 : BravyiKoenig.Gate (CoolQ W N L)).supp =
      (poolGate (L := L) u e).supp.map (poolInr W N L) := by
  change univ.map _ = (univ.map _).map _
  rw [Finset.map_map]
  rfl

theorem map_gateNoise_regGate (K : KrausFamily (ZMod 2) (ZMod 2)) (e : W × Fin (N + 1) × ℕ) :
    (gateNoise K (regGate u e.1 e.2.1 e.2.2 : BravyiKoenig.Gate (CoolQ W N L))).map =
      (placeFam (poolInr W N L) (gateNoise K (poolGate (L := L) u e))).map := by
  have h1 := map_gateNoise_placeGate (regEmb (L := L) e.1 e.2.1) K
    (u ((e.2.2 + (N - e.2.1)) % (N + 1)))
  refine h1.trans (Eq.trans ?_ (map_placeFam_congr (poolInr W N L)
    (map_gateNoise_placeGate (poolEmb e.1 e.2.1) K _)).symm)
  rw [placeFam_placeFam]
  rfl

variable (h0 : ∀ j, P ≤ τ j) (h1 : ∀ j, τ j < T)
  (h2 : ∀ j j' w, j < j' → w ∈ S j → w ∈ S j' → τ j < τ j')
  (hlg : ∀ j, (lg j).supp = useSites (S j) (τ j))
include h0 h1 h2 hlg

theorem pairwise_poolOps : (poolOps (N := N) P T S τ).Pairwise fun a b =>
    Disjoint (poolGate (L := L) u a).supp (poolGate u b).supp ∨ b.2.2 < a.2.2 := by
  have h := (pairwise_coolOps (u := u) h0 h1 h2 hlg).filter fun e => !decide (P ≤ elTime τ e)
  rw [map_inr_poolOps h0, List.pairwise_map] at h
  refine h.imp fun {a b} h => h.imp_left fun h => ?_
  have h' : Disjoint (regGate u a.1 a.2.1 a.2.2 : BravyiKoenig.Gate (CoolQ W N L)).supp
    (regGate u b.1 b.2.1 b.2.2).supp := h
  rwa [supp_regGate, supp_regGate, disjoint_map] at h'

theorem pairwise_lateOps : ((coolOps P T S τ).filter fun e => decide (P ≤ elTime τ e)).Pairwise
    fun a b => Disjoint (elGate lg u a).supp (elGate lg u b).supp ∨
      elTime τ b - P < elTime τ a - P :=
  ((pairwise_coolOps h0 h1 h2 hlg).filter _).imp_of_mem fun {a b} ha hb h => h.imp_right fun h => by
    have h3 := of_decide_eq_true (List.mem_filter.1 ha).2
    have h4 := of_decide_eq_true (List.mem_filter.1 hb).2
    omega

/-- **The gates of a layer of the first time steps have disjoint supports.** -/
theorem isLayer_poolLayers : ∀ gs ∈ poolLayers (N := N) (L := L) P T S τ u, IsLayer gs := by
  intro gs hgs
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hgs
  exact isLayer_layerAt (pairwise_poolOps h0 h1 h2 hlg) t

/-- **The gates of a layer have disjoint supports.** -/
theorem isLayer_coolLayers : ∀ gs ∈ coolLayers P T S τ lg u, IsLayer gs := by
  intro gs hgs
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hgs
  exact isLayer_layerAt (pairwise_lateOps h0 h1 h2 hlg) t

omit h0 h1 h2 hlg in
/-- The gates on the registers act on one register. -/
theorem card_supp_poolLayers : ∀ gs ∈ poolLayers (N := N) (L := L) P T S τ u, ∀ g ∈ gs,
    g.supp.card ≤ 3 ^ L := by
  intro gs hgs g hg
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hgs
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hg
  change (univ.map _).card ≤ _
  rw [card_map, card_univ, card_cIdx]

omit h0 h1 h2 in
/-- The gates of the circuit act on a bounded number of qubits. -/
theorem card_supp_coolLayers {k : ℕ} (hk : 1 ≤ k) (hS : ∀ j, (S j).card ≤ k) :
    ∀ gs ∈ coolLayers P T S τ lg u, ∀ g ∈ gs, g.supp.card ≤ k * (1 + 3 ^ L) := by
  intro gs hgs g hg
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hgs
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hg
  exact card_supp_elGate_le hk hS hlg e

/-- **The circuit in time steps is the product of the channels of its locations** (Gottesman,
Sections 10.1.1, 15.4.3), if from the time step `P` on every wire is in exactly one location in
every time step, in the order of the locations. The noise `K` acts on every qubit in every time
step, in the first `P` time steps on the registers. -/
theorem map_noisyRun_cooling (hPT : P < T) (h3 : ∀ w, ∀ s < T, P ≤ s → ∃ j, w ∈ S j ∧ τ j = s)
    (K : KrausFamily (ZMod 2) (ZMod 2)) :
    (noisyRun K ((coolLayers P T S τ lg u).map layerMat)).map ∘ₗ
        (placeFam (poolInr W N L) (noisyRun K ((poolLayers (N := N) P T S τ u).map layerMat))).map =
      (List.ofFn fun i : Fin m =>
        ((segFam P T S τ lg u K i.rev).map : Module.End ℂ (Op (CoolQ W N L)))).prod := by
  have hp := pairwise_coolOps (u := u) h0 h1 h2 hlg
  rw [← prod_coolOps, List.prod_map_eq_filter_mul _ (fun e => decide (P ≤ elTime τ e)) _
    (hp.imp fun {a b} hab ha hb => map_commute_of_disjoint (gateNoise_supported _)
      (gateNoise_supported _) (hab.resolve_right fun h => of_decide_eq_false ha
        ((of_decide_eq_true hb).trans h.le))), Module.End.mul_eq_comp]
  refine congrArg₂ _ ?_ ?_
  · rw [coolLayers, List.map_map]
    refine map_noisyRun_schedule (T - P) _ (fun e he => ?_) (pairwise_lateOps h0 h1 h2 hlg)
      fun t ht q => ?_
    · have h4 := elTime_lt h1 e (List.mem_filter.1 he).1
      have h5 := of_decide_eq_true (List.mem_filter.1 he).2
      omega
    · obtain ⟨e, he, het, heq⟩ := exists_mem_coolOps (u := u) hPT h3 hlg (t := P + t) (by omega) q
        fun _ _ => Nat.le_add_right _ _
      exact ⟨e, List.mem_filter.2 ⟨he, decide_eq_true (by omega)⟩, by omega, heq⟩
  · rw [map_inr_poolOps h0, List.map_map]
    have h4 := map_noisyRun_schedule (K := K) (g := poolGate (L := L) u) (τ := fun e => e.2.2) P
      (poolOps P T S τ) (fun e he => ?_) (pairwise_poolOps h0 h1 h2 hlg) fun t ht q => ?_
    · have h5 : (seqFam ((poolOps P T S τ).map fun e => gateNoise K (poolGate (L := L) u e))).map =
          (noisyRun K ((poolLayers (N := N) P T S τ u).map layerMat)).map := by
        rw [map_seqFam, List.map_map, poolLayers, List.map_map]
        exact h4.symm
      rw [← map_placeFam_congr _ h5, ← prod_map_placeFam, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun e _ => (map_gateNoise_regGate K e).symm)
    · have h5 : (Sum.inr e : CoolE W N m) ∈ (coolOps P T S τ).filter fun e =>
          !decide (P ≤ elTime τ e) := map_inr_poolOps (S := S) (T := T) h0 ▸ List.mem_map_of_mem he
      have h6 := (List.mem_filter.1 h5).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h6
      exact not_le.1 h6
    · obtain ⟨e, he, het, heq⟩ := exists_mem_coolOps (u := u) hPT h3 hlg (t := t) (by omega)
        (Sum.inr q) fun _ h => absurd h Sum.inr_ne_inl
      have h5 : e ∈ (coolOps P T S τ).filter fun e => !decide (P ≤ elTime τ e) :=
        List.mem_filter.2 ⟨he, by simp; omega⟩
      rw [map_inr_poolOps h0] at h5
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h5
      refine ⟨y, hy, het, ?_⟩
      have h6 : (Sum.inr q : CoolQ W N L) ∈ (regGate u y.1 y.2.1 y.2.2).supp := heq
      rw [supp_regGate] at h6
      exact (mem_map' (poolInr W N L)).1 h6

end Pool

end NonUnitalQubit
