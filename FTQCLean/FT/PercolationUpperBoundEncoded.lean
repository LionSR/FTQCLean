/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PercolationUpperBoundCoupling

/-!
# Entanglement-breaking percolation: `m`-qubit encoded inputs and logarithmic survival time

This file completes Corollary `cor:memory` of `docs/new-results/percolation-upper-bounds.tex` by
extending `PercolationUpperBound.FixedScheduleCircuit` from single-qubit inputs to arbitrary
`m`-qubit encoded inputs and deriving the logarithmic survival-time upper bound:

* `FixedSchedule.InClusterFrom`, `FixedSchedule.inputVerts`, `FixedSchedule.activeSetU`:
  full-graph open clusters originating from an arbitrary subset `U : Finset Q` of `m = U.card`
  input physical qubits at time `0`.
* `FixedScheduleCircuit.encodedEmbed`, `encodedChannelLin`, `encodedChannel`,
  `encodedChannelGivenLin`, `encodedChannelGiven`: storage channel when the logical input qubit
  is encoded into `U` via an arbitrary trace-preserving CPTP map
  `enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)` and all qubits outside `U` are initialized
  in fresh states `initState q`.
* `FixedScheduleCircuit.encodedChannel_coupling`: full coupling theorem `Λ_T = (1 - δ_U) E + δ_U Λ'`
  for `m`-qubit encoded inputs, where `δ_U` is the probability that the open cluster of at least
  one vertex in `inputVerts U` reaches time `T`.
* `FixedScheduleCircuit.encodedChannel_re_entFid_le`, `encodedChannel_avgFid_le`,
  `encodedChannel_exists_diamondNorm_sub_eb_le`: unconditional `F_e`, `F_avg`, and diamond-norm
  bounds scaling linearly in `m = U.card`, with **no** coupling hypothesis.
* `FixedScheduleCircuit.encodedChannel_survivalTime_le`: logarithmic survival-time upper bound
  `T ≤ log (2 k m / ε) / log (1 / ((2 k - 1) * a))` whenever `F_e(Λ_T) > 1 / 2 + ε`
  (Corollary `cor:memory`, displayed inequality).
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace PercolationUpperBound

open UpperBounds.TwoQubit

section EncodedInput

/-! ### Multi-vertex open clusters in the gate graph -/

namespace FixedSchedule

variable {Q : Type} [Fintype Q] {T : ℕ} (S : FixedSchedule Q T)

/-- Reachability from an arbitrary starting vertex `u` in `gateGraph` using open edges `Φ`. -/
def InClusterFrom (u : S.Vert) (Φ : Finset (Fin T × Q)) (v : S.Vert) : Prop :=
  ∃ l, S.gateGraph.Valid u l ∧ (∀ e ∈ l, e ∈ Φ) ∧ S.gateGraph.endpoint u l = v

/-- The time-`0` vertices holding an input qubit subset `U ⊆ Q`. -/
noncomputable def inputVerts (U : Finset Q) : Finset S.Vert := by
  classical
  exact U.image fun q => ⟨0, S.gate 0 q⟩

omit [Fintype Q] in
theorem card_inputVerts_le (U : Finset Q) : (S.inputVerts U).card ≤ U.card := by
  classical
  exact Finset.card_image_le

omit [Fintype Q] in
theorem timeFn_eq_zero_of_mem_inputVerts {U : Finset Q} {u : S.Vert}
    (hu : u ∈ S.inputVerts U) : S.timeFn u = 0 := by
  classical
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu
  rfl

/-- Qubits at time `t` whose location lies in the open cluster of some vertex in `inputVerts U`. -/
noncomputable def activeSetU (U : Finset Q) (Φ : Finset (Fin T × Q)) (t : Fin (T + 1)) :
    Finset Q := by
  classical
  exact univ.filter fun q => ∃ u ∈ S.inputVerts U, S.InClusterFrom u Φ ⟨t, S.gate t q⟩

theorem mem_activeSetU (U : Finset Q) (Φ : Finset (Fin T × Q)) (t : Fin (T + 1)) (q : Q) :
    q ∈ S.activeSetU U Φ t ↔
      ∃ u ∈ S.inputVerts U, S.InClusterFrom u Φ ⟨t, S.gate t q⟩ := by
  classical
  simp [activeSetU]

theorem subset_activeSetU_zero (U : Finset Q) (Φ : Finset (Fin T × Q)) :
    U ⊆ S.activeSetU U Φ 0 := by
  classical
  intro q hq
  rw [mem_activeSetU]
  exact ⟨⟨0, S.gate 0 q⟩, Finset.mem_image.mpr ⟨q, hq, rfl⟩, [], trivial, by simp, rfl⟩

/-- An open wire `(t, q) ∈ Φ` never crosses between `activeSetU U Φ t` and its complement. -/
theorem mem_activeSetU_iff_of_mem (U : Finset Q) {Φ : Finset (Fin T × Q)} {t : Fin T} {q : Q}
    (he : (t, q) ∈ Φ) :
    q ∈ S.activeSetU U Φ t.castSucc ↔ q ∈ S.activeSetU U Φ t.succ := by
  simp only [mem_activeSetU, InClusterFrom]
  have hne : S.gateGraph.src (t, q) ≠ ⟨t.succ, S.gate t.succ q⟩ := by
    intro h
    have := congrArg (fun v => v.1.val) h
    simp [gateGraph] at this
  constructor
  · rintro ⟨u, hu, l, hval, hΦ, hend⟩
    refine ⟨u, hu, l ++ [(t, q)], ?_, ?_, ?_⟩
    · rw [S.gateGraph.valid_append, hend]
      exact ⟨hval, Or.inl rfl, trivial⟩
    · intro e he'
      rcases List.mem_append.mp he' with h1 | h2
      · exact hΦ e h1
      · simp only [List.mem_singleton] at h2; rwa [h2]
    · rw [S.gateGraph.endpoint_append, hend]
      simp [MultiGraph.endpoint, MultiGraph.other, gateGraph]
  · rintro ⟨u, hu, l, hval, hΦ, hend⟩
    refine ⟨u, hu, l ++ [(t, q)], ?_, ?_, ?_⟩
    · rw [S.gateGraph.valid_append, hend]
      exact ⟨hval, Or.inr rfl, trivial⟩
    · intro e he'
      rcases List.mem_append.mp he' with h1 | h2
      · exact hΦ e h1
      · simp only [List.mem_singleton] at h2; rwa [h2]
    · rw [S.gateGraph.endpoint_append, hend]
      simp only [MultiGraph.endpoint, List.foldl_cons, List.foldl_nil, MultiGraph.other,
        hne, ↓reduceIte]
      rfl

/-- If no vertex in `inputVerts U` reaches time `T`, then `activeSetU U Φ (Fin.last T)` is empty. -/
theorem activeSetU_last_eq_empty_of_not_reaches {U : Finset Q} {Φ : Finset (Fin T × Q)}
    (hnot : ¬ ∃ u ∈ S.inputVerts U, S.gateGraph.ReachesTime S.timeFn u (T : ℤ) Φ) :
    S.activeSetU U Φ (Fin.last T) = ∅ := by
  ext q
  simp only [mem_activeSetU, notMem_empty, iff_false]
  rintro ⟨u, hu, l, hval, hΦ, hend⟩
  apply hnot
  refine ⟨u, hu, l, hval, hΦ, ?_⟩
  rw [hend]
  simp [timeFn]

end FixedSchedule

/-! ### Encoded initial Bell state and `IsSplitPSD` base case -/

section EncodedBell

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
/-- Product of PSD `2 × 2` matrices over a finite subset `S ⊆ Q` is PSD. -/
private theorem posSemidef_prod_subset {initState : Q → M2} (S : Finset Q)
    (hinit : ∀ q ∈ S, (initState q).PosSemidef) :
    (Matrix.of fun (u v : {q // q ∈ S} → Fin 2) =>
      ∏ q : {q // q ∈ S}, initState q.val (u q) (v q)).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h1 : (Matrix.of fun (u v : {q // q ∈ (∅ : Finset Q)} → Fin 2) =>
          ∏ q : {q // q ∈ (∅ : Finset Q)}, initState q.val (u q) (v q)) = 1 := by
        ext u v
        have huv : u = v := by funext ⟨q, hq⟩; exact (notMem_empty q hq).elim
        subst huv; simp
      rw [h1]
      exact Matrix.PosSemidef.one
  | insert a s ha ih =>
      have hsub : (Matrix.of fun (u v : {q // q ∈ insert a s} → Fin 2) =>
            ∏ q : {q // q ∈ insert a s}, initState q.val (u q) (v q)) =
          ((initState a) ⊗ₖ
            (Matrix.of fun (u v : {q // q ∈ s} → Fin 2) =>
              ∏ q : {q // q ∈ s}, initState q.val (u q) (v q))).submatrix
            (fun u : {q // q ∈ insert a s} → Fin 2 =>
              (u ⟨a, mem_insert_self a s⟩,
                fun q => u ⟨q.val, mem_insert_of_mem q.property⟩))
            (fun u : {q // q ∈ insert a s} → Fin 2 =>
              (u ⟨a, mem_insert_self a s⟩,
                fun q => u ⟨q.val, mem_insert_of_mem q.property⟩)) := by
        ext u v
        simp only [Matrix.of_apply, Matrix.submatrix_apply, kroneckerMap_apply]
        have hL : (∏ q : {q // q ∈ insert a s}, initState q.val (u q) (v q)) =
            ∏ q ∈ insert a s,
              if h : q ∈ insert a s then initState q (u ⟨q, h⟩) (v ⟨q, h⟩) else 1 := by
          rw [← Finset.prod_coe_sort (insert a s)]
          refine prod_congr rfl fun q _ => by simp [q.property]
        rw [hL, Finset.prod_insert ha, dite_eq_left (mem_insert_self a s)]
        congr 1
        rw [← Finset.prod_coe_sort s]
        refine prod_congr rfl fun q _ => by
          simp [mem_insert_of_mem q.property]
      rw [hsub]
      exact ((hinit a (mem_insert_self a s)).kronecker
        (ih fun q hq => hinit q (mem_insert_of_mem hq))).submatrix _

/-- **Encoded base case:** the Bell state on `(R, logical)` encoded onto `U ⊆ Q` by any Kraus
family `enc` and tensored with fresh PSD states on `Uᶜ` satisfies `IsSplitPSD A` whenever
`U ⊆ A`. -/
theorem isSplitPSD_encodedBell (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2))
    {initState : Q → M2} (hinit : ∀ q, q ∉ U → (initState q).PosSemidef)
    {A : Finset Q} (hUA : U ⊆ A) :
    IsSplitPSD A (Matrix.of fun p p' : Fin 2 × (Q → Fin 2) =>
      enc.map (single p.1 p'.1 (1 : ℂ)) (fun q => p.2 q.val) (fun q => p'.2 q.val) *
        ∏ q ∈ Uᶜ, initState q (p.2 q) (p'.2 q)) := by
  let v : enc.Index → (Fin 2 × ({q // q ∈ U} → Fin 2)) → ℂ := fun k p => enc.op k p.2 p.1
  let bellEnc : Matrix (Fin 2 × ({q // q ∈ U} → Fin 2))
      (Fin 2 × ({q // q ∈ U} → Fin 2)) ℂ :=
    ∑ k : enc.Index, Matrix.vecMulVec (v k) (star (v k))
  have hbellEnc_psd : bellEnc.PosSemidef :=
    Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_vecMulVec_self_star (v k)
  have hbellEnc_apply : ∀ r r' (u u' : {q // q ∈ U} → Fin 2),
      bellEnc (r, u) (r', u') = enc.map (single r r' (1 : ℂ)) u u' := fun r r' u u' => by
    simp only [bellEnc, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, v,
      KrausFamily.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single r']
    · rw [Finset.sum_eq_single r]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact (h (mem_univ _)).elim
    · intro b _ hb
      rw [Finset.sum_eq_zero fun a _ => by simp [Ne.symm hb], zero_mul]
    · intro h; exact (h (mem_univ _)).elim
  let ωLrest : Matrix ({q // q ∈ A \ U} → Fin 2) ({q // q ∈ A \ U} → Fin 2) ℂ :=
    Matrix.of fun u v => ∏ q : {q // q ∈ A \ U}, initState q.val (u q) (v q)
  have hωLrest : ωLrest.PosSemidef :=
    posSemidef_prod_subset (A \ U) fun q hq => hinit q (mem_sdiff.mp hq).2
  let eL : Fin 2 × ({q // q ∈ A} → Fin 2) →
      (Fin 2 × ({q // q ∈ U} → Fin 2)) × ({q // q ∈ A \ U} → Fin 2) :=
    fun p => ((p.1, fun q => p.2 ⟨q.val, hUA q.property⟩),
      fun q => p.2 ⟨q.val, (mem_sdiff.mp q.property).1⟩)
  let ωL := (bellEnc ⊗ₖ ωLrest).submatrix eL eL
  let ωR : Matrix ({q // q ∉ A} → Fin 2) ({q // q ∉ A} → Fin 2) ℂ :=
    Matrix.of fun u v => ∏ q : {q // q ∉ A}, initState q.val (u q) (v q)
  have hωR : ωR.PosSemidef := by
    let eR : ({q // q ∉ A} → Fin 2) → ({q // q ∈ Aᶜ} → Fin 2) :=
      fun u q => u ⟨q.val, mem_compl.mp q.property⟩
    have hEq : ωR = (Matrix.of fun (u v : {q // q ∈ Aᶜ} → Fin 2) =>
        ∏ q : {q // q ∈ Aᶜ}, initState q.val (u q) (v q)).submatrix eR eR := by
      ext u v
      simp only [ωR, Matrix.of_apply, Matrix.submatrix_apply, eR]
      exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun q => (mem_compl).symm)
        (fun q : {q // q ∉ A} => initState q.val (u q) (v q))
        (fun q : {q // q ∈ Aᶜ} => initState q.val (u ⟨q.val, mem_compl.mp q.property⟩)
          (v ⟨q.val, mem_compl.mp q.property⟩)) fun _ => rfl
    rw [hEq]
    exact (posSemidef_prod_subset Aᶜ fun q hq =>
      hinit q fun h => (mem_compl.mp hq) (hUA h)).submatrix eR
  refine ⟨ωL, ωR, (hbellEnc_psd.kronecker hωLrest).submatrix eL, hωR, fun r x r' x' => ?_⟩
  simp only [ωL, ωLrest, ωR, Matrix.of_apply, Matrix.submatrix_apply, kroneckerMap_apply, eL]
  rw [hbellEnc_apply, mul_assoc]
  congr 1
  have hsplit : Uᶜ = (A \ U) ∪ Aᶜ := by
    ext q
    simp only [mem_compl, mem_union, mem_sdiff]
    by_cases hq : q ∈ A
    · simp [hq]
    · have hqU : q ∉ U := fun h => hq (hUA h)
      simp [hq, hqU]
  have hdisj : Disjoint (A \ U) Aᶜ := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact (mem_compl.mp h2) (mem_sdiff.mp h1).1
  rw [hsplit, Finset.prod_union hdisj]
  congr 1
  · exact (Finset.prod_coe_sort (A \ U) (fun q => initState q (x q) (x' q))).symm
  · rw [← Finset.prod_coe_sort Aᶜ (fun q => initState q (x q) (x' q))]
    exact (Fintype.prod_equiv (Equiv.subtypeEquivRight fun q => (mem_compl).symm)
      (fun q : {q // q ∉ A} => initState q.val (x q.val) (x' q.val))
      (fun q : {q // q ∈ Aᶜ} => initState q.val (x q.val) (x' q.val)) fun _ => rfl).symm

end EncodedBell

/-! ### `m`-qubit encoded storage channel, coupling, and Corollary `cor:memory` -/

namespace FixedScheduleCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : ℕ} (C : FixedScheduleCircuit Q T)

/-- Embed a logical qubit state `ρ : M2` onto qubit subset `U ⊆ Q` via encoding Kraus family
`enc`, initializing every qubit outside `U` in `C.initState q`. -/
noncomputable def encodedEmbed (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) : M2 →ₗ[ℂ] FinTwoOp Q where
  toFun ρ := Matrix.of fun x y =>
    enc.map ρ (fun q => x q.val) (fun q => y q.val) *
      ∏ q ∈ Uᶜ, C.initState q (x q) (y q)
  map_add' ρ₁ ρ₂ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, map_add, add_mul]
  map_smul' c ρ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul,
      mul_assoc]

theorem trace_encodedEmbed (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (henc : enc.IsTP)
    (hinitU : ∀ q, q ∉ U → IsState (C.initState q)) (ρ : M2) :
    (C.encodedEmbed U enc ρ).trace = ρ.trace := by
  let e : (Q → Fin 2) ≃ ({q // q ∈ U} → Fin 2) × ({q // q ∈ Uᶜ} → Fin 2) :=
    { toFun := fun x => (fun q => x q.val, fun q => x q.val)
      invFun := fun p q => if h : q ∈ U then p.1 ⟨q, h⟩ else p.2 ⟨q, mem_compl.mpr h⟩
      left_inv := fun x => by funext q; by_cases h : q ∈ U <;> simp [h]
      right_inv := fun ⟨u, v⟩ => Prod.ext
        (by funext ⟨q, hq⟩; simp [hq])
        (by funext ⟨q, hq⟩; simp [mem_compl.mp hq]) }
  simp only [encodedEmbed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
    Matrix.of_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h1 : ∀ u : {q // q ∈ U} → Fin 2,
      ∑ v : {q // q ∈ Uᶜ} → Fin 2,
        enc.map ρ (fun q => e.symm (u, v) q.val) (fun q => e.symm (u, v) q.val) *
          ∏ q ∈ Uᶜ, C.initState q (e.symm (u, v) q) (e.symm (u, v) q) =
      enc.map ρ u u := fun u => by
    have hU : ∀ v : {q // q ∈ Uᶜ} → Fin 2,
        (fun q : {q // q ∈ U} => e.symm (u, v) q.val) = u := fun v => by
      funext ⟨q, hq⟩; simp [e, hq]
    rw [Finset.sum_congr (s₁ := univ) rfl fun v _ => by rw [hU v]]
    rw [← Finset.mul_sum]
    have hprod :
        ∑ v : {q // q ∈ Uᶜ} → Fin 2,
          ∏ q ∈ Uᶜ, C.initState q (e.symm (u, v) q) (e.symm (u, v) q) = 1 := by
      have hrewrite : ∀ v : {q // q ∈ Uᶜ} → Fin 2,
          ∏ q ∈ Uᶜ, C.initState q (e.symm (u, v) q) (e.symm (u, v) q) =
            ∏ q : {q // q ∈ Uᶜ}, C.initState q.val (v q) (v q) := fun v => by
        rw [← Finset.prod_coe_sort Uᶜ]
        refine prod_congr rfl fun q _ => ?_
        have hnot : q.val ∉ U := mem_compl.mp q.property
        simp [e, hnot]
      rw [Finset.sum_congr (s₁ := univ) rfl fun v _ => hrewrite v]
      have hps :
          (∑ v : {q // q ∈ Uᶜ} → Fin 2,
            ∏ q : {q // q ∈ Uᶜ}, C.initState q.val (v q) (v q)) =
          ∏ q : {q // q ∈ Uᶜ}, ∑ b : Fin 2, C.initState q.val b b := by
        convert (Fintype.prod_sum (fun (q : {q // q ∈ Uᶜ}) (b : Fin 2) =>
          C.initState q.val b b)).symm
      rw [hps]
      refine Finset.prod_eq_one fun q _ => ?_
      exact (hinitU q.val (mem_compl.mp q.property)).2
    rw [hprod, mul_one]
  rw [Finset.sum_congr (s₁ := univ) rfl fun u _ => h1 u]
  exact KrausFamily.trace_map henc ρ

/-- Encoded-input storage channel `Λ_T : M2 →ₗ[ℂ] M2` when the logical qubit is encoded onto `U`. -/
noncomputable def encodedChannelLin (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) : M2 →ₗ[ℂ] M2 :=
  (C.evolveFrom T 0 (by simp) []).comp (C.encodedEmbed U enc)

/-- Encoded-input storage channel `Λ_T` as a function `M2 → M2`. -/
noncomputable def encodedChannel (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (ρ : M2) : M2 :=
  C.encodedChannelLin U enc ρ

/-- Conditional encoded-input storage channel `Λ_T^Φ : M2 →ₗ[ℂ] M2` for fixed open edges `Φ`. -/
noncomputable def encodedChannelGivenLin (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (Φ : Finset (Fin T × Q)) : M2 →ₗ[ℂ] M2 :=
  (C.evolveFromGiven Φ T 0 (by simp) []).comp (C.encodedEmbed U enc)

/-- Conditional encoded-input storage channel `Λ_T^Φ` as a function `M2 → M2`. -/
noncomputable def encodedChannelGiven (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (Φ : Finset (Fin T × Q)) (ρ : M2) : M2 :=
  C.encodedChannelGivenLin U enc Φ ρ

/-- Bernoulli coin expansion of the encoded-input storage channel. -/
theorem encodedChannelLin_eq_sum_faultWeight (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) :
    C.encodedChannelLin U enc =
      ∑ Φ : Finset (Fin T × Q),
        (faultWeight C.openProb Φ : ℂ) • C.encodedChannelGivenLin U enc Φ := by
  let e0 : ({s : Fin T // (0 : Fin (T + 1)).val ≤ s.val} × Q) ≃ (Fin T × Q) :=
    { toFun := fun p => (p.1.val, p.2)
      invFun := fun p => (⟨p.1, Nat.zero_le _⟩, p.2)
      left_inv := fun ⟨⟨s, _⟩, q⟩ => rfl
      right_inv := fun ⟨s, q⟩ => rfl }
  let eFin : Finset ({s : Fin T // (0 : Fin (T + 1)).val ≤ s.val} × Q) ≃ Finset (Fin T × Q) :=
    { toFun := fun Ψ => Ψ.map e0.toEmbedding
      invFun := fun Φ => Φ.map e0.symm.toEmbedding
      left_inv := fun Ψ => by
        ext x
        simp only [mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
          rw [e0.symm_apply_apply] at hy
          exact hy ▸ hz
        · intro hx
          exact ⟨e0 x, ⟨x, hx, rfl⟩, e0.symm_apply_apply x⟩
      right_inv := fun Φ => by
        ext x
        simp only [mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
          rw [e0.apply_symm_apply] at hy
          exact hy ▸ hz
        · intro hx
          exact ⟨e0.symm x, ⟨x, hx, rfl⟩, e0.apply_symm_apply x⟩ }
  rw [encodedChannelLin, C.evolveFrom_eq_sum T 0 (by simp) [], linSum_comp,
    ← Equiv.sum_comp eFin]
  refine sum_congr rfl fun Ψ _ => ?_
  rw [LinearMap.smul_comp, encodedChannelGivenLin]
  congr 1
  have hfw :
      faultWeight (fun p : {s : Fin T // (0 : Fin (T + 1)).val ≤ s.val} × Q =>
        C.openProb (p.1.val, p.2)) Ψ =
      faultWeight C.openProb (eFin Ψ) := by
    simp only [faultWeight, eFin, Equiv.coe_fn_mk, Finset.prod_map]
    congr 1
    have hcomp : (Ψ.map e0.toEmbedding)ᶜ = Ψᶜ.map e0.toEmbedding := by
      ext p
      simp only [mem_compl, mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hp
        exact ⟨e0.symm p, fun hmem => hp ⟨e0.symm p, hmem, e0.apply_symm_apply p⟩,
          e0.apply_symm_apply p⟩
      · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
        exact hx (e0.injective hyx ▸ hy)
    rw [hcomp, Finset.prod_map]
    rfl
  rw [hfw]

theorem trace_encodedChannelGiven (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (henc : enc.IsTP)
    (hinitU : ∀ q, q ∉ U → IsState (C.initState q)) (Φ : Finset (Fin T × Q)) (ρ : M2) :
    (C.encodedChannelGiven U enc Φ ρ).trace = ρ.trace := by
  simp only [encodedChannelGiven, encodedChannelGivenLin, LinearMap.comp_apply]
  rw [C.trace_evolveFromGiven, C.trace_encodedEmbed U enc henc hinitU]

private noncomputable def encodedBellMat (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) : RegMat Q :=
  Matrix.of fun p p' : Fin 2 × (Q → Fin 2) =>
    enc.map (single p.1 p'.1 (1 : ℂ)) (fun q => p.2 q.val) (fun q => p'.2 q.val) *
      ∏ q ∈ Uᶜ, C.initState q (p.2 q) (p'.2 q)

private theorem choiM_comp_encodedEmbed (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (L : FinTwoOp Q →ₗ[ℂ] M2) :
    choiM (L.comp (C.encodedEmbed U enc)) = extR L (C.encodedBellMat U enc) := by
  ext ⟨r, a⟩ ⟨r', b⟩
  rw [choiM_apply, extR_apply, LinearMap.comp_apply]
  exact congrArg (fun M => L M a b) (by
    ext x y
    simp only [encodedEmbed, LinearMap.coe_mk, AddHom.coe_mk, encodedBellMat, Matrix.of_apply])

theorem choiM_encodedChannelGiven_posSemidef (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2))
    (hinitU : ∀ q, q ∉ U → IsState (C.initState q)) (Φ : Finset (Fin T × Q)) :
    (choiM (C.encodedChannelGiven U enc Φ)).PosSemidef := by
  change (choiM (C.encodedChannelGivenLin U enc Φ)).PosSemidef
  rw [encodedChannelGivenLin, C.choiM_comp_encodedEmbed]
  exact C.posSemidef_extR_evolveFromGiven Φ T 0 (by simp) []
    (isSplitPSD_encodedBell U enc (fun q hq => (hinitU q hq).1) (subset_univ U))

/-- Every gate support at time `t` sits wholly inside `activeSetU U Φ t` or wholly outside it. -/
theorem gateSupport_subset_or_disjoint_activeSetU (U : Finset Q) (Φ : Finset (Fin T × Q))
    (t : Fin (T + 1)) (g : Fin (C.sched.numGates t)) :
    C.gateSupport t g ⊆ C.sched.activeSetU U Φ t ∨
      Disjoint (C.gateSupport t g) (C.sched.activeSetU U Φ t) := by
  by_cases h : ∃ u ∈ C.sched.inputVerts U, C.sched.InClusterFrom u Φ ⟨t, g⟩
  · left
    intro q hq
    rw [FixedSchedule.mem_activeSetU]
    have hg : C.sched.gate t q = g := (mem_filter.mp hq).2
    rwa [hg]
  · right
    rw [Finset.disjoint_left]
    intro q hq hact
    rw [FixedSchedule.mem_activeSetU] at hact
    have hg : C.sched.gate t q = g := (mem_filter.mp hq).2
    exact h (hg ▸ hact)

/-- Separable Choi induction for `activeSetU U Φ`: if `activeSetU U Φ (Fin.last T) = ∅`, then
`extR (evolveFromGiven Φ rem t ht hist)` maps `IsSplitPSD (activeSetU U Φ t)` to a finite sum
of PSD Kronecker products. -/
theorem evolveFromGiven_isSumKroneckerU (U : Finset Q) (Φ : Finset (Fin T × Q))
    (hlast : C.sched.activeSetU U Φ (Fin.last T) = ∅) :
    ∀ (rem : ℕ) (t : Fin (T + 1)) (ht : t.val + rem = T) (hist : List C.Out)
      {ρ : RegMat Q}, IsSplitPSD (C.sched.activeSetU U Φ t) ρ →
      ∃ (β : Type) (_ : Fintype β) (WR Wout : β → M2),
        (∀ b, (WR b).PosSemidef) ∧ (∀ b, (Wout b).PosSemidef) ∧
        extR (C.evolveFromGiven Φ rem t ht hist) ρ = ∑ b : β, WR b ⊗ₖ Wout b
  | 0, t, ht, hist, ρ, hρ => by
      have htLast : t = Fin.last T := Fin.ext (by simp [Fin.last]; omega)
      subst htLast
      rw [hlast] at hρ
      rw [evolveFromGiven, extR_sum]
      have hbranch : ∀ y : Fin (C.sched.numGates (Fin.last T)) → C.Out,
          ∃ WR Wout : M2, WR.PosSemidef ∧ Wout.PosSemidef ∧
            extR ((C.decoder (hist ++ List.ofFn y)).map.comp
              (C.gateLayerMap (Fin.last T) hist y)) ρ = WR ⊗ₖ Wout := fun y => by
        rw [extR_comp]
        have hgate : IsSplitPSD ∅ (extR (C.gateLayerMap (Fin.last T) hist y) ρ) :=
          C.isSplitPSD_extR_applyGatesPrefix (Fin.last T) hist
            (fun g => Or.inr (Finset.disjoint_empty_right _))
            (C.sched.numGates (Fin.last T)) le_rfl y hρ
        exact extR_decoder_of_isSplitPSD_empty (C.decoder (hist ++ List.ofFn y)) hgate
      choose WR Wout hWR hWout hEq using hbranch
      exact ⟨Fin (C.sched.numGates (Fin.last T)) → C.Out, inferInstance, WR, Wout, hWR, hWout,
        sum_congr rfl fun y _ => hEq y⟩
  | rem + 1, t, ht, hist, ρ, hρ => by
      let t' : Fin T := ⟨t.val, by omega⟩
      have htCast : t'.castSucc = t := Fin.ext rfl
      rw [evolveFromGiven, extR_sum]
      have hbranch : ∀ y : Fin (C.sched.numGates t) → C.Out,
          ∃ (β : Type) (_ : Fintype β) (WR Wout : β → M2),
            (∀ b, (WR b).PosSemidef) ∧ (∀ b, (Wout b).PosSemidef) ∧
            extR (((C.evolveFromGiven Φ rem t'.succ (by simp [t']; omega)
              (hist ++ List.ofFn y)).comp (C.noiseLayerGiven Φ t')).comp
              (C.gateLayerMap t hist y)) ρ = ∑ b : β, WR b ⊗ₖ Wout b := fun y => by
        rw [extR_comp, extR_comp]
        have hgate : IsSplitPSD (C.sched.activeSetU U Φ t)
            (extR (C.gateLayerMap t hist y) ρ) :=
          C.isSplitPSD_extR_applyGatesPrefix t hist
            (C.gateSupport_subset_or_disjoint_activeSetU U Φ t)
            (C.sched.numGates t) le_rfl y hρ
        obtain ⟨β₁, _, M₁, hM₁, hEq₁⟩ :=
          C.extR_noiseLayerGiven_isSumSplit Φ t' (C.sched.activeSetU U Φ t)
            (C.sched.activeSetU U Φ t'.succ)
            (fun q hq => htCast ▸ C.sched.mem_activeSetU_iff_of_mem U hq) hgate
        rw [hEq₁, map_sum]
        have hsub : ∀ b₁ : β₁,
            ∃ (β₂ : Type) (_ : Fintype β₂) (WR Wout : β₂ → M2),
              (∀ b, (WR b).PosSemidef) ∧ (∀ b, (Wout b).PosSemidef) ∧
              extR (C.evolveFromGiven Φ rem t'.succ (by simp [t']; omega)
                (hist ++ List.ofFn y)) (M₁ b₁) = ∑ b : β₂, WR b ⊗ₖ Wout b := fun b₁ =>
          evolveFromGiven_isSumKroneckerU U Φ hlast rem t'.succ (by simp [t']; omega)
            (hist ++ List.ofFn y) (hM₁ b₁)
        choose β₂ _ WR₂ Wout₂ hWR₂ hWout₂ hEq₂ using hsub
        refine ⟨Σ b₁ : β₁, β₂ b₁, inferInstance,
          fun p => WR₂ p.1 p.2, fun p => Wout₂ p.1 p.2,
          fun p => hWR₂ p.1 p.2, fun p => hWout₂ p.1 p.2, ?_⟩
        rw [Fintype.sum_sigma]
        exact sum_congr rfl fun b₁ _ => hEq₂ b₁
      choose β _ WR Wout hWR hWout hEq using hbranch
      refine ⟨Σ y : Fin (C.sched.numGates t) → C.Out, β y, inferInstance,
        fun p => WR p.1 p.2, fun p => Wout p.1 p.2,
        fun p => hWR p.1 p.2, fun p => hWout p.1 p.2, ?_⟩
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun y _ => hEq y

/-- If no vertex in `inputVerts U` reaches time `T`, then `encodedChannelGiven U enc Φ` is
measure-and-prepare (`IsMeasurePrepare`). -/
theorem encodedChannelGiven_isMeasurePrepare_of_not_reaches (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (henc : enc.IsTP)
    (hinitU : ∀ q, q ∉ U → IsState (C.initState q)) {Φ : Finset (Fin T × Q)}
    (hnot : ¬ ∃ u ∈ C.sched.inputVerts U,
      C.sched.gateGraph.ReachesTime C.sched.timeFn u (T : ℤ) Φ) :
    IsMeasurePrepare (C.encodedChannelGiven U enc Φ) := by
  have hlast := C.sched.activeSetU_last_eq_empty_of_not_reaches hnot
  have hinit : IsSplitPSD (C.sched.activeSetU U Φ 0) (C.encodedBellMat U enc) :=
    isSplitPSD_encodedBell U enc (fun q hq => (hinitU q hq).1)
      (C.sched.subset_activeSetU_zero U Φ)
  obtain ⟨β, _, WR, Wout, hWR, hWout, hEq⟩ :=
    C.evolveFromGiven_isSumKroneckerU U Φ hlast T 0 (by simp) [] hinit
  have hchoi : choiM (C.encodedChannelGivenLin U enc Φ) = ∑ b : β, WR b ⊗ₖ Wout b := by
    rw [encodedChannelGivenLin, C.choiM_comp_encodedEmbed, hEq]
  exact isMeasurePrepare_of_choiM_eq_sum_kronecker (C.encodedChannelGivenLin U enc Φ)
    (C.trace_encodedChannelGiven U enc henc hinitU Φ) WR Wout hWR hWout hchoi

open scoped Classical in
/-- **Encoded-input coupling theorem (Corollary `cor:memory`, `m`-qubit encoded inputs):**
for any subset `U ⊆ Q` of `m = U.card` physical qubits and any trace-preserving encoding map
`enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)`, the encoded storage channel satisfies
`Λ_T = (1 - δ_U) E + δ_U Λ'` where `δ_U` is the probability that the open cluster of at least
one input vertex in `inputVerts U` reaches time `T`, `E` is measure-and-prepare, and `Λ'` is
CPTP with `(entFid Λ').re ≤ 1`. -/
theorem encodedChannel_coupling (U : Finset Q)
    (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (henc : enc.IsTP)
    (hinitU : ∀ q, q ∉ U → IsState (C.initState q)) :
    let δ := ∑ Φ with (∃ u ∈ C.sched.inputVerts U,
      C.sched.gateGraph.ReachesTime C.sched.timeFn u (T : ℤ) Φ), faultWeight C.openProb Φ
    ∃ (E Λ' : M2 →ₗ[ℂ] M2),
      IsMeasurePrepare E ∧
      (choiM E).PosSemidef ∧ partialTraceRight (choiM E) = 1 ∧
      (choiM Λ').PosSemidef ∧ partialTraceRight (choiM Λ') = 1 ∧
      (entFid Λ').re ≤ 1 ∧
      C.encodedChannelLin U enc = ((1 - δ : ℝ) : ℂ) • E + (δ : ℂ) • Λ' := by
  intro δ
  set w := faultWeight C.openProb
  have hw := isLocalStochastic_faultWeight C.hopen0 C.hopen1
  let reach := univ.filter fun Φ : Finset (Fin T × Q) =>
    ∃ u ∈ C.sched.inputVerts U, C.sched.gateGraph.ReachesTime C.sched.timeFn u (T : ℤ) Φ
  let noreach := univ.filter fun Φ : Finset (Fin T × Q) =>
    ¬ ∃ u ∈ C.sched.inputVerts U, C.sched.gateGraph.ReachesTime C.sched.timeFn u (T : ℤ) Φ
  have hδ_eq : δ = ∑ Φ ∈ reach, w Φ := rfl
  have h1sub_eq : 1 - δ = ∑ Φ ∈ noreach, w Φ := by
    have hsplit : ∑ Φ ∈ reach, w Φ + ∑ Φ ∈ noreach, w Φ = ∑ Φ, w Φ :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    linarith [hw.sum_eq_one]
  have hδ0 : 0 ≤ δ := sum_nonneg fun Φ _ => hw.nonneg Φ
  have h1sub0 : 0 ≤ 1 - δ := h1sub_eq ▸ sum_nonneg fun Φ _ => hw.nonneg Φ
  let depZ : M2 →ₗ[ℂ] M2 :=
    { toFun := dephaseAxis 3
      map_add' := fun X Y => by
        simp only [dephaseAxis, Matrix.mul_add, Matrix.add_mul, smul_add]
        abel
      map_smul' := fun c X => by
        simp only [dephaseAxis, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, RingHom.id_apply]
        rw [smul_comm] }
  have hdepZ_eb : IsMeasurePrepare depZ := isMeasurePrepare_dephaseAxis 3 (by decide)
  have hdepZ_tp : ∀ ρ, (depZ ρ).trace = ρ.trace := fun ρ => by
    simp only [depZ, LinearMap.coe_mk, AddHom.coe_mk, dephaseAxis, trace_smul, trace_add,
      Matrix.trace_mul_cycle (pauli 3), pauli_mul_self, Matrix.one_mul, smul_eq_mul]
    ring
  have hdepZ_cp : (choiM depZ).PosSemidef := by
    obtain ⟨κ, _, F, σ, hF, _, hσ, hEq⟩ := hdepZ_eb
    have hch : choiM depZ = ∑ j : κ, (F j)ᵀ ⊗ₖ σ j := by
      ext ⟨i, a⟩ ⟨k, b⟩
      rw [choiM_apply, hEq]
      simp [Matrix.sum_apply, kroneckerMap_apply, trace_mul_single]
    rw [hch]
    exact Matrix.posSemidef_sum _ fun j _ => (hF j).transpose.kronecker (hσ j).1
  have hid_cp : (choiM (LinearMap.id : M2 →ₗ[ℂ] M2)).PosSemidef := by
    have hch : choiM (LinearMap.id : M2 →ₗ[ℂ] M2) = Matrix.vecMulVec bellVec (star bellVec) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [choiM_apply, Matrix.single, Matrix.vecMulVec_apply, bellVec]
      split_ifs <;> simp_all
    rw [hch]
    exact Matrix.posSemidef_vecMulVec_self_star bellVec
  let E : M2 →ₗ[ℂ] M2 :=
    if h : 1 - δ = 0 then depZ
    else (((1 - δ)⁻¹ : ℝ) : ℂ) • ∑ Φ ∈ noreach, (w Φ : ℂ) • C.encodedChannelGivenLin U enc Φ
  let Λ' : M2 →ₗ[ℂ] M2 :=
    if h : δ = 0 then LinearMap.id
    else ((δ⁻¹ : ℝ) : ℂ) • ∑ Φ ∈ reach, (w Φ : ℂ) • C.encodedChannelGivenLin U enc Φ
  have hE_eb : IsMeasurePrepare E := by
    by_cases h : 1 - δ = 0
    · simpa [E, h] using hdepZ_eb
    · simp only [E, h, ↓reduceDIte]
      have hpos : 0 < 1 - δ := lt_of_le_of_ne h1sub0 (Ne.symm h)
      have hfun :
          (⇑((((1 - δ)⁻¹ : ℝ) : ℂ) •
            ∑ Φ ∈ noreach, (w Φ : ℂ) • C.encodedChannelGivenLin U enc Φ)) =
          fun ρ => ∑ Φ ∈ noreach,
            (((1 - δ)⁻¹ * w Φ : ℝ) : ℂ) • C.encodedChannelGiven U enc Φ ρ := by
        funext ρ
        simp only [LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum, smul_smul,
          encodedChannelGiven]
        refine sum_congr rfl fun Φ _ => by push_cast; rfl
      rw [hfun]
      refine isMeasurePrepare_sum noreach (fun Φ => (1 - δ)⁻¹ * w Φ)
        (fun Φ _ => mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (hw.nonneg Φ)) ?_
        (C.encodedChannelGiven U enc) (fun Φ hΦ =>
          C.encodedChannelGiven_isMeasurePrepare_of_not_reaches U enc henc hinitU
            (mem_filter.mp hΦ).2)
      rw [← Finset.mul_sum, ← h1sub_eq, inv_mul_cancel₀ h]
  have hE_cp : (choiM E).PosSemidef := by
    by_cases h : 1 - δ = 0
    · simpa [E, h] using hdepZ_cp
    · simp only [E, h, ↓reduceDIte]
      have hpos : 0 < 1 - δ := lt_of_le_of_ne h1sub0 (Ne.symm h)
      have hch :
          choiM (⇑((((1 - δ)⁻¹ : ℝ) : ℂ) •
            ∑ Φ ∈ noreach, (w Φ : ℂ) • C.encodedChannelGivenLin U enc Φ)) =
          (((1 - δ)⁻¹ : ℝ) : ℂ) •
            ∑ Φ ∈ noreach, (w Φ : ℂ) • choiM (C.encodedChannelGiven U enc Φ) := by
        ext p q
        simp [choiM_apply, encodedChannelGiven]
      rw [hch]
      exact (Matrix.posSemidef_sum _ fun Φ _ =>
        (C.choiM_encodedChannelGiven_posSemidef U enc hinitU Φ).smul
          (Complex.zero_le_real.mpr (hw.nonneg Φ))).smul
        (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hpos)))
  have hE_tp : ∀ ρ, (E ρ).trace = ρ.trace := fun ρ => by
    by_cases h : 1 - δ = 0
    · simpa [E, h] using hdepZ_tp ρ
    · simp only [E, h, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sum_apply, trace_smul,
        trace_sum, smul_eq_mul]
      have h1 : ∀ Φ ∈ noreach, (C.encodedChannelGivenLin U enc Φ ρ).trace = ρ.trace :=
        fun Φ _ => C.trace_encodedChannelGiven U enc henc hinitU Φ ρ
      rw [sum_congr rfl fun Φ hΦ => by rw [h1 Φ hΦ], ← Finset.sum_mul, ← Complex.ofReal_sum,
        ← h1sub_eq, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one,
        one_mul]
  have hΛ'_cp : (choiM Λ').PosSemidef := by
    by_cases h : δ = 0
    · simpa [Λ', h] using hid_cp
    · simp only [Λ', h, ↓reduceDIte]
      have hpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm h)
      have hch :
          choiM (⇑(((δ⁻¹ : ℝ) : ℂ) •
            ∑ Φ ∈ reach, (w Φ : ℂ) • C.encodedChannelGivenLin U enc Φ)) =
          ((δ⁻¹ : ℝ) : ℂ) •
            ∑ Φ ∈ reach, (w Φ : ℂ) • choiM (C.encodedChannelGiven U enc Φ) := by
        ext p q
        simp [choiM_apply, encodedChannelGiven]
      rw [hch]
      exact (Matrix.posSemidef_sum _ fun Φ _ =>
        (C.choiM_encodedChannelGiven_posSemidef U enc hinitU Φ).smul
          (Complex.zero_le_real.mpr (hw.nonneg Φ))).smul
        (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hpos)))
  have hΛ'_tp : ∀ ρ, (Λ' ρ).trace = ρ.trace := fun ρ => by
    by_cases h : δ = 0
    · simp [Λ', h]
    · simp only [Λ', h, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sum_apply, trace_smul,
        trace_sum, smul_eq_mul]
      have h1 : ∀ Φ ∈ reach, (C.encodedChannelGivenLin U enc Φ ρ).trace = ρ.trace :=
        fun Φ _ => C.trace_encodedChannelGiven U enc henc hinitU Φ ρ
      rw [sum_congr rfl fun Φ hΦ => by rw [h1 Φ hΦ], ← Finset.sum_mul, ← Complex.ofReal_sum,
        ← hδ_eq, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one,
        one_mul]
  have hΛ'_fid : (entFid Λ').re ≤ 1 := by
    have hpt : partialTraceRight (choiM Λ') = 1 := partialTraceRight_choiM hΛ'_tp
    have htr : (choiM Λ').trace = 2 := by
      calc (choiM Λ').trace = (partialTraceRight (choiM Λ')).trace := by
            simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, partialTraceRight_apply]
        _ = (1 : M2).trace := by rw [hpt]
        _ = 2 := by simp [Matrix.trace]
    exact re_entFid_le_one_of_choiM hΛ'_cp htr
  have hmix : C.encodedChannelLin U enc = ((1 - δ : ℝ) : ℂ) • E + (δ : ℂ) • Λ' := by
    rw [C.encodedChannelLin_eq_sum_faultWeight U enc,
      ← Finset.sum_filter_add_sum_filter_not univ
        (fun Φ : Finset (Fin T × Q) =>
          ∃ u ∈ C.sched.inputVerts U, C.sched.gateGraph.ReachesTime C.sched.timeFn u (T : ℤ) Φ)]
    rw [add_comm]
    congr 1
    · by_cases h : 1 - δ = 0
      · have h0 : ∀ Φ ∈ noreach, w Φ = 0 := fun Φ hΦ =>
          (Finset.sum_eq_zero_iff_of_nonneg fun Ψ _ => hw.nonneg Ψ).mp
            (h1sub_eq.symm.trans h) Φ hΦ
        have hzero : ∑ Φ ∈ noreach, (w Φ : ℂ) • C.encodedChannelGivenLin U enc Φ = 0 :=
          Finset.sum_eq_zero fun Φ hΦ => by simp [h0 Φ hΦ]
        rw [h, Complex.ofReal_zero, zero_smul]
        exact hzero
      · simp only [E, h, ↓reduceDIte, smul_smul]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]
    · by_cases h : δ = 0
      · have h0 : ∀ Φ ∈ reach, w Φ = 0 := fun Φ hΦ =>
          (Finset.sum_eq_zero_iff_of_nonneg fun Ψ _ => hw.nonneg Ψ).mp
            (hδ_eq.symm.trans h) Φ hΦ
        have hzero : ∑ Φ ∈ reach, (w Φ : ℂ) • C.encodedChannelGivenLin U enc Φ = 0 :=
          Finset.sum_eq_zero fun Φ hΦ => by simp [h0 Φ hΦ]
        rw [h, Complex.ofReal_zero, zero_smul]
        exact hzero
      · simp only [Λ', h, ↓reduceDIte, smul_smul]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]
  exact ⟨E, Λ', hE_eb, hE_cp, partialTraceRight_choiM hE_tp, hΛ'_cp,
    partialTraceRight_choiM hΛ'_tp, hΛ'_fid, hmix⟩

open scoped Classical in
/-- Helper bound on the multi-vertex reach probability `δ_U` for `k`-qubit gates. -/
private theorem encoded_reach_prob_le {n k : ℕ} (C : FixedScheduleCircuit Q (n + 1)) (hk : 1 ≤ k)
    (hdeg : ∀ t g, (univ.filter fun q : Q => C.sched.gate t q = g).card ≤ k)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ e, C.openProb e ≤ a) (U : Finset Q) :
    (∑ Φ with (∃ u ∈ C.sched.inputVerts U,
        C.sched.gateGraph.ReachesTime C.sched.timeFn u ((n + 1 : ℕ) : ℤ) Φ),
        faultWeight C.openProb Φ) ≤
      (U.card : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1)) := by
  classical
  have hw_open := isLocalStochastic_faultWeight C.hopen0 C.hopen1
  have hw : IsLocalStochastic (faultWeight C.openProb) (fun _ => a) :=
    ⟨hw_open.nonneg, hw_open.sum_eq_one, fun S =>
      (hw_open.sum_superset_le S).trans
        (Finset.prod_le_prod₀ (fun e _ => C.hopen0 e) (fun e _ => ha e))⟩
  have h1 := C.sched.gateGraph.prob_reach_set_le ha0 hw (D := 2 * k)
    (C.sched.card_incSet_gateGraph_le hdeg) C.sched.timeLipschitz_gateGraph
    (C.sched.inputVerts U) (T₀ := 0) (fun u hu => C.sched.timeFn_eq_zero_of_mem_inputVerts hu) n
  simp only [zero_add] at h1
  have hcard : ((C.sched.inputVerts U).card : ℝ) ≤ (U.card : ℝ) :=
    Nat.cast_le.mpr (C.sched.card_inputVerts_le U)
  have hnonneg : 0 ≤ (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have h2k : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
    positivity
  have hcast : (((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) - 1) ^ n * a ^ (n + 1)) =
      (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1) := by
    push_cast; rfl
  rw [hcast] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hcard hnonneg)

/-- **Unconditional `m`-qubit encoded entanglement-fidelity bound (Corollary `cor:memory`):**
for any logical qubit encoded into `m = U.card` physical qubits at time `0`,
`F_e(Λ_{n+1}) ≤ 1 / 2 + (1 / 2) * m * 2 k * (2 k - 1)^n * a^(n + 1)`. -/
theorem encodedChannel_re_entFid_le {n k : ℕ} (C : FixedScheduleCircuit Q (n + 1)) (hk : 1 ≤ k)
    (hdeg : ∀ t g, (univ.filter fun q : Q => C.sched.gate t q = g).card ≤ k)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ e, C.openProb e ≤ a)
    (U : Finset Q) (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (henc : enc.IsTP)
    (hinitU : ∀ q, q ∉ U → IsState (C.initState q)) :
    (entFid (C.encodedChannel U enc)).re ≤
      1 / 2 + (1 / 2) *
        ((U.card : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1))) := by
  classical
  have hw_open := isLocalStochastic_faultWeight C.hopen0 C.hopen1
  obtain ⟨E, Λ', hE, _, _, _, _, hΛ'fid, hmix⟩ :=
    C.encodedChannel_coupling U enc henc hinitU
  set δ := ∑ Φ with (∃ u ∈ C.sched.inputVerts U,
    C.sched.gateGraph.ReachesTime C.sched.timeFn u ((n + 1 : ℕ) : ℤ) Φ),
    faultWeight C.openProb Φ
  have hδ0 : 0 ≤ δ := sum_nonneg fun Φ _ => hw_open.nonneg Φ
  have hδ1 : δ ≤ 1 := by
    have hle := Finset.sum_le_univ_sum_of_nonneg (f := faultWeight C.openProb) hw_open.nonneg
      (s := univ.filter fun Φ : Finset (Fin (n + 1) × Q) =>
        ∃ u ∈ C.sched.inputVerts U,
          C.sched.gateGraph.ReachesTime C.sched.timeFn u ((n + 1 : ℕ) : ℤ) Φ)
    linarith [hw_open.sum_eq_one]
  have hchan : C.encodedChannel U enc = fun ρ => ((1 - δ : ℝ) : ℂ) • E ρ + (δ : ℂ) • Λ' ρ := by
    funext ρ
    have h := LinearMap.congr_fun hmix ρ
    simpa only [encodedChannel, LinearMap.add_apply, LinearMap.smul_apply] using h
  have hfid : (entFid (C.encodedChannel U enc)).re ≤ 1 / 2 + δ / 2 := by
    rw [hchan]
    exact re_entFid_mixture_le hE hΛ'fid hδ0 hδ1
  have hδle : δ ≤ (U.card : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1)) := by
    convert C.encoded_reach_prob_le hk hdeg ha0 ha U
  linarith

/-- **Unconditional `m`-qubit encoded average-fidelity bound (Corollary `cor:memory`):**
`F_avg(Λ_{n+1}) ≤ 2 / 3 + (1 / 3) * m * 2 k * (2 k - 1)^n * a^(n + 1)`. -/
theorem encodedChannel_avgFid_le {n k : ℕ} (C : FixedScheduleCircuit Q (n + 1)) (hk : 1 ≤ k)
    (hdeg : ∀ t g, (univ.filter fun q : Q => C.sched.gate t q = g).card ≤ k)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ e, C.openProb e ≤ a)
    (U : Finset Q) (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (henc : enc.IsTP)
    (hinitU : ∀ q, q ∉ U → IsState (C.initState q)) :
    avgFid (C.encodedChannel U enc) ≤
      2 / 3 + (1 / 3) *
        ((U.card : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1))) := by
  have h := C.encodedChannel_re_entFid_le hk hdeg ha0 ha U enc henc hinitU
  unfold avgFid
  linarith

/-- **Unconditional `m`-qubit encoded diamond-norm bound (Corollary `cor:memory`):**
`Λ_{n+1}` lies within diamond distance `2 * m * 2 k * (2 k - 1)^n * a^(n + 1)` of an
entanglement-breaking channel `E`. -/
theorem encodedChannel_exists_diamondNorm_sub_eb_le {n k : ℕ}
    (C : FixedScheduleCircuit Q (n + 1)) (hk : 1 ≤ k)
    (hdeg : ∀ t g, (univ.filter fun q : Q => C.sched.gate t q = g).card ≤ k)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ e, C.openProb e ≤ a)
    (U : Finset Q) (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (henc : enc.IsTP)
    (hinitU : ∀ q, q ∉ U → IsState (C.initState q)) :
    ∃ (KE : KrausFamily (Fin 2) (Fin 2)),
      KE.IsTP ∧ IsMeasurePrepare KE.map ∧
      IndependentNoise.diamondNorm (C.encodedChannelLin U enc - KE.map) ≤
        2 * ((U.card : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1))) := by
  classical
  have hw_open := isLocalStochastic_faultWeight C.hopen0 C.hopen1
  obtain ⟨E, Λ', hE_eb, hE_cp, hE_tp, hΛ'_cp, hΛ'_tp, _, hmix⟩ :=
    C.encodedChannel_coupling U enc henc hinitU
  obtain ⟨KE, hKE_tp, hKE_eq⟩ := exists_krausFamily_of_choiM E hE_cp hE_tp
  obtain ⟨KΛ, hKΛ_tp, hKΛ_eq⟩ := exists_krausFamily_of_choiM Λ' hΛ'_cp hΛ'_tp
  set δ := ∑ Φ with (∃ u ∈ C.sched.inputVerts U,
    C.sched.gateGraph.ReachesTime C.sched.timeFn u ((n + 1 : ℕ) : ℤ) Φ),
    faultWeight C.openProb Φ
  have hδ0 : 0 ≤ δ := sum_nonneg fun Φ _ => hw_open.nonneg Φ
  have hδle : δ ≤ (U.card : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1)) := by
    convert C.encoded_reach_prob_le hk hdeg ha0 ha U
  refine ⟨KE, hKE_tp, hKE_eq.symm ▸ hE_eb, ?_⟩
  have hdn := diamondNorm_mixture_sub_le (Λ := C.encodedChannelLin U enc) hKE_tp hKΛ_tp hδ0
    (by rw [hmix, hKE_eq, hKΛ_eq])
  linarith

/-- **Logarithmic survival-time bound (Corollary `cor:memory`, displayed inequality):**
in a fixed-schedule circuit of `k`-qubit instruments (`k ≥ 1`) with `(2 k - 1) * a < 1`, if a
logical qubit encoded into `m = U.card` physical qubits survives `T = n + 1` steps with
entanglement fidelity `F_e(Λ_T) > 1 / 2 + ε` (`ε > 0`), then
`T ≤ log (2 k m / ε) / log (1 / ((2 k - 1) * a))`. -/
theorem encodedChannel_survivalTime_le {n k : ℕ} (C : FixedScheduleCircuit Q (n + 1)) (hk : 1 ≤ k)
    (hdeg : ∀ t g, (univ.filter fun q : Q => C.sched.gate t q = g).card ≤ k)
    {a ε : ℝ} (ha0 : 0 ≤ a) (ha : ∀ e, C.openProb e ≤ a)
    (hsub : (2 * (k : ℝ) - 1) * a < 1) (hε : 0 < ε)
    (U : Finset Q) (enc : KrausFamily (Fin 2) ({q // q ∈ U} → Fin 2)) (henc : enc.IsTP)
    (hinitU : ∀ q, q ∉ U → IsState (C.initState q))
    (hsurv : 1 / 2 + ε < (entFid (C.encodedChannel U enc)).re) :
    ((n + 1 : ℕ) : ℝ) ≤
      Real.log (2 * (k : ℝ) * (U.card : ℝ) / ε) /
        Real.log (1 / ((2 * (k : ℝ) - 1) * a)) := by
  have hfid := C.encodedChannel_re_entFid_le hk hdeg ha0 ha U enc henc hinitU
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hDpos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hDge1 : (1 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
  have hεlt : ε < (U.card : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1)) := by
    have hhalf : ε < (1 / 2) *
        ((U.card : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1))) := by linarith
    have hnonneg :
        0 ≤ (U.card : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1)) := by
      positivity
    linarith
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha0 with rfl | hpos
    · simp at hεlt; linarith
    · exact hpos
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    by_contra hle
    have h0 : (U.card : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hεlt
    linarith
  have hr_pos : 0 < (2 * (k : ℝ) - 1) * a := mul_pos hDpos ha_pos
  have hinv_gt1 : 1 < 1 / ((2 * (k : ℝ) - 1) * a) := (one_lt_div hr_pos).mpr hsub
  have hlog_pos : 0 < Real.log (1 / ((2 * (k : ℝ) - 1) * a)) := Real.log_pos hinv_gt1
  have hpow_le : (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1) ≤ ((2 * (k : ℝ) - 1) * a) ^ (n + 1) := by
    rw [mul_pow, pow_succ (2 * (k : ℝ) - 1) n]
    have h1 : (2 * (k : ℝ) - 1) ^ n ≤ (2 * (k : ℝ) - 1) ^ n * (2 * (k : ℝ) - 1) :=
      le_mul_of_one_le_right (pow_nonneg (le_of_lt hDpos) n) hDge1
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg ha0 (n + 1))
  have hεle : ε < (2 * (k : ℝ) * (U.card : ℝ)) * ((2 * (k : ℝ) - 1) * a) ^ (n + 1) := by
    have hmul :
        (U.card : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1)) ≤
          (2 * (k : ℝ) * (U.card : ℝ)) * ((2 * (k : ℝ) - 1) * a) ^ (n + 1) := by
      calc (U.card : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) ^ n * a ^ (n + 1))
          = (2 * (k : ℝ) * (U.card : ℝ)) * ((2 * (k : ℝ) - 1) ^ n * a ^ (n + 1)) := by ring
        _ ≤ (2 * (k : ℝ) * (U.card : ℝ)) * ((2 * (k : ℝ) - 1) * a) ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact lt_of_lt_of_le hεlt hmul
  have hinv_pow :
      (1 / ((2 * (k : ℝ) - 1) * a)) ^ (n + 1) ≤ 2 * (k : ℝ) * (U.card : ℝ) / ε := by
    rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ (pow_pos hr_pos (n + 1)) hε]
    linarith
  have hlog_le :
      ((n + 1 : ℕ) : ℝ) * Real.log (1 / ((2 * (k : ℝ) - 1) * a)) ≤
        Real.log (2 * (k : ℝ) * (U.card : ℝ) / ε) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (div_pos one_pos hr_pos) (n + 1)) hinv_pow
  exact (le_div_iff₀ hlog_pos).mpr hlog_le

end FixedScheduleCircuit

end EncodedInput

end PercolationUpperBound
