/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerChecks
import FTQCLean.Stabilizer.QuantumTannerSingleShotMemory

/-!
# Single-shot decoding of quantum Tanner codes from measured syndrome bits

The single-shot theorems model syndrome noise as words `η v` added to the local views at the
check vertices. Physically, the syndrome is read from the measured outcomes of the checks, the
rows of the check matrix `QuantumTanner.hZ`: one bit per vertex `v` of type `10` or `01` and
basis vector `b_i` of `P = C_A^⊥ ⊗ C_B^⊥`. A fault flips some of these bits.

The measured bits at a vertex determine the local syndrome: they are the pairings of the local
view with the basis of `P`, and the local syndrome is the local view modulo `P^⊥ = C_A ⊗ F + F ⊗
C_B`. Fix vectors `u_i` with `b_j · u_i = δ_ij` (`QuantumTanner.dualVec`, from extending the
coordinate functionals of the basis). The decoder reads the bits `σ_v` at `v` as the local
syndrome of `Σ_i σ_v(i) u_i` (`QuantumTanner.measSyn`). Flipping the bits `ζ` then adds the
word `Σ_i ζ_v(i) u_i` to the local view (`QuantumTanner.measSyn_hZ_add`). This word has weight
at most `|A| |B|` per flipped bit (`QuantumTanner.noiseWt_liftNoise_le`).

So the single-shot memory holds with faults on qubits and on measured bits. A round with at
most `k` faults has data errors and syndrome noise of total weight at most `|A| |B| k`.

## Main results

* `QuantumTanner.pairing`, `QuantumTanner.lift`, `QuantumTanner.pairing_lift`,
  `QuantumTanner.add_lift_pairing_mem_dual`: the dual basis of a local code.
* `QuantumTanner.hZ_mulVec_apply`: the measured bits are the pairings of the local views.
* `QuantumTanner.measSyn_hZ_add`: noisy measured bits give the noisy local syndromes.
* `QuantumTanner.singleShot_memory_measured_of_faults`,
  `QuantumTanner.singleShot_memory_measured_stochastic`: the bit-flip memory with faults on
  qubits and measured bits.
-/

open Finset LinearCode Matrix

namespace QuantumTanner

/-! ### The dual basis of a local code -/

section Local

variable {ι : Type*} [Fintype ι] (P : LinearCode F2 ι)

/-- The basis vectors of `P`. -/
noncomputable def bvec (i : Fin (Module.finrank F2 P)) : ι → F2 :=
  (Module.finBasis F2 P i : P)

/-- The pairings of a word with the basis vectors of `P`: the measured bits. -/
noncomputable def pairing : (ι → F2) →ₗ[F2] (Fin (Module.finrank F2 P) → F2) where
  toFun c i := bvec P i ⬝ᵥ c
  map_add' x y := by funext i; simp [dotProduct_add]
  map_smul' a x := by funext i; simp [dotProduct_smul]

theorem pairing_apply (c : ι → F2) (i : Fin (Module.finrank F2 P)) :
    pairing P c i = bvec P i ⬝ᵥ c :=
  rfl

theorem exists_dualVec (i : Fin (Module.finrank F2 P)) :
    ∃ u : ι → F2, ∀ j, bvec P j ⬝ᵥ u = if i = j then 1 else 0 := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.finBasis F2 P).coord i)
  refine ⟨fun k => g fun j => if k = j then 1 else 0, fun j => ?_⟩
  have h1 : g (bvec P j) = if i = j then 1 else 0 := by
    have := congrArg (fun f => f (Module.finBasis F2 P j)) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [bvec, this, (Module.finBasis F2 P).coord_apply, (Module.finBasis F2 P).repr_self,
      Finsupp.single_apply]
    by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]
  rw [← h1, LinearMap.pi_apply_eq_sum_univ g (bvec P j)]
  simp [dotProduct]

/-- The dual basis: `b_j · u_i = δ_ij`. -/
noncomputable def dualVec (i : Fin (Module.finrank F2 P)) : ι → F2 :=
  (exists_dualVec P i).choose

theorem bvec_dotProduct_dualVec (i j : Fin (Module.finrank F2 P)) :
    bvec P j ⬝ᵥ dualVec P i = if i = j then 1 else 0 :=
  (exists_dualVec P i).choose_spec j

/-- The word read from measured bits: `Σ_i σ(i) u_i`. -/
noncomputable def lift (σ : Fin (Module.finrank F2 P) → F2) : ι → F2 :=
  ∑ i, σ i • dualVec P i

theorem lift_add (σ τ : Fin (Module.finrank F2 P) → F2) :
    lift P (σ + τ) = lift P σ + lift P τ := by
  simp [lift, add_smul, Finset.sum_add_distrib]

theorem pairing_lift (σ : Fin (Module.finrank F2 P) → F2) : pairing P (lift P σ) = σ := by
  funext j
  simp [pairing_apply, lift, dotProduct_sum, dotProduct_smul, bvec_dotProduct_dualVec]

/-- A word whose pairings all vanish lies in `P^⊥`. -/
theorem mem_dual_of_pairing_eq_zero {x : ι → F2} (hx : pairing P x = 0) : x ∈ P.dual := by
  refine mem_dual.2 fun y hy => ?_
  have hy' : y = ∑ j, (Module.finBasis F2 P).repr ⟨y, hy⟩ j • bvec P j := by
    have := (Module.finBasis F2 P).sum_repr ⟨y, hy⟩
    have h2 := congrArg Subtype.val this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  rw [hy', sum_dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_dotProduct, ← pairing_apply, hx, Pi.zero_apply, smul_zero]

/-- A word and the word read from its own pairings agree modulo `P^⊥`. -/
theorem add_lift_pairing_mem_dual (c : ι → F2) : c + lift P (pairing P c) ∈ P.dual := by
  refine mem_dual_of_pairing_eq_zero P ?_
  rw [map_add, pairing_lift]
  exact F2.vec_add_self _

theorem hammingNorm_lift_le (σ : Fin (Module.finrank F2 P) → F2) :
    hammingNorm (lift P σ) ≤ hammingNorm σ * Fintype.card ι := by
  classical
  have hσ : lift P σ = ∑ i ∈ Finset.univ.filter (σ · ≠ 0), dualVec P i := by
    rw [lift, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : σ i = 0
    · simp [h]
    · have h1 : σ i = 1 := (by decide : ∀ a : F2, a ≠ 0 → a = 1) _ h
      simp [h1]
  rw [hσ]
  calc hammingNorm (∑ i ∈ Finset.univ.filter (σ · ≠ 0), dualVec P i)
      ≤ ∑ i ∈ Finset.univ.filter (σ · ≠ 0), hammingNorm (dualVec P i) := by
        induction (Finset.univ.filter (σ · ≠ 0)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)
    _ ≤ ∑ _i ∈ Finset.univ.filter (σ · ≠ 0), Fintype.card ι :=
        Finset.sum_le_sum fun i _ => by
          unfold hammingNorm; exact Finset.card_le_univ _
    _ = hammingNorm σ * Fintype.card ι := by
        rw [Finset.sum_const, smul_eq_mul]
        rfl

end Local

/-! ### Measured syndromes -/

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

variable (CA CB) in
/-- The checked local code `P = C_A^⊥ ⊗ C_B^⊥` of the `Z`-checks. -/
noncomputable abbrev zLoc : LinearCode F2 (A × B) := productCode CA.dual CB.dual

variable (CA CB) in
/-- The measured bits of the `Z`-checks. -/
abbrev ZRow := (Bool × G) × Fin (Module.finrank F2 (zLoc CA CB))

omit [Group G] in
theorem sum_hammingNorm_curry {V I : Type*} [Fintype V] [Fintype I] (ζ : V × I → F2) :
    ∑ v, hammingNorm (fun i => ζ (v, i)) = hammingNorm ζ := by
  classical
  have h1 : hammingNorm ζ = ∑ r : V × I, if ζ r ≠ 0 then 1 else 0 := Finset.card_filter _ _
  have h2 : ∀ v, hammingNorm (fun i => ζ (v, i)) = ∑ i : I, if ζ (v, i) ≠ 0 then 1 else 0 :=
    fun v => Finset.card_filter _ _
  rw [h1, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => h2 v

/-- **The measured bits are the pairings of the local views** with the basis of `P`. -/
theorem hZ_mulVec_apply (e : Sq A B → F2) (v : Bool × G)
    (i : Fin (Module.finrank F2 (zLoc CA CB))) :
    (hZ CA CB *ᵥ e) (v, i) = pairing (zLoc CA CB) (chkView e v) i := by
  rw [pairing_apply]
  change (hZ CA CB).row (v, i) ⬝ᵥ e = _
  rw [chkMat_row]
  rcases v with ⟨_ | _, h⟩
  · exact place_dotProduct isChart_10 h _ e
  · exact place_dotProduct isChart_01 h _ e

variable (CA CB) in
/-- **The decoder's reading of measured bits**: the local syndrome of `Σ_i σ_v(i) u_i`. -/
noncomputable def measSyn (σ : ZRow CA CB → F2) (v : Bool × G) : LocSyn CA CB :=
  Submodule.Quotient.mk (lift (zLoc CA CB) fun i => σ (v, i))

variable (CA CB) in
/-- The syndrome noise of flipped measured bits: `Σ_i ζ_v(i) u_i` at each vertex. -/
noncomputable def liftNoise (ζ : ZRow CA CB → F2) (v : Bool × G) : A × B → F2 :=
  lift (zLoc CA CB) fun i => ζ (v, i)

/-- **Noisy measured bits give noisy local syndromes.** -/
theorem measSyn_hZ_add (e : Sq A B → F2) (ζ : ZRow CA CB → F2) :
    measSyn CA CB (hZ CA CB *ᵥ e + ζ) = noisySyn CA CB e (liftNoise CA CB ζ) := by
  funext v
  simp only [measSyn, noisySyn, liftNoise]
  rw [Submodule.Quotient.eq]
  have hfun : (fun i => (hZ CA CB *ᵥ e + ζ) (v, i)) =
      pairing (zLoc CA CB) (chkView e v) + fun i => ζ (v, i) := by
    funext i
    simp only [Pi.add_apply, hZ_mulVec_apply]
  rw [hfun, lift_add]
  have : lift (zLoc CA CB) (pairing (zLoc CA CB) (chkView e v)) +
      lift (zLoc CA CB) (fun i => ζ (v, i)) -
      (chkView e v + lift (zLoc CA CB) fun i => ζ (v, i)) =
      chkView e v + lift (zLoc CA CB) (pairing (zLoc CA CB) (chkView e v)) := by
    rw [sub_eq_iff_eq_add]
    rw [show chkView e v + lift (zLoc CA CB) (pairing (zLoc CA CB) (chkView e v)) +
        (chkView e v + lift (zLoc CA CB) fun i => ζ (v, i)) =
        lift (zLoc CA CB) (pairing (zLoc CA CB) (chkView e v)) +
        lift (zLoc CA CB) (fun i => ζ (v, i)) + (chkView e v + chkView e v) by abel,
      F2.vec_add_self, add_zero]
  rw [this, dualTensor_eq_dual_productCode]
  exact add_lift_pairing_mem_dual _ _

omit [Group G] [DecidableEq G] in
/-- The syndrome noise of flipped measured bits has weight at most `|A| |B|` per flipped bit. -/
theorem noiseWt_liftNoise_le (ζ : ZRow CA CB → F2) :
    noiseWt (liftNoise CA CB ζ) ≤ A.card * B.card * hammingNorm ζ := by
  rw [noiseWt, ← sum_hammingNorm_curry, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have := hammingNorm_lift_le (zLoc CA CB) fun i => ζ (v, i)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at this
  exact this.trans (le_of_eq (Nat.mul_comm _ _))

/-! ### The memory with faults on qubits and measured bits -/

/-- **A single-shot memory read from measured bits.** In round `t` the decoder reads the noisy
measured bits `hZ x t + ζ t`. If every round has `|f t| + |A| |B| |ζ t| ≤ k`, then after `T`
rounds a final noiseless round returns the state to the code space without a logical error. -/
theorem singleShot_memory_measured_of_faults {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dX : ℝ} (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX →
      x ∈ (code CA CB).C_X)
    (T : ℕ) (x : ℕ → Sq A B → F2) (ζ : ℕ → ZRow CA CB → F2) (f : ℕ → Sq A B → F2)
    (Lf : ℕ → Lines CA CB)
    (hreach : ∀ t < T, Relation.ReflTransGen
      (Step CA CB (mismatch CA CB (measSyn CA CB (hZ CA CB *ᵥ x t + ζ t))) ε ρ)
      (Lines.zero CA CB) (Lf t))
    (hfinal : ∀ t < T, ∀ L',
      ¬ Step CA CB (mismatch CA CB (measSyn CA CB (hZ CA CB *ᵥ x t + ζ t))) ε ρ (Lf t) L')
    (hx : ∀ t < T,
      x (t + 1) = x t + output CA CB (measSyn CA CB (hZ CA CB *ᵥ x t + ζ t)) (Lf t) + f t)
    {b k : ℝ} (hx0 : (hammingNorm (x 0) : ℝ) ≤ b)
    (hfault : ∀ t < T, (hammingNorm (f t) : ℝ) + Δ ^ 2 * hammingNorm (ζ t) ≤ k)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * δ * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k < dX)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dX)
    (LF : Lines CA CB)
    (hreachF : Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB (x T))) ε ρ)
      (Lines.zero CA CB) LF)
    (hfinalF : ∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB (x T))) ε ρ LF L') :
    x T + output CA CB (locSyn CA CB (x T)) LF ∈ (code CA CB).C_X := by
  simp only [measSyn_hZ_add] at hreach hfinal hx
  refine singleShot_memory_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA
    hlB hspA hspB hαL hαδ hbig hdist T x (fun t => liftNoise CA CB (ζ t)) f Lf hreach hfinal hx
    hx0 (fun t ht => ?_) hbk hn1 hn2 hX hb1 hb2 hbX LF hreachF hfinalF
  have h1 := noiseWt_liftNoise_le (CA := CA) (CB := CB) (ζ t)
  rw [hA, hB] at h1
  have h2 : (noiseWt (liftNoise CA CB (ζ t)) : ℝ) ≤ Δ ^ 2 * hammingNorm (ζ t) := by
    rw [sq]; exact_mod_cast h1
  linarith [hfault t ht]

variable (CA CB) in
/-- The locations of a round read from measured bits: a qubit, for a data error, or a measured
bit, for a measurement error. -/
abbrev RoundLocM := Sq A B ⊕ ZRow CA CB

omit [Group G] [DecidableEq G] in
/-- Errors supported on the faults of round `t` have total weight at most the number of faults of
that round. -/
theorem hammingNorm_add_hammingNorm_le {T : ℕ} (Φ : Finset (Fin T × RoundLocM CA CB))
    (t : Fin T) (f : Sq A B → F2) (ζ : ZRow CA CB → F2)
    (hf : ∀ q, f q ≠ 0 → (t, Sum.inl q) ∈ Φ) (hζ : ∀ r, ζ r ≠ 0 → (t, Sum.inr r) ∈ Φ) :
    hammingNorm f + hammingNorm ζ ≤ #(Φ.filter (·.1 = t)) := by
  classical
  set S1 : Finset (Sq A B) := {q | f q ≠ 0}
  set S2 : Finset (ZRow CA CB) := {r | ζ r ≠ 0}
  let e1 : Sq A B ↪ Fin T × RoundLocM CA CB :=
    ⟨fun q => (t, Sum.inl q), fun a b h => by simpa using h⟩
  let e2 : ZRow CA CB ↪ Fin T × RoundLocM CA CB :=
    ⟨fun r => (t, Sum.inr r), fun a b h => by simpa using h⟩
  have hsub : S1.map e1 ∪ S2.map e2 ⊆ Φ.filter (·.1 = t) := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨hf q (Finset.mem_filter.1 hq).2, rfl⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨hζ r (Finset.mem_filter.1 hr).2, rfl⟩
  have hdisj : Disjoint (S1.map e1) (S2.map e2) := by
    refine Finset.disjoint_left.2 fun z hz1 hz2 => ?_
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hz1
    obtain ⟨r, -, h⟩ := Finset.mem_map.1 hz2
    have h' : ((t, Sum.inr r) : Fin T × RoundLocM CA CB) = (t, Sum.inl q) := h
    simp at h'
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at this
  exact this

omit [Group G] [DecidableEq G] in
/-- A round has at most `3 |G| Δ²` locations. -/
theorem card_roundLocM_le (hA : A.card = Δ) (hB : B.card = Δ) :
    Fintype.card (RoundLocM CA CB) ≤ 3 * Fintype.card G * Δ ^ 2 := by
  have hP : Module.finrank F2 (zLoc CA CB) ≤ Δ ^ 2 := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, hA, hB, sq]
  simp only [RoundLocM, ZRow, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, hA, hB,
    Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (Fintype.card G)]

/-- **A single-shot memory read from measured bits, under local stochastic noise.** Faults on
the qubits and measured bits of `T` rounds are drawn from a local stochastic distribution of
rate `p` with `2 e (3 |G| Δ²) p ≤ k + 1`. The fault paths with more than `k` faults in some round
have probability at most `T · 2^{-(k+1)}`. On every other fault path, for any data errors and
measurement errors supported on the faults and any decoder runs, the final noiseless round returns
the state to the code space without a logical error. The smallness conditions are those of
`singleShot_memory_stochastic` at the weight budget `Δ² k`. -/
theorem singleShot_memory_measured_stochastic {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dX : ℝ} (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX →
      x ∈ (code CA CB).C_X)
    {T : ℕ} [DecidableEq (RoundLocM CA CB)] {w : Finset (Fin T × RoundLocM CA CB) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (k : ℕ) {b : ℝ}
    (hp : 2 * Real.exp 1 * (3 * Fintype.card G * Δ ^ 2 : ℕ) * p ≤ k + 1)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) ≤ b)
    (hn1 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * δ * Fintype.card G)
    (hX : 2 * b + Δ ^ 2 * k + 2 * (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) < dX)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dX) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤ T * (1 / 2) ^ (k + 1) ∧
    ∀ Φ : Finset (Fin T × RoundLocM CA CB), (∀ t : Fin T, #(Φ.filter (·.1 = t)) ≤ k) →
      ∀ (x : ℕ → Sq A B → F2) (ζ : ℕ → ZRow CA CB → F2) (f : ℕ → Sq A B → F2)
        (Lf : ℕ → Lines CA CB) (LF : Lines CA CB),
      (∀ (t : Fin T) q, f t q ≠ 0 → (t, Sum.inl q) ∈ Φ) →
      (∀ (t : Fin T) r, ζ t r ≠ 0 → (t, Sum.inr r) ∈ Φ) →
      (∀ t < T, Relation.ReflTransGen
        (Step CA CB (mismatch CA CB (measSyn CA CB (hZ CA CB *ᵥ x t + ζ t))) ε ρ)
        (Lines.zero CA CB) (Lf t)) →
      (∀ t < T, ∀ L',
        ¬ Step CA CB (mismatch CA CB (measSyn CA CB (hZ CA CB *ᵥ x t + ζ t))) ε ρ (Lf t) L') →
      (∀ t < T,
        x (t + 1) = x t + output CA CB (measSyn CA CB (hZ CA CB *ᵥ x t + ζ t)) (Lf t) + f t) →
      (hammingNorm (x 0) : ℝ) ≤ b →
      Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB (x T))) ε ρ)
        (Lines.zero CA CB) LF →
      (∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB (x T))) ε ρ LF L') →
      x T + output CA CB (locSyn CA CB (x T)) LF ∈ (code CA CB).C_X := by
  refine ⟨?_, fun Φ hΦ x ζ f Lf LF hf hζ hreach hfinal hx hx0 hreachF hfinalF => ?_⟩
  · refine (sum_bad_le hw k).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hc : ((Fintype.card (RoundLocM CA CB)).choose (k + 1) : ℝ) ≤
        ((3 * Fintype.card G * Δ ^ 2).choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (k + 1) (card_roundLocM_le hA hB)
    refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hp0 _)).trans ?_
    exact choose_mul_pow_le_half_pow _ _ (Nat.succ_pos k) hp0 (by push_cast at hp ⊢; linarith)
  · have hΔ1 : (1 : ℝ) ≤ Δ ^ 2 := by
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      nlinarith
    refine singleShot_memory_measured_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA
      hlamB hlA hlB hspA hspB hαL hαδ hbig hdist T x ζ f Lf hreach hfinal hx hx0
      (fun t ht => ?_) hbk hn1 hn2 hX hb1 hb2 hbX LF hreachF hfinalF
    have h := hammingNorm_add_hammingNorm_le Φ ⟨t, ht⟩ (f t) (ζ t)
      (fun q hq => hf ⟨t, ht⟩ q hq) (fun r hr => hζ ⟨t, ht⟩ r hr)
    have h' : (hammingNorm (f t) : ℝ) + hammingNorm (ζ t) ≤ k := by
      exact_mod_cast h.trans (hΦ ⟨t, ht⟩)
    have hf0 : (0 : ℝ) ≤ hammingNorm (f t) := Nat.cast_nonneg _
    nlinarith

end QuantumTanner
