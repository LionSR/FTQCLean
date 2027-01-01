/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Bounds.HammingAndGilbertVarshamov
import FTQCLean.Classical.Weights.GeneralizedHammingWeights

/-!
# The covering radius

A code `C ⊆ α^n` **covers with radius `ρ`** if every word lies within Hamming distance `ρ` of a
codeword. The **covering radius** `ρ(C)` is the least such `ρ`. For a linear code it is the largest
weight of a coset leader, so it bounds the number of errors that syndrome decoding ever has to
correct.

## Main results

* `ClassicalCode.Covers`, `ClassicalCode.coveringRadius`, `ClassicalCode.covers_coveringRadius`.
* `ClassicalCode.sphere_covering_bound`: `q^n ≤ |C| · V_q(n, ρ)` when `C` covers with radius `ρ`.
* `LinearCode.exists_supported_sup_eq_top`: some `n - k` coordinates complement `C`:
  `C + K^J = K^n` with `|J| = n - k`.
* `LinearCode.covers_redundancy`: **the redundancy bound** `ρ(C) ≤ n - k` for a linear code.
* `LinearCode.sphere_covering_bound`: `q^{n-k} ≤ V_q(n, ρ)` for a linear code.
-/

open Finset Module

namespace ClassicalCode

variable {α ι : Type*} [Fintype ι] [DecidableEq α]

/-- `C` covers with radius `ρ`: every word is within distance `ρ` of a codeword. -/
def Covers (C : ClassicalCode α ι) (ρ : ℕ) : Prop :=
  ∀ y : ι → α, ∃ c ∈ C, hammingDist y c ≤ ρ

theorem Covers.mono {C : ClassicalCode α ι} {ρ ρ' : ℕ} (h : Covers C ρ) (hρ : ρ ≤ ρ') :
    Covers C ρ' := fun y => (h y).imp fun _ hc => ⟨hc.1, hc.2.trans hρ⟩

theorem covers_card {C : ClassicalCode α ι} (hC : C.Nonempty) : Covers C (Fintype.card ι) :=
  fun _ => ⟨hC.some, hC.some_mem, hammingDist_le_card_fintype⟩

/-- The covering radius: the least radius with which `C` covers (`0` for the empty code). -/
noncomputable def coveringRadius (C : ClassicalCode α ι) : ℕ := sInf {ρ | Covers C ρ}

theorem covers_coveringRadius {C : ClassicalCode α ι} (hC : C.Nonempty) :
    Covers C (coveringRadius C) :=
  Nat.sInf_mem (s := {ρ | Covers C ρ}) ⟨_, covers_card hC⟩

theorem coveringRadius_le {C : ClassicalCode α ι} {ρ : ℕ} (h : Covers C ρ) :
    coveringRadius C ≤ ρ :=
  Nat.sInf_le h

theorem covers_iff_coveringRadius_le {C : ClassicalCode α ι} (hC : C.Nonempty) {ρ : ℕ} :
    Covers C ρ ↔ coveringRadius C ≤ ρ :=
  ⟨coveringRadius_le, (covers_coveringRadius hC).mono⟩

/-- A perfect code covers with its packing radius. -/
theorem IsPerfect.covers [Fintype α] {C : ClassicalCode α ι} {t : ℕ}
    (h : IsPerfect C t) : Covers C t := fun y => by
  obtain ⟨c, hc, hd⟩ := ((isPerfect_iff_forall_exists h.1).1 h) y
  exact ⟨c, hc, by rwa [hammingDist_comm]⟩

/-- **The sphere-covering bound.** If `C` covers with radius `ρ`, then
`q^n ≤ |C| · V_q(n, ρ)`. -/
theorem sphere_covering_bound [Fintype α] {C : Finset (ι → α)} {ρ : ℕ}
    (h : Covers (C : Set (ι → α)) ρ) :
    Fintype.card α ^ Fintype.card ι ≤
      #C * hammingBallCard (Fintype.card α) (Fintype.card ι) ρ := by
  classical
  have hsub : (univ : Finset (ι → α)) ⊆
      C.biUnion fun c => univ.filter fun y : ι → α => hammingDist c y ≤ ρ := fun y _ => by
    obtain ⟨c, hc, hd⟩ := h y
    exact mem_biUnion.2 ⟨c, hc, by simpa [hammingDist_comm] using hd⟩
  have := (card_le_card hsub).trans card_biUnion_le
  rw [card_univ, Fintype.card_fun] at this
  refine this.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun c _ => card_hammingDist_le c ρ, sum_const, smul_eq_mul]

end ClassicalCode

namespace LinearCode

variable {K ι : Type*} [Field K] [Fintype ι]

/-- **Complementary coordinates.** For every `m ≤ n - k` there are `m` coordinates `J` with
`C ∩ K^J = 0`. -/
theorem exists_supported_inf_eq_bot (C : LinearCode K ι) {m : ℕ}
    (hm : m + finrank K C ≤ Fintype.card ι) :
    ∃ J : Finset ι, #J = m ∧ C ⊓ supported J = ⊥ := by
  classical
  -- the classes of the coordinate vectors span `K^n / C`: choose a basis among them
  obtain ⟨κ, a, ha, hspan, hli⟩ :=
    exists_linearIndependent' K fun i => C.mkQ (Pi.single i (1 : K))
  have : Fintype κ := Fintype.ofInjective a ha
  have htop : Submodule.span K (Set.range fun i => C.mkQ (Pi.single i (1 : K))) = ⊤ := by
    rw [Set.range_comp' C.mkQ, ← Submodule.map_span, ← C.range_mkQ, ← Submodule.map_top]
    congr 1
    simp_rw [← Pi.basisFun_apply K ι, (Pi.basisFun K ι).span_eq]
  have hcard : m ≤ #(univ : Finset κ) := by
    have h1 := finrank_span_eq_card hli
    have h2 := C.finrank_quotient_add_finrank
    rw [hspan, htop, finrank_top] at h1
    rw [Module.finrank_fintype_fun_eq_card] at h2
    rw [card_univ]
    omega
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq hcard
  refine ⟨T.map ⟨a, ha⟩, by rw [card_map, hT], ?_⟩
  rw [eq_bot_iff]
  rintro x ⟨hxC, hxJ⟩
  have hx : x = ∑ t ∈ T, x (a t) • Pi.single (a t) (1 : K) := by
    have := sum_map T ⟨a, ha⟩ fun i => x i • (Pi.single i (1 : K) : ι → K)
    rw [Function.Embedding.coeFn_mk] at this
    rw [← this]
    conv_lhs => rw [pi_eq_sum_univ' x]
    exact (sum_subset (subset_univ _) fun i _ hi => by rw [hxJ i hi, zero_smul]).symm
  have h0 : ∑ t ∈ T, x (a t) • C.mkQ (Pi.single (a t) (1 : K)) = 0 := by
    simp_rw [← map_smul, ← map_sum]
    rw [← hx]
    simpa using hxC
  have := linearIndependent_iff'.1 hli T _ h0
  rw [hx]
  exact sum_eq_zero fun t ht => by rw [this t ht, zero_smul]

/-- **An information-set complement.** There are `n - k` coordinates `J` with `C + K^J = K^n`. -/
theorem exists_supported_sup_eq_top (C : LinearCode K ι) :
    ∃ J : Finset ι, #J + finrank K C = Fintype.card ι ∧ C ⊔ supported J = ⊤ := by
  classical
  have hk := Submodule.finrank_le C
  rw [Module.finrank_fintype_fun_eq_card] at hk
  obtain ⟨J, hJ, hJC⟩ := exists_supported_inf_eq_bot C (m := Fintype.card ι - finrank K C)
    (by omega)
  refine ⟨J, by omega, Submodule.eq_top_of_finrank_eq ?_⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq C (supported J)
  rw [hJC, finrank_bot, finrank_supported, hJ, Module.finrank_fintype_fun_eq_card] at *
  omega

variable [DecidableEq K]

/-- **The redundancy bound.** A linear code of dimension `k` covers with radius `n - k`. -/
theorem covers_redundancy (C : LinearCode K ι) :
    ClassicalCode.Covers (C : Set (ι → K)) (Fintype.card ι - finrank K C) := by
  obtain ⟨J, hJ, htop⟩ := exists_supported_sup_eq_top C
  intro y
  have hy : y ∈ C ⊔ supported J := by rw [htop]; trivial
  obtain ⟨c, hc, s, hs, hcs⟩ := Submodule.mem_sup.1 hy
  refine ⟨c, hc, ?_⟩
  rw [← hcs, hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_cancel_left]
  calc hammingNorm s ≤ #J := by
        refine card_le_card fun i hi => ?_
        by_contra hiJ
        exact (mem_filter.1 hi).2 (hs i hiJ)
    _ = _ := by omega

theorem coveringRadius_le_redundancy (C : LinearCode K ι) :
    ClassicalCode.coveringRadius (C : Set (ι → K)) ≤ Fintype.card ι - finrank K C :=
  ClassicalCode.coveringRadius_le (covers_redundancy C)

/-- **The sphere-covering bound for linear codes.** If a linear code of dimension `k` covers with
radius `ρ`, then `q^{n-k} ≤ V_q(n, ρ)`, in the form `q^n ≤ q^k · V_q(n, ρ)`. -/
theorem sphere_covering_bound [Fintype K] (C : LinearCode K ι) {ρ : ℕ}
    (h : ClassicalCode.Covers (C : Set (ι → K)) ρ) :
    Fintype.card K ^ Fintype.card ι ≤
      Fintype.card K ^ finrank K C * hammingBallCard (Fintype.card K) (Fintype.card ι) ρ := by
  classical
  have h' : ClassicalCode.Covers ((C : Set (ι → K)).toFinset : Set (ι → K)) ρ := by
    rwa [Set.coe_toFinset]
  have := ClassicalCode.sphere_covering_bound h'
  have hcard : #(C : Set (ι → K)).toFinset = Fintype.card K ^ finrank K C := by
    rw [Set.toFinset_card]
    convert Module.card_eq_pow_finrank (K := K) (V := C)
  rwa [hcard] at this

end LinearCode
