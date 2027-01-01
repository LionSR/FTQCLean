/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Cost
import FTQCLean.Stabilizer.ErrorStructure.Erasure.WeightedCollisions

/-!
# From weighted collision counts to a uniform guarantee for a memory

Only the lower layers up to the selected count cutoff need a code
estimate. An error on one of these layers can cause a wrong recovery
only when there is a logical competitor of no greater weight. A single
moment of this exceptional set bounds its contribution at both higher
and lower noise than the evaluation point.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p : ℝ} {s : ℕ}

/-- It suffices to cover the failures below a cutoff by an
exceptional set of words. Only those words enter the union bound. -/
theorem reliable_of_exceptions (block : J → B)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : s < Fintype.card ι)
    (q : (κ → F2) → Symp ι F2) (A : Finset (Symp ι F2))
    (ha : ∀ x : Symp ι F2, x.weight ≤ s → x - q (sympSyndrome M x) ∉ S.hat → x ∈ A) :
    Reliable S M block p (Fintype.card J * (sharp (Fintype.card ι) (s + 1) p +
      ∑ x ∈ A, p ^ x.weight)) := by
  classical
  let Q : Recovery ι κ J B := fun σ b => ∑ j with block j = b, q (σ j)
  refine ⟨Q,?_⟩
  intro w hw E hE
  let T (j : J) (U : Finset (J × ι)) := Fintype.preimage (fun i => (j,i)) U
  let big := univ.filter fun U => ∃ j, s + 1 ≤ (T j U).card
  let small (j : J) := A.biUnion fun x => univ.filter fun U => x.support ⊆ T j U
  have hb : ∑ U ∈ big, w U ≤ Fintype.card J * sharp (Fintype.card ι) (s + 1) p :=
    sum_slices_le hw hp hp' hs (fun j i => (j,i)) (fun _ _ _ h => congrArg Prod.snd h)
      _ (fun _ h => h)
  have hc (j : J) : ∑ U ∈ small j, w U ≤ ∑ x ∈ A, p ^ x.weight := by
    refine (sum_biUnion_le_sum_of_nonneg A _ w hw.nonneg).trans (sum_le_sum fun x _ => ?_)
    have hh := (slice_local hw (fun i : ι => (j,i)) (fun _ _ h =>
      congrArg Prod.snd h)).sum_superset_le x.support
    rw [sum_fiberWeight_filter,prod_const] at hh
    exact hh
  have hu : univ.filter (fun U => Fails S M block Q (E U)) ⊆ big ∪ univ.biUnion small := by
    intro U hU
    by_contra h
    rw [mem_union,not_or] at h
    obtain ⟨b,hb⟩ := (mem_filter.mp hU).2
    apply hb
    unfold Q
    rw [← sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_contra hv
    by_cases hx : (E U j).weight ≤ s
    · exact h.2 (mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨E U j,
        ha _ hx hv,mem_filter.mpr ⟨mem_univ _,hE U j⟩⟩⟩)
    exact h.1 (mem_filter.mpr ⟨mem_univ _,j,
      le_trans (Nat.lt_of_not_ge hx) (card_le_card (hE U j))⟩)
  rw [mul_add]
  refine (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => hw.nonneg _)).trans ?_
  apply le_trans (le_add_of_nonneg_right
    (sum_nonneg (s := big ∩ univ.biUnion small) (fun x _ => hw.nonneg x)))
  rw [sum_union_inter]
  refine add_le_add hb ((sum_biUnion_le_sum_of_nonneg _ _ _ hw.nonneg).trans ?_)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (fun j (_ : j ∈ univ) => hc j)

/-- Joint memory certificate for a given code, counting only the
small errors with logical competitors below the cutoff. -/
theorem reliable_of_collisions (hM : S.IsGeneratedBy M) (block : J → B)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : s < Fintype.card ι) :
    Reliable S M block p (Fintype.card J * (sharp (Fintype.card ι) (s + 1) p +
      ∑ x ∈ S.collisions with x.weight ≤ s, p ^ x.weight)) := by
  classical
  obtain ⟨q,hq⟩ := CosetDecoding.exists_isMinWeightDecoder (sympSyndrome M) Symp.weight
  refine reliable_of_exceptions block hp hp' hs q _ ?_
  intro x hx hv
  exact mem_filter.mpr ⟨(mem_collisions _ _).mpr ⟨_,(hq _).2,
    (hM.sympSyndrome_eq_iff _ _).mp (hq _).1.symm,hv⟩,hx⟩

open Real

/-- A single tilted weight enumerator covers every noise level.
Above the tilt the worst reweighting is at the upper cutoff. Below
it the moment itself rules out collisions below half the cutoff. -/
theorem transfer_moment {g : ℝ} (hg : 1 < g) (hp : 0 ≤ p)
    (hm : ∑ x ∈ S.collisions, ((1 / (3 * g)) ^ 2) ^ x.weight ≤ (1 / (9 * g)) ^ s) :
    ∑ x ∈ S.collisions with x.weight ≤ s, p ^ x.weight ≤
      max (√p / 3) (g * p) ^ s := by
  let z := 1 / (3 * g)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z < 1 := (div_lt_one (by positivity : 0 < 3 * g)).mpr (by linarith)
  have hbase : 1 / (9 * g) ≤ z := by
    unfold z
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  let A := S.collisions.filter fun x => x.weight ≤ s
  have hA : ∑ x ∈ A, (z ^ 2) ^ x.weight ≤ (1 / (9 * g)) ^ s :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans hm
  have he (a : ℝ) (ha : 0 ≤ a) (h : ∀ x ∈ A, p ^ x.weight ≤ a * (z ^ 2) ^ x.weight) :
      ∑ x ∈ A, p ^ x.weight ≤ a * (1 / (9 * g)) ^ s := by
    refine (sum_le_sum h).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hA ha
  rcases le_total (z ^ 2) p with h|h
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    have hx : 1 ≤ p / z ^ 2 := (one_le_div (by positivity)).mpr h
    have hu := he ((p / z ^ 2) ^ s) (by positivity) (fun x hx' => by
      rw [← div_le_iff₀ (by positivity), ← div_pow]
      exact pow_le_pow_right₀ hx (mem_filter.mp hx').2)
    refine hu.trans_eq ?_
    rw [← mul_pow]
    congr 1
    unfold z
    field_simp
    ring
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _)
  have hx : √p / z ≤ 1 := (div_le_one hz).mpr ((sqrt_le_iff).mpr ⟨hz.le,h⟩)
  have hu := he ((√p / z) ^ s) (by positivity) (fun x hx' => by
    have hpow := (single_le_sum (f := fun y : Symp ι F2 => (z ^ 2) ^ y.weight)
      (fun _ _ => by positivity) hx').trans hA
    have hwt : s ≤ 2 * x.weight := by
      rw [← pow_mul] at hpow
      by_contra! h'
      exact (pow_lt_pow_right_of_lt_one₀ hz hz' h').not_ge
        (hpow.trans (pow_le_pow_left₀ (by positivity) hbase _))
    rw [← div_le_iff₀ (by positivity), ← div_pow, show p / z ^ 2 = (√p / z) ^ 2 by
      rw [div_pow (√p) z,sq_sqrt hp],← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) hx hwt)
  refine hu.trans_eq ?_
  rw [← mul_pow]
  congr 1
  unfold z
  field_simp
  ring

end StabCode.Memory
