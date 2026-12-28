/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Padding
import FTQCLean.Quantum.Code.Qudit.Redundancy
import FTQCLean.Classical.Cyclic.HartmannTzeng

/-!
# Sharing extension-field power checks between two Pauli coordinates

New construction extending the affine checks of Gottesman (1996,
Phys. Rev. A 54, 1862) to weighted, possibly incomplete point sets,
arbitrary finite fields and higher distances. The distance argument
uses the BCH power-sum criterion. Two constant checks suffice for
the zeroth moment. Each additional exponent costs at most the
extension degree, and an exponent obtained by a field endomorphism
fixing both the alphabet and the multiplier is free.
-/

open Module Finset

namespace QCode.PowerChecks

variable {ι K L : Type*} [Field K] [Field L] [Algebra K L]
  {S : Finset ℕ} {x : ι → L} {w : ι → K} {α : L} {t : ℕ}

def powers (S : Finset ℕ) (y : L) : S → L := fun j => y ^ (j : ℕ)

/-- Exponents that are either paid for or follow by induction from a
smaller exponent. The zeroth moment is always checked separately. -/
def Covers (K : Type*) [Field K] [Algebra K L] (α : L) (S : Finset ℕ) (s : ℕ) : Prop :=
  ∀ j, 0 < j → j < s → j ∈ S ∨
    ∃ k < j, ∃ σ : L →ₐ[K] L, σ α = α ∧ ∀ y : L, σ (y ^ k) = y ^ j

/-- Orthogonality of the weighted evaluations, over the base field. -/
def Balanced [Fintype ι] (x : ι → L) (w : ι → K) (S : Finset ℕ) : Prop :=
  ∀ (c d : K) (f g : Module.Dual K (S → L)),
    ∑ i, w i * (c + f (powers S (x i))) * (d + g (powers S (x i))) = 0

/-- One linear functional is shared by the two halves of a check. -/
def checks (x : ι → L) (w : ι → K) (α : L) (S : Finset ℕ) :
    K × K × Module.Dual K (S → L) →ₗ[K] Symp ι K where
  toFun p := Symp.mk (fun i => p.1 + p.2.2 (powers S (x i)))
    (fun i => w i * (p.2.1 + p.2.2 (α • powers S (x i))))
  map_add' p q := by
    funext j
    cases j <;> simp [Symp.mk] <;> ring
  map_smul' a p := by
    funext j
    cases j <;> simp [Symp.mk] <;> ring

variable [Fintype ι]

theorem Balanced.isIsotropic (hb : Balanced x w S) (α : L) :
    Symp.IsIsotropic (LinearMap.range (checks x w α S)) := by
  rw [Symp.isIsotropic_iff]
  rintro _ ⟨⟨a,b,f⟩,rfl⟩ _ ⟨⟨c,d,g⟩,rfl⟩
  rw [Symp.form_apply]
  let A := LinearMap.mulLeft K (fun _ : S => α)
  change ∑ i, w i * (b + f (A (powers S (x i)))) * (c + g (powers S (x i))) -
    ∑ i, (a + f (powers S (x i))) * (w i * (d + g (A (powers S (x i))))) = 0
  rw [show (∑ i, w i * (b + f (A (powers S (x i)))) * (c + g (powers S (x i)))) = 0
    from hb b c (f ∘ₗ A) g,zero_sub,neg_eq_zero,← hb a d f (g ∘ₗ A)]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply]
  ring

variable [FiniteDimensional K L]

omit [Fintype ι] in
theorem rank_le (x : ι → L) (w : ι → K) (α : L) (S : Finset ℕ) :
    finrank K (LinearMap.range (checks x w α S)) ≤ 2 + #S * finrank K L := by
  refine (LinearMap.finrank_range_le _).trans ?_
  simp only [Module.finrank_prod,Module.finrank_self,Subspace.dual_finrank_eq,
    Module.finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
  omega

omit [FiniteDimensional K L] in
private theorem moments (hc : Covers K α S (2 * t)) {a b : ι → K}
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (hv : ∑ i, (a i • (α • powers S (x i)) - b i • powers S (x i)) = 0) :
    ∀ j < 2 * t, ∑ i, (algebraMap K L (a i) * α - algebraMap K L (b i)) * x i ^ j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases h0 : j = 0
    · simp only [h0,pow_zero,mul_one,sum_sub_distrib,← sum_mul,← map_sum,ha,hb,
        map_zero,zero_mul,sub_zero]
    rcases hc j (Nat.pos_of_ne_zero h0) hj with hs | ⟨k,hk,σ,hσ,he⟩
    · have h := congrFun hv ⟨j,hs⟩
      rw [Finset.sum_apply] at h
      simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,powers] at h
      simp only [smul_eq_mul] at h
      simp only [Algebra.smul_def] at h
      rw [← h]
      refine sum_congr rfl fun i _ => ?_
      ring
    · have h := congrArg σ (ih k hk (hk.trans hj))
      simpa only [map_sum,map_mul,map_sub,AlgHom.commutes,hσ,he,map_zero] using h

omit [FiniteDimensional K L] in
theorem distance [DecidableEq K] (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0)
    (hα : α ∉ Set.range (algebraMap K L)) (hc : Covers K α S (2 * t))
    {v : Symp ι K} (hv : v ∈ Symp.dual (LinearMap.range (checks x w α S)))
    (hd : Symp.weight v < 2 * t + 1) : v = 0 := by
  classical
  let a := fun i => w i * v (Sum.inl i)
  let b := fun i => v (Sum.inr i)
  have hgen : ∀ (c d : K) (f : Module.Dual K (S → L)),
      ∑ i, ((d + f (α • powers S (x i))) * a i - (c + f (powers S (x i))) * b i) = 0 := by
    intro c d f
    have h := Symp.mem_dual.mp hv _ ⟨(c,d,f),rfl⟩
    rw [Symp.form_apply,dotProduct,dotProduct] at h
    rw [← h,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    change _ = w i * (d + f (α • powers S (x i))) * v (Sum.inl i) -
      (c + f (powers S (x i))) * b i
    dsimp only [a]
    ring
  have ha : ∑ i, a i = 0 := by simpa using hgen 0 1 0
  have hb : ∑ i, b i = 0 := by simpa using hgen 1 0 0
  have hvec : ∑ i, (a i • (α • powers S (x i)) - b i • powers S (x i)) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff K _).mp fun f => ?_
    rw [map_sum,← hgen 0 0 f]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sub,map_smul f (a i),map_smul f (b i),smul_eq_mul,smul_eq_mul,zero_add,zero_add]
    ring
  have hz := CyclicCode.eq_zero_of_sum_pow hx (moments hc ha hb hvec) (by
    refine le_trans (card_le_card ?_) (Nat.le_of_lt_succ hd)
    intro i hi
    by_contra h
    obtain ⟨hi₁,hi₂⟩ := Symp.notMem_support.mp h
    simp [a,b,hi₁,hi₂] at hi)
  have hab (i : ι) : a i = 0 ∧ b i = 0 := by
    have he := sub_eq_zero.mp (congrFun hz i)
    by_cases h : a i = 0
    · rw [h,map_zero,zero_mul] at he
      exact ⟨h,(map_eq_zero (algebraMap K L)).mp he.symm⟩
    apply False.elim
    refine hα ⟨b i / a i,?_⟩
    rw [map_div₀,div_eq_iff (by simpa using h),mul_comm]
    exact he.symm
  funext j
  cases j with
  | inl i => exact (mul_eq_zero.mp (hab i).1).resolve_left (hw i)
  | inr i => exact (hab i).2

/-- A Hilbert-space code from a balanced evaluation set. The check
count is an upper bound, so one can also request fewer logical sites.
Additional physical sites are allowed. -/
theorem feasible [Fintype K] {n k : ℕ}
    (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0)
    (hα : α ∉ Set.range (algebraMap K L)) (hc : Covers K α S (2 * t))
    (hb : Balanced x w S) (hn : Fintype.card ι ≤ n)
    (hk : k ≤ Fintype.card ι - (2 + #S * finrank K L)) :
    Feasible (Fintype.card K) n k t := by
  classical
  have hi := hb.isIsotropic α
  obtain ⟨Q,hQ⟩ := exists_code_of_isotropic (Nat.sub_le _ _) _ hi
    (Nat.sub_sub_self hi.finrank_le).symm
    (fun v hv hd => (distance hx hw hα hc hv hd).symm ▸ Submodule.zero_mem _)
  have hle := hk.trans (Nat.sub_le_sub_left (rank_le x w α S) (Fintype.card ι))
  obtain ⟨R,hR,hr⟩ := QCode.exists_le_finrank_eq Q (m := Fintype.card K ^ k) (by
    rw [hQ.finrank_eq]
    exact Nat.pow_le_pow_right Fintype.card_pos hle)
  have hR' : HasParams R (Fintype.card K ^ k) (2 * t + 1) := ⟨hr,hQ.distGE.anti hR⟩
  obtain ⟨P,hP⟩ := hR'.pad (0 : K) (κ := Fin n) (by simpa)
  exact hP.of_card_le (by simp)

end QCode.PowerChecks
