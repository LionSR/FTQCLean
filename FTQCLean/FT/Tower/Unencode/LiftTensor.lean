/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.FactoryState

/-!
# Tensor products of operators on the parts of a register

A register of qubits `Σ x, P x` has the parts `P x`. The operator `piMat K` acts as `K x` on the
part `x`.

## Main statements

* `DistillTower.liftM_mk`, `DistillTower.liftM_piMat`: operators at some places are such products.
* `DistillTower.prod_liftM_mk`: the operators of one part after another.
* `DistillTower.trace_piMat_mul_liftM`: if every part gives the expectation values of
  `w x |ψ x⟩⟨ψ x|` at the places `o x`, then the product state gives those of the product, also for
  operators that are not products.
-/

open Finset Matrix

namespace DistillTower

/-- A lift along a composition is a lift of a lift. -/
theorem liftM_comp {A B P : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Fintype P] [DecidableEq P] (g : A → B) {f : B → P} (hf : Function.Injective f)
    (K : Matrix (A → F2) (A → F2) ℂ) :
    liftM (f ∘ g) K = liftM f (liftM g K) := by
  ext σ τ
  have h : F2.EqOffRange (f ∘ g) σ τ ↔ F2.EqOffRange f σ τ ∧ F2.EqOffRange g (σ ∘ f) (τ ∘ f) := by
    refine ⟨fun h => ⟨fun q hq => h q fun x => hq (g x), fun b hb => h (f b) fun x hx =>
      hb x (hf hx)⟩, fun h q hq => ?_⟩
    by_cases hr : ∃ b, f b = q
    · obtain ⟨b, rfl⟩ := hr
      exact h.2 b fun x hx => hq x (congrArg f hx)
    · exact h.1 q fun b hb => hr ⟨b, hb⟩
  simp only [liftM, of_apply]
  by_cases h1 : F2.EqOffRange f σ τ <;> by_cases h2 : F2.EqOffRange g (σ ∘ f) (τ ∘ f) <;> simp [h,
      h1, h2]; rfl

section Pi

variable {X : Type} [Fintype X] [DecidableEq X] {P A : X → Type} [∀ x, Fintype (P x)]
  [∀ x, DecidableEq (P x)] [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)]

/-- The tensor product of one operator for each part of a register. -/
def piMat (K : ∀ x, Matrix (P x → F2) (P x → F2) ℂ) :
    Matrix ((Σ x, P x) → F2) ((Σ x, P x) → F2) ℂ :=
  fun u v => ∏ x, K x (fun q => u ⟨x, q⟩) fun q => v ⟨x, q⟩

theorem sum_prod_sigma {R : Type} [CommSemiring R] (f : ∀ x, (P x → F2) → R) :
    ∑ u : (Σ x, P x) → F2, ∏ x, f x (fun q => u ⟨x, q⟩) = ∏ x, ∑ v, f x v := by
  classical
  rw [← Equiv.sum_comp (Equiv.piCurry fun _ _ => F2).symm]
  exact (prod_univ_sum (fun _ => univ) f).symm

theorem piMat_mul (K L : ∀ x, Matrix (P x → F2) (P x → F2) ℂ) :
    piMat K * piMat L = piMat fun x => K x * L x := by
  funext u v
  refine (sum_congr rfl fun w _ => prod_mul_distrib.symm).trans ?_
  exact sum_prod_sigma fun x w => K x (fun q => u ⟨x, q⟩) w * L x w fun q => v ⟨x, q⟩

omit [DecidableEq X] [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)] in
theorem piMat_conjTranspose (K : ∀ x, Matrix (P x → F2) (P x → F2) ℂ) :
    (piMat K)ᴴ = piMat fun x => (K x)ᴴ := by
  funext u v
  simp [piMat, conjTranspose_apply, star_prod]

omit [DecidableEq X] [∀ x, DecidableEq (P x)] in
theorem piMat_one : piMat (fun x => (1 : Matrix (P x → F2) (P x → F2) ℂ)) = 1 := by
  funext u v
  unfold piMat
  by_cases h : u = v
  · subst h
    exact (prod_eq_one fun x _ => Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm
  · obtain ⟨⟨x, q⟩, hq⟩ := Function.ne_iff.1 h
    have h2 : (fun q => u ⟨x, q⟩) ≠ fun q => v ⟨x, q⟩ := fun h' => hq (congrFun h' q)
    have h3 : (1 : Matrix (P x → F2) (P x → F2) ℂ) (fun q => u ⟨x, q⟩) (fun q => v ⟨x, q⟩) = 0 :=
      Matrix.one_apply_ne h2
    exact (prod_eq_zero (mem_univ x) h3).trans (Matrix.one_apply_ne h).symm

theorem trace_piMat (K : ∀ x, Matrix (P x → F2) (P x → F2) ℂ) :
    trace (piMat K) = ∏ x, trace (K x) := sum_prod_sigma fun x w => K x w w

omit [∀ x, DecidableEq (A x)] in
/-- Operators at some places of every part. -/
theorem liftM_piMat (o : ∀ x, A x → P x) (K : ∀ x, Matrix (A x → F2) (A x → F2) ℂ) :
    liftM (fun q : Σ x, A x => (⟨q.1, o q.1 q.2⟩ : Σ x, P x)) (piMat K) =
      piMat fun x => liftM (o x) (K x) := by
  funext u v
  simp only [liftM, of_apply, piMat]
  by_cases h : ∀ x, F2.EqOffRange (o x) (fun q => u ⟨x, q⟩) fun q => v ⟨x, q⟩
  · refine (ite_eq_left ?_).trans (prod_congr rfl fun x _ => (ite_eq_left (h x)).symm)
    exact fun ⟨x, q⟩ hq => h x q fun b hb => hq ⟨x, b⟩ (by rw [← hb])
  · push Not at h
    obtain ⟨x, hx⟩ := h
    refine (ite_eq_right fun h' => hx fun q hq => h' ⟨x, q⟩ fun ⟨x', b⟩ hb => ?_).trans
      (prod_eq_zero (mem_univ x) (ite_eq_right hx)).symm
    cases hb
    exact hq b rfl

/-- An operator on one part. -/
theorem liftM_mk (x : X) (K : Matrix (P x → F2) (P x → F2) ℂ) :
    liftM (Sigma.mk x) K = piMat (Function.update (fun _ => 1) x K) := by
  funext u v
  simp only [liftM, of_apply, piMat]
  rw [← mul_prod_erase univ _ (mem_univ x), Function.update_self]
  by_cases h : F2.EqOffRange (Sigma.mk x) u v
  · rw [ite_eq_left h, prod_eq_one fun x' hx' => ?_, mul_one]
    · rfl
    · rw [Function.update_of_ne (ne_of_mem_erase hx')]
      exact (congrArg (fun w => (1 : Matrix (P x' → F2) (P x' → F2) ℂ) w _) (funext fun q =>
        h ⟨x', q⟩ fun b hb => ne_of_mem_erase hx' (congrArg Sigma.fst hb).symm)).trans
          (Matrix.one_apply_eq _)
  · rw [ite_eq_right h]
    unfold F2.EqOffRange at h
    push Not at h
    obtain ⟨⟨x', q⟩, h1, h2⟩ := h
    have hne : x' ≠ x := fun e => by subst e; exact h1 q rfl
    rw [prod_eq_zero (mem_erase.2 ⟨hne, mem_univ x'⟩), mul_zero]
    rw [Function.update_of_ne hne]
    exact Matrix.one_apply_ne fun e => h2 (congrFun e q)

/-- The operators of one part after another. -/
theorem prod_liftM_mk {ι : X → Type} (l : ∀ x, List (ι x))
    (K : ∀ x, ι x → Matrix (P x → F2) (P x → F2) ℂ) (s : List X) (hs : s.Nodup) :
    ((s.flatMap fun x => (l x).map (Sigma.mk x)).map
      fun p : Σ x, ι x => liftM (Sigma.mk p.1) (K p.1 p.2)).prod =
        piMat fun x => if x ∈ s then ((l x).map (K x)).prod else 1 := by
  induction s with
  | nil => simp [piMat_one]
  | cons x s ih =>
    have h1 : (((l x).map (Sigma.mk x)).map
        fun p : Σ x, ι x => liftM (Sigma.mk p.1) (K p.1 p.2)).prod =
          liftM (Sigma.mk x) ((l x).map (K x)).prod := by
      induction l x with
      | nil => simp [liftM_one sigma_mk_injective]
      | cons i l ih =>
        simp only [List.map_cons, List.prod_cons, liftM_mul sigma_mk_injective] at ih ⊢
        rw [ih]
    rw [List.flatMap_cons, List.map_append, List.prod_append, h1, ih (List.nodup_cons.1 hs).2,
      liftM_mk, piMat_mul]
    refine congrArg _ (funext fun x' => ?_)
    by_cases h : x' = x
    · subst h
      simp [(List.nodup_cons.1 hs).1]
    · simp [h]

omit [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)] in
/-- The sum over the choices of a term for every part. -/
theorem sum_piMat {ι : X → Type} [∀ x, Fintype (ι x)]
    (K : ∀ x, ι x → Matrix (P x → F2) (P x → F2) ℂ) :
    ∑ m : ∀ x, ι x, piMat (fun x => K x (m x)) = piMat fun x => ∑ i, K x i := by
  classical
  funext u v
  simp only [Matrix.sum_apply, piMat]
  exact (prod_univ_sum (fun _ => univ) fun x i => K x i (fun q => u ⟨x, q⟩) fun q => v ⟨x, q⟩).symm

omit [DecidableEq X] [∀ x, DecidableEq (A x)] in
/-- A matrix unit is a product of matrix units. -/
theorem single_eq_piMat (u v : (Σ x, A x) → F2) (c : ℂ) :
    Matrix.single u v c = c • piMat fun x =>
      Matrix.single (fun q => u ⟨x, q⟩) (fun q => v ⟨x, q⟩) (1 : ℂ) := by
  funext s t
  by_cases hs : u = s ∧ v = t
  · obtain ⟨rfl, rfl⟩ := hs
    have h : piMat (fun x => Matrix.single (fun q => u ⟨x, q⟩) (fun q => v ⟨x, q⟩) (1 : ℂ)) u v =
        1 := prod_eq_one fun x _ => Matrix.single_apply_same _ _ _
    rw [Matrix.smul_apply, h, Matrix.single_apply_same, smul_eq_mul, mul_one]
  · have h2 : ∃ x, ¬ ((fun q => u ⟨x, q⟩) = (fun q => s ⟨x, q⟩) ∧
        (fun q => v ⟨x, q⟩) = fun q => t ⟨x, q⟩) := by
      by_contra h3
      push Not at h3
      exact hs ⟨funext fun ⟨x, q⟩ => congrFun (h3 x).1 q,
        funext fun ⟨x, q⟩ => congrFun (h3 x).2 q⟩
    obtain ⟨x, hx⟩ := h2
    have h : piMat (fun x => Matrix.single (fun q => u ⟨x, q⟩) (fun q => v ⟨x, q⟩) (1 : ℂ)) s t =
        0 := prod_eq_zero (mem_univ x) (Matrix.single_apply_of_ne _ _ _ _ _ hx)
    rw [Matrix.smul_apply, h, Matrix.single_apply_of_ne _ _ _ _ _ hs, smul_zero]

/-- The expectation value of a product operator in a product state. -/
theorem star_dotProduct_piMat (K : ∀ x, Matrix (A x → F2) (A x → F2) ℂ)
    (ψ : ∀ x, (A x → F2) → ℂ) :
    star (fun u : (Σ x, A x) → F2 => ∏ x, ψ x fun q => u ⟨x, q⟩) ⬝ᵥ
        (piMat K *ᵥ fun u => ∏ x, ψ x fun q => u ⟨x, q⟩) =
      ∏ x, star (ψ x) ⬝ᵥ (K x *ᵥ ψ x) := by
  have h1 : ∀ u, (piMat K *ᵥ fun u : (Σ x, A x) → F2 => ∏ x, ψ x fun q => u ⟨x, q⟩) u =
      ∏ x, (K x *ᵥ ψ x) fun q => u ⟨x, q⟩ := fun u =>
    (sum_congr rfl fun w _ => prod_mul_distrib.symm).trans
      (sum_prod_sigma fun x w => K x (fun q => u ⟨x, q⟩) w * ψ x w)
  rw [funext h1]
  refine (sum_congr rfl fun u _ => ?_).trans
    (sum_prod_sigma fun x w => star (ψ x w) * (K x *ᵥ ψ x) w)
  rw [Pi.star_apply, star_prod, ← prod_mul_distrib]

/-- **Two product functionals are equal** if they are equal on every part. -/
theorem trace_piMat_mul_liftM {o : ∀ x, A x → P x} (ho : ∀ x, Function.Injective (o x))
    {ρ : ∀ x, Matrix (P x → F2) (P x → F2) ℂ} {w : X → ℂ} {ψ : ∀ x, (A x → F2) → ℂ}
    (h : ∀ x M, trace (ρ x * liftM (o x) M) = w x * (star (ψ x) ⬝ᵥ (M *ᵥ ψ x)))
    (M : Matrix ((Σ x, A x) → F2) ((Σ x, A x) → F2) ℂ) :
    trace (piMat ρ * liftM (fun q : Σ x, A x => (⟨q.1, o q.1 q.2⟩ : Σ x, P x)) M) =
      (∏ x, w x) * (star (fun u => ∏ x, ψ x fun q => u ⟨x, q⟩) ⬝ᵥ
        (M *ᵥ fun u => ∏ x, ψ x fun q => u ⟨x, q⟩)) := by
  have hl : Function.Injective fun q : Σ x, A x => (⟨q.1, o q.1 q.2⟩ : Σ x, P x) := by
    rintro ⟨x, q⟩ ⟨x', q'⟩ h
    obtain rfl : x = x' := congrArg Sigma.fst h
    exact congrArg _ (ho x (eq_of_heq (Sigma.mk.inj h).2))
  induction M using Matrix.induction_on' with
  | h_zero => simp [liftM_zero]
  | h_add M N hM hN =>
    rw [liftM_add, Matrix.mul_add, trace_add, hM, hN, Matrix.add_mulVec, dotProduct_add, mul_add]
  | h_std_basis u v c =>
    rw [single_eq_piMat, liftM_smul, liftM_piMat, Matrix.mul_smul, trace_smul, piMat_mul,
      trace_piMat, prod_congr rfl fun x _ => h x _, prod_mul_distrib, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
    exact congrArg _ (congrArg _ (star_dotProduct_piMat _ _).symm)

end Pi

end DistillTower
