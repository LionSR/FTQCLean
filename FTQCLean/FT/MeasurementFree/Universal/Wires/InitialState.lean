/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.KrausBridge
import FTQCLean.FT.MeasurementFree.Universal.Wires.InitialLocations

/-!
# Circuits with an arbitrary initial state (Sections 10.1.1, 15.4.3)

Gottesman, Section 15.4.3: the qubits are prepared at the beginning, and the preparations are
noisy. This file considers an arbitrary joint initial state of the wires and of their environment,
which includes every kind of correlated preparation errors. It is the ideal initial state followed
by faults at the first locations of the wires: let the environment of every wire hold a second copy
of the wire, let these copies and the environment be in the given state, and let the first location
of every wire begin with the exchange of the wire and the copy. These exchanges commute with the
earlier locations, which are on other wires, so the first effect of the circuit is to exchange all
wires with their copies.

## Main definitions

* `HilbertStrip.StripCircuit.chanState`, `HilbertStrip.StripCircuit.chanOut`: the state after a
  sequence of channels, and its outcome distribution.
* `HilbertMB.SlotEnv.withSlot`, `HilbertMB.SlotEnv.swapFam`: a location with an additional
  environment that holds a copy of every wire, and the exchange of wires with their copies.

## Main statements

* `HilbertMB.WSpec.chanOut_eq_of_isInitial`: **if faults at an initial set of locations do not
  change the outcome distribution, it does not depend on the initial state**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.2, Sections 10.1.1, 15.4.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

/-- **Moving factors through a product**: if every `g i` commutes with the earlier factors `f j`,
the product of the `f i * g i`, the last one first, is the product of the `f i` times the product
of the `g i`. -/
theorem List.prod_ofFn_rev_mul {M : Type*} [Monoid M] : ∀ {N : ℕ} (f g : Fin N → M),
    (∀ i j, j < i → Commute (g i) (f j)) → (List.ofFn fun i : Fin N => f i.rev * g i.rev).prod =
      (List.ofFn fun i : Fin N => f i.rev).prod * (List.ofFn fun i : Fin N => g i.rev).prod
  | 0, _, _, _ => by simp
  | N + 1, f, g, h => by
    have ih := List.prod_ofFn_rev_mul (fun i : Fin N => f i.castSucc) (fun i => g i.castSucc)
      fun i j hij => h _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)
    have hc : Commute (g (Fin.last N)) (List.ofFn fun i : Fin N => f i.rev.castSucc).prod := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact h _ _ (Fin.castSucc_lt_last _)
    simp only [List.ofFn_succ, List.prod_cons, Fin.rev_zero, Fin.rev_succ]
    rw [ih, mul_assoc, ← mul_assoc (g (Fin.last N)), hc.eq]
    simp only [mul_assoc]

/-- The product of the values, at disjoint sets, of a function that takes disjoint unions to
products. -/
theorem List.prod_ofFn_rev_biUnion {M B : Type*} [Monoid M] [DecidableEq B] {f : Finset B → M}
    (h0 : f ∅ = 1) (hf : ∀ A A', _root_.Disjoint A A' → f A * f A' = f (A ∪ A')) :
    ∀ {N : ℕ} (A : Fin N → Finset B), (∀ i j, i ≠ j → _root_.Disjoint (A i) (A j)) →
      (List.ofFn fun i : Fin N => f (A i.rev)).prod = f (univ.biUnion A)
  | 0, _, _ => by rw [List.ofFn_zero, List.prod_nil, univ_eq_empty, biUnion_empty, h0]
  | N + 1, A, h => by
    have ih := List.prod_ofFn_rev_biUnion h0 hf (fun i : Fin N => A i.castSucc) fun i j hij =>
      h _ _ fun he => hij (Fin.castSucc_injective _ he)
    simp only [List.ofFn_succ, List.prod_cons, Fin.rev_zero, Fin.rev_succ]
    rw [ih, hf]
    · refine congrArg f ?_
      ext b
      simp only [mem_union, mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ']
      exact or_comm
    · exact (disjoint_biUnion_right _ _ _).2 fun i _ => h _ _ (Fin.castSucc_lt_last i).ne'

namespace HilbertStrip

namespace StripCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L]
  {R : Type} [Fintype R] [DecidableEq R]

/-- **The state after the channels `T 0, …, T (n + 1)`** on the register and the environment, for
the joint initial state `σ` of the register and the environment. -/
noncomputable def chanState (σ : Matrix (L × R) (L × R) ℂ) (T : Fin (n + 2) → KFam (L × R)) :
    Matrix (L × R) (L × R) ℂ :=
  (List.ofFn fun i : Fin (n + 2) => ((T i.rev).toKraus.map : Module.End ℂ _)).prod σ

variable (C : StripCircuit n L Out)

/-- **The outcome distribution of the channels `T 0, …, T (n + 1)`** with a final readout of the
register. -/
noncomputable def chanOut [DecidableEq Out] (σ : Matrix (L × R) (L × R) ℂ)
    (T : Fin (n + 2) → KFam (L × R)) : Out → ℝ :=
  C.readout (chanState σ T)

/-- The state of a realization is the state after its channels. -/
theorem Realization.state_eq_chanState {F : Finset (Fin (n + 2))} (r : C.Realization R F) :
    r.state (n + 2) = chanState r.initState r.loc := by
  have key : ∀ m, r.state m =
      (List.ofFn fun i : Fin m => ((r.locN i.rev).toKraus.map : Module.End ℂ _)).prod
        r.initState := by
    intro m
    induction m with
    | zero =>
      rw [List.ofFn_zero, List.prod_nil, one_apply_eq_self]
      exact KFam.app_one _
    | succ m ih =>
      rw [r.state_succ, ih, List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
      simp only [Fin.rev_succ, Fin.val_castSucc, Fin.rev_zero, Fin.val_last]
      rfl
  rw [key, chanState]
  refine congrArg (fun l : List (Module.End ℂ (Matrix (L × R) (L × R) ℂ)) => l.prod _)
    (congrArg List.ofFn (funext fun i => ?_))
  rw [Realization.locN, dite_eq_left i.rev.isLt]

/-- The expectation of a function `s` of the outcome is a trace. -/
theorem sum_mul_readout [Fintype Out] [DecidableEq Out] (s : Out → ℝ)
    (ρ : Matrix (L × R) (L × R) ℂ) : ∑ o, s o * C.readout ρ o =
      ((diagonal fun p : L × R => (s (C.read p.1) : ℂ)) * ρ).trace.re := by
  have h1 : ((diagonal fun p : L × R => (s (C.read p.1) : ℂ)) * ρ).trace.re =
      ∑ x, s (C.read x) * ∑ e, (ρ (x, e) (x, e)).re := by
    rw [trace, Complex.re_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [diag_apply, diagonal_mul, Complex.re_ofReal_mul]
  rw [h1, ← sum_fiberwise univ C.read]
  refine sum_congr rfl fun o _ => ?_
  rw [readout, mul_sum]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]

end StripCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip DepthOne

/-! ### An environment with a copy of every wire -/

namespace SlotEnv

variable {B Lb Eb : Type}

/-- The configurations of the wires and of an environment that holds a copy of every wire: those of
the wires and the environment, and those of the copies. -/
def slotEquiv (B Lb Eb : Type) : (B → Lb) × (B → Lb × Eb) ≃ ((B → Lb) × (B → Eb)) × (B → Lb) where
  toFun p := ((p.1, fun b => (p.2 b).2), fun b => (p.2 b).1)
  invFun q := (q.1.1, fun b => (q.2 b, q.1.2 b))
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype B] [DecidableEq Lb]

/-- **A location that does not act on the copies of the wires.** -/
def withSlot (F : KFam ((B → Lb) × (B → Eb))) : KFam ((B → Lb) × (B → Lb × Eb)) :=
  ⟨F.idx, fun k => (F.op k ⊗ₖ (1 : Matrix (B → Lb) (B → Lb) ℂ)).submatrix (slotEquiv B Lb Eb)
    (slotEquiv B Lb Eb)⟩

/-- A state of the wires and the environment together with a state of the copies. -/
def slotState (X : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ)
    (Y : Matrix (B → Lb) (B → Lb) ℂ) :
    Matrix ((B → Lb) × (B → Lb × Eb)) ((B → Lb) × (B → Lb × Eb)) ℂ :=
  (X ⊗ₖ Y).submatrix (slotEquiv B Lb Eb) (slotEquiv B Lb Eb)

theorem withSlot_isTP [DecidableEq B] [Fintype Lb] [Fintype Eb] [DecidableEq Eb]
    {F : KFam ((B → Lb) × (B → Eb))} (hF : F.IsTP) : (withSlot F).IsTP := by
  have h1 : ∀ k : F.idx, ((withSlot F).op k)ᴴ * (withSlot F).op k =
      (((F.op k)ᴴ * F.op k) ⊗ₖ (1 : Matrix (B → Lb) (B → Lb) ℂ)).submatrix (slotEquiv B Lb Eb)
        (slotEquiv B Lb Eb) := by
    intro k
    change ((F.op k ⊗ₖ (1 : Matrix (B → Lb) (B → Lb) ℂ)).submatrix (slotEquiv B Lb Eb)
      (slotEquiv B Lb Eb))ᴴ * (F.op k ⊗ₖ (1 : Matrix (B → Lb) (B → Lb) ℂ)).submatrix
        (slotEquiv B Lb Eb) (slotEquiv B Lb Eb) = _
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul]
  change ∑ k : F.idx, _ = _
  rw [sum_congr rfl fun k _ => h1 k]
  have h2 : ∀ M : F.idx → Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ,
      ∑ k, (M k ⊗ₖ (1 : Matrix (B → Lb) (B → Lb) ℂ)).submatrix (slotEquiv B Lb Eb)
        (slotEquiv B Lb Eb) = ((∑ k, M k) ⊗ₖ (1 : Matrix (B → Lb) (B → Lb) ℂ)).submatrix
          (slotEquiv B Lb Eb) (slotEquiv B Lb Eb) := by
    intro M
    ext p q
    simp only [Matrix.sum_apply, submatrix_apply, kroneckerMap_apply, sum_mul]
  rw [h2, show ∑ k, (F.op k)ᴴ * F.op k = 1 from hF, one_kronecker_one, submatrix_one_equiv]

/-- The action of a location on a state of the wires, the environment and the copies. -/
theorem map_withSlot [DecidableEq B] [Fintype Lb] [Fintype Eb] (F : KFam ((B → Lb) × (B → Eb)))
    (X : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) (Y : Matrix (B → Lb) (B → Lb) ℂ) :
    (withSlot F).toKraus.map (slotState X Y) = slotState (F.toKraus.map X) Y := by
  have h1 : ∀ k : F.idx, (withSlot F).op k * slotState X Y * ((withSlot F).op k)ᴴ =
      slotState (F.op k * X * (F.op k)ᴴ) Y := by
    intro k
    change (F.op k ⊗ₖ (1 : Matrix (B → Lb) (B → Lb) ℂ)).submatrix (slotEquiv B Lb Eb)
      (slotEquiv B Lb Eb) * slotState X Y * ((F.op k ⊗ₖ (1 : Matrix (B → Lb) (B → Lb) ℂ)).submatrix
        (slotEquiv B Lb Eb) (slotEquiv B Lb Eb))ᴴ = _
    rw [slotState, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    rfl
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  refine (sum_congr rfl fun (k : F.idx) _ => h1 k).trans ?_
  ext p q
  exact (Matrix.sum_apply p q univ _).trans ((sum_mul univ _ _).symm.trans
    (congrArg (· * Y (fun b => (p.2 b).1) fun b => (q.2 b).1) (Matrix.sum_apply _ _ univ _).symm))

/-- A location on the wires of `S` and their environments stays one. -/
theorem isBlockLocal_withSlot {F : KFam ((B → Lb) × (B → Eb))} {S : Finset B} {k : F.idx}
    (h : IsBlockLocal (F.op k) S) : IsBlockLocal ((withSlot F).op k) S := by
  have key : ∀ σ τ : B → Lb × (Lb × Eb), regroupOp ((withSlot F).op k) σ τ =
      regroupOp (F.op k) (fun b => ((σ b).1, (σ b).2.2)) (fun b => ((τ b).1, (τ b).2.2)) *
        if (fun b => (σ b).2.1) = fun b => (τ b).2.1 then 1 else 0 := fun σ τ => rfl
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [key]
    by_cases hs : (fun b => (σ b).2.1) = fun b => (τ b).2.1
    · refine mul_eq_zero_of_left (h.1 _ _ ⟨v, hv, fun he => hne ?_⟩) _
      have h5 := Prod.ext_iff.1 he
      exact Prod.ext h5.1 (Prod.ext (congrFun hs v) h5.2)
    · rw [ite_eq_right hs, mul_zero]
  · rw [key, key]
    have h5 : ((fun b => (σ b).2.1) = fun b => (τ b).2.1) ↔
        ((fun b => (σ' b).2.1) = fun b => (τ' b).2.1) := by
      have h6 : ∀ b, (σ b).2.1 = (τ b).2.1 ↔ (σ' b).2.1 = (τ' b).2.1 := fun b => by
        by_cases hb : b ∈ S
        · rw [h1 b hb, h2 b hb]
        · rw [h3 b hb, h4 b hb]
          simp
      rw [funext_iff, funext_iff]
      exact forall_congr' h6
    refine congrArg₂ _ (h.2 _ _ _ _ (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
      fun v hv => ?_) (if_congr h5 rfl rfl)
    · simp only [h1 v hv]
    · simp only [h2 v hv]
    · simp only [h3 v hv]
    · simp only [h4 v hv]

/-- A location without fault stays one. -/
theorem cohIdealOn_withSlot {G : KFam (B → Lb)} {F : KFam ((B → Lb) × (B → Eb))}
    (h : KFam.CohIdealOn G F) : KFam.CohIdealOn G (withSlot F) := by
  intro k
  obtain ⟨A, hA⟩ := h k
  let e : (B → Lb × Eb) ≃ (B → Eb) × (B → Lb) :=
    { toFun := fun r => (fun b => (r b).2, fun b => (r b).1)
      invFun := fun q b => (q.2 b, q.1 b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun a => (A a ⊗ₖ (1 : Matrix (B → Lb) (B → Lb) ℂ)).submatrix e e, ?_⟩
  change (F.op k ⊗ₖ (1 : Matrix (B → Lb) (B → Lb) ℂ)).submatrix (slotEquiv B Lb Eb)
    (slotEquiv B Lb Eb) = _
  rw [hA]
  ext p q
  simp only [Matrix.sum_apply, submatrix_apply, kroneckerMap_apply, sum_mul]
  exact sum_congr rfl fun a _ => mul_assoc _ _ _

/-! ### The exchange of wires with their copies -/

variable [DecidableEq B]

/-- The exchange of the wires of `A` with their copies, on configurations. -/
def swapFun (A : Finset B) (p : (B → Lb) × (B → Lb × Eb)) : (B → Lb) × (B → Lb × Eb) :=
  (fun b => if b ∈ A then (p.2 b).1 else p.1 b,
    fun b => if b ∈ A then (p.1 b, (p.2 b).2) else p.2 b)

omit [Fintype B] [DecidableEq Lb] in
theorem swapFun_swapFun {A A' : Finset B} (h : Disjoint A A') (p : (B → Lb) × (B → Lb × Eb)) :
    swapFun A (swapFun A' p) = swapFun (A ∪ A') p := by
  have h1 : ∀ b, b ∈ A → b ∉ A' := fun b hb => disjoint_left.1 h hb
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_) <;>
  · by_cases hA : b ∈ A
    · simp [swapFun, hA, h1 b hA]
    · by_cases hA' : b ∈ A' <;> simp [swapFun, hA, hA']

omit [Fintype B] [DecidableEq Lb] in
theorem swapFun_involutive (A : Finset B) :
    Function.Involutive (swapFun (Lb := Lb) (Eb := Eb) A) := fun p => by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_) <;>
    by_cases hA : b ∈ A <;> simp [swapFun, hA]

variable [DecidableEq Eb]

/-- **The exchange of the wires of `A` with their copies.** -/
def swapFam (A : Finset B) : KFam ((B → Lb) × (B → Lb × Eb)) :=
  KFam.ofKraus (KrausFamily.single (permM (swapFun A)))

theorem swapFam_isTP [Fintype Lb] [Fintype Eb] (A : Finset B) :
    (swapFam (Lb := Lb) (Eb := Eb) A).IsTP := by
  change ∑ _k : Unit, (permM (swapFun A))ᴴ * permM (swapFun A) = 1
  rw [univ_unique, sum_singleton,
    Wire.conjTranspose_permM_mul_self (swapFun_involutive A).injective]

theorem map_swapFam [Fintype Lb] [Fintype Eb] (A : Finset B)
    (X : Matrix ((B → Lb) × (B → Lb × Eb)) ((B → Lb) × (B → Lb × Eb)) ℂ) :
    (swapFam A).toKraus.map X = X.submatrix (swapFun A) (swapFun A) := by
  refine (KrausFamily.map_single (permM (swapFun A)) X).trans ?_
  ext p q
  have hiff : ∀ p a : (B → Lb) × (B → Lb × Eb), p = swapFun A a ↔ a = swapFun A p := fun p a =>
    ⟨fun h => by rw [h, swapFun_involutive A], fun h => by rw [h, swapFun_involutive A]⟩
  simp [Matrix.mul_apply, permM_apply, hiff p, hiff q]

/-- The exchanges of disjoint sets of wires with their copies together. -/
theorem map_swapFam_union [Fintype Lb] [Fintype Eb] {A A' : Finset B} (h : Disjoint A A') :
    ((swapFam (Lb := Lb) (Eb := Eb) A).toKraus.map : Module.End ℂ _) *
      (swapFam A').toKraus.map = (swapFam (A ∪ A')).toKraus.map := by
  refine LinearMap.ext fun X => ?_
  rw [mul_apply_eq_comp, map_swapFam, map_swapFam, map_swapFam, submatrix_submatrix]
  have h1 : swapFun (Lb := Lb) (Eb := Eb) A' ∘ swapFun A = swapFun (A ∪ A') := by
    rw [union_comm]
    exact funext fun p => swapFun_swapFun h.symm p
  rw [h1]

/-- The exchange acts on the wires of `A` and their environments. -/
theorem isBlockLocal_swapFam {A S : Finset B} (hA : A ⊆ S)
    (k : (swapFam (Lb := Lb) (Eb := Eb) A).idx) : IsBlockLocal ((swapFam A).op k) S := by
  have key : ∀ σ τ : B → Lb × (Lb × Eb), regroupOp ((swapFam A).op k) σ τ =
      if ∀ b, σ b = if b ∈ A then ((τ b).2.1, ((τ b).1, (τ b).2.2)) else τ b then 1 else 0 := by
    intro σ τ
    change (if ((fun b => (σ b).1, fun b => (σ b).2) : (B → Lb) × (B → Lb × Eb)) =
      swapFun A (fun b => (τ b).1, fun b => (τ b).2) then (1 : ℂ) else 0) = _
    refine if_congr ?_ rfl rfl
    rw [Prod.ext_iff, funext_iff, funext_iff, ← forall_and]
    refine forall_congr' fun b => ?_
    by_cases hb : b ∈ A <;> simp [swapFun, hb, Prod.ext_iff]
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [key, ite_eq_right fun h => hne ((h v).trans (ite_eq_right fun h' => hv (hA h')))]
  · rw [key, key]
    refine if_congr (forall_congr' fun b => ?_) rfl rfl
    by_cases hb : b ∈ S
    · rw [h1 b hb, h2 b hb]
    · rw [ite_eq_right fun h => hb (hA h), ite_eq_right fun h => hb (hA h), h3 b hb, h4 b hb]
      simp

/-- The exchange of no wire. -/
theorem map_swapFam_empty [Fintype Lb] [Fintype Eb] :
    (swapFam (Lb := Lb) (Eb := Eb) (∅ : Finset B)).toKraus.map = LinearMap.id := by
  refine LinearMap.ext fun X => ?_
  have h : swapFun (Lb := Lb) (Eb := Eb) (∅ : Finset B) = id := funext fun p => by simp [swapFun]
  rw [map_swapFam, h, submatrix_id_id, LinearMap.id_apply]

omit [DecidableEq Lb] [DecidableEq Eb] in
/-- Locations on disjoint sets of wires and their environments commute. -/
theorem map_commute [Fintype Lb] [Fintype Eb] {F G : KFam ((B → Lb) × (B → Eb))} {S T : Finset B}
    (hF : ∀ k, IsBlockLocal (F.op k) S) (hG : ∀ k, IsBlockLocal (G.op k) T) (h : Disjoint S T) :
    Commute (F.toKraus.map : Module.End ℂ _) (G.toKraus.map : Module.End ℂ _) := by
  refine LinearMap.ext fun X => ?_
  change F.toKraus.map (G.toKraus.map X) = G.toKraus.map (F.toKraus.map X)
  rw [← KrausFamily.map_comp, ← KrausFamily.map_comp, KrausFamily.map_apply, KrausFamily.map_apply]
  refine Fintype.sum_equiv (Equiv.prodComm F.idx G.idx) _ _ fun p => ?_
  have h1 : F.op p.1 * G.op p.2 = G.op p.2 * F.op p.1 :=
    AdaptiveCM.isBlockLocal_commute (hF p.1) (hG p.2) h
  change (F.op p.1 * G.op p.2) * X * (F.op p.1 * G.op p.2)ᴴ = _
  rw [h1]
  rfl

end SlotEnv

/-! ### Arbitrary initial states -/

open SlotEnv

variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **The first location of a wire**: the wires on which no location is before the location `j`. -/
def WSpec.firstOn (Ws : WSpec W n Out) (j : Fin (n + 2)) : Finset W :=
  (Ws.supp j).filter fun w => ∀ j' < j, w ∉ Ws.supp j'

/-- **If faults at an initial set of locations do not change the outcome distribution, it does not
depend on the initial state** (Gottesman, Section 15.4.3): let every realization with faults in `Φ`
and in the initial set `I` have the outcome distribution `τ`. Then channels on the wires of the
locations and their environments, which are without fault at the locations outside `Φ` and `I`, have
the outcome distribution `τ` for every joint initial state `σ` of the wires and the environment. -/
theorem WSpec.chanOut_eq_of_isInitial (Ws : WSpec W n Out) {I : Finset (Fin (n + 2))}
    (hI : Ws.IsInitial I) {Φ : Finset (Fin (n + 2))} {τ : Out → ℝ}
    (hτ : ∀ r : Ws.noisy.Real (Φ ∪ I), Ws.noisy.out r = τ) {Eb : Type} [Fintype Eb]
    [DecidableEq Eb] {F : Fin (n + 2) → KFam ((W → F2) × (W → Eb))} (hF : ∀ j, (F j).IsTP)
    (hFl : ∀ j k, IsBlockLocal ((F j).op k) (Ws.supp j))
    (hFi : ∀ j ∉ Φ ∪ I, KFam.CohIdealOn (Ws.kind j).fam (F j))
    {σ : Matrix ((W → F2) × (W → Eb)) ((W → F2) × (W → Eb)) ℂ} (hσ : σ.PosSemidef)
    (hσ1 : σ.trace = 1) : Ws.circuit.shadow.chanOut σ F = τ := by
  set C := Ws.circuit.shadow with hC
  have hfirst : ∀ j, Ws.firstOn j ⊆ Ws.supp j := fun j => filter_subset _ _
  -- every wire has its first location in `I`
  have hempty : ∀ j ∉ I, Ws.firstOn j = ∅ := by
    intro j hj
    refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
    obtain ⟨hw, hw'⟩ := mem_filter.1 hw
    obtain ⟨j₀, hj₀, hw₀⟩ := hI.2 w
    rcases lt_trichotomy j j₀ with h | rfl | h
    · exact hj (hI.1 j j₀ w h hw hw₀ hj₀)
    · exact hj hj₀
    · exact hw' j₀ h hw₀
  have hdisj : ∀ i j, i ≠ j → Disjoint (Ws.firstOn i) (Ws.firstOn j) := by
    intro i j hij
    refine disjoint_left.2 fun w hw hw' => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact (mem_filter.1 hw').2 i h (mem_filter.1 hw).1
    · exact (mem_filter.1 hw).2 j h (mem_filter.1 hw').1
  have huniv : univ.biUnion Ws.firstOn = univ := by
    refine eq_univ_of_forall fun w => ?_
    obtain ⟨j₀, -, hw₀⟩ := hI.2 w
    have hne : (univ.filter fun j => w ∈ Ws.supp j).Nonempty :=
      ⟨j₀, mem_filter.2 ⟨mem_univ _, hw₀⟩⟩
    obtain ⟨-, h1⟩ := mem_filter.1 ((univ.filter fun j => w ∈ Ws.supp j).min'_mem hne)
    refine mem_biUnion.2 ⟨_, mem_univ _, mem_filter.2 ⟨h1, fun j' hj' hw' => ?_⟩⟩
    exact absurd ((univ.filter fun j => w ∈ Ws.supp j).min'_le j'
      (mem_filter.2 ⟨mem_univ _, hw'⟩)) (not_le.2 hj')
  -- the copies and the environment in the state `σ`
  let e : (W → F2 × Eb) ≃ (W → F2) × (W → Eb) := Equiv.arrowProdEquivProdArrow W _ _
  let G : Fin (n + 2) → KFam ((W → F2) × (W → F2 × Eb)) := fun j =>
    (withSlot (F j)).comp (swapFam (Ws.firstOn j))
  let s : C.Realization (W → F2 × Eb) univ :=
    { env := σ.submatrix e e
      env_psd := hσ.submatrix _
      env_trace := by
        rw [← hσ1, trace, trace]
        exact e.sum_comp fun x => σ x x
      loc := G
      loc_tp := fun j => (withSlot_isTP (hF j)).comp (swapFam_isTP _)
      loc_ideal := fun j hj => absurd (mem_univ j) hj }
  have hid : ∀ j ∉ Φ ∪ I, KFam.CohIdealOn (Ws.circuit.gate j) (s.loc j) := by
    rintro j hj ⟨k', k⟩
    obtain ⟨A, hA⟩ := cohIdealOn_withSlot (hFi j hj) k
    refine ⟨A, Eq.trans ?_ hA⟩
    change (withSlot (F j)).op k * permM (swapFun (Ws.firstOn j)) = _
    have h1 : swapFun (Lb := F2) (Eb := Eb) (Ws.firstOn j) = id := by
      rw [hempty j fun h => hj (mem_union_right _ h)]
      exact funext fun p => by simp [swapFun]
    rw [h1, permM_id, Matrix.mul_one]
  have hloc : ∀ j k, IsBlockLocal ((s.loc j).op k) (Ws.supp j) := fun j k =>
    IsBlockLocal.mul (isBlockLocal_withSlot (hFl j k.2)) (isBlockLocal_swapFam (hfirst j) k.1)
  let r : Ws.noisy.Real (Φ ∪ I) :=
    ⟨⟨F2 × Eb, inferInstance, inferInstance⟩, ChCircuit.CohLocalRealization.ofShadow s hid hloc⟩
  have h1 : Ws.noisy.out r = C.readout (s.state (n + 2)) :=
    (ChCircuit.CohLocalRealization.toCohRealization
      (ChCircuit.CohLocalRealization.ofShadow s hid hloc)).out_eq_readout
  -- the exchanges take place before all locations
  have h2 : s.state (n + 2) =
      slotState (StripCircuit.chanState σ F) (vecMulVec C.input (star C.input)) := by
    rw [s.state_eq_chanState, StripCircuit.chanState]
    have h3 : (fun i : Fin (n + 2) => ((s.loc i.rev).toKraus.map : Module.End ℂ _)) =
        fun i => ((withSlot (F i.rev)).toKraus.map : Module.End ℂ _) *
          (swapFam (Ws.firstOn i.rev)).toKraus.map :=
      funext fun i => LinearMap.ext fun X => KFam.map_toKraus_comp _ _ X
    rw [h3, List.prod_ofFn_rev_mul (fun j => ((withSlot (F j)).toKraus.map : Module.End ℂ _))
      (fun j => (swapFam (Ws.firstOn j)).toKraus.map) fun i j hij => ?_,
      List.prod_ofFn_rev_biUnion (f := fun A => ((swapFam A).toKraus.map : Module.End ℂ _))
        map_swapFam_empty (fun _ _ => map_swapFam_union) _ hdisj,
      huniv, mul_apply_eq_comp, map_swapFam]
    · have h4 : s.initState.submatrix (swapFun univ) (swapFun univ) =
          slotState σ (vecMulVec C.input (star C.input)) := by
        ext p q
        change vecMulVec C.input (star C.input) (swapFun univ p).1 (swapFun univ q).1 *
          σ (e (swapFun univ p).2) (e (swapFun univ q).2) = _
        rw [mul_comm]
        simp only [swapFun, mem_univ, ite_true]
        rfl
      rw [h4]
      have h5 : ∀ (l : List (KFam ((W → F2) × (W → Eb)))) X Y,
          (l.map fun K => ((withSlot K).toKraus.map : Module.End ℂ _)).prod (slotState X Y) =
            slotState ((l.map fun K => (K.toKraus.map : Module.End ℂ _)).prod X) Y := by
        intro l X Y
        induction l with
        | nil => rfl
        | cons K l ih =>
          rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, map_withSlot, List.map_cons,
            List.prod_cons, mul_apply_eq_comp]
      have h6 := h5 (List.ofFn fun i : Fin (n + 2) => F i.rev) σ (vecMulVec C.input (star C.input))
      rw [List.map_ofFn, List.map_ofFn] at h6
      exact h6
    · refine map_commute (isBlockLocal_swapFam subset_rfl)
        (fun k => isBlockLocal_withSlot (hFl j k)) (disjoint_left.2 fun w hw hw' => ?_)
      exact (mem_filter.1 hw).2 j hij hw'
  rw [← hτ r, h1, h2]
  -- the readout of the wires
  funext o
  refine sum_congr rfl fun x _ => ?_
  have h7 : ∑ y, (vecMulVec C.input (star C.input) y y) = 1 := by
    have h8 := trace_vecMulVec C.input (star C.input)
    rw [dotProduct_comm, C.input_norm] at h8
    exact h8
  have h9 : ∀ Y : Matrix ((W → F2) × (W → Eb)) ((W → F2) × (W → Eb)) ℂ, (∑ g : W → Eb,
      Y (x, g) (x, g)) = ∑ g : W → F2 × Eb, slotState Y (vecMulVec C.input (star C.input))
        (x, g) (x, g) := by
    intro Y
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun g _ => ?_
    change _ = ∑ y, Y (x, g) (x, g) * vecMulVec C.input (star C.input) y y
    rw [← mul_sum, h7, mul_one]
  rw [← Complex.re_sum, ← Complex.re_sum, h9]

end HilbertMB
