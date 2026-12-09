/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BalancedProduct

/-!
# Homology of quotient complexes and balanced products for groups of odd order

Breuckmann–Eberhardt (arXiv:2103.06309v2, App. A.6, L1081–1082) state a Künneth formula for
the balanced product `C ⊗_G D` of complexes with an action of a finite group of odd order.
Over `𝔽₂` the quotient of a complex by a group action is the complex of orbit chains, and for a
group of **odd** order the pullback of chains along the orbit map identifies the quotient
complex with the subcomplex of `G`-invariant chains. Its homology is therefore the invariant
homology of the original complex: `H_n(C/G) ≅ (Z_n(C) ∩ C_n^G) / (B_n(C) ∩ C_n^G)`.

Applied to the diagonal action on `C ⊗ D`, this computes the homology of the balanced product
`C ⊗_G D = (C ⊗ D)/G` as the invariant homology of the tensor product complex.

## Main statements

* `ComplexAction.invariants`: the `G`-invariant `n`-chains.
* `ComplexAction.pullback`: pulling back orbit chains along the orbit map.
* `ComplexAction.d_mulVec_pullback`: the pullback is a chain map (for `|G|` odd).
* `ComplexAction.range_pullback`: its image is the invariant chains (for `|G|` odd).
* `ComplexAction.map_pullback_cycles`, `ComplexAction.map_pullback_boundaries`: the pullback
  carries the cycles and boundaries of the quotient onto the invariant cycles and boundaries.
* `ComplexAction.betti_quotient`: `b_n(C/G) = dim (Z_n ∩ C_n^G) - dim (B_n ∩ C_n^G)`.
* `ComplexAction.betti_balancedProduct`: the same for `C ⊗_G D` and the invariant chains of
  `C ⊗ D`.
* `ComplexAction.OrderTwo.betti_quotient_ne`: for `G` of order two the formula fails
  (`b₀(C/G) = 1`, invariant homology `0`).

**Scope restriction (invariant homology):** the review states the balanced Künneth formula
`H_n(C ⊗_G D) ≅ ⊕_{p+q=n} H_p(C) ⊗_G H_q(D)` for `|G|` odd (App. A.6, L1081–1082, after
arXiv:2012.09271). Formalized here is only the reduction of the homology of `C ⊗_G D` to the
`G`-invariant homology of `C ⊗ D`; the identification of the invariant homology with
`⊕ H_p(C) ⊗_G H_q(D)` is in `Stabilizer/BalancedKunnethFormula.lean`
(`ComplexAction.betti_balancedProduct_eq_sum`). The odd order is used: for `ℤ/2` acting freely
on the two-term complex `𝔽₂[ℤ/2] → 𝔽₂[ℤ/2]`, multiplication by `1 + g`, the quotient has zero
boundary, so `b_0(C/G) = 1`, while every invariant `0`-chain is a boundary
(`ComplexAction.OrderTwo.betti_quotient_ne`). Recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, section "BE-11: the balanced Künneth
formula".
-/

open Finset Matrix

namespace ComplexAction

variable {G : Type*} [Group G] {C : BasedComplex} (A : ComplexAction G C)

/-! ### Invariant chains and the pullback of orbit chains -/

/-- The **`G`-invariant `n`-chains** `C_n^G = {x | x(g a) = x(a)}`. -/
def invariants (n : ℕ) : Submodule F2 (C.Cell n → F2) where
  carrier := {x | ∀ (g : G) a, x (A.act n g a) = x a}
  add_mem' hx hy g a := by simp only [Pi.add_apply, hx g a, hy g a]
  zero_mem' _ _ := rfl
  smul_mem' c x hx g a := by simp only [Pi.smul_apply, hx g a]

theorem mem_invariants {n : ℕ} {x : C.Cell n → F2} :
    x ∈ A.invariants n ↔ ∀ (g : G) a, x (A.act n g a) = x a :=
  Iff.rfl

/-- The **pullback of orbit chains** along the orbit map, `y ↦ y ∘ [·]`. -/
def pullback (n : ℕ) : (A.Orbit n → F2) →ₗ[F2] (C.Cell n → F2) :=
  LinearMap.funLeft F2 F2 (A.orbit n)

@[simp] theorem pullback_apply (n : ℕ) (y : A.Orbit n → F2) (a : C.Cell n) :
    A.pullback n y a = y (A.orbit n a) :=
  rfl

theorem pullback_injective (n : ℕ) : Function.Injective (A.pullback n) :=
  LinearMap.funLeft_injective_of_surjective _ _ _ fun q => ⟨q.out, A.orbit_out n q⟩

theorem pullback_mem_invariants (n : ℕ) (y : A.Orbit n → F2) :
    A.pullback n y ∈ A.invariants n := fun g a => by
  simp only [pullback_apply, orbit_act]

/-! ### Orbit counting for groups of odd order -/

section Counting

variable [Fintype G]

/-- The group elements carrying `a` to a point `a'` of its orbit are as many as those fixing
`a` (a coset of the stabilizer). -/
theorem card_act_eq_card_stabilizer (n : ℕ) {a a' : C.Cell n}
    (h : A.orbit n a' = A.orbit n a) :
    #(univ.filter fun g : G => A.act n g a = a') =
      #(univ.filter fun g : G => A.act n g a = a) := by
  classical
  obtain ⟨k, hk⟩ := A.orbit_eq_iff.1 h.symm
  refine Finset.card_nbij' (fun g => k⁻¹ * g) (fun g => k * g) (fun g hg => ?_) (fun g hg => ?_)
    (fun g _ => by simp only [mul_inv_cancel_left]) (fun g _ => by simp only [inv_mul_cancel_left])
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [act_mul_apply, hg, ← hk, act_inv_act]
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [act_mul_apply, hg, hk]

/-- **Orbit–stabilizer**: `|G a| · |G_a| = |G|`. -/
theorem card_orbit_mul_card_stabilizer (n : ℕ) (a : C.Cell n) :
    #(univ.filter fun a' => A.orbit n a' = A.orbit n a) *
        #(univ.filter fun g : G => A.act n g a = a) = Fintype.card G := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset G))
    (f := fun g : G => A.act n g a) (t := univ.filter fun a' => A.orbit n a' = A.orbit n a)
    (fun g _ => by simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, orbit_act])
  rw [Finset.sum_const_nat fun a' ha' => A.card_act_eq_card_stabilizer n (mem_filter.1 ha').2,
    Finset.card_univ] at h
  exact h.symm

/-- For a group of odd order, summing over the group is summing over the orbit:
`Σ_g f(g a) = Σ_{a' ∈ G a} f(a')`. -/
theorem sum_act_eq_sum_orbit (hG : Odd (Fintype.card G)) (n : ℕ) (f : C.Cell n → F2)
    (a : C.Cell n) :
    ∑ g : G, f (A.act n g a) = ∑ a' ∈ univ.filter fun a' => A.orbit n a' = A.orbit n a, f a' := by
  classical
  have hodd : Odd #(univ.filter fun g : G => A.act n g a = a) := by
    have h := A.card_orbit_mul_card_stabilizer n a
    rw [← h] at hG
    exact (Nat.odd_mul.1 hG).2
  rw [← Finset.sum_fiberwise_of_maps_to' (s := univ) (g := fun g : G => A.act n g a)
    (t := univ.filter fun a' => A.orbit n a' = A.orbit n a)
    (fun g _ => by simp only [mem_filter, mem_univ, true_and, orbit_act]) f]
  refine Finset.sum_congr rfl fun a' ha' => ?_
  rw [Finset.sum_const, A.card_act_eq_card_stabilizer n (mem_filter.1 ha').2, nsmul_eq_mul,
    ZMod.natCast_eq_one_iff_odd.2 hodd, one_mul]

/-- For a group of odd order, the sum of `∂` over the orbit of the first argument equals the
sum over the orbit of the second: `Σ_{b ∈ G b₀} ∂(a, b) = Σ_{a' ∈ G a} ∂(a', b₀)`. -/
theorem sum_orbit_d_comm (hG : Odd (Fintype.card G)) (i : ℕ) (a : C.Cell i)
    (b₀ : C.Cell (i + 1)) :
    ∑ b ∈ univ.filter (fun b => A.orbit (i + 1) b = A.orbit (i + 1) b₀), C.d i a b =
      ∑ a' ∈ univ.filter (fun a' => A.orbit i a' = A.orbit i a), C.d i a' b₀ := by
  rw [← A.sum_act_eq_sum_orbit hG, ← A.sum_act_eq_sum_orbit hG]
  calc ∑ g : G, C.d i a (A.act (i + 1) g b₀)
      = ∑ g : G, C.d i (A.act i g⁻¹ a) b₀ := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← A.d_act i g⁻¹ a (A.act (i + 1) g b₀), act_inv_act]
    _ = ∑ g : G, C.d i (A.act i g a) b₀ :=
        Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl

/-- **The pullback is a chain map** for a group of odd order:
`∂ (y ∘ [·]) = (∂̄ y) ∘ [·]`. -/
theorem d_mulVec_pullback (hG : Odd (Fintype.card G)) (i : ℕ) (y : A.Orbit (i + 1) → F2) :
    C.d i *ᵥ A.pullback (i + 1) y = A.pullback i (A.quotientD i *ᵥ y) := by
  classical
  funext a
  simp only [mulVec, dotProduct, pullback_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := A.orbit (i + 1))
    (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq : ∀ b ∈ univ.filter (fun b => A.orbit (i + 1) b = q),
      C.d i a b * y (A.orbit (i + 1) b) = C.d i a b * y q := fun b hb => by
    rw [(mem_filter.1 hb).2]
  rw [Finset.sum_congr rfl hq, ← Finset.sum_mul]
  congr 1
  have hfilt : (univ.filter fun b => A.orbit (i + 1) b = q) =
      univ.filter fun b => A.orbit (i + 1) b = A.orbit (i + 1) q.out := by
    rw [orbit_out]
  rw [hfilt, A.sum_orbit_d_comm hG, quotientD, Matrix.of_apply]

omit [Fintype G] in
/-- The orbit sums `P x = (Σ_{a ∈ q} x a)_q` are a chain map: `∂̄ (P x) = P (∂ x)`. -/
theorem quotientD_mulVec_proj (i : ℕ) (x : C.Cell (i + 1) → F2) :
    A.quotientD i *ᵥ (A.proj (i + 1) *ᵥ x) = A.proj i *ᵥ (C.d i *ᵥ x) := by
  rw [mulVec_mulVec, proj_mul_d, ← mulVec_mulVec]

/-- For a group of odd order, an invariant chain is the pullback of its orbit sums. -/
theorem pullback_proj_of_mem (hG : Odd (Fintype.card G)) {n : ℕ} {x : C.Cell n → F2}
    (hx : x ∈ A.invariants n) : A.pullback n (A.proj n *ᵥ x) = x := by
  classical
  funext a
  simp only [pullback_apply, mulVec, dotProduct, proj, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [← Finset.sum_filter, ← A.sum_act_eq_sum_orbit hG]
  simp only [hx _ a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ZMod.natCast_eq_one_iff_odd.2 hG, one_mul]

/-- For a group of odd order, the pulled-back orbit chains are exactly the invariant chains. -/
theorem range_pullback (hG : Odd (Fintype.card G)) (n : ℕ) :
    LinearMap.range (A.pullback n) = A.invariants n := by
  refine le_antisymm ?_ fun x hx => ⟨A.proj n *ᵥ x, A.pullback_proj_of_mem hG hx⟩
  rintro _ ⟨y, rfl⟩
  exact A.pullback_mem_invariants n y

/-! ### Cycles, boundaries and Betti numbers -/

omit [Fintype G] in
theorem finrank_map_pullback {n : ℕ} (p : Submodule F2 (A.Orbit n → F2)) :
    Module.finrank F2 (p.map (A.pullback n)) = Module.finrank F2 p :=
  (Submodule.equivMapOfInjective _ (A.pullback_injective n) p).finrank_eq.symm

/-- **Cycles of the quotient** (odd order): the pullback carries `Z_n(C/G)` onto
`Z_n(C) ∩ C_n^G`. -/
theorem map_pullback_cycles (hG : Odd (Fintype.card G)) :
    ∀ n, (A.quotient.cycles n).map (A.pullback n) = C.cycles n ⊓ A.invariants n
  | 0 => by
    change (⊤ : Submodule F2 (A.Orbit 0 → F2)).map (A.pullback 0) = ⊤ ⊓ A.invariants 0
    rw [Submodule.map_top, top_inf_eq, A.range_pullback hG]
  | i + 1 => by
    ext x
    change x ∈ (LinearMap.ker (A.quotientD i).mulVecLin).map (A.pullback (i + 1)) ↔
      x ∈ LinearMap.ker (C.d i).mulVecLin ⊓ A.invariants (i + 1)
    simp only [Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_inf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, A.pullback_mem_invariants _ y⟩
      rw [A.d_mulVec_pullback hG, hy, map_zero]
    · rintro ⟨hx, hinv⟩
      refine ⟨A.proj (i + 1) *ᵥ x, ?_, A.pullback_proj_of_mem hG hinv⟩
      rw [quotientD_mulVec_proj, hx, mulVec_zero]

/-- **Boundaries of the quotient** (odd order): the pullback carries `B_n(C/G)` onto
`B_n(C) ∩ C_n^G`. -/
theorem map_pullback_boundaries (hG : Odd (Fintype.card G)) (n : ℕ) :
    (A.quotient.boundaries n).map (A.pullback n) = C.boundaries n ⊓ A.invariants n := by
  ext x
  change x ∈ (LinearMap.range (A.quotientD n).mulVecLin).map (A.pullback n) ↔
    x ∈ LinearMap.range (C.d n).mulVecLin ⊓ A.invariants n
  simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_inf]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨⟨A.pullback (n + 1) z, A.d_mulVec_pullback hG n z⟩,
      A.pullback_mem_invariants n _⟩
  · rintro ⟨⟨z, rfl⟩, hinv⟩
    refine ⟨A.proj n *ᵥ (C.d n *ᵥ z), ⟨A.proj (n + 1) *ᵥ z, A.quotientD_mulVec_proj n z⟩, ?_⟩
    exact A.pullback_proj_of_mem hG hinv

/-- **Homology of the quotient complex is invariant homology** (odd order;
Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082, reduced form):
`b_n(C/G) = dim (Z_n(C) ∩ C_n^G) - dim (B_n(C) ∩ C_n^G)`. -/
theorem betti_quotient (hG : Odd (Fintype.card G)) (n : ℕ) :
    A.quotient.betti n = Module.finrank F2 (C.cycles n ⊓ A.invariants n : Submodule F2 _) -
      Module.finrank F2 (C.boundaries n ⊓ A.invariants n : Submodule F2 _) := by
  have hZ := A.finrank_map_pullback (A.quotient.cycles n)
  have hB := A.finrank_map_pullback (A.quotient.boundaries n)
  rw [A.map_pullback_cycles hG] at hZ
  rw [A.map_pullback_boundaries hG] at hB
  have h := A.quotient.betti_add_rank n
  rw [← BasedComplex.finrank_boundaries] at h
  rw [hZ, hB]
  exact Nat.eq_sub_of_add_eq h

end Counting

/-! ### The balanced product -/

section BalancedProduct

variable [Fintype G] {D : BasedComplex} (B : ComplexAction G D)

/-- **Homology of the balanced product** (odd order; Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082, reduced form): the Betti numbers of `C ⊗_G D` are the
dimensions of the `G`-invariant homology of `C ⊗ D` under the diagonal action. -/
theorem betti_balancedProduct (hG : Odd (Fintype.card G)) (n : ℕ) :
    (A.balancedProduct B).betti n =
      Module.finrank F2
          ((C.tensor D).cycles n ⊓ (A.tensor B).invariants n : Submodule F2 _) -
        Module.finrank F2
          ((C.tensor D).boundaries n ⊓ (A.tensor B).invariants n : Submodule F2 _) :=
  (A.tensor B).betti_quotient hG n

end BalancedProduct

/-! ### The order-two counterexample

The odd order is needed (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082, scope
of the balanced Künneth formula): the group `Perm (Fin 2)` of order two acts
freely, by the swap, on the two-term complex `𝔽₂[ℤ/2] → 𝔽₂[ℤ/2]`, multiplication by `1 + g`
(the all-ones `2 × 2` matrix). The quotient complex has zero boundary and `b₀ = 1`, while every
invariant `0`-chain is a boundary, so the invariant homology vanishes and the conclusion of
`ComplexAction.betti_quotient` fails. -/

namespace OrderTwo

/-- Multiplication by `1 + g` on `𝔽₂[ℤ/2]`: the all-ones matrix. -/
def H : Matrix (Fin 2) (Fin 2) F2 := fun _ _ => 1

/-- The swap action of `Perm (Fin 2)` on the bits and the checks. -/
def action : ComplexAction (Equiv.Perm (Fin 2)) (BasedComplex.ofMatrix H) :=
  ComplexAction.ofMatrix H (MonoidHom.id _) (MonoidHom.id _) fun _ _ _ => rfl

theorem card_group : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

theorem not_odd_card_group : ¬Odd (Fintype.card (Equiv.Perm (Fin 2))) := by
  rw [card_group]
  decide

/-- The action is free. -/
theorem isFree : action.IsFree := by
  intro i g a h
  match i, a with
  | 0, a => revert g a; decide
  | 1, a => revert g a; decide
  | _ + 2, a => exact (a : Empty).elim

/-- All `0`-cells lie in one orbit. -/
theorem orbit_zero_eq (a : Fin 2) : action.orbit 0 a = action.orbit 0 (0 : Fin 2) := by
  refine action.orbit_eq_iff.2 ⟨Equiv.swap a 0, ?_⟩
  change Equiv.swap a 0 a = 0
  exact Equiv.swap_apply_left a 0

/-- The quotient boundary vanishes: every orbit of checks meets a bit twice. -/
theorem quotientD_zero : action.quotientD 0 = 0 := by
  ext q q'
  induction q using Quotient.ind with | _ a => ?_
  rw [quotientD, Matrix.of_apply, Matrix.zero_apply]
  have hfilt : (univ.filter fun a' => action.orbit 0 a' = Quotient.mk _ a) = univ := by
    ext a'
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact (orbit_zero_eq a').trans (orbit_zero_eq a).symm
  rw [hfilt]
  change ∑ a : Fin 2, H a q'.out = 0
  rw [Fin.sum_univ_two]
  rfl

theorem card_orbit_zero : Fintype.card (action.Orbit 0) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨action.orbit 0 (0 : Fin 2), fun q => ?_⟩
  induction q using Quotient.ind with | _ a => exact orbit_zero_eq a

/-- **`b₀(C/G) = 1`.** -/
theorem betti_zero_quotient : action.quotient.betti 0 = 1 := by
  change Fintype.card (action.Orbit 0) - (action.quotientD 0).rank = 1
  rw [quotientD_zero, Matrix.rank_zero, card_orbit_zero]

/-- **Every invariant `0`-chain is a boundary**: an invariant chain is constant, `(c, c)`, and
equals `H (c, 0)`. -/
theorem cycles_inf_invariants_zero :
    ((BasedComplex.ofMatrix H).cycles 0 ⊓ action.invariants 0 : Submodule F2 _) =
      (BasedComplex.ofMatrix H).boundaries 0 ⊓ action.invariants 0 := by
  refine le_antisymm (fun x hx => ?_)
    (inf_le_inf_right _ ((BasedComplex.ofMatrix H).boundaries_le_cycles 0))
  obtain ⟨-, hinv⟩ := Submodule.mem_inf.1 hx
  have h10 : x (1 : Fin 2) = x (0 : Fin 2) := hinv (Equiv.swap 0 1) (0 : Fin 2)
  refine Submodule.mem_inf.2 ⟨⟨Pi.single (0 : Fin 2) (x (0 : Fin 2)), ?_⟩, hinv⟩
  have key : ∀ i : Fin 2, (H *ᵥ Pi.single 0 (x (0 : Fin 2))) i = x i := by
    intro i
    fin_cases i
    · simp [H, mulVec_single]
    · simp [H, mulVec_single, h10]
  funext i
  exact key i

/-- **The reduction to invariant homology fails for `|G| = 2`**: `b₀(C/G) = 1`, while
`dim (Z₀ ∩ C₀^G) − dim (B₀ ∩ C₀^G) = 0`. -/
theorem betti_quotient_ne :
    action.quotient.betti 0 ≠
      Module.finrank F2 ((BasedComplex.ofMatrix H).cycles 0 ⊓ action.invariants 0 :
          Submodule F2 _) -
        Module.finrank F2 ((BasedComplex.ofMatrix H).boundaries 0 ⊓ action.invariants 0 :
          Submodule F2 _) := by
  rw [cycles_inf_invariants_zero, Nat.sub_self, betti_zero_quotient]
  exact one_ne_zero

end OrderTwo

end ComplexAction
