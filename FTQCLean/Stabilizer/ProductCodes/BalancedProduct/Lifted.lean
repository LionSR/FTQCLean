/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.BalancedProduct
import FTQCLean.Stabilizer.GroupAlgebra.PermLift
import FTQCLean.Codes.Quantum.TwistedToric

/-!
# Balanced products of free actions are lifted products

Breuckmann and Eberhardt (arXiv:2103.06309v2, App. A.6, L1083; App. A.5, L1064; Fig. 6 caption)
state that for a group acting freely the balanced product specializes to the lifted product of
Panteleev and Kalachev (arXiv:2012.04068v2). This file proves it for any finite group `G`, abelian
or not.

A matrix `A` over the group algebra `𝔽₂[G]` (`mA × nA`, entries `A i j : G → 𝔽₂`) expands to the
binary matrix `liftA A` on `(mA × G) × (nA × G)` with blocks `leftRegMatrix (A i j)`, and these
commute with right translation of the `G`-coordinate; so `G` acts freely on the two-term complex
of `liftA A` on the right (`actA`). A matrix `B` expands with blocks `rightRegMatrix (B i j)`,
which commute with left translation (`actB`). The balanced product `C_A ⊗_G C_B` then has the
check matrices of `CSSCode.groupLiftedProduct A B` (`balancedProductCSS_eq_groupLiftedProduct`):
the orbit of a cell `(u, v) = ((a, g), (b, h))` of the tensor product is labelled by
`(a, b, g h)`.

**Correction:** the review describes the passage from the hypergraph product of the expanded
matrices to the lifted product as collapsing every `ℓ² × ℓ²` block "by adding all of its
`ℓ × ℓ` submatrices" (§4.3, L551–552; App. A.5, L1054–1060). That operation sends a block
`u ⊗ v` to `|u| · v`, which forgets `u`. The correct collapse is the quotient by the diagonal
action: the basis vectors `g ⊗ h` of the tensor product are identified along orbits and labelled
by the product `g h`, so `u ⊗ v ↦ u v` (`collapse`, `collapse_eq_iff`). The lifted product check
matrices are those of Panteleev–Kalachev, `lpHX`, `lpHZ` .

## Main definitions

* `BalancedLifted.liftA`, `BalancedLifted.liftBt`: the expanded binary matrices.
* `BalancedLifted.actA`, `BalancedLifted.actB`: `G` acts freely on their complexes.
* `BalancedLifted.collapse`: the label `(a, b, g h)` of the orbit of `((a, g), (b, h))`.

## Main statements

* `IsAction.quotient_d_eq_submatrix`: the boundary of a quotient complex read through
  classifying maps of the orbits.
* `BalancedLifted.balancedProductCSS_eq_groupLiftedProduct`: the balanced product code is the
  group-algebra lifted product code, up to relabelling the qubits.
* `TwistedToric.balancedProductCSS_eq_code`: the `[[12, 2, 3]]` code of Fig. 6 is the balanced
  product over `ℤ₃` of the `3`-cycle and the `6`-cycle.
-/

open Finset Matrix

namespace BasedComplex.IsAction

variable {G : Type*} [Group G] {C : BasedComplex} {act : C.CellAction G} (A : C.IsAction act)

/-- The orbits of the cells of degree `i`, identified with `Q` through a surjective map whose
fibres are the orbits. -/
noncomputable def orbitEquivOfClassifier {i : ℕ} {Q : Type*} (p : C.Cell i → Q)
    (hp : ∀ a b, p a = p b ↔ ∃ g : G, act i g a = b) (hs : Function.Surjective p) :
    A.Orbit i ≃ Q :=
  Equiv.ofBijective (Quotient.lift p fun a b hab => (hp a b).2 hab)
    ⟨fun q q' h => by
      induction q using Quotient.inductionOn with | h a => ?_
      induction q' using Quotient.inductionOn with | h b => ?_
      exact Quotient.sound ((hp a b).1 h),
    fun y => by
      obtain ⟨a, rfl⟩ := hs y
      exact ⟨A.orbit i a, rfl⟩⟩

@[simp] theorem orbitEquivOfClassifier_orbit {i : ℕ} {Q : Type*} (p : C.Cell i → Q)
    (hp : ∀ a b, p a = p b ↔ ∃ g : G, act i g a = b) (hs : Function.Surjective p)
    (a : C.Cell i) : A.orbitEquivOfClassifier p hp hs (A.orbit i a) = p a :=
  rfl

/-- **The quotient boundary through classifying maps**: if `p`, `p'` classify the orbits of the
cells of degrees `i` and `i + 1`, and the orbit sums `Σ_{p a' = p a} ∂(a', b)` are the entries
`M (p a) (p' b)`, then the quotient boundary is `M` (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.4, L573–576). -/
theorem quotient_d_eq_submatrix {i : ℕ} {Q Q' : Type*} [DecidableEq Q] (p : C.Cell i → Q)
    (hp : ∀ a b, p a = p b ↔ ∃ g : G, act i g a = b) (hs : Function.Surjective p)
    (p' : C.Cell (i + 1) → Q')
    (hp' : ∀ a b, p' a = p' b ↔ ∃ g : G, act (i + 1) g a = b)
    (hs' : Function.Surjective p') (M : Matrix Q Q' F2)
    (hM : ∀ a b, ∑ a' ∈ univ.filter (fun a' => p a' = p a), C.d i a' b = M (p a) (p' b)) :
    A.quotient.d i = M.submatrix (A.orbitEquivOfClassifier p hp hs)
      (A.orbitEquivOfClassifier p' hp' hs') := by
  ext q q'
  induction q using Quotient.inductionOn with | h a => ?_
  induction q' using Quotient.inductionOn with | h b => ?_
  change A.quotient.d i (A.orbit i a) (A.orbit (i + 1) b) = M (p a) (p' b)
  rw [quotient_d_mk, ← hM]
  refine Finset.sum_congr (Finset.filter_congr fun a' _ => ?_) fun _ _ => rfl
  rw [orbit_eq_iff, ← hp]

end BasedComplex.IsAction

namespace BalancedLifted

variable {G : Type} [Group G]

/-- Right translation `(a, h) ↦ (a, h g⁻¹)` of the `G`-coordinate, as a left action. -/
def rightTransl (α : Type) : G →* Equiv.Perm (α × G) where
  toFun g := Equiv.prodCongr (Equiv.refl α) (Equiv.mulRight g⁻¹)
  map_one' := Equiv.ext fun x => by simp
  map_mul' g h := Equiv.ext fun x => by simp [Prod.map, mul_assoc]

/-- Left translation `(a, h) ↦ (a, g h)` of the `G`-coordinate. -/
def leftTransl (α : Type) : G →* Equiv.Perm (α × G) where
  toFun g := Equiv.prodCongr (Equiv.refl α) (Equiv.mulLeft g)
  map_one' := Equiv.ext fun x => by simp
  map_mul' g h := Equiv.ext fun x => by simp [Prod.map]

@[simp] theorem rightTransl_apply {α : Type} (g : G) (x : α × G) :
    rightTransl α g x = (x.1, x.2 * g⁻¹) :=
  rfl

@[simp] theorem leftTransl_apply {α : Type} (g : G) (x : α × G) :
    leftTransl α g x = (x.1, g * x.2) :=
  rfl

variable {mA nA mB nB : Type} [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB]
  [DecidableEq mA] [DecidableEq nA] [DecidableEq mB] [DecidableEq nB]

section Lift

variable [Fintype G] [DecidableEq G]

/-- The binary expansion of a matrix `A` over `𝔽₂[G]` by left-regular blocks:
`(liftA A) (i, g) (j, h) = A i j (g h⁻¹)`. -/
def liftA (A : mA → nA → (G → F2)) : Matrix (mA × G) (nA × G) F2 :=
  Matrix.of fun r c => leftRegMatrix (A r.1 c.1) r.2 c.2

/-- The transpose of the binary expansion of a matrix `B` over `𝔽₂[G]` by right-regular blocks:
`(liftBt B) (j, h) (i, g) = B i j (g⁻¹ h)`. -/
def liftBt (B : mB → nB → (G → F2)) : Matrix (nB × G) (mB × G) F2 :=
  Matrix.of fun r c => rightRegMatrix (B c.1 r.1) c.2 r.2

/-- **The free right action on the complex of `A`** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1076, L1083): `G` translates the `G`-coordinate of bits and
checks on the right. -/
theorem actA (A : mA → nA → (G → F2)) : (BasedComplex.ofMatrix (liftA A)).IsAction
    (BasedComplex.IsAction.ofMatrixAct (liftA A) (rightTransl mA) (rightTransl nA)) :=
  BasedComplex.IsAction.ofMatrix _ _ _ fun g c b => by
    simp only [liftA, rightTransl_apply, Matrix.of_apply, leftRegMatrix_apply]
    congr 1
    group

/-- **The free left action on the complex of `B`** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1076, L1083): `G` translates the `G`-coordinate on the left. -/
theorem actB (B : mB → nB → (G → F2)) : (BasedComplex.ofMatrix (liftBt B)ᵀ).IsAction
    (BasedComplex.IsAction.ofMatrixAct (liftBt B)ᵀ (leftTransl mB) (leftTransl nB)) :=
  BasedComplex.IsAction.ofMatrix _ _ _ fun g c b => by
    simp only [liftBt, leftTransl_apply, Matrix.transpose_apply, Matrix.of_apply,
      rightRegMatrix_apply]
    congr 1
    group

end Lift

/-! ### The collapse map -/

/-- **The collapse map** `u ⊗ v ↦ u v` on basis vectors: the orbit of `((a, g), (b, h))` under
the diagonal action is labelled by `(a, b, g h)`. -/
def collapse (α β : Type) : (α × G) × (β × G) → α × β × G :=
  fun x => (x.1.1, x.2.1, x.1.2 * x.2.2)

/-- The diagonal action `g · ((a, k), (b, h)) = ((a, k g⁻¹), (b, g h))`. -/
def diag (α β : Type) (g : G) (x : (α × G) × (β × G)) : (α × G) × (β × G) :=
  ((x.1.1, x.1.2 * g⁻¹), (x.2.1, g * x.2.2))

/-- The fibres of the collapse map are the orbits of the diagonal action. -/
theorem collapse_eq_iff {α β : Type} (x y : (α × G) × (β × G)) :
    collapse α β x = collapse α β y ↔ ∃ g : G, diag α β g x = y := by
  obtain ⟨⟨a, k⟩, ⟨b, h⟩⟩ := x
  obtain ⟨⟨a', k'⟩, ⟨b', h'⟩⟩ := y
  simp only [collapse, diag, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, hkh⟩
    refine ⟨h' * h⁻¹, ⟨rfl, ?_⟩, rfl, by group⟩
    calc k * (h' * h⁻¹)⁻¹ = k * h * h'⁻¹ := by group
      _ = k' := by rw [hkh]; group
  · rintro ⟨g, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨rfl, rfl, by group⟩

theorem collapse_surjective (α β : Type) : Function.Surjective (collapse (G := G) α β) :=
  fun q => ⟨((q.1, q.2.2), (q.2.1, 1)), by simp [collapse]⟩

variable [Fintype G] [DecidableEq G]

theorem sum_filter_collapse {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (f : (α × G) × (β × G) → F2) (a : α) (b : β) (k : G) :
    ∑ x ∈ univ.filter (fun x => collapse α β x = (a, b, k)), f x =
      ∑ g : G, f ((a, g), (b, g⁻¹ * k)) := by
  symm
  refine Finset.sum_nbij' (fun g => ((a, g), (b, g⁻¹ * k))) (fun x => x.1.2) ?_ ?_ ?_ ?_ ?_
  · intro g _
    simp [collapse]
  · intro _ _
    exact Finset.mem_univ _
  · intro _ _
    rfl
  · intro x hx
    obtain ⟨⟨a', k'⟩, ⟨b', h'⟩⟩ := x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, collapse, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    simp
  · intro _ _
    rfl

theorem sum_filter_sumMap_inl {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (f : ((α × G) × (β × G)) ⊕ ((α' × G) × (β' × G)) → F2) (t : α × β × G) :
    ∑ y ∈ univ.filter (fun y => Sum.map (collapse α β) (collapse α' β') y = Sum.inl t), f y =
      ∑ x ∈ univ.filter (fun x => collapse α β x = t), f (Sum.inl x) := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
  simp

theorem sum_filter_sumMap_inr {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (f : ((α × G) × (β × G)) ⊕ ((α' × G) × (β' × G)) → F2) (t : α' × β' × G) :
    ∑ y ∈ univ.filter (fun y => Sum.map (collapse α β) (collapse α' β') y = Sum.inr t), f y =
      ∑ x ∈ univ.filter (fun x => collapse α' β' x = t), f (Sum.inr x) := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
  simp

/-! ### The orbit sums of the hypergraph product -/

variable (A : mA → nA → (G → F2)) (B : mB → nB → (G → F2))

/-- The `X`-check matrix of the lifted product. -/
abbrev lpX : Matrix (mA × mB × G) ((nA × mB × G) ⊕ (mA × nB × G)) F2 :=
  lpHX (fun i j => leftRegMatrix (A i j)) (fun i j => rightRegMatrix (B i j))

/-- The `Z`-check matrix of the lifted product. -/
abbrev lpZ : Matrix (nA × nB × G) ((nA × mB × G) ⊕ (mA × nB × G)) F2 :=
  lpHZ (fun i j => leftRegMatrix (A i j)) (fun i j => rightRegMatrix (B i j))

omit [Fintype nA] [Fintype nB] [DecidableEq nA] [DecidableEq nB] in
theorem orbitSum_hgpHX (q : mA × mB × G)
    (c : ((nA × G) × (mB × G)) ⊕ ((mA × G) × (nB × G))) :
    ∑ x ∈ univ.filter (fun x => collapse mA mB x = q), hgpHX (liftA A) (liftBt B) x c =
      lpX A B q (Sum.map (collapse nA mB) (collapse mA nB) c) := by
  obtain ⟨i₁, i₂, k⟩ := q
  rw [sum_filter_collapse]
  rcases c with ⟨⟨j, η⟩, ⟨i₂', η'⟩⟩ | ⟨⟨i₁', η⟩, ⟨j, η'⟩⟩
  · rw [Finset.sum_eq_single (k * η'⁻¹)]
    · simp only [hgpHX_apply_inl, Sum.map_inl, collapse, lpHX_apply_inl, Prod.mk.injEq, liftA,
        Matrix.of_apply, leftRegMatrix_apply]
      have h1 : (k * η'⁻¹)⁻¹ * k = η' := by group
      have h2 : k * η'⁻¹ * η⁻¹ = k * (η * η')⁻¹ := by group
      simp only [h1, and_true, h2]
    · intro g _ hg
      have : g⁻¹ * k ≠ η' := fun h => hg (by rw [← h]; group)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single η]
    · simp only [hgpHX_apply_inr, Sum.map_inr, collapse, lpHX_apply_inr, Prod.mk.injEq, liftBt,
        Matrix.of_apply, rightRegMatrix_apply]
      have h2 : (η⁻¹ * k)⁻¹ * η' = k⁻¹ * (η * η') := by group
      simp only [and_true, h2]
    · intro g _ hg
      simp [hg]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem orbitSum_hgpHZ (z : (nA × G) × (nB × G)) (t : (nA × mB × G) ⊕ (mA × nB × G)) :
    ∑ y ∈ univ.filter (fun y => Sum.map (collapse nA mB) (collapse mA nB) y = t),
        hgpHZ (liftA A) (liftBt B) z y =
      lpZ A B (collapse nA nB z) t := by
  obtain ⟨⟨j, η⟩, ⟨j₂, η'⟩⟩ := z
  rcases t with ⟨j', i₂, k⟩ | ⟨i₁, j₂', k⟩
  · rw [sum_filter_sumMap_inl, sum_filter_collapse, Finset.sum_eq_single η]
    · simp only [hgpHZ_apply_inl, collapse, lpHZ_apply_inl, Prod.mk.injEq, liftBt,
        Matrix.of_apply, rightRegMatrix_apply]
      have h2 : (η⁻¹ * k)⁻¹ * η' = k⁻¹ * (η * η') := by group
      simp only [and_true, h2]
    · intro g _ hg
      simp [Ne.symm hg]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [sum_filter_sumMap_inr, sum_filter_collapse, Finset.sum_eq_single (k * η'⁻¹)]
    · simp only [hgpHZ_apply_inr, collapse, lpHZ_apply_inr, Prod.mk.injEq, liftA,
        Matrix.of_apply, leftRegMatrix_apply]
      have h1 : (k * η'⁻¹)⁻¹ * k = η' := by group
      have h2 : k * η'⁻¹ * η⁻¹ = k * (η * η')⁻¹ := by group
      simp only [h1, and_true, h2]
    · intro g _ hg
      have : η' ≠ g⁻¹ * k := fun h => hg (by rw [h]; group)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### The tensor product of the two complexes and its orbits -/

/-- The diagonal permutations of the cells of the tensor product of the complexes of `A` and
`B`. -/
abbrev diagAct := BasedComplex.IsAction.tensorAct
  (BasedComplex.IsAction.ofMatrixAct (liftA A) (rightTransl mA) (rightTransl nA))
  (BasedComplex.IsAction.ofMatrixAct (liftBt B)ᵀ (leftTransl mB) (leftTransl nB))

/-- The diagonal action of `G` on the tensor product of the complexes of `A` and `B`. -/
theorem isAction_diagAct : (BasedComplex.tensor (BasedComplex.ofMatrix (liftA A))
    (BasedComplex.ofMatrix (liftBt B)ᵀ)).IsAction (diagAct A B) :=
  (actA A).tensor (actB B)

/-- The cells of degree `0` (the `X`-checks of the hypergraph product). -/
abbrev e₀ := twoTermEquiv₀ (liftA A) (liftBt B)

/-- The cells of degree `1` (the qubits of the hypergraph product). -/
abbrev e₁ := twoTermEquiv₁ (liftA A) (liftBt B)

/-- The cells of degree `2` (the `Z`-checks of the hypergraph product). -/
abbrev e₂ := twoTermEquiv₂ (liftA A) (liftBt B)

theorem e₀_act (g : G) (c : (BasedComplex.tensor (BasedComplex.ofMatrix (liftA A))
    (BasedComplex.ofMatrix (liftBt B)ᵀ)).Cell 0) :
    e₀ A B (diagAct A B 0 g c) = diag mA mB g (e₀ A B c) := by
  rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
  have h := Finset.mem_antidiagonal.1 hab
  match a, b with
  | 0, 0 => rfl
  | 0, _ + 1 => omega
  | _ + 1, _ => omega

theorem e₁_act (g : G) (c : (BasedComplex.tensor (BasedComplex.ofMatrix (liftA A))
    (BasedComplex.ofMatrix (liftBt B)ᵀ)).Cell 1) :
    e₁ A B (diagAct A B 1 g c) =
      Sum.map (diag nA mB g) (diag mA nB g) (e₁ A B c) := by
  rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
  have h := Finset.mem_antidiagonal.1 hab
  match a, b with
  | 1, 0 => rfl
  | 0, 1 => rfl
  | 0, 0 => omega
  | 0, _ + 2 => omega
  | 1, _ + 1 => omega
  | _ + 2, _ => omega

theorem e₂_act (g : G) (c : (BasedComplex.tensor (BasedComplex.ofMatrix (liftA A))
    (BasedComplex.ofMatrix (liftBt B)ᵀ)).Cell 2) :
    e₂ A B (diagAct A B 2 g c) = diag nA nB g (e₂ A B c) := by
  rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
  have h := Finset.mem_antidiagonal.1 hab
  match a, b with
  | 1, 1 => rfl
  | 2, 0 => exact Empty.elim p.1
  | 0, 2 => exact Empty.elim p.2
  | 0, 0 => omega
  | 0, 1 => omega
  | 0, _ + 3 => omega
  | 1, 0 => omega
  | 1, _ + 2 => omega
  | 2, _ + 1 => omega
  | _ + 3, _ => omega

omit [Fintype G] [DecidableEq G] in
theorem sumMap_collapse_eq_iff {α β α' β' : Type}
    (u v : ((α × G) × (β × G)) ⊕ ((α' × G) × (β' × G))) :
    Sum.map (collapse α β) (collapse α' β') u = Sum.map (collapse α β) (collapse α' β') v ↔
      ∃ g : G, Sum.map (diag α β g) (diag α' β' g) u = v := by
  rcases u with x | x <;> rcases v with y | y <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, collapse_eq_iff,
      reduceCtorEq, exists_const]

/-- The classifying map of the orbits of `X`-checks: `((a, g), (b, h)) ↦ (a, b, g h)`. -/
abbrev p₀ := collapse (G := G) mA mB ∘ e₀ A B

/-- The classifying map of the orbits of qubits. -/
abbrev p₁ := Sum.map (collapse (G := G) nA mB) (collapse mA nB) ∘ e₁ A B

/-- The classifying map of the orbits of `Z`-checks. -/
abbrev p₂ := collapse (G := G) nA nB ∘ e₂ A B

theorem p₀_eq_iff (c c') :
    p₀ A B c = p₀ A B c' ↔ ∃ g : G, diagAct A B 0 g c = c' := by
  change collapse mA mB (e₀ A B c) = collapse mA mB (e₀ A B c') ↔ _
  rw [collapse_eq_iff]
  exact exists_congr fun g => by rw [← e₀_act, (e₀ A B).apply_eq_iff_eq]

theorem p₁_eq_iff (c c') :
    p₁ A B c = p₁ A B c' ↔ ∃ g : G, diagAct A B 1 g c = c' := by
  change Sum.map (collapse nA mB) (collapse mA nB) (e₁ A B c) =
    Sum.map (collapse nA mB) (collapse mA nB) (e₁ A B c') ↔ _
  rw [sumMap_collapse_eq_iff]
  exact exists_congr fun g => by rw [← e₁_act, (e₁ A B).apply_eq_iff_eq]

theorem p₂_eq_iff (c c') :
    p₂ A B c = p₂ A B c' ↔ ∃ g : G, diagAct A B 2 g c = c' := by
  change collapse nA nB (e₂ A B c) = collapse nA nB (e₂ A B c') ↔ _
  rw [collapse_eq_iff]
  exact exists_congr fun g => by rw [← e₂_act, (e₂ A B).apply_eq_iff_eq]

theorem p₀_surjective : Function.Surjective (p₀ A B) :=
  (collapse_surjective _ _).comp (e₀ A B).surjective

theorem p₁_surjective : Function.Surjective (p₁ A B) :=
  (Sum.map_surjective.2 ⟨collapse_surjective _ _, collapse_surjective _ _⟩).comp
    (e₁ A B).surjective

theorem p₂_surjective : Function.Surjective (p₂ A B) :=
  (collapse_surjective _ _).comp (e₂ A B).surjective

/-- The `X`-checks of `C_A ⊗_G C_B` are labelled by `mA × mB × G`. -/
noncomputable def E₀ : (isAction_diagAct A B).Orbit 0 ≃ mA × mB × G :=
  (isAction_diagAct A B).orbitEquivOfClassifier (p₀ A B) (p₀_eq_iff A B) (p₀_surjective A B)

/-- The qubits of `C_A ⊗_G C_B` are labelled by `(nA × mB × G) ⊕ (mA × nB × G)`, the qubits of
the lifted product. -/
noncomputable def E₁ : (isAction_diagAct A B).Orbit 1 ≃ (nA × mB × G) ⊕ (mA × nB × G) :=
  (isAction_diagAct A B).orbitEquivOfClassifier (p₁ A B) (p₁_eq_iff A B) (p₁_surjective A B)

/-- The `Z`-checks of `C_A ⊗_G C_B` are labelled by `nA × nB × G`. -/
noncomputable def E₂ : (isAction_diagAct A B).Orbit 2 ≃ nA × nB × G :=
  (isAction_diagAct A B).orbitEquivOfClassifier (p₂ A B) (p₂_eq_iff A B) (p₂_surjective A B)

/-- **The first boundary of the balanced product is the lifted product `X`-check matrix**
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1083). -/
theorem balancedProduct_d_zero :
    ((actA A).balancedProduct (actB B)).d 0 = (lpX A B).submatrix (E₀ A B) (E₁ A B) := by
  refine (isAction_diagAct A B).quotient_d_eq_submatrix (p₀ A B) (p₀_eq_iff A B) (p₀_surjective A B)
    (p₁ A B) (p₁_eq_iff A B) (p₁_surjective A B) (lpX A B) fun a b => ?_
  rw [tensor_twoTerm_d0]
  simp only [Matrix.submatrix_apply]
  refine (Finset.sum_equiv (e₀ A B) (fun a' => ?_) (fun _ _ => rfl)).trans
    (orbitSum_hgpHX A B (p₀ A B a) (e₁ A B b))
  simp

/-- **The second boundary of the balanced product is the transposed lifted product `Z`-check
matrix** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1083). -/
theorem balancedProduct_d_one :
    ((actA A).balancedProduct (actB B)).d 1 = (lpZ A B)ᵀ.submatrix (E₁ A B) (E₂ A B) := by
  refine (isAction_diagAct A B).quotient_d_eq_submatrix (p₁ A B) (p₁_eq_iff A B) (p₁_surjective A B)
    (p₂ A B) (p₂_eq_iff A B) (p₂_surjective A B) (lpZ A B)ᵀ fun a b => ?_
  have hd : ∀ a', (BasedComplex.tensor (BasedComplex.ofMatrix (liftA A))
      (BasedComplex.ofMatrix (liftBt B)ᵀ)).d 1 a' b =
        hgpHZ (liftA A) (liftBt B) (e₂ A B b) (e₁ A B a') := fun a' =>
    congrFun (congrFun (tensor_twoTerm_d1_transpose (liftA A) (liftBt B)) b) a'
  simp only [hd, Matrix.transpose_apply]
  refine (Finset.sum_equiv (e₁ A B) (fun a' => ?_) (fun _ _ => rfl)).trans
    (orbitSum_hgpHZ A B (e₂ A B b) (p₁ A B a))
  simp

/-- **Balanced product equals lifted product** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1083, App. A.5, L1064, §4.3, L550–555; Panteleev–Kalachev, arXiv:2012.04068v2,
eq. `lp-ansatz`): for any finite group `G` and matrices `A`, `B` over `𝔽₂[G]`, the CSS code of the
balanced product `C_A ⊗_G C_B` of the complexes of the expanded matrices, with the free right and
left translation actions, is the group-algebra lifted product `CSSCode.groupLiftedProduct A B`
with its qubits relabelled along `E₁`. The review states this for abelian `G`; it holds for every
finite group.

**Correction:** the identification is the collapse `u ⊗ v ↦ u v` of `collapse`, not the
sum of the `ℓ × ℓ` subblocks printed in §4.3, L551–552 and App. A.5, L1054–1060. -/
theorem balancedProductCSS_eq_groupLiftedProduct :
    (actA A).balancedProductCSS (actB B) 0 =
      (CSSCode.groupLiftedProduct A B).reindex (E₁ A B).symm := by
  have hZ : (((actA A).balancedProduct (actB B)).d 1)ᵀ =
      (lpZ A B).submatrix (E₂ A B) (E₁ A B) := by
    have h1 := balancedProduct_d_one A B
    ext x y
    exact congrFun (congrFun h1 y) x
  have hX := balancedProduct_d_zero A B
  have hLP : lpX A B * (lpZ A B)ᵀ = 0 := lpHX_mul_lpHZ_transpose _ _ fun i₁ j₁ i₂ j₂ =>
    leftRegMatrix_mul_rightRegMatrix (A i₁ j₁) (B i₂ j₂)
  have h := CSSCode.ofCheck_submatrix (lpX A B) (lpZ A B) hLP (E₀ A B) (E₂ A B) (E₁ A B)
    (by rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hLP, Matrix.submatrix_zero]
        rfl)
  refine Eq.trans ?_ h
  ext y
  · change y ∈ LinearCode.ofGenerator (((actA A).balancedProduct (actB B)).d 0) ↔
      y ∈ LinearCode.ofGenerator ((lpX A B).submatrix (E₀ A B) (E₁ A B))
    rw [hX]
    exact Iff.rfl
  · change y ∈ LinearCode.ofGenerator (((actA A).balancedProduct (actB B)).d 1)ᵀ ↔
      y ∈ LinearCode.ofGenerator ((lpZ A B).submatrix (E₂ A B) (E₁ A B))
    rw [hZ]
    exact Iff.rfl

/-- The balanced product code and the lifted product code encode the same number of logical
qubits. -/
theorem numLogical_balancedProductCSS :
    ((actA A).balancedProductCSS (actB B) 0).toStabCode.numLogical =
      (CSSCode.groupLiftedProduct A B).toStabCode.numLogical := by
  rw [balancedProductCSS_eq_groupLiftedProduct]
  exact CSSCode.numLogical_reindex _ _

/-- The balanced product code and the lifted product code have the same distance. -/
theorem distance_balancedProductCSS :
    ((actA A).balancedProductCSS (actB B) 0).toStabCode.distance =
      (CSSCode.groupLiftedProduct A B).toStabCode.distance := by
  rw [balancedProductCSS_eq_groupLiftedProduct]
  exact CSSCode.distance_reindex _ _

end BalancedLifted

namespace TwistedToric

open BalancedLifted

/-- **The twisted toric code is a balanced product** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§4.4, L578–580, Fig. 6 and its caption): the `[[12, 2, 3]]` code `TwistedToric.code` is, up to
relabelling the qubits, the balanced product over `ℤ₃` of the complex of `liftA matA` (the
`3`-cycle, `ℤ₃` rotating it) and the complex of `(liftBt matB)ᵀ` (the `6`-cycle, `ℤ₃` rotating
it by two steps). -/
theorem balancedProductCSS_eq_code :
    (actA matA).balancedProductCSS (actB matB) 0 = code.reindex (E₁ matA matB).symm :=
  balancedProductCSS_eq_groupLiftedProduct matA matB

/-- The balanced product of the `3`- and `6`-cycles over `ℤ₃` encodes `2` logical qubits
(Breuckmann–Eberhardt, Fig. 6). -/
theorem numLogical_balancedProductCSS :
    ((actA matA).balancedProductCSS (actB matB) 0).toStabCode.numLogical = 2 := by
  rw [balancedProductCSS_eq_code]
  exact (CSSCode.numLogical_reindex _ _).trans numLogical

/-- The balanced product of the `3`- and `6`-cycles over `ℤ₃` has distance `3`
(Breuckmann–Eberhardt, Fig. 6). -/
theorem distance_balancedProductCSS :
    ((actA matA).balancedProductCSS (actB matB) 0).toStabCode.distance = 3 := by
  rw [balancedProductCSS_eq_code]
  exact (CSSCode.distance_reindex _ _).trans distance

end TwistedToric
