/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Universality.ProjectiveUniversality
import FTQCLean.FT.Synthesis.Universality.CliffordT
import FTQCLean.Quantum.FibonacciAnyons.ThreeAnyons
import QICLean.Circuit.Compile.Universality

/-!
# The exchanges of Fibonacci anyons are dense

**The density theorem of Freedman, Larsen and Wang** for Fibonacci anyons: for `n ≥ 3` anyons, the
closure of the group of their exchanges contains every pair of operators of determinant one on the
two fusion spaces of `n` anyons (`mem_braidClosure`). The consequences for quantum gates are in
`FTQCLean.Quantum.FibonacciAnyons.Gates`, and those for circuits on qubits are in
`FTQCLean.Quantum.FibonacciAnyons.Qubits` and `FTQCLean.Quantum.FibonacciAnyons.Circuits`.

The proof is an induction on `n`. Let `Θ x y g` be the operator that acts as `g ∈ SU(2)` on the
paths `x` and `y` with the total charge `τ`. For `n = 3` there are only two such paths, and
`Fibonacci.dense_closure_twist` applies. For `n + 2` anyons, `n ≥ 2`, take a path `p` of `n` anyons
to `τ` and a path `q` to `1`. The paths to `τ` that extend `p` are `e₀ = (p, 1, τ)` and
`e₁ = (p, τ, τ)`, and one extension of `q` is `f = (q, τ, τ)`. By induction the closure contains the
operator with the phases `w` on `e₁` and `w̄` on `f`. For `w = v²` it is the product of
`Θ e₀ e₁ diag(v̄, v)` with a diagonal operator that has the same phase on `e₀` and `e₁`. The last
exchange conjugates the first factor to a rotation about another axis, because it acts on `e₀` and
`e₁` by the matrix `B`, and it commutes with the second factor. So, up to diagonal operators that
commute with all `Θ e₀ e₁ g`, the closure contains the rotations about two axes. These generate
SU(2), and a commutator removes the diagonal operators. The other pairs of paths follow by
conjugation with operators from the induction hypothesis.

## Main definitions

* `Fibonacci.braidClosure`: the closure of the group of the exchanges of `n` anyons.
* `Fibonacci.level`: the operators of SU(2) on two fusion paths.

## Main statements

* `Fibonacci.mem_braidClosure`: the density theorem.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
introduction of Chapter 17; M. H. Freedman, M. Larsen and Z. Wang, *A modular functor which is
universal for quantum computation*, Commun. Math. Phys. 227 (2002).
-/

open Matrix QuantumCircuit Universality SolovayKitaev
open scoped goldenRatio

namespace Fibonacci

local notation "SU₂" => specialUnitaryGroup (Fin 2) ℂ

/-! ### Two axes up to a commuting factor -/

section TwoAxes

variable {G : Type*} [Group G] {H Z : Subgroup G} {Θ : SU₂ →* G}

/-- **Two rotation axes up to commuting factors.** Let a subgroup contain the rotations about two
axes, up to factors that commute with each other and with the image of SU(2). If the axes are far
enough from parallel, the subgroup contains the image of SU(2): each element of SU(2) is a
commutator, and the factors cancel in it. -/
theorem mem_of_two_axes {u₁ u₂ : Fin 3 → ℝ} (hu₁ : normSq3 u₁ = 1) (hu₂ : normSq3 u₂ = 1)
    (hdot : 2 * (dot3 u₁ u₂) ^ 2 - 1 < 0) (hZ : ∀ z ∈ Z, ∀ w ∈ Z, z * w = w * z)
    (hΘ : ∀ g, ∀ z ∈ Z, Θ g * z = z * Θ g)
    (h₁ : ∀ t, ∃ z ∈ Z, Θ (rotAxisSU u₁ hu₁ t) * z ∈ H)
    (h₂ : ∀ t, ∃ z ∈ Z, Θ (rotAxisSU u₂ hu₂ t) * z ∈ H) (g : SU₂) : Θ g ∈ H := by
  have hmul (g g' : SU₂) (z w : G) (hz : z ∈ Z) :
      Θ g * z * (Θ g' * w) = Θ (g * g') * (z * w) := by
    rw [map_mul, mul_assoc, ← mul_assoc z, ← hΘ g' z hz]
    simp only [mul_assoc]
  let Q : Subgroup SU₂ :=
    { carrier := {g | ∃ z ∈ Z, Θ g * z ∈ H}
      one_mem' := ⟨1, Z.one_mem, by rw [map_one, one_mul]; exact H.one_mem⟩
      mul_mem' := by
        rintro g g' ⟨z, hz, h⟩ ⟨w, hw, h'⟩
        exact ⟨z * w, Z.mul_mem hz hw, by rw [← hmul g g' z w hz]; exact H.mul_mem h h'⟩
      inv_mem' := by
        rintro g ⟨z, hz, h⟩
        refine ⟨z⁻¹, Z.inv_mem hz, ?_⟩
        rw [hΘ g⁻¹ _ (Z.inv_mem hz), map_inv, ← _root_.mul_inv_rev]
        exact H.inv_mem h }
  have hQ : Q = ⊤ := su2_eq_top_of_two_axes hu₁ hu₂ h₁ h₂ hdot
  obtain ⟨V, V', rfl⟩ : ∃ V V' : SU₂, g = V * V' * V⁻¹ * V'⁻¹ := by
    obtain ⟨V, V', h, -⟩ := su2_exists_balanced_groupComm g
    exact ⟨V, V', h⟩
  obtain ⟨z, hz, h⟩ : V ∈ Q := hQ ▸ Subgroup.mem_top V
  obtain ⟨w, hw, h'⟩ : V' ∈ Q := hQ ▸ Subgroup.mem_top V'
  have h₃ : Θ (V * V' * V⁻¹ * V'⁻¹) =
      Θ V * z * (Θ V' * w) * (Θ V' * w * (Θ V * z))⁻¹ := by
    rw [hmul V V' z w hz, hmul V' V w z hw, hZ w hw z hz, _root_.mul_inv_rev, ← mul_assoc,
      mul_inv_cancel_right, ← map_inv, ← map_mul, _root_.mul_inv_rev]
    simp only [mul_assoc]
  rw [h₃]
  exact H.mul_mem (H.mul_mem h h') (H.inv_mem (H.mul_mem h' h))

end TwoAxes

/-! ### Operators on two fusion paths -/

/-- **The operator of SU(2) on two fusion paths** `x` and `y` with the total charge `a`. It is the
identity on the other paths and on the other charge. -/
noncomputable def level {n : ℕ} (a : Charge) {x y : FusionPath n a} (h : x ≠ y) :
    SU₂ →* FusionGroup n :=
  (MonoidHom.mulSingle (fun a => unitaryGroup (FusionPath n a) ℂ) a).comp
    ((Submonoid.inclusion fun _ h => (mem_specialUnitaryGroup_iff.1 h).1).comp (pairSU h))

theorem level_self {n : ℕ} {a : Charge} {x y : FusionPath n a} (h : x ≠ y) (g : SU₂) :
    (level a h g a : Matrix (FusionPath n a) (FusionPath n a) ℂ) =
      twoLevel x y (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  change ((Pi.mulSingle a _ : FusionGroup n) a).val = _
  rw [Pi.mulSingle_eq_same]
  rfl

theorem level_ne {n : ℕ} {a b : Charge} {x y : FusionPath n a} (h : x ≠ y) (g : SU₂)
    (hb : b ≠ a) : level a h g b = 1 :=
  Pi.mulSingle_eq_of_ne hb _

/-- Exchange of the two basis states of a matrix of SU(2). -/
noncomputable def swapSU (g : SU₂) : SU₂ :=
  ⟨(g : Matrix (Fin 2) (Fin 2) ℂ).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1), by
    obtain ⟨h₁, h₂⟩ := mem_specialUnitaryGroup_iff.1 g.property
    refine mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
    · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
        submatrix_mul_equiv, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 h₁,
        submatrix_one_equiv]
    · rw [det_submatrix_equiv_self, h₂]⟩

theorem twoLevel_swap {ι : Type*} [DecidableEq ι] {a b : ι} (h : a ≠ b)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevel a b g = twoLevel b a (g.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) := by
  ext x y
  have hi (x : ι) (hx : x = a ∨ x = b) : Equiv.swap 0 1 (twoLevelIdx b x) = twoLevelIdx a x := by
    rcases hx with rfl | rfl
    · rw [twoLevelIdx_self, twoLevelIdx_of_ne h.symm, Equiv.swap_apply_right]
    · rw [twoLevelIdx_self, twoLevelIdx_of_ne h, Equiv.swap_apply_left]
  by_cases hx : x = a ∨ x = b
  · by_cases hy : y = a ∨ y = b
    · simp only [twoLevel, of_apply, submatrix_apply, hx, hy, hx.symm, hy.symm, and_self,
        ite_true, hi]
    · rw [twoLevel_apply_of_not_mem_right g x hy,
        twoLevel_apply_of_not_mem_right _ x fun h => hy h.symm]
  · rw [twoLevel_apply_of_not_mem_left g hx, twoLevel_apply_of_not_mem_left _ fun h => hx h.symm]

/-- The quarter turn as an element of SU(2). -/
noncomputable def quarterSU : SU₂ :=
  ⟨quarterTwo, mem_specialUnitaryGroup_iff.2
    ⟨quarterTwo_isSpecialTwo.mem_unitary, quarterTwo_isSpecialTwo.det_eq_one⟩⟩

/-- A group of operators contains the whole SU(2) on the paths `x` and `y`. -/
def Full {n : ℕ} (H : Subgroup (FusionGroup n)) (a : Charge) (x y : FusionPath n a) : Prop :=
  ∀ (h : x ≠ y) (g : SU₂), level a h g ∈ H

section Full

variable {n : ℕ} {H : Subgroup (FusionGroup n)} {a : Charge} {x y z : FusionPath n a}

theorem Full.symm (h : Full H a x y) : Full H a y x := by
  intro hxy g
  have : level a hxy g = level a hxy.symm (swapSU g) := by
    funext b
    rcases eq_or_ne b a with rfl | hb
    · refine Subtype.ext ?_
      rw [level_self, level_self]
      exact twoLevel_swap hxy _
    · rw [level_ne _ _ hb, level_ne _ _ hb]
  rw [this]
  exact h _ _

/-- The conjugation with a quarter turn on `z` and `y` moves the path `z` to `y`. The quarter turn
can have any action on the other charge. -/
theorem Full.conj (h : Full H a x z) (hxz : x ≠ z) (hyz : y ≠ z) {T : FusionGroup n} (hT : T ∈ H)
    (hT' : (T a : Matrix (FusionPath n a) (FusionPath n a) ℂ) = twoLevel z y quarterTwo) :
    Full H a x y := by
  intro hxy g
  have : level a hxy g = T⁻¹ * level a hxz g * T := by
    funext b
    rcases eq_or_ne b a with rfl | hb
    · refine Subtype.ext ?_
      change (level b hxy g b).val = (T b).valᴴ * (level b hxz g b).val * (T b).val
      rw [level_self, level_self, hT']
      exact twoLevel_conj_quarterTwo hxy hxz hyz _
    · change _ = (T b)⁻¹ * level a hxz g b * T b
      rw [level_ne _ _ hb, level_ne _ _ hb, mul_one, inv_mul_cancel]
  rw [this]
  exact H.mul_mem (H.mul_mem (H.inv_mem hT) (h hxz g)) hT

theorem Full.trans (h : Full H a x z) (h' : Full H a z y) : Full H a x y := by
  rcases eq_or_ne x z with rfl | hxz
  · exact h'
  rcases eq_or_ne y z with rfl | hyz
  · exact h
  exact h.conj hxz hyz (h' hyz.symm quarterSU) (level_self _ _)

/-- A group that contains SU(2) on all pairs of paths with either charge contains all operators of
determinant one. -/
theorem mem_of_full (h : ∀ a x y, Full H a x y) (g : FusionGroup n)
    (hg : ∀ a, (g a : Matrix (FusionPath n a) (FusionPath n a) ℂ).det = 1) : g ∈ H := by
  have key (a : Charge) : Pi.mulSingle a (g a) ∈ H := by
    obtain ⟨l, -, hl, he⟩ := isTwoLevelWord_of_det_eq_one (g a).property (hg a)
    have hw (l : List (FusionPath n a × FusionPath n a × Matrix (Fin 2) (Fin 2) ℂ))
        (hl : ∀ p ∈ l, p.1 ≠ p.2.1 ∧ IsSpecialTwo p.2.2) :
        ∃ u : unitaryGroup (FusionPath n a) ℂ, Pi.mulSingle a u ∈ H ∧
          (u : Matrix _ _ ℂ) = (l.map fun p => twoLevel p.1 p.2.1 p.2.2).prod := by
      induction l with
      | nil => exact ⟨1, by rw [Pi.mulSingle_one]; exact H.one_mem, rfl⟩
      | cons p l ih =>
        obtain ⟨u, hu, hu'⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
        obtain ⟨hp₁, hp₂⟩ := hl p List.mem_cons_self
        let v : SU₂ := ⟨p.2.2, mem_specialUnitaryGroup_iff.2 ⟨hp₂.mem_unitary, hp₂.det_eq_one⟩⟩
        refine ⟨level a hp₁ v a * u, ?_, ?_⟩
        · rw [Pi.mulSingle_mul]
          refine H.mul_mem ?_ hu
          have : (Pi.mulSingle a (level a hp₁ v a) : FusionGroup n) = level a hp₁ v := by
            funext b
            rcases eq_or_ne b a with rfl | hb
            · rw [Pi.mulSingle_eq_same]
            · rw [Pi.mulSingle_eq_of_ne hb, level_ne _ _ hb]
          rw [this]
          exact h a _ _ hp₁ v
        · rw [Submonoid.coe_mul, level_self, hu', List.map_cons, List.prod_cons]
    obtain ⟨u, hu, hu'⟩ := hw l hl
    rwa [show g a = u from Subtype.ext (he.trans hu'.symm)]
  have : g = Pi.mulSingle Charge.vac (g .vac) * Pi.mulSingle Charge.tau (g .tau) := by
    funext b
    cases b
    · rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by decide), mul_one]
    · rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by decide), one_mul]
  rw [this]
  exact H.mul_mem (key _) (key _)

end Full

/-! ### One anyon more -/

/-- Operators on `n` anyons as operators on `n + 1` anyons. -/
def extU (n : ℕ) : FusionGroup n →* FusionGroup (n + 1) where
  toFun g a := ⟨ext (fun a => (g a).val) a, ext_mem (fun a => (g a).property) a⟩
  map_one' := funext fun a => Subtype.ext (congrFun (ext_one n) a)
  map_mul' g h := funext fun a => Subtype.ext (ext_mul (fun a => (g a).val) (fun a => (h a).val) a)

theorem continuous_extU (n : ℕ) : Continuous (extU n) := by
  have h (a : Charge) : Continuous fun g : FusionGroup n => (g a).val :=
    continuous_subtypeVal.comp (continuous_apply a)
  refine continuous_pi fun a => Continuous.subtype_mk ?_ _
  cases a
  · exact h .tau
  · exact (h .vac).matrix_fromBlocks continuous_const continuous_const (h .tau)

/-- A straight strand at the end of a braid. -/
theorem fibRep_addStrand (n : ℕ) (b : BraidGroup n) :
    fibRep (n + 1) (BraidGroup.addStrand n b) = extU n (fibRep n b) := by
  have : (fibRep (n + 1)).comp (BraidGroup.addStrand n) = (extU n).comp (fibRep n) := by
    refine BraidGroup.hom_ext fun i => funext fun a => Subtype.ext ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, BraidGroup.addStrand_σ, fibRep_σ]
    change braidMat (n + 1) i a = ext (fun a => (fibRep n (BraidGroup.σ i) a).val) a
    rw [funext (fibRep_σ n i), braidMat_succ (by omega)]
  exact DFunLike.congr_fun this b

/-- **The closure of the group of the exchanges of `n` anyons**, in the unitary operators on the two
fusion spaces. -/
noncomputable def braidClosure (n : ℕ) : Subgroup (FusionGroup n) :=
  (fibRep n).range.topologicalClosure

theorem fibRep_mem (n : ℕ) (b : BraidGroup n) : fibRep n b ∈ braidClosure n :=
  Subgroup.le_topologicalClosure _ ⟨b, rfl⟩

theorem isClosed_braidClosure (n : ℕ) : IsClosed (braidClosure n : Set (FusionGroup n)) :=
  Subgroup.isClosed_topologicalClosure _

theorem extU_mem {n : ℕ} {g : FusionGroup n} (hg : g ∈ braidClosure n) :
    extU n g ∈ braidClosure (n + 1) := by
  have h : (fibRep n).range.topologicalClosure ≤ (braidClosure (n + 1)).comap (extU n) := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      ((isClosed_braidClosure (n + 1)).preimage (continuous_extU n))
    rintro _ ⟨b, rfl⟩
    exact Subgroup.mem_comap.2 (fibRep_addStrand n b ▸ fibRep_mem (n + 1) _)
  exact h hg

/-! ### Three anyons -/

section Three

/-- The path of three anyons with the charges `τ, 1, τ`. -/
def pathOne : FusionPath 3 .tau :=
  (Sum.inl (Sum.inl ()) : (Unit ⊕ Empty) ⊕ (Empty ⊕ (Unit ⊕ Empty)))

/-- The path of three anyons with the charges `τ, τ, τ`. -/
def pathTau : FusionPath 3 .tau :=
  (Sum.inr (Sum.inr (Sum.inl ())) : (Unit ⊕ Empty) ⊕ (Empty ⊕ (Unit ⊕ Empty)))

theorem pathOne_ne : pathOne ≠ pathTau := by decide

theorem eq_pathOne_or (x : FusionPath 3 .tau) : x = pathOne ∨ x = pathTau := by
  revert x
  decide

/-- The matrix of an operator on the two states of three anyons with the total charge `τ`. -/
theorem eq_twoLevel_three (M : Matrix (FusionPath 3 .tau) (FusionPath 3 .tau) ℂ) :
    M = twoLevel pathOne pathTau
      !![M pathOne pathOne, M pathOne pathTau; M pathTau pathOne, M pathTau pathTau] := by
  ext x y
  rcases eq_pathOne_or x with rfl | rfl <;> rcases eq_pathOne_or y with rfl | rfl <;>
    simp [twoLevel, twoLevelIdx, pathOne_ne, pathOne_ne.symm]

/-- The first exchange of three anyons acts by the matrix `R`. -/
theorem braidMat_three_zero : braidMat 3 0 .tau = twoLevel pathOne pathTau fibR := by
  have h : braidMat 3 0 .tau = fromBlocks (braidLast 0 .vac) 0 0 (braidLast 0 .tau) := by
    rw [braidMat_succ (by omega), braidMat_last]
    rfl
  rw [braidLast_vac, braidLast_tau] at h
  rw [eq_twoLevel_three (braidMat 3 0 .tau), h, fibR]
  congr
  · exact mul_one rVac
  · exact mul_one rTau

/-- The second exchange of three anyons acts by the matrix `B`. -/
theorem braidMat_three_one : braidMat 3 1 .tau = twoLevel pathOne pathTau fibB := by
  rw [eq_twoLevel_three (braidMat 3 1 .tau), braidMat_last 1, braidLast_tau, eta_fin_two fibB]
  congr
  · exact mul_one (fibB 0 0)
  · exact mul_one (fibB 0 1)
  · exact mul_one (fibB 1 0)
  · exact mul_one (fibB 1 1)

end Three

/-! ### The last exchange -/

section Last

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- The last exchange in the blocks of `Fibonacci.braidLast_tau`. -/
noncomputable def lastTau (A B : Type) [DecidableEq A] [DecidableEq B] :
    Matrix (B ⊕ (A ⊕ B)) (B ⊕ (A ⊕ B)) ℂ :=
  fromBlocks (fibB 0 0 • (1 : Matrix B B ℂ)) (fromCols (0 : Matrix B A ℂ) (fibB 0 1 • 1))
    (fromRows (0 : Matrix A B ℂ) (fibB 1 0 • 1)) (fromBlocks (rTau • 1) 0 0 (fibB 1 1 • 1))

theorem mul_twoLevel_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix ι ι ℂ) (x y : ι) :
    (M * twoLevel a b g) x y = if y = a then M x a * g 0 0 + M x b * g 1 0
      else if y = b then M x a * g 0 1 + M x b * g 1 1 else M x y := by
  have h : M * twoLevel a b g = (twoLevel a b gᴴ * Mᴴ)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, twoLevel_conjTranspose,
      conjTranspose_conjTranspose]
  rw [h, conjTranspose_apply, twoLevel_mul_apply hab]
  split_ifs <;> simp [conjTranspose_apply, mul_comm]

/-- The last exchange acts by the matrix `B` on the two extensions `(p, 1, τ)` and `(p, τ, τ)` of a
path `p`. -/
theorem lastTau_mul_twoLevel [Fintype A] [Fintype B] (p : B) {g g' : Matrix (Fin 2) (Fin 2) ℂ}
    (h : fibB * g = g' * fibB) :
    lastTau A B * twoLevel (Sum.inl p) (Sum.inr (Sum.inr p)) g =
      twoLevel (Sum.inl p) (Sum.inr (Sum.inr p)) g' * lastTau A B := by
  have h' (i j : Fin 2) : fibB i 0 * g 0 j + fibB i 1 * g 1 j =
      g' i 0 * fibB 0 j + g' i 1 * fibB 1 j := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h i) j
  have key {i j : B} {r₀ r₁ s₀ s₁ g₀ g₁ g₂ g₃ : ℂ} (c : ℂ)
      (e : r₀ * g₀ + r₁ * g₁ = g₂ * s₀ + g₃ * s₁) :
      (if j = p then (r₀ • (1 : Matrix B B ℂ)) i p * g₀ + (r₁ • (1 : Matrix B B ℂ)) i p * g₁
        else (c • (1 : Matrix B B ℂ)) i j) =
      if i = p then g₂ * (s₀ • (1 : Matrix B B ℂ)) p j + g₃ * (s₁ • (1 : Matrix B B ℂ)) p j
        else (c • (1 : Matrix B B ℂ)) i j := by
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rcases eq_or_ne i p with rfl | hi
    · rcases eq_or_ne j i with rfl | hj
      · simpa using e
      · simp [hj, hj.symm]
    · rcases eq_or_ne j p with rfl | hj
      · simp [hi]
      · simp [hi, hj]
  ext x y
  rw [mul_twoLevel_apply (by simp), twoLevel_mul_apply (by simp)]
  rcases x with i | i | i <;> rcases y with j | j | j
  all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, lastTau,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr]
  · exact key _ (h' 0 0)
  · simp [Matrix.zero_apply]
  · exact key _ (h' 0 1)
  · simp [Matrix.zero_apply]
  · simp [Matrix.zero_apply]
  · exact key _ (h' 1 0)
  · simp [Matrix.zero_apply]
  · exact key _ (h' 1 1)

/-- The last exchange commutes with the diagonal operators that have the same phase on the two
extensions of each path to `τ`. -/
theorem lastTau_mul_diagonal [Fintype A] [Fintype B] {d : B ⊕ (A ⊕ B) → ℂ}
    (h : ∀ p, d (Sum.inl p) = d (Sum.inr (Sum.inr p))) :
    lastTau A B * diagonal d = diagonal d * lastTau A B := by
  have key {C : Type} [DecidableEq C] (c : ℂ) (e e' : C → ℂ) (he : ∀ i, e i = e' i) (i j : C) :
      (c • (1 : Matrix C C ℂ)) i j * e j = e' i * (c • (1 : Matrix C C ℂ)) i j := by
    rcases eq_or_ne i j with rfl | hij
    · rw [he, mul_comm]
    · simp [hij]
  ext x y
  rw [mul_diagonal, diagonal_mul]
  rcases x with i | i | i <;> rcases y with j | j | j
  all_goals simp only [lastTau, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl,
    fromRows_apply_inr, Matrix.zero_apply, zero_mul, mul_zero]
  · exact key _ (fun i => d (.inl i)) (fun i => d (.inl i)) (fun _ => rfl) _ _
  · exact key _ (fun i => d (.inr (.inr i))) (fun i => d (.inl i)) (fun i => (h i).symm) _ _
  · exact key _ (fun i => d (.inr (.inl i))) (fun i => d (.inr (.inl i))) (fun _ => rfl) _ _
  · exact key _ (fun i => d (.inl i)) (fun i => d (.inr (.inr i))) h _ _
  · exact key _ (fun i => d (.inr (.inr i))) (fun i => d (.inr (.inr i))) (fun _ => rfl) _ _

end Last

/-! ### The rotation axes -/

/-- The rotation about the third axis is a diagonal matrix. -/
theorem rotAxis_ez_eq (t : ℝ) : rotAxis ez t =
    diagonal ![Complex.exp ((-t : ℝ) * Complex.I), Complex.exp ((t : ℝ) * Complex.I)] := by
  have h : (rotAxis ez t : Matrix (Fin 2) (Fin 2) ℂ) =
      !![⟨Real.cos t, -(Real.sin t * 1)⟩, ⟨-(Real.sin t * 0), -(Real.sin t * 0)⟩;
        ⟨Real.sin t * 0, -(Real.sin t * 0)⟩, ⟨Real.cos t, Real.sin t * 1⟩] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_neg]

/-- `|B₀₀|² = φ⁻²`: the exchange turns the third axis far away from itself. -/
theorem fibB_zero_mul_star : fibB 0 0 * star (fibB 0 0) = gi ^ 2 := by
  have h : fibB 0 0 = rTau * gi * (gi * rTau + 1) := by
    rw [fibB_eq]
    change rTau + (rVac - rTau) * (gi * gi) = _
    rw [rVac_eq]
    linear_combination -rTau * gi_sq_add_gi
  rw [h]
  simp only [star_mul', star_add, star_gi, star_one]
  linear_combination gi ^ 2 * (gi ^ 2 * (rTau * star rTau + 1) + gi * (rTau + star rTau) + 1) *
    rTau_mul_star + gi ^ 3 * rTau_add_star

/-- The third component of the axis to which an element of SU(2) turns the third axis. -/
theorem dot3_ez_adjAct (S : specialUnitaryGroup F2 ℂ) :
    ((dot3 ez (adjAct S ez) : ℝ) : ℂ) = 2 * (S.val 0 0 * star (S.val 0 0)) - 1 := by
  obtain ⟨c, x, y, z, hn, hU⟩ := exists_su2OfAxis_of_mem_specialUnitaryGroup S.property
  have h := congrFun (congrFun (conj_su2OfAxis_zero S ez) 0) 0
  rw [hU, su2OfAxis_conjTranspose, su2OfAxis_mul, su2OfAxis_mul, su2OfAxis_00, su2OfAxis_00] at h
  have h₁ := congrArg Complex.im h
  have h₂ : dot3 ez (adjAct S ez) = adjAct S ez 2 := by
    change 0 * _ + 0 * _ + 1 * _ = _
    ring
  have h₃ : adjAct S ez 2 = 2 * (c ^ 2 + z ^ 2) - 1 := by
    simp only [show ez 0 = 0 from rfl, show ez 1 = 0 from rfl, show ez 2 = 1 from rfl] at h₁
    linear_combination h₁ - hn
  rw [h₂, h₃, hU, su2OfAxis_00, Complex.star_def, Complex.mul_conj, Complex.normSq_mk]
  push_cast
  ring

theorem mul_eq_conj_mul {N : Type*} [Fintype N] [DecidableEq N] {S : Matrix N N ℂ} {μ : ℂ}
    (hμ : μ ≠ 0) (h : (μ⁻¹ • S)ᴴ * (μ⁻¹ • S) = 1) (g : Matrix N N ℂ) :
    S * g = μ⁻¹ • S * g * (μ⁻¹ • S)ᴴ * S := by
  have h₁ : (μ⁻¹ • S)ᴴ * S = μ • 1 := by
    rw [← h, ← Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  rw [Matrix.mul_assoc _ _ᴴ, h₁, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ hμ, one_smul]

/-- The exchange as an element of SU(2): it turns the third axis to an axis that is far enough from
parallel. -/
theorem exists_axis : ∃ S : SU₂, (∀ g : SU₂, fibB * g.val = (S * g * S⁻¹).val * fibB) ∧
    2 * (dot3 ez (adjAct S ez)) ^ 2 - 1 < 0 := by
  obtain ⟨μ, hμ, hS⟩ := exists_phase_mem_specialUnitaryGroup (⟨fibB, fibB_mem⟩ :
    unitaryGroup (Fin 2) ℂ)
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
  refine ⟨⟨_, hS⟩, fun g => mul_eq_conj_mul hμ0 (mem_unitaryGroup_iff'.1 hS.1) _, ?_⟩
  set S : SU₂ := ⟨_, hS⟩
  have h₀ : S.val 0 0 * star (S.val 0 0) = gi ^ 2 := by
    change μ⁻¹ * fibB 0 0 * star (μ⁻¹ * fibB 0 0) = _
    have hm : μ⁻¹ * star μ⁻¹ = 1 := by
      rw [Complex.star_def, Complex.mul_conj', norm_inv, hμ]
      norm_num
    rw [star_mul', ← fibB_zero_mul_star]
    linear_combination (fibB 0 0 * star (fibB 0 0)) * hm
  have hd : dot3 ez (adjAct S ez) = 2 * φ⁻¹ ^ 2 - 1 := by
    have h : ((dot3 ez (adjAct S ez) : ℝ) : ℂ) = 2 * gi ^ 2 - 1 := by
      rw [← h₀]
      exact dot3_ez_adjAct S
    rw [gi] at h
    exact_mod_cast h
  have h₁ : φ⁻¹ ^ 2 = 1 - φ⁻¹ := by linear_combination inv_sq_add_inv
  have h₂ : (φ⁻¹ : ℝ) < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have h₃ : (1 / 2 : ℝ) < φ⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ Real.goldenRatio_pos Real.goldenRatio_lt_two
  rw [hd, h₁]
  nlinarith

/-! ### The induction -/

/-- The operators that are diagonal in the basis of fusion paths. -/
def diagGroup (n : ℕ) : Subgroup (FusionGroup n) where
  carrier := {z | ∀ a, ∃ d, (z a).val = diagonal d}
  one_mem' a := ⟨1, diagonal_one.symm⟩
  mul_mem' := by
    intro z w hz hw a
    obtain ⟨d, hd⟩ := hz a
    obtain ⟨e, he⟩ := hw a
    exact ⟨fun x => d x * e x, by
      change (z a).val * (w a).val = _
      rw [hd, he, diagonal_mul_diagonal]⟩
  inv_mem' := by
    intro z hz a
    obtain ⟨d, hd⟩ := hz a
    exact ⟨star d, by
      change (z a).valᴴ = _
      rw [hd, diagonal_conjTranspose]⟩

theorem diagGroup_comm {n : ℕ} {z w : FusionGroup n} (hz : z ∈ diagGroup n)
    (hw : w ∈ diagGroup n) : z * w = w * z := by
  funext a
  obtain ⟨d, hd⟩ := hz a
  obtain ⟨e, he⟩ := hw a
  refine Subtype.ext ?_
  change (z a).val * (w a).val = (w a).val * (z a).val
  rw [hd, he, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm]

/-- A diagonal matrix with equal entries at `a` and `b` commutes with the operators on `a`, `b`. -/
theorem diagonal_mul_twoLevel {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    {d : ι → ℂ} (h : d a = d b) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    diagonal d * twoLevel a b g = twoLevel a b g * diagonal d := by
  ext x y
  rw [diagonal_mul, mul_diagonal]
  by_cases hx : x = a ∨ x = b
  · by_cases hy : y = a ∨ y = b
    · have : d x = d y := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [h]
      rw [this, mul_comm]
    · have : x ≠ y := fun h => hy (h ▸ hx)
      rw [twoLevel_apply_of_not_mem_right g x hy, ite_eq_right this, mul_zero, zero_mul]
  · rw [twoLevel_apply_of_not_mem_left g hx]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero, zero_mul]

theorem fromBlocks_one_twoLevel {A B : Type*} [DecidableEq A] [DecidableEq B] {x y : B}
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    fromBlocks (1 : Matrix A A ℂ) 0 0 (twoLevel x y g) =
      twoLevel (Sum.inr x) (Sum.inr y) g := by
  ext (i | i) (j | j) <;> simp [twoLevel, twoLevelIdx, Matrix.one_apply]

section Step

variable {k : ℕ}

/-- The extension of a path to `τ` by one more anyon to the charge `τ`. -/
def snocTau {n : ℕ} (x : FusionPath n .tau) : FusionPath (n + 1) .tau :=
  (Sum.inr x : FusionPath n .vac ⊕ FusionPath n .tau)

/-- The extension of a path to `1` by one more anyon. -/
def snocVac {n : ℕ} (x : FusionPath n .vac) : FusionPath (n + 1) .tau :=
  (Sum.inl x : FusionPath n .vac ⊕ FusionPath n .tau)

/-- The extension of a path to `τ` by one more anyon to the charge `1`. -/
def snocOne {n : ℕ} (x : FusionPath n .tau) : FusionPath (n + 1) .vac := x

theorem snocTau_injective {n : ℕ} : Function.Injective (snocTau (n := n)) := Sum.inr_injective

theorem snocVac_ne_snocTau {n : ℕ} (x : FusionPath n .vac) (y : FusionPath n .tau) :
    snocVac x ≠ snocTau y := Sum.inl_ne_inr

theorem exists_eq_snoc {n : ℕ} (x : FusionPath (n + 1) .tau) :
    (∃ y, x = snocVac y) ∨ ∃ y, x = snocTau y := by
  rcases x with y | y
  · exact .inl ⟨y, rfl⟩
  · exact .inr ⟨y, rfl⟩

/-- An operator on two paths to `τ`, as an operator on one anyon more: it acts on the extensions to
`1` and on the extensions to `τ`. -/
theorem extU_level_tau {n : ℕ} {x y : FusionPath n .tau} (h : x ≠ y) (g : SU₂) :
    (extU n (level .tau h g) .tau).val = twoLevel (snocTau x) (snocTau y) g.val := by
  change fromBlocks (level .tau h g .vac).val 0 0 (level .tau h g .tau).val = _
  rw [level_self, level_ne _ _ (by decide)]
  exact fromBlocks_one_twoLevel _

theorem extU_level_vac {n : ℕ} {x y : FusionPath n .tau} (h : x ≠ y) (g : SU₂) :
    (extU n (level .tau h g) .vac).val = twoLevel (snocOne x) (snocOne y) g.val :=
  level_self h g

theorem braidLast_vac_diagonal (n : ℕ) : ∃ d, braidLast n .vac = diagonal d := by
  have h {A B : Type} [DecidableEq A] [DecidableEq B] (c d : ℂ) :
      fromBlocks (c • (1 : Matrix A A ℂ)) 0 0 (d • (1 : Matrix B B ℂ)) =
        diagonal (Sum.elim (fun _ => c) fun _ => d) := by
    rw [smul_one_eq_diagonal, smul_one_eq_diagonal, fromBlocks_diagonal]
  exact ⟨_, (braidLast_vac n).trans (h _ _)⟩

/-- **The step of the induction, for the two extensions of a path** `p` of `n` anyons to `τ`. -/
theorem full_snoc (q : FusionPath k .vac) (p : FusionPath k .tau)
    (IH : ∀ x y, Full (braidClosure (k + 1)) .tau x y) :
    Full (braidClosure (k + 2)) .tau (snocVac (snocOne p)) (snocTau (snocTau p)) := by
  intro hp
  have hpq : snocTau p ≠ snocVac q := (snocVac_ne_snocTau q p).symm
  have hpq' : snocOne (snocTau p) ≠ snocOne (snocVac q) := hpq
  set H := braidClosure (k + 2)
  set Θ : SU₂ →* FusionGroup (k + 2) := level .tau hp
  let R (t : ℝ) : SU₂ := rotAxisSU ez normSq3_ez t
  let D (t : ℝ) : FusionGroup (k + 2) := extU (k + 1) (level .tau hpq (R t))
  have hD (t : ℝ) : D t ∈ H := extU_mem (IH _ _ hpq _)
  set s : FusionGroup (k + 2) := fibRep (k + 2) (BraidGroup.σ ⟨k, by omega⟩)
  have hs : s ∈ H := fibRep_mem _ _
  have hsv : (s .vac).val = braidLast k .vac := by rw [fibRep_σ, braidMat_last]
  have hst : (s .tau).val = lastTau (FusionPath k .vac) (FusionPath k .tau) := by
    rw [fibRep_σ, braidMat_last, braidLast_tau]
    rfl
  -- the diagonal operators
  let e (t : ℝ) : ℂ := Complex.exp ((t : ℝ) * Complex.I)
  have hR (t : ℝ) : (R t).val = diagonal ![e (-t), e t] := rotAxis_ez_eq t
  have hRi (t : ℝ) : (R t)⁻¹ = R (-t) := Subtype.ext (rotAxis_conjTranspose ez t)
  have he (t u : ℝ) : e t * e u = e (t + u) := by
    simp only [e]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hΘd (t : ℝ) : Θ (R t) ∈ diagGroup (k + 2) := by
    intro a
    cases a
    · exact ⟨1, by rw [level_ne _ _ (by decide)]; exact diagonal_one.symm⟩
    · exact ⟨_, by rw [level_self, hR, twoLevel_diagonal hp]⟩
  have hDd (t : ℝ) : D t ∈ diagGroup (k + 2) := by
    intro a
    cases a
    · exact ⟨_, by rw [extU_level_vac, hR, twoLevel_diagonal hpq']⟩
    · exact ⟨_, by rw [extU_level_tau, hR, twoLevel_diagonal (snocTau_injective.ne hpq)]⟩
  let z (t : ℝ) : FusionGroup (k + 2) := (Θ (R t))⁻¹ * D (-2 * t)
  have hzd (t : ℝ) : z t ∈ diagGroup (k + 2) :=
    (diagGroup _).mul_mem ((diagGroup _).inv_mem (hΘd t)) (hDd _)
  -- they have the same phase on the two extensions of each path
  have hzt (t : ℝ) : ∃ d, (z t .tau).val = diagonal d ∧
      ∀ p', d (snocVac (snocOne p')) = d (snocTau (snocTau p')) := by
    refine ⟨fun x => (if x = snocVac (snocOne p) then e t
        else if x = snocTau (snocTau p) then e (-t) else 1) *
      (if x = snocTau (snocTau p) then e (2 * t)
        else if x = snocTau (snocVac q) then e (-(2 * t)) else 1), ?_, ?_⟩
    · change ((Θ (R t))⁻¹ .tau).val * (D (-2 * t) .tau).val = _
      rw [← map_inv, hRi, level_self, extU_level_tau, hR, hR, twoLevel_diagonal hp,
        twoLevel_diagonal (snocTau_injective.ne hpq), diagonal_mul_diagonal]
      simp only [neg_neg, neg_mul]
      rfl
    · intro p'
      have h₁ : snocVac (snocOne p) ≠ snocTau (snocTau p) := snocVac_ne_snocTau _ _
      have h₂ : snocVac (snocOne p') ≠ snocTau (snocTau p) := snocVac_ne_snocTau _ _
      have h₃ : snocVac (snocOne p') ≠ snocTau (snocVac q) := snocVac_ne_snocTau _ _
      have h₄ : snocTau (snocTau p') ≠ snocTau (snocVac q) :=
        snocTau_injective.ne (snocVac_ne_snocTau q p').symm
      have h₅ : snocTau (snocTau p') ≠ snocVac (snocOne p) := (snocVac_ne_snocTau _ _).symm
      rcases eq_or_ne p' p with rfl | h
      · simp [h₁.symm, h₁, h₃, he]
        ring_nf
      · have h₆ : snocTau (snocTau p') ≠ snocTau (snocTau p) :=
          snocTau_injective.ne (snocTau_injective.ne h)
        have h₇ : snocVac (snocOne p') ≠ snocVac (snocOne p) := fun h' => h (Sum.inl_injective h')
        simp [h₂, h₃, h₄, h₅, h₆, h₇]
  have hzΘ (t : ℝ) (g : SU₂) : Θ g * z t = z t * Θ g := by
    funext a
    refine Subtype.ext ?_
    change (Θ g a).val * (z t a).val = (z t a).val * (Θ g a).val
    cases a
    · rw [level_ne _ _ (by decide)]
      exact (Matrix.one_mul _).trans (Matrix.mul_one _).symm
    · obtain ⟨d, hd, hd'⟩ := hzt t
      rw [hd, level_self, diagonal_mul_twoLevel hp (hd' p)]
  have hzs (t : ℝ) : s * z t = z t * s := by
    funext a
    refine Subtype.ext ?_
    change (s a).val * (z t a).val = (z t a).val * (s a).val
    cases a
    · obtain ⟨d, hd⟩ := hzd t .vac
      obtain ⟨d', hd'⟩ := braidLast_vac_diagonal k
      rw [hd, hsv, hd', diagonal_mul_diagonal, diagonal_mul_diagonal]
      simp only [mul_comm]
    · obtain ⟨d, hd, hd'⟩ := hzt t
      rw [hd, hst]
      exact lastTau_mul_diagonal hd'
  -- the last exchange turns the axis
  obtain ⟨S, hS, hdot⟩ := exists_axis
  have hsΘ (g : SU₂) : s * Θ g = Θ (S * g * S⁻¹) * s := by
    funext a
    refine Subtype.ext ?_
    change (s a).val * (Θ g a).val = (Θ (S * g * S⁻¹) a).val * (s a).val
    cases a
    · rw [level_ne _ _ (by decide), level_ne _ _ (by decide)]
      exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
    · rw [level_self, level_self, hst]
      exact lastTau_mul_twoLevel p (hS g)
  refine mem_of_two_axes (Z := diagGroup (k + 2) ⊓ Subgroup.centralizer (Set.range Θ))
    normSq3_ez ((normSq3_adjAct S ez).trans normSq3_ez) hdot
    (fun z hz w hw => diagGroup_comm hz.1 hw.1)
    (fun g z hz => Subgroup.mem_centralizer_iff.1 hz.2 _ ⟨g, rfl⟩) (fun t => ?_) (fun t => ?_)
  · refine ⟨z t, ⟨hzd t, Subgroup.mem_centralizer_iff.2 ?_⟩, ?_⟩
    · rintro _ ⟨g, rfl⟩
      exact hzΘ t g
    · rw [mul_inv_cancel_left]
      exact hD _
  · refine ⟨z t, ⟨hzd t, Subgroup.mem_centralizer_iff.2 ?_⟩, ?_⟩
    · rintro _ ⟨g, rfl⟩
      exact hzΘ t g
    · have h₁ : Θ (R t) * z t ∈ H := by
        rw [mul_inv_cancel_left]
        exact hD _
      have h₂ : rotAxisSU (adjAct S ez) ((normSq3_adjAct S ez).trans normSq3_ez) t =
          S * R t * S⁻¹ := (conj_rotAxisSU S ez normSq3_ez t).symm
      have h₃ : Θ (S * R t * S⁻¹) * z t = s * (Θ (R t) * z t) * s⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hzs, ← mul_assoc, ← hsΘ, mul_assoc]
      rw [h₂, h₃]
      exact H.mul_mem (H.mul_mem hs h₁) (H.inv_mem hs)

/-- **The step of the induction.** -/
theorem full_succ (q : FusionPath k .vac) (p : FusionPath k .tau)
    (IH : ∀ x y, Full (braidClosure (k + 1)) .tau x y) :
    ∀ x y, Full (braidClosure (k + 2)) .tau x y := by
  have h₁ (x y : FusionPath (k + 1) .tau) (h : x ≠ y) (g : SU₂) :
      extU (k + 1) (level .tau h g) ∈ braidClosure (k + 2) := extU_mem (IH x y h g)
  -- a path through the charge `1` and a path through the charge `τ`
  have h₂ (p : FusionPath k .tau) (y : FusionPath (k + 1) .tau) :
      Full (braidClosure (k + 2)) .tau (snocVac (snocOne p)) (snocTau y) := by
    rcases eq_or_ne y (snocTau p) with rfl | hy
    · exact full_snoc q p IH
    · exact (full_snoc q p IH).conj (snocVac_ne_snocTau _ _) (snocTau_injective.ne hy)
        (h₁ _ _ hy.symm quarterSU) (extU_level_tau _ _)
  intro x y
  rcases exists_eq_snoc x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases exists_eq_snoc y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact (h₂ x (snocVac q)).trans (h₂ y (snocVac q)).symm
  · exact h₂ x y
  · exact (h₂ y x).symm
  · exact (h₂ p x).symm.trans (h₂ p y)

end Step

/-! ### The base of the induction -/

theorem continuous_level {n : ℕ} (a : Charge) {x y : FusionPath n a} (h : x ≠ y) :
    Continuous (level a h) := by
  refine continuous_pi fun b => ?_
  rcases eq_or_ne b a with rfl | hb
  · refine continuous_induced_rng.2 ?_
    have : Subtype.val ∘ (fun g => level b h g b) = fun g : SU₂ => twoLevel x y g.val :=
      funext fun g => level_self h g
    rw [this]
    refine continuous_matrix fun i j => ?_
    simp only [twoLevel, of_apply]
    split_ifs
    · exact continuous_subtypeVal.matrix_elem _ _
    · exact continuous_const
    · exact continuous_const
  · have : (fun g => level a h g b) = fun _ => 1 := funext fun g => level_ne h g hb
    rw [this]
    exact continuous_const

/-- The only path of three anyons with the total charge `1`. -/
def pathVac : FusionPath 3 .vac := (Sum.inr (Sum.inl ()) : Empty ⊕ (Unit ⊕ Empty))

theorem eq_pathVac (x : FusionPath 3 .vac) : x = pathVac := by
  revert x
  decide

theorem braidMat_three_zero_vac : braidMat 3 0 .vac = rTau • 1 := by
  have h : braidMat 3 0 .vac = braidLast 0 .tau := by
    rw [braidMat_succ (by omega), braidMat_last]
    rfl
  rw [h, braidLast_tau]
  ext x y
  rw [eq_pathVac x, eq_pathVac y]
  rfl

theorem braidMat_three_one_vac : braidMat 3 1 .vac = rTau • 1 := by
  rw [braidMat_last 1, braidLast_vac]
  ext x y
  rw [eq_pathVac x, eq_pathVac y]
  rfl

/-- **Three anyons**: the closure of the exchanges contains SU(2) on the two paths to `τ`. -/
theorem full_three (x y : FusionPath 3 .tau) : Full (braidClosure 3) .tau x y := by
  suffices h : Full (braidClosure 3) .tau pathOne pathTau by
    rcases eq_pathOne_or x with rfl | rfl <;> rcases eq_pathOne_or y with rfl | rfl
    · exact fun h => absurd rfl h
    · exact h
    · exact h.symm
    · exact fun h => absurd rfl h
  have hr : (rTau • (1 : Matrix (FusionPath 3 .vac) (FusionPath 3 .vac) ℂ)) *
      (rTau • (1 : Matrix (FusionPath 3 .vac) (FusionPath 3 .vac) ℂ))ᴴ = 1 := by
    rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, rTau_mul_star, one_smul,
      Matrix.mul_one]
  have hr' : (rTau • (1 : Matrix (FusionPath 3 .vac) (FusionPath 3 .vac) ℂ))ᴴ *
      (rTau • (1 : Matrix (FusionPath 3 .vac) (FusionPath 3 .vac) ℂ)) = 1 :=
    mul_eq_one_comm.1 hr
  let s₀ : BraidGroup 3 := BraidGroup.σ ⟨0, by omega⟩
  let s₁ : BraidGroup 3 := BraidGroup.σ ⟨1, by omega⟩
  have h₁ : level .tau pathOne_ne twist = fibRep 3 (s₀ * s₁⁻¹) := by
    funext a
    refine Subtype.ext ?_
    rw [map_mul, map_inv]
    change _ = (fibRep 3 s₀ a).val * (fibRep 3 s₁ a).valᴴ
    rw [fibRep_σ, fibRep_σ]
    cases a
    · rw [level_ne _ _ (by decide), braidMat_three_zero_vac, braidMat_three_one_vac]
      exact hr.symm
    · rw [level_self, braidMat_three_zero, braidMat_three_one, twoLevel_conjTranspose,
        twoLevel_mul pathOne_ne]
      rfl
  have h₂ : level .tau pathOne_ne twist' = fibRep 3 (s₁⁻¹ * s₀) := by
    funext a
    refine Subtype.ext ?_
    rw [map_mul, map_inv]
    change _ = (fibRep 3 s₁ a).valᴴ * (fibRep 3 s₀ a).val
    rw [fibRep_σ, fibRep_σ]
    cases a
    · rw [level_ne _ _ (by decide), braidMat_three_zero_vac, braidMat_three_one_vac]
      exact hr'.symm
    · rw [level_self, braidMat_three_zero, braidMat_three_one, twoLevel_conjTranspose,
        twoLevel_mul pathOne_ne]
      rfl
  intro h g
  have h₃ : Subgroup.closure {twist, twist'} ≤ (braidClosure 3).comap (level .tau h) := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact Subgroup.mem_comap.2 (h₁ ▸ fibRep_mem 3 _)
    · exact Subgroup.mem_comap.2 (h₂ ▸ fibRep_mem 3 _)
  exact closure_minimal h₃ ((isClosed_braidClosure 3).preimage (continuous_level .tau h))
    (dense_closure_twist g)

/-! ### The density theorem -/

theorem nonempty_tau : ∀ n, Nonempty (FusionPath (n + 1) .tau)
  | 0 => ⟨snocVac (n := 0) ()⟩
  | n + 1 => (nonempty_tau n).map snocTau

theorem nonempty_vac (n : ℕ) : Nonempty (FusionPath (n + 2) .vac) :=
  (nonempty_tau n).map snocOne

theorem full_tau : ∀ m : ℕ, ∀ x y, Full (braidClosure (m + 3)) .tau x y
  | 0 => full_three
  | m + 1 => by
    obtain ⟨q⟩ := nonempty_vac m
    obtain ⟨p⟩ := nonempty_tau (m + 1)
    exact full_succ q p (full_tau m)

theorem full_vac (m : ℕ) (x y : FusionPath (m + 4) .vac) :
    Full (braidClosure (m + 4)) .vac x y := by
  intro h g
  have h' : (show FusionPath (m + 3) .tau from x) ≠ (show FusionPath (m + 3) .tau from y) := h
  have : level .vac h g =
      extU (m + 3) (level .tau h' g) * (level .tau (snocTau_injective.ne h') g)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    funext a
    refine Subtype.ext ?_
    change (level .vac h g a).val * (level .tau _ g a).val = _
    cases a
    · rw [level_self, level_ne _ _ (by decide)]
      exact (Matrix.mul_one _).trans (extU_level_vac h' g).symm
    · rw [level_self, level_ne _ _ (by decide)]
      exact (Matrix.one_mul _).trans (extU_level_tau h' g).symm
  rw [this]
  exact (braidClosure _).mul_mem (extU_mem (full_tau m _ _ h' g))
    ((braidClosure _).inv_mem (full_tau (m + 1) _ _ _ g))

/-- **The density theorem of Freedman, Larsen and Wang for Fibonacci anyons.** For `n ≥ 3` anyons,
every pair of operators of determinant one on the fusion spaces with the total charges `1` and `τ`
is a limit of exchanges of neighbouring anyons. -/
theorem mem_braidClosure {n : ℕ} (hn : 3 ≤ n) (g : FusionGroup n)
    (hg : ∀ a, (g a).val.det = 1) : g ∈ braidClosure n := by
  refine mem_of_full (fun a => ?_) g hg
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  cases a
  · cases m with
    | zero =>
      intro x y h
      refine absurd ?_ h
      revert x y
      decide
    | succ m => exact full_vac m
  · exact full_tau m

end Fibonacci
