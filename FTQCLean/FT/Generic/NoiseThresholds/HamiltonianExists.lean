/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.HamiltonianModel
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

/-!
# Hamiltonian models of circuits over an alphabet exist

The Hamiltonian model of a circuit (`HilbertMB.Kit.ACircuit.HamModel`, Gottesman's Definition 15.2)
asks for a Hermitian matrix on the systems and the classical cell of every location whose evolution
over one time step is the ideal instrument, with the outcome written coherently into the cell. This
file shows that the model has instances on every circuit over every alphabet: the Kraus operators
of an instrument are the columns, at the blank cell, of a unitary matrix, and a unitary matrix is
the evolution over one time step of a constant Hermitian matrix. With one location per time step,
any bounded Hamiltonian of the bath and any bounded self-adjoint coupling at each location give a
model with one coupling term, so the threshold theorems for Hamiltonian noise are not vacuous.

## Main statements

* `Kit.exists_isSelfAdjoint_stepExp`: a unitary with finite spectrum is the evolution over one time
  step of a self-adjoint element.
* `Kit.exists_unitary_column`: a complete family of Kraus operators is a column of a unitary.
* `Kit.exists_generator`: every location of an alphabet has a Hermitian generator.
* `Kit.ACircuit.exists_hamModel`: **Hamiltonian models exist**, with one location per time step, any
  Hamiltonian of the bath and any coupling at each location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308).
-/

open Matrix Finset

namespace HilbertMB

open HilbertStrip Compile QHam CoherentTower NonMarkovianModel NonMarkovianLimit

namespace Kit

/-- **A unitary with finite spectrum is the evolution over one time step** of a self-adjoint
element. -/
theorem exists_isSelfAdjoint_stepExp {A : Type*} [CStarAlgebra A] {u : A} (hu : u ∈ unitary A)
    (hf : (spectrum ℂ u).Finite) : ∃ h : A, IsSelfAdjoint h ∧ stepExp h 1 = u := by
  have hn : IsStarNormal u := isStarNormal_of_mem_unitary hu
  have hc : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ u) := fun f => hf.continuousOn f
  let g : ℂ → ℂ := fun z => ((-z.arg : ℝ) : ℂ)
  have hsa : IsSelfAdjoint (cfc g u) := by
    rw [isSelfAdjoint_iff, ← cfc_star]
    refine cfc_congr fun z _ => ?_
    exact Complex.conj_ofReal _
  refine ⟨cfc g u, hsa, ?_⟩
  rw [stepExp, ← cfc_smul _ g u (hc g)]
  let g' : ℂ → ℂ := fun z => (-((1 : ℝ) : ℂ) * Complex.I) • g z
  change NormedSpace.exp (cfc g' u) = u
  have hn' : IsStarNormal (cfc g' u) := cfc_predicate g' u
  have h1 : cfc Complex.exp (cfc g' u) = NormedSpace.exp (cfc g' u) :=
    CFC.complex_exp_eq_normedSpace_exp hn'
  have h2 : cfc (fun z => Complex.exp (g' z)) u = cfc Complex.exp (cfc g' u) :=
    cfc_comp' Complex.exp g' u Complex.continuous_exp.continuousOn (hc g') hn
  rw [← h1, ← h2]
  refine (cfc_congr fun z hz => ?_).trans (cfc_id' ℂ u hn)
  have hz1 : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hu hz
  have h3 := Complex.norm_mul_exp_arg_mul_I z
  rw [hz1, Complex.ofReal_one, one_mul] at h3
  refine Eq.trans (congrArg Complex.exp ?_) h3
  simp only [g', g, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one]
  ring

/-- **A complete family of Kraus operators is a column of a unitary matrix.** -/
theorem exists_unitary_column {O Z : Type} [Fintype O] [DecidableEq O] [Fintype Z] [DecidableEq Z]
    (a₀ : O) {G : O → Matrix Z Z ℂ} (hG : ∑ a, (G a)ᴴ * G a = 1) :
    ∃ U ∈ unitary (Matrix (O × Z) (O × Z) ℂ), ∀ a x y, U (a, x) (a₀, y) = G a x y := by
  let v : O × Z → EuclideanSpace ℂ (O × Z) := fun q => WithLp.toLp 2 fun p => G p.1 p.2 q.2
  have hv : Orthonormal ℂ (({q | q.1 = a₀} : Set (O × Z)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨⟨a, y⟩, rfl : a = a₀⟩ ⟨⟨a', y'⟩, h' : a' = a⟩
    subst h'
    have h := congrFun (congrFun hG y) y'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply] at h
    have e : inner ℂ (v (a', y)) (v (a', y')) = if y = y' then 1 else 0 := by
      refine Eq.trans ?_ (h.trans Matrix.one_apply)
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
      simp [v, mul_comm]
    refine Eq.trans e (if_congr ?_ rfl rfl)
    simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun (O × Z) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (O × Z) ℂ).toMatrix_orthonormalBasis_mem_unitary b, fun a x y => ?_⟩
  rw [Module.Basis.toMatrix_apply, hb (a₀, y) rfl]
  rfl

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

/-- **Every location of an alphabet has a Hermitian generator**: a constant Hermitian matrix on its
cell and its systems whose evolution over one time step is the ideal instrument, with the outcome
written coherently into the blank cell. -/
theorem exists_generator (A : Alphabet Lb) (σ : A.Sh) (p : A.P σ) (a₀ : A.O σ) :
    ∃ k : Matrix (A.O σ × (Fin (A.ar σ) → Lb)) (A.O σ × (Fin (A.ar σ) → Lb)) ℂ, k.IsHermitian ∧
      ∀ a x y, cellEvol (fun _ => k) (a, x) (a₀, y) = A.gate σ p a x y := by
  obtain ⟨U, hU, h⟩ := exists_unitary_column a₀ (G := A.gate σ p) (A.gate_proj σ p).tp
  let e := toEuclideanCLM (n := A.O σ × (Fin (A.ar σ) → Lb)) (𝕜 := ℂ)
  have hU' : e U ∈ unitary (EuclideanSpace ℂ (A.O σ × (Fin (A.ar σ) → Lb)) →L[ℂ]
      EuclideanSpace ℂ (A.O σ × (Fin (A.ar σ) → Lb))) := Unitary.map_mem e hU
  have hf : (spectrum ℂ (e U)).Finite := by
    exact (AlgEquiv.spectrum_eq e U).symm ▸ Matrix.finite_spectrum U
  obtain ⟨k, hk, hkU⟩ := exists_isSelfAdjoint_stepExp hU' hf
  refine ⟨e.symm k, ?_, fun a x y => ?_⟩
  · rw [IsHermitian, ← star_eq_conjTranspose, ← map_star, hk.star_eq]
  · rw [← h, cellEvol]
    rcases isEmpty_or_nonempty (Fin (A.ar σ) → Lb) with hE | hE
    · exact hE.elim x
    have : Nonempty (A.O σ × (Fin (A.ar σ) → Lb)) := ⟨(a₀, y)⟩
    change e.symm (timeOrderedExp (fun _ => e (e.symm k)) 1) (a, x) (a₀, y) = _
    rw [StarAlgEquiv.apply_symm_apply, timeOrderedExp_const _ zero_le_one, hkU,
      StarAlgEquiv.symm_apply_apply]

namespace ACircuit

variable {A : Alphabet Lb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A n B M Out) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- **Hamiltonian models of a circuit over an alphabet exist** (Definition 15.2): for every initial
value of the cells, every bounded self-adjoint Hamiltonian `HB` of the bath and every bounded
self-adjoint coupling `V i` at each location `i`, there is a model with one location per time step,
the Hamiltonian `HB` of the bath and the coupling `V i` during the step of the location `i`. It has
one coupling term at each location. -/
theorem exists_hamModel (blank : C.Rec) {HB : H →L[ℂ] H} (hHB : IsSelfAdjoint HB)
    {V : Fin (n + 2) → CoherentTower.Op (C.Rec × (B → Lb)) H} (hV : ∀ i, IsSelfAdjoint (V i))
    (hVm : ∀ i, V i ∈ tensAlg H (C.locAlg Fin.val blank i)) :
    ∃ Mh : C.HamModel H 0, Mh.blank = blank ∧ Mh.steps = n + 2 ∧ Mh.time = Fin.val ∧
      (∀ s, Mh.HB s = HB) ∧ (∀ i : Fin (n + 2), ∀ s ∈ Set.Ico (0 : ℝ) 1, Mh.hSB 0 (i + s) = V i) ∧
      (∀ η : ℝ, 0 ≤ η → (∀ i, ‖V i‖ ≤ η) → ∀ a s, ‖Mh.hSB a s‖ ≤ η) ∧
      ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ 1 := by
  choose k hk hkid using fun (i : Fin (n + 2)) (p : A.P (C.prog.sh i)) =>
    exists_generator A (C.prog.sh i) p (blank i)
  let h : Fin (0 + 1) → ℝ → CoherentTower.Op (C.Rec × (B → Lb)) H := fun _ s =>
    if hs : ⌊s⌋₊ < n + 2 then V ⟨⌊s⌋₊, hs⟩ else 0
  let cl : ℕ → Fin (0 + 1) → Option (Fin (n + 2)) := fun j _ =>
    if hj : j < n + 2 then some ⟨j, hj⟩ else none
  have hh : ∀ (j : ℕ) (hj : j < n + 2), ∀ a, ∀ s ∈ Set.Ico (0 : ℝ) 1, h a (j + s) = V ⟨j, hj⟩ := by
    intro j hj a s hs
    have hfl : ⌊(j : ℝ) + s⌋₊ = j := by
      rw [Nat.floor_eq_iff (by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
      constructor <;> linarith [hs.1, hs.2]
    simp only [h, hfl, hj, dite_true]
  refine ⟨⟨blank,
    { steps := n + 2
      one_le_steps := by omega
      time := Fin.val
      time_lt := fun i => i.isLt
      time_sorted := HamNoise.pairwise_finRange_le_iff.2 fun _ _ h => h
      disjoint := (HamNoise.pairwise_finRange_iff fun _ _ h e => (h e.symm).symm).2
        fun i j hij ht => absurd (Fin.ext ht) hij
      causal := fun i o o' ho => C.selAt_congr ho
      k := fun i p _ => k i p
      k_isHermitian := fun i p _ => hk i p
      k_isTerm := fun _ _ _ => trivial
      k_ideal := fun i p a x y => by
        exact (congrFun (congrFun (cellDyson_eq_cellEvol
          (continuousOn_const (c := k i p))) (a, x)) (blank i, y)).trans (hkid i p a x y)
      HB := fun _ => HB
      HB_isSelfAdjoint := fun _ => hHB
      hSB := h
      hSB_isSelfAdjoint := fun a s => ?_
      cloc := cl
      cloc_some := fun j hj a i hi => ?_
      cloc_none := fun j hj a hn => ?_ },
    { k_continuousOn := fun _ _ => continuousOn_const
      HB_stepwise := fun _ _ => ⟨fun _ => HB, continuousOn_const, fun _ _ => rfl⟩
      hSB_stepwise := fun a j hj => ⟨fun _ => V ⟨j, hj⟩, continuousOn_const,
        fun s hs => hh j hj a s hs⟩ }⟩, rfl, rfl, rfl, fun _ => rfl,
    fun i s hs => hh i.val i.isLt 0 s hs, fun η hη0 hη a s => ?_, fun i => ?_⟩
  · simp only [h]
    split_ifs
    exacts [hV _, IsSelfAdjoint.zero _]
  · simp only [cl, hj, dite_true, Option.some.injEq] at hi
    subst hi
    exact ⟨rfl, fun s hs => by rw [hh j hj a s hs]; exact hVm _⟩
  · simp [cl, hj] at hn
  · change ‖h a s‖ ≤ η
    simp only [h]
    split_ifs
    exacts [hη _, by rwa [norm_zero]]
  · change locCount cl (n + 2) (some i) ≤ 1
    refine card_le_one.2 fun x hx y hy => ?_
    simp only [mem_filter, mem_product, mem_range, cl] at hx hy
    have hx1 := hx.2
    have hy1 := hy.2
    rw [dite_eq_left hx.1.1, Option.some.injEq] at hx1
    rw [dite_eq_left hy.1.1, Option.some.injEq] at hy1
    exact Prod.ext (congrArg Fin.val (hx1.trans hy1.symm))
      (Fin.ext (by have := x.2.isLt; have := y.2.isLt; omega))

end ACircuit

end Kit

end HilbertMB
