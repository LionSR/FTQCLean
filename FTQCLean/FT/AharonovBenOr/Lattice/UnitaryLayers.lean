/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.BlockEncoder
import FTQCLean.FT.AharonovBenOr.Lattice.Layout
import QICLean.Circuit.Model.Unitary

/-!
# Layers of unitary gates as timed circuits

A layer of a `QuantumCircuit.UnitaryCircuit` of `QICLean` is a product of unitary matrices on
disjoint blocks of wires (`LayerBlocks.kraus_eq`). `Computes σ p t U` says that a timed circuit of
`t` steps, laid out at the sites `p` with the placements `σ`, computes the matrix `U`. Such circuits
are composed in time (`Computes.mul`) and in space (`Computes.blocks`).
-/

open Matrix Finset QuantumCircuit ManyBody

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

open ComputationCode

variable {Q A B : Ports} {G : Alphabet Q} {X : Type} {σ : Shape G X} {s t : ℕ}

/-- A circuit of exactly `t` time steps, whose wires start and end at the sites `p` and whose gates
have the placements `σ`, computes the matrix `U`. -/
def Computes (σ : Shape G X) (p : A → X) (t : ℕ) (U : Act Q A A) : Prop :=
  ∃ u : Script G A A, u.Timed ∧ u.space ≤ Fintype.card A ∧ u.ticks = t ∧
    u.events.length ≤ Fintype.card A * t ∧ LaidOut σ u (Set.range p) p p ∧
    ∀ M, Branch u 0 M → M = U

/-- The product of matrices on disjoint blocks of wires. -/
def joined {I : Type} [Fintype I] {A : I → Ports} (U : ∀ i, Act Q (A i) (A i)) :
    Matrix ((Σ i, A i) → Q) ((Σ i, A i) → Q) ℂ :=
  (piKronecker U).submatrix (fun y i a => y ⟨i, a⟩) fun x i a => x ⟨i, a⟩

theorem joined_mul {I : Type} [Fintype I] [DecidableEq I] {A : I → Ports}
    (U V : ∀ i, Act Q (A i) (A i)) : joined U * joined V = joined fun i => U i * V i := by
  refine (Matrix.submatrix_mul_equiv (piKronecker U) (piKronecker V) _
    (Equiv.piCurry fun i (_ : A i) => (Q : Type)) _).trans ?_
  rw [piKronecker_mul]
  rfl

namespace Computes

theorem of_eq {p : A → X} {U V : Act Q A A} (hu : Computes σ p t U) (h : V = U) :
    Computes σ p t V := h ▸ hu

theorem mul {p : A → X} {U V : Act Q A A} (hv : Computes σ p s V) (hu : Computes σ p t U) :
    Computes σ p (s + t) (U * V) := by
  obtain ⟨v, hv, sv, rfl, ev, lv, bv⟩ := hv
  obtain ⟨u, hu, su, rfl, eu, lu, bu⟩ := hu
  refine ⟨.thenDo v u, ⟨hv, hu⟩, max_le sv su, rfl, ?_, ⟨p, lv, lu⟩, fun M hM => ?_⟩
  · rw [Net.events, List.length_append, mul_add]
    exact Nat.add_le_add ev eu
  rw [Branch] at hM
  obtain ⟨a, b, L, R, e, hL, hR, rfl⟩ := hM
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e
  rw [bv _ hL, bu _ hR]

theorem beside {p : side A B → X} (hp : p.Injective) {U : Act Q A A} {V : Act Q B B}
    (hu : Computes σ (fun i : A => p (.inl i)) t U)
    (hv : Computes σ (fun i : B => p (.inr i)) t V) :
    Computes σ p t (Network.beside U V) := by
  obtain ⟨u, hu, su, rfl, eu, lu, bu⟩ := hu
  obtain ⟨v, hv, sv, e, ev, lv, bv⟩ := hv
  have hc : Fintype.card (side A B) = Fintype.card A + Fintype.card B := Fintype.card_sum
  refine ⟨.both u v, ⟨hu, hv, e.symm⟩, (Nat.add_le_add su sv).trans_eq hc.symm, ?_, ?_,
    ⟨_, _, ?_, ?_, ?_, lu, lv⟩, fun M hM => ?_⟩
  · rw [Net.ticks, e, max_self]
  · rw [Net.events, List.length_append, hc, add_mul]
    exact Nat.add_le_add eu ev
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    cases hp hj
  · exact Set.range_comp_subset_range _ _
  · exact Set.range_comp_subset_range _ _
  rw [Branch] at hM
  obtain ⟨a, b, L, R, e, hL, hR, rfl⟩ := hM
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e
  rw [bu _ hL, bv _ hR]

theorem wires {p : B → X} (e : B ≃ A) {U : Act Q A A} (hu : Computes σ (p ∘ e.symm) t U) :
    Computes σ p t (rename e e U) := by
  obtain ⟨u, hu, su, rfl, eu, lu, bu⟩ := hu
  refine ⟨.wires u e e, hu, su.trans_eq (Fintype.card_congr e).symm, rfl,
    eu.trans_eq (by rw [Fintype.card_congr e]), ?_, fun M hM => ?_⟩
  · rwa [e.symm.surjective.range_comp p] at lu
  rw [Branch] at hM
  obtain ⟨N, hN, rfl⟩ := hM
  rw [bu _ hN]

/-- One time step on blocks of wires. -/
theorem blocks {I : Type} [Finite I] : ∀ [Fintype I] [DecidableEq I] [Nonempty I]
    (A : I → Ports) (p : (Σ i, A i) → X) (_ : p.Injective) (U : ∀ i, Act Q (A i) (A i)),
    (∀ i, Computes σ (fun a => p ⟨i, a⟩) t (U i)) →
    Computes (A := Ports.of (Σ i, A i)) σ p t (joined U) := by
  induction I using Finite.induction_empty_option with
  | @of_equiv I J e ih =>
    intro _ _ _ A p hp U h
    let : Fintype I := Fintype.ofEquiv J e.symm
    let : DecidableEq I := e.injective.decidableEq
    let : Nonempty I := e.nonempty
    let f : Ports.of (Σ i, A i) ≃ Ports.of (Σ i, A (e i)) :=
      (Equiv.sigmaCongrLeft (β := fun i => A i) e).symm
    refine (wires (p := p) f (ih (fun i => A (e i)) _ (hp.comp f.symm.injective)
      (fun i => U (e i)) fun i => h (e i))).of_eq ?_
    ext y x
    exact (Equiv.prod_comp e fun i => U i (fun a => y ⟨i, a⟩) (fun a => x ⟨i, a⟩)).symm
  | h_empty =>
    intro _ _ h
    exact h.elim fun i => i.elim
  | @h_option I _ ih =>
    intro hf _ _ A p hp U h
    classical
    obtain rfl : hf = instFintypeOption := Subsingleton.elim _ _
    rcases isEmpty_or_nonempty I with hI | hI
    · let e : Ports.of (Σ i, A i) ≃ A none :=
        { toFun := fun | ⟨none, a⟩ => a | ⟨some i, _⟩ => isEmptyElim i
          invFun := fun a => ⟨none, a⟩
          left_inv := by
            rintro ⟨_ | i, a⟩
            · rfl
            exact (IsEmpty.false i).elim
          right_inv := fun _ => rfl }
      refine (wires (p := p) e (h none)).of_eq ?_
      ext y x
      refine (Fintype.prod_option _).trans ?_
      rw [Fintype.prod_empty, mul_one]
      rfl
    let e : Ports.of (Σ i, A i) ≃ side (A none) (Ports.of (Σ i, A (some i))) :=
      { toFun := fun | ⟨none, a⟩ => .inl a | ⟨some i, a⟩ => .inr ⟨i, a⟩
        invFun := fun | .inl a => ⟨none, a⟩ | .inr ⟨i, a⟩ => ⟨some i, a⟩
        left_inv := by rintro ⟨_ | i, a⟩ <;> rfl
        right_inv := by rintro (a | ⟨i, a⟩) <;> rfl }
    have hq : (p ∘ e.symm).Injective := hp.comp e.symm.injective
    refine (wires (p := p) e (beside hq (h none) (ih (fun i => A (some i)) _
      (fun a b hab => Sum.inr_injective (hq hab)) (fun i => U (some i))
      fun i => h (some i)))).of_eq ?_
    ext y x
    exact Fintype.prod_option _

/-- All wires wait. -/
theorem idle [Nonempty A] {p : A → X} (hp : p.Injective)
    (h : ∀ i, Computes σ (fun _ : one => p i) t (1 : Act Q one one)) : Computes σ p t 1 := by
  let e : A ≃ Ports.of (Σ _ : A, one) := (Equiv.sigmaPUnit A).symm
  refine (wires e (blocks (fun _ : A => one) _ (hp.comp e.symm.injective)
    (fun _ => (1 : Act Q one one)) h)).of_eq ?_
  rw [joined, piKronecker_one]
  exact (Matrix.submatrix_one (fun (y : A → Q) (a : A) (_ : Unit) => y a) fun y z h =>
    funext fun a => congrFun (congrFun h a) ()).symm

/-- The output law of a circuit that computes the unitary matrix `U`. -/
theorem expected {A : Ports} {G : Alphabet Q} {U : Act Q A A} (hU : Uᴴ * U = 1)
    {u : Script G A A} (hu : ∀ M, Branch u 0 M → M = U) (x : Wire A Q) :
    Entrance.expected u x id = fun y => ‖U y x‖ ^ 2 := by
  have hp := performs_of_branch (E := (1 : Act Q A A)) (by simp) hU
    (fun {M} hM => ⟨1, by rw [hu M hM, mul_one, one_smul]⟩) (Entrance.density x)
  rw [conjTranspose_one, one_mul, mul_one] at hp
  have hx (y : Wire A Q) (i : Wire start Q) : (U * loadWord x) y i = U y x := by
    rw [Matrix.mul_apply]
    simp [loadWord]
  let : Unique (Wire start Q) := inferInstanceAs (Unique (Empty → Q))
  funext y
  have hs : (Finset.univ.filter fun z : Wire A Q => id z = y) = {y} := by ext; simp
  rw [Entrance.expected, hp, Entrance.density_formula, SupportedChannel.born, SupportedChannel.mass,
    hs, Finset.sum_singleton, ← Matrix.mul_assoc, Matrix.mul_assoc, ← conjTranspose_mul,
    Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply, hx, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end Computes

theorem Entrance.Polylog.cost_nonneg (C : Entrance.Polylog) {v : ℕ} (hv : 0 < v) {ε : ℝ}
    (hε : 0 < ε) : 0 ≤ C.cost v ε := by
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have he : 0 < min ε (1 / 2) := by positivity
  exact mul_nonneg C.pos.le (pow_nonneg (Real.log_nonneg ((le_div_iff₀ he).mpr
    (by linarith [min_le_right ε ((1 : ℝ) / 2)]))) _)

theorem Entrance.Polylog.cost_mono (C : Entrance.Polylog) {v w : ℕ} (hv : 0 < v) (h : v ≤ w)
    {ε : ℝ} (hε : 0 < ε) : C.cost v ε ≤ C.cost w ε := by
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have he : 0 < min ε (1 / 2) := by positivity
  have hl : 0 ≤ Entrance.logSize v ε :=
    Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith [min_le_right ε ((1 : ℝ) / 2)]))
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl ?_ _) C.pos.le
  exact Real.log_le_log (by positivity) (by gcongr)

/-! ### The blocks of a layer -/

namespace LayerBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : Geometry V}
    (L : Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type))

/-- The blocks of a layer: its cells, and the sites that are in no cell. -/
def ports : L.cells ⊕ L.Free → Ports := Sum.elim (fun b => Ports.of (Γ.cell b)) fun _ => one

/-- The site of a wire of a block. -/
def site : (Σ i, ports L i) → V
  | ⟨.inl _, v⟩ => v.val
  | ⟨.inr s, _⟩ => s.val

omit [Fintype V] in
theorem site_bijective : Function.Bijective (site L) := by
  constructor
  · rintro ⟨b | s, v⟩ ⟨c | t, w⟩ h
    · have h : v.val = w.val := h
      have hbc : b = c := by
        by_contra hne
        exact Finset.disjoint_left.mp (L.pairwiseDisjoint b.property c.property
          (Subtype.coe_injective.ne hne)) v.property (h ▸ w.property)
      subst hbc
      rw [Subtype.ext h]
    · have h : v.val = t.val := h
      exact (t.property (h ▸ Finset.mem_biUnion.mpr ⟨b, b.property, v.property⟩)).elim
    · have h : s.val = w.val := h
      exact (s.property (h ▸ Finset.mem_biUnion.mpr ⟨c, c.property, w.property⟩)).elim
    · obtain rfl : s = t := Subtype.ext h
      rfl
  intro v
  by_cases hv : v ∈ L.cells.biUnion Γ.cell
  · obtain ⟨b, hb, hv⟩ := Finset.mem_biUnion.mp hv
    exact ⟨⟨.inl ⟨b, hb⟩, ⟨v, hv⟩⟩, rfl⟩
  exact ⟨⟨.inr ⟨v, hv⟩, ()⟩, rfl⟩

/-- Every site belongs to one block. -/
def equiv : Ports.of V ≃ Ports.of (Σ i, ports L i) := (Equiv.ofBijective _ (site_bijective L)).symm

variable {L} (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) (i : L.Index)

/-- The unitary matrix on a block. -/
def unitary : ∀ j, Matrix.unitaryGroup (Wire (ports L j) Q) ℂ
  | .inl b => ⟨(L.gate b).op (i.1 b), mem_unitaryGroup_iff'.mpr ((hL.1 b).2 (i.1 b)).1⟩
  | .inr s => GateDensity.relabel (Equiv.funUnique Unit Q)
      ⟨(L.onsite s).op (i.2 s), mem_unitaryGroup_iff'.mpr ((hL.2 s).2 (i.2 s)).1⟩

/-- The matrix of a layer is the product of the unitary matrices on its blocks. -/
theorem kraus_eq : L.kraus KrausGate.ev i =
    rename (equiv L) (equiv L) (joined fun j => (unitary hL i j).val) := by
  ext y x
  refine ((Fintype.prod_sum_type _).trans ?_).symm
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun s _ => ?_)
  change (GateDensity.relabel (Equiv.funUnique Unit Q) _).val _ _ = _
  rw [GateDensity.relabel_apply]
  rfl

end LayerBlocks

/-- If every layer takes `s` time steps and waiting takes `t`, then `n` layers take `s * n + t`
time steps. -/
theorem Computes.layers {V : Type} [Fintype V] [DecidableEq V] {Γ : Geometry V} {p : V → X}
    (h₀ : Computes (A := Ports.of V) σ p t 1)
    (h : ∀ (L : Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type)),
      L.Forall KrausGate.ev KrausFamily.IsUnitary → ∀ i : L.Index,
        Computes (A := Ports.of V) σ p s (L.kraus KrausGate.ev i)) :
    ∀ (Ls : List (Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type)))
      (_ : ∀ L ∈ Ls, L.Forall KrausGate.ev KrausFamily.IsUnitary) (i : (Circuit.seq Ls).Index),
      Computes (A := Ports.of V) σ p (s * Ls.length + t) ((Circuit.seq Ls).kraus KrausGate.ev i)
  | [], _, _ => by
    rw [List.length_nil, mul_zero, zero_add]
    exact h₀
  | L :: Ls, hu, ⟨i, j⟩ => by
    have hh := (h L (hu L List.mem_cons_self) i).mul
      (layers h₀ h Ls (fun M hM => hu M (List.mem_cons_of_mem _ hM)) j)
    rwa [show s + (s * Ls.length + t) = s * (L :: Ls).length + t by
      rw [List.length_cons]; ring] at hh

/-- The output law of a circuit that computes a Kraus operator of the unitary circuit `c` is the law
of the measured output of `c`. -/
theorem expected_unitaryCircuit {V : Type} [Fintype V] [DecidableEq V] {Γ : Geometry V}
    (c : UnitaryCircuit Γ fun _ => (Q : Type)) (i : c.toCircuit.Index)
    {u : Script G (Ports.of V) (Ports.of V)}
    (hu : ∀ M, Branch u 0 M → M = c.toCircuit.kraus KrausGate.ev i) (x : V → Q) :
    Entrance.expected u x id = fun y => ‖c.op y x‖ ^ 2 := by
  have hc := c.kraus_eq_smul_op i
  have hU : (c.toCircuit.kraus KrausGate.ev i)ᴴ * c.toCircuit.kraus KrausGate.ev i = 1 := by
    rw [hc, conjTranspose_smul, smul_mul_smul_comm, c.conjTranspose_op_mul_op, star_star,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, c.norm_phase]
    simp
  refine (Computes.expected hU hu x).trans (funext fun y => congrArg (· ^ 2) ?_)
  refine (congrArg norm (congrFun (congrFun hc y) x)).trans ((norm_mul _ _).trans ?_)
  rw [norm_star, c.norm_phase, one_mul]

end

end FTQCLean.AharonovBenOr.Network
