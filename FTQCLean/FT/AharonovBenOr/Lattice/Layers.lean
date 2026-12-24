/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.Layout
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Overhead
import QICLean.Circuit.Model.Unitary

/-!
# Layers of local gates as timed circuits

A layer of a circuit of `QICLean` is a product of Kraus families on disjoint blocks of wires
(`LayerBlocks.sameOps`). `Computes σ p t K` says that a timed circuit of `t` steps, laid out at the
sites `p` with the placements `σ`, has the Kraus operators of the family `K`. Such circuits are
composed in time (`Computes.comp`) and in space (`Computes.blocks`). `ComputesMatrix` is the case of
a single operator.
-/

open Matrix Finset QuantumCircuit ManyBody

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B : Ports} {G : Alphabet Q} {X : Type} {σ : Shape G X} {s t : ℕ}

/-- The two families have the same operators, with the same multiplicities. -/
def SameOps {α β : Type} (K L : KrausFamily α β) : Prop :=
  ∃ e : K.Index ≃ L.Index, ∀ i, L.op (e i) = K.op i

theorem SameOps.trans {α β : Type} {K L M : KrausFamily α β} (h : SameOps K L)
    (h' : SameOps L M) : SameOps K M := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, fun i => (hf (e i)).trans (he i)⟩

theorem SameOps.symm {α β : Type} {K L : KrausFamily α β} (h : SameOps K L) : SameOps L K := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun i => (he _).symm.trans (congrArg _ (e.apply_symm_apply i))⟩

/-- A family with one operator. -/
theorem SameOps.single {α β : Type} {K : KrausFamily α β} [Unique K.Index] {U : Matrix β α ℂ}
    (h : ∀ i, K.op i = U) : SameOps (KrausFamily.single U) K :=
  ⟨Equiv.ofUnique Unit K.Index, fun _ => h _⟩

/-- A circuit of exactly `t` time steps, whose wires start and end at the sites `p` and whose gates
have the placements `σ`, has the Kraus operators of `K`. -/
def Computes (σ : Shape G X) (p : A → X) (t : ℕ) (K : Device Q A A) : Prop :=
  ∃ u : Script G A A, u.Timed ∧ u.space ≤ Fintype.card A ∧ u.ticks = t ∧
    u.events.length ≤ Fintype.card A * t ∧ LaidOut σ u (Set.range p) p p ∧ SameOps K u.ideal

/-- A circuit of exactly `t` time steps, whose wires start and end at the sites `p` and whose gates
have the placements `σ`, has the single operator `U`. -/
abbrev ComputesMatrix (σ : Shape G X) (p : A → X) (t : ℕ) (U : Act Q A A) : Prop :=
  Computes σ p t (KrausFamily.single U)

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

/-- The product of Kraus families on disjoint blocks of wires. -/
def joinedFamily {I : Type} [Fintype I] [DecidableEq I] {A : I → Ports}
    (K : ∀ i, Device Q (A i) (A i)) : Device Q (Ports.of (Σ i, A i)) (Ports.of (Σ i, A i)) :=
  ⟨∀ i, (K i).Index, fun f => joined fun i => (K i).op (f i)⟩

theorem SameOps.joined {I : Type} [Fintype I] [DecidableEq I] {A : I → Ports}
    {K L : ∀ i, Device Q (A i) (A i)} (h : ∀ i, SameOps (K i) (L i)) :
    SameOps (joinedFamily K) (joinedFamily L) := by
  choose e he using h
  exact ⟨Equiv.piCongrRight e, fun f => congrArg Network.joined (funext fun i => he i (f i))⟩

/-- A unitary family has the single operator of a unitary matrix. -/
theorem SameOps.of_isUnitary {α : Type} [Fintype α] [DecidableEq α] {K : KrausFamily α α}
    (h : K.IsUnitary) : ∃ U : Matrix.unitaryGroup α ℂ, SameOps K (KrausFamily.single U.val) := by
  obtain ⟨⟨hu⟩, h⟩ := h
  exact ⟨⟨K.op default, mem_unitaryGroup_iff'.mpr (h _).1⟩, Equiv.ofUnique K.Index Unit,
    fun i => congrArg K.op (Subsingleton.elim _ _)⟩

theorem SameOps.refl {α β : Type} (K : KrausFamily α β) : SameOps K K :=
  ⟨Equiv.refl _, fun _ => rfl⟩

theorem SameOps.reindex {α β α' β' : Type} {K L : KrausFamily α β} (h : SameOps K L)
    (e : α' ≃ α) (f : β' ≃ β) : SameOps (K.reindex e f) (L.reindex e f) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun i => congrArg (Matrix.submatrix · f e) (hg i)⟩

theorem SameOps.comp {α β γ : Type} [Fintype β] {K K' : KrausFamily β γ}
    {L L' : KrausFamily α β} (hK : SameOps K K') (hL : SameOps L L') :
    SameOps (K.comp L) (K'.comp L') := by
  obtain ⟨e, he⟩ := hK
  obtain ⟨f, hf⟩ := hL
  exact ⟨e.prodCongr f, fun i => congrArg₂ (· * ·) (he i.1) (hf i.2)⟩

theorem SameOps.comp_single {α β γ : Type} [Fintype β] (M : Matrix γ β ℂ) (N : Matrix β α ℂ) :
    SameOps ((KrausFamily.single M).comp (KrausFamily.single N)) (KrausFamily.single (M * N)) :=
  ⟨Equiv.prodUnique Unit Unit, fun _ => rfl⟩

theorem joined_one {I : Type} [Fintype I] {A : I → Ports} :
    joined (Q := Q) (fun i => (1 : Act Q (A i) (A i))) = 1 := by
  rw [joined, piKronecker_one]
  exact Matrix.submatrix_one (fun (y : (Σ i, A i) → Q) (i : I) (a : A i) => y ⟨i, a⟩)
    fun y z h => funext fun a => congrFun (congrFun h a.1) a.2

theorem joined_smul {I : Type} [Fintype I] {A : I → Ports} (θ : I → ℂ)
    (U : ∀ i, Act Q (A i) (A i)) : joined (fun i => θ i • U i) = (∏ i, θ i) • joined U := by
  ext y x
  simp only [joined, Matrix.submatrix_apply, piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.prod_mul_distrib

namespace Computes

theorem of_same {p : A → X} {K L : Device Q A A} (hK : Computes σ p t K) (h : SameOps L K) :
    Computes σ p t L := by
  obtain ⟨u, h₁, h₂, h₃, h₄, h₅, hu⟩ := hK
  exact ⟨u, h₁, h₂, h₃, h₄, h₅, h.trans hu⟩

theorem comp {p : A → X} {K L : Device Q A A} (hL : Computes σ p s L) (hK : Computes σ p t K) :
    Computes σ p (s + t) (K.comp L) := by
  obtain ⟨v, hv, sv, rfl, ev, lv, e, he⟩ := hL
  obtain ⟨u, hu, su, rfl, eu, lu, f, hf⟩ := hK
  refine ⟨.thenDo v u, ⟨hv, hu⟩, max_le sv su, rfl, ?_, ⟨p, lv, lu⟩, f.prodCongr e, fun i => ?_⟩
  · rw [Net.events, List.length_append, mul_add]
    exact Nat.add_le_add ev eu
  exact congrArg₂ (· * ·) (hf i.1) (he i.2)

theorem beside {p : side A B → X} (hp : p.Injective) {K : Device Q A A} {L : Device Q B B}
    (hu : Computes σ (fun i : A => p (.inl i)) t K)
    (hv : Computes σ (fun i : B => p (.inr i)) t L) :
    Computes σ p t (tensorDevice K L) := by
  obtain ⟨u, hu, su, rfl, eu, lu, e, he⟩ := hu
  obtain ⟨v, hv, sv, hk, ev, lv, f, hf⟩ := hv
  have hc : Fintype.card (side A B) = Fintype.card A + Fintype.card B := Fintype.card_sum
  refine ⟨.both u v, ⟨hu, hv, hk.symm⟩, (Nat.add_le_add su sv).trans_eq hc.symm, ?_, ?_,
    ⟨_, _, ?_, ?_, ?_, lu, lv⟩, e.prodCongr f, fun i => ?_⟩
  · rw [Net.ticks, hk, max_self]
  · rw [Net.events, List.length_append, hc, add_mul]
    exact Nat.add_le_add eu ev
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    cases hp hj
  · exact Set.range_comp_subset_range _ _
  · exact Set.range_comp_subset_range _ _
  exact congrArg₂ Network.beside (he i.1) (hf i.2)

theorem wires {p : B → X} (e : B ≃ A) {K : Device Q A A} (hu : Computes σ (p ∘ e.symm) t K) :
    Computes σ p t (K.reindex (move Q e) (move Q e)) := by
  obtain ⟨u, hu, su, rfl, eu, lu, f, hf⟩ := hu
  refine ⟨.wires u e e, hu, su.trans_eq (Fintype.card_congr e).symm, rfl,
    eu.trans_eq (by rw [Fintype.card_congr e]), ?_, f, fun i => congrArg (rename e e) (hf i)⟩
  rwa [e.symm.surjective.range_comp p] at lu

/-- One time step on blocks of wires. -/
theorem blocks {I : Type} [Finite I] : ∀ [Fintype I] [DecidableEq I] [Nonempty I]
    (A : I → Ports) (p : (Σ i, A i) → X) (_ : p.Injective) (K : ∀ i, Device Q (A i) (A i)),
    (∀ i, Computes σ (fun a => p ⟨i, a⟩) t (K i)) →
    Computes (A := Ports.of (Σ i, A i)) σ p t (joinedFamily K) := by
  induction I using Finite.induction_empty_option with
  | @of_equiv I J e ih =>
    intro _ _ _ A p hp K h
    let : Fintype I := Fintype.ofEquiv J e.symm
    let : DecidableEq I := e.injective.decidableEq
    let : Nonempty I := e.nonempty
    let f : Ports.of (Σ i, A i) ≃ Ports.of (Σ i, A (e i)) :=
      (Equiv.sigmaCongrLeft (β := fun i => A i) e).symm
    refine (wires (p := p) f (ih (fun i => A (e i)) _ (hp.comp f.symm.injective)
      (fun i => K (e i)) fun i => h (e i))).of_same
      ⟨(Equiv.piCongrLeft (fun i => (K i).Index) e).symm, fun g => ?_⟩
    ext y x
    exact Equiv.prod_comp e fun i => (K i).op (g i) (fun a => y ⟨i, a⟩) (fun a => x ⟨i, a⟩)
  | h_empty =>
    intro _ _ h
    exact h.elim fun i => i.elim
  | @h_option I _ ih =>
    intro hf _ _ A p hp K h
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
      refine (wires (p := p) e (h none)).of_same (L := joinedFamily K)
        ⟨(Equiv.piOptionEquivProd (β := fun i => (K i).Index)).trans
          (Equiv.prodUnique _ _), fun g => ?_⟩
      ext y x
      refine Eq.symm ((Fintype.prod_option _).trans ?_)
      rw [Fintype.prod_empty, mul_one]
      rfl
    let e : Ports.of (Σ i, A i) ≃ side (A none) (Ports.of (Σ i, A (some i))) :=
      { toFun := fun | ⟨none, a⟩ => .inl a | ⟨some i, a⟩ => .inr ⟨i, a⟩
        invFun := fun | .inl a => ⟨none, a⟩ | .inr ⟨i, a⟩ => ⟨some i, a⟩
        left_inv := by rintro ⟨_ | i, a⟩ <;> rfl
        right_inv := by rintro (a | ⟨i, a⟩) <;> rfl }
    have hq : (p ∘ e.symm).Injective := hp.comp e.symm.injective
    have hw := wires (p := p) e (beside hq (h none) (ih (fun i => A (some i)) _
      (fun a b hab => Sum.inr_injective (hq hab)) (fun i => K (some i))
      fun i => h (some i)))
    refine hw.of_same (L := joinedFamily K)
      ⟨Equiv.piOptionEquivProd (β := fun i => (K i).Index), fun g => ?_⟩
    ext y x
    exact (Fintype.prod_option fun i => (K i).op (g i) (fun a => y ⟨i, a⟩)
      (fun a => x ⟨i, a⟩)).symm

end Computes

namespace ComputesMatrix

theorem of_eq {p : A → X} {U V : Act Q A A} (hu : ComputesMatrix σ p t U) (h : V = U) :
    ComputesMatrix σ p t V := h ▸ hu

theorem mul {p : A → X} {U V : Act Q A A} (hv : ComputesMatrix σ p s V)
    (hu : ComputesMatrix σ p t U) : ComputesMatrix σ p (s + t) (U * V) :=
  (Computes.comp hv hu).of_same ⟨(Equiv.prodUnique Unit Unit).symm, fun _ => rfl⟩

theorem beside {p : side A B → X} (hp : p.Injective) {U : Act Q A A} {V : Act Q B B}
    (hu : ComputesMatrix σ (fun i : A => p (.inl i)) t U)
    (hv : ComputesMatrix σ (fun i : B => p (.inr i)) t V) :
    ComputesMatrix σ p t (Network.beside U V) :=
  (Computes.beside hp hu hv).of_same ⟨(Equiv.prodUnique Unit Unit).symm, fun _ => rfl⟩

theorem wires {p : B → X} (e : B ≃ A) {U : Act Q A A}
    (hu : ComputesMatrix σ (p ∘ e.symm) t U) : ComputesMatrix σ p t (rename e e U) :=
  (Computes.wires e hu).of_same ⟨Equiv.refl Unit, fun _ => rfl⟩

theorem blocks {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : I → Ports) (p : (Σ i, A i) → X) (hp : p.Injective) (U : ∀ i, Act Q (A i) (A i))
    (h : ∀ i, ComputesMatrix σ (fun a => p ⟨i, a⟩) t (U i)) :
    ComputesMatrix (A := Ports.of (Σ i, A i)) σ p t (joined U) :=
  (Computes.blocks A p hp _ h).of_same
    ⟨(Equiv.ofUnique Unit (∀ _ : I, Unit)), fun _ => rfl⟩

/-- All wires wait. -/
theorem idle [Nonempty A] {p : A → X} (hp : p.Injective)
    (h : ∀ i, ComputesMatrix σ (fun _ : one => p i) t (1 : Act Q one one)) :
    ComputesMatrix σ p t (1 : Act Q A A) := by
  let e : A ≃ Ports.of (Σ _ : A, one) := (Equiv.sigmaPUnit A).symm
  refine (wires e (blocks (fun _ : A => one) _ (hp.comp e.symm.injective)
    (fun _ => (1 : Act Q one one)) h)).of_eq ?_
  rw [joined, piKronecker_one]
  exact (Matrix.submatrix_one (fun (y : A → Q) (a : A) (_ : Unit) => y a) fun y z h =>
    funext fun a => congrFun (congrFun h a) ()).symm

/-- Waiting longer. -/
theorem pad [Nonempty A] {p : A → X} (hp : p.Injective)
    (h₁ : ∀ i, ComputesMatrix σ (fun _ : one => p i) 1 (1 : Act Q one one)) {U : Act Q A A}
    (hu : ComputesMatrix σ p t U) : ∀ m, ComputesMatrix σ p (t + m) U
  | 0 => hu
  | m + 1 => ((pad hp h₁ hu m).mul (idle (t := 1) hp h₁)).of_eq (Matrix.one_mul U).symm

end ComputesMatrix

/-- The matrices of a sequence of layers, the first on the right. -/
theorem SameOps.seq {V : Type} [Fintype V] [DecidableEq V] {Γ : Geometry V}
    (L : Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type))
    (Ls : List (Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type))) :
    SameOps ((Circuit.seq (L :: Ls)).krausFamily KrausGate.ev)
      (((Circuit.seq Ls).krausFamily KrausGate.ev).comp (L.krausFamily KrausGate.ev)) :=
  ⟨(Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _), fun _ => rfl⟩

/-- The output law of a circuit is the sum of the laws of its Kraus operators. -/
theorem SameOps.expected {u : Script G A A} {K : Device Q A A} (h : SameOps K u.ideal)
    (x : Wire A Q) : Entrance.expected u x id = fun y => ∑ i, ‖K.op i y x‖ ^ 2 := by
  obtain ⟨e, he⟩ := h
  let : Unique (Wire start Q) := inferInstanceAs (Unique (Empty → Q))
  have hx (i) (y : Wire A Q) (j : Wire start Q) :
      (u.ideal.op i * loadWord x) y j = u.ideal.op i y x := by
    rw [Matrix.mul_apply]
    simp [loadWord]
  funext y
  have hs : (Finset.univ.filter fun z : Wire A Q => id z = y) = {y} := by ext; simp
  rw [Entrance.expected, Entrance.density_formula, SupportedChannel.born, SupportedChannel.mass,
    hs, Finset.sum_singleton, KrausFamily.map_apply, Matrix.sum_apply, Complex.re_sum,
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc, Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_apply,
    Fintype.sum_unique, conjTranspose_apply, hx, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, he]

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

/-- The Kraus family on a block. -/
def family : ∀ j, Device Q (ports L j) (ports L j)
  | .inl b => L.gate b
  | .inr s => (L.onsite s).reindex (Equiv.funUnique Unit Q) (Equiv.funUnique Unit Q)

/-- The Kraus operators of a layer are the products of the operators on its blocks. -/
theorem sameOps : SameOps (L.krausFamily KrausGate.ev)
    ((joinedFamily (family L)).reindex (move Q (equiv L)) (move Q (equiv L))) := by
  refine ⟨(Equiv.sumPiEquivProdPi fun j => (family L j).Index).symm, fun i => ?_⟩
  ext y x
  exact Fintype.prod_sum_type _

omit [Fintype V] in
theorem family_unitary (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) :
    ∀ j, (family L j).IsUnitary
  | .inl b => hL.1 b
  | .inr s => (hL.2 s).reindex _ _

omit [Fintype V] in
theorem family_tp (hL : L.Forall KrausGate.ev KrausFamily.IsTP) : ∀ j, (family L j).IsTP
  | .inl b => hL.1 b
  | .inr s => (hL.2 s).reindex _ _

end LayerBlocks

/-- If every layer takes `s` time steps and waiting takes `t`, then `n` layers take `s * n + t`
time steps. -/
theorem Computes.layers {V : Type} [Fintype V] [DecidableEq V] {Γ : Geometry V} {p : V → X}
    (h₀ : ComputesMatrix (A := Ports.of V) σ p t 1) :
    ∀ (Ls : List (Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type)))
      (_ : ∀ L ∈ Ls, Computes (A := Ports.of V) σ p s (L.krausFamily KrausGate.ev)),
      Computes (A := Ports.of V) σ p (s * Ls.length + t)
        ((Circuit.seq Ls).krausFamily KrausGate.ev)
  | [], _ => by
    rw [List.length_nil, mul_zero, zero_add]
    exact h₀
  | L :: Ls, h => by
    have hh := (h L List.mem_cons_self).comp
      (layers h₀ Ls fun M hM => h M (List.mem_cons_of_mem _ hM))
    rw [show s + (s * Ls.length + t) = s * (L :: Ls).length + t by
      rw [List.length_cons]; ring] at hh
    exact hh.of_same ⟨(Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _), fun _ => rfl⟩

/-- The law of the measured output of a Kraus family on a basis state. -/
theorem law_eq_map {α : Type} [Fintype α] [DecidableEq α] (K : KrausFamily α α) (x : α) :
    (fun y => ∑ i, ‖K.op i y x‖ ^ 2) = fun y => (K.map (single x x 1) y y).re := by
  funext y
  rw [KrausFamily.map_matrixUnit_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The law of the measured output of a unitary circuit. -/
theorem law_unitaryCircuit {V : Type} [Fintype V] [DecidableEq V] {Γ : Geometry V}
    (c : UnitaryCircuit Γ fun _ => (Q : Type)) (y x : V → Q) :
    ∑ i, ‖(c.toCircuit.krausFamily KrausGate.ev).op i y x‖ ^ 2 = ‖c.op y x‖ ^ 2 := by
  refine (Fintype.sum_unique (ι := c.toCircuit.Index) _).trans (congrArg (· ^ 2) ?_)
  refine (congrArg norm (congrFun (congrFun (c.kraus_eq_smul_op _) y) x)).trans
    ((norm_mul _ _).trans ?_)
  rw [norm_star, c.norm_phase, one_mul]

end

end FTQCLean.AharonovBenOr.Network
