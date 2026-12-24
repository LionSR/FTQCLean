/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.SharedNoise
import QICLean.Circuit.Model.Unitary

/-!
# The threshold theorem for unitary circuits on qudits

Theorem 14 of Aharonov and Ben-Or, for the unitary circuits of `QICLean`: layers of arbitrary
unitary gates on disjoint cells of one or two qudits. Each layer becomes three time steps of
two-qudit gates and waits: one step for the cells of two qudits, and two steps for the gates on
one qudit, which are applied in pairs.
-/

open Matrix Finset QuantumCircuit ManyBody

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

open ComputationCode Target

variable {Q : Ports}

/-- The gate set of all unitary gates on two qudits. -/
def allPairs (q : Q) : SetUp Q := ⟨q, Ports.of Bool, Set.univ⟩

theorem allPairs_valid [Nontrivial Q] (q : Q) : (allPairs q).Valid where
  alphabet_size := inferInstance
  fan_in := inferInstanceAs (Nontrivial Bool)
  universal := by
    refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
    have h : Subgroup.closure ((allPairs q).letters ∪ GateDensity.ScalarSet _) = ⊤ :=
      top_unique ((Subgroup.closure_univ).symm.le.trans
        (Subgroup.closure_mono Set.subset_union_left))
    rw [h]
    exact dense_univ

variable {q : Q}

/-- A circuit of two-qudit gates and waits of exactly `t` time steps computes the matrix `U`. -/
def Computes (q : Q) {A : Ports} (t : ℕ) (U : Act Q A A) : Prop :=
  ∃ u : Script (source (allPairs q)) A A, u.Timed ∧ u.ticks = t ∧
    u.events.length ≤ Fintype.card A * t ∧ ∀ M, Branch u 0 M → M = U

namespace Computes

variable {A B : Ports} {s t : ℕ}

theorem of_eq {U V : Act Q A A} (hu : Computes q t U) (h : V = U) : Computes q t V := h ▸ hu

theorem mul {U V : Act Q A A} (hv : Computes q s V) (hu : Computes q t U) :
    Computes q (s + t) (U * V) := by
  obtain ⟨v, hv, rfl, ev, bv⟩ := hv
  obtain ⟨u, hu, rfl, eu, bu⟩ := hu
  refine ⟨.thenDo v u, ⟨hv, hu⟩, rfl, ?_, fun M hM => ?_⟩
  · rw [Net.events, List.length_append, mul_add]
    exact Nat.add_le_add ev eu
  rw [Branch] at hM
  obtain ⟨a, b, L, R, e, hL, hR, rfl⟩ := hM
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e
  rw [bv _ hL, bu _ hR]

theorem beside {U : Act Q A A} {V : Act Q B B} (hu : Computes q t U) (hv : Computes q t V) :
    Computes q t (Network.beside U V) := by
  obtain ⟨u, hu, rfl, eu, bu⟩ := hu
  obtain ⟨v, hv, e, ev, bv⟩ := hv
  refine ⟨.both u v, ⟨hu, hv, e.symm⟩, ?_, ?_, fun M hM => ?_⟩
  · rw [Net.ticks, e, max_self]
  · rw [Net.events, List.length_append,
      show Fintype.card (side A B) = Fintype.card A + Fintype.card B from Fintype.card_sum,
      add_mul]
    exact Nat.add_le_add eu ev
  rw [Branch] at hM
  obtain ⟨a, b, L, R, e, hL, hR, rfl⟩ := hM
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e
  rw [bu _ hL, bv _ hR]

theorem wires {U : Act Q A A} (hu : Computes q t U) (e : B ≃ A) :
    Computes q t (rename e e U) := by
  obtain ⟨u, hu, rfl, eu, bu⟩ := hu
  refine ⟨.wires u e e, hu, rfl, eu.trans_eq (by rw [Fintype.card_congr e]), fun M hM => ?_⟩
  rw [Branch] at hM
  obtain ⟨N, hN, rfl⟩ := hM
  rw [bu _ hN]

theorem gate (g : Matrix.unitaryGroup (Wire (Ports.of Bool) Q) ℂ) : Computes q 1 g.val := by
  let u : Script (source (allPairs q)) (Ports.of Bool) (Ports.of Bool) :=
    Net.gate (G := source (allPairs q)) () (some ⟨g, Set.mem_univ _⟩)
  refine ⟨u, trivial, rfl, ?_, fun M hM => ?_⟩
  · change 1 ≤ Fintype.card Bool * 1
    simp
  rcases hM with ⟨_, _, rfl⟩ | h
  · rfl
  cases h

theorem wait : Computes q 1 (1 : Act Q one one) := by
  let u : Script (source (allPairs q)) one one :=
    Net.gate (G := source (allPairs q)) () none
  refine ⟨u, trivial, rfl, ?_, fun M hM => ?_⟩
  · change 1 ≤ Fintype.card Unit * 1
    simp
  rcases hM with ⟨_, _, rfl⟩ | h
  · rfl
  cases h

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

/-- One time step on blocks of wires. -/
theorem blocks {I : Type} [Finite I] : ∀ [Fintype I] [DecidableEq I] [Nonempty I]
    (A : I → Ports) (U : ∀ i, Act Q (A i) (A i)), (∀ i, Computes q t (U i)) →
    Computes q (A := Ports.of (Σ i, A i)) t (joined U) := by
  induction I using Finite.induction_empty_option with
  | @of_equiv I J e ih =>
    intro _ _ _ A U h
    let : Fintype I := Fintype.ofEquiv J e.symm
    let : DecidableEq I := e.injective.decidableEq
    let : Nonempty I := e.nonempty
    have hh := (ih (fun i => A (e i)) (fun i => U (e i)) fun i => h (e i)).wires
      (B := Ports.of (Σ i, A i)) (Equiv.sigmaCongrLeft (β := fun i => A i) e).symm
    refine hh.of_eq ?_
    ext y x
    exact (Equiv.prod_comp e fun i => U i (fun a => y ⟨i, a⟩) (fun a => x ⟨i, a⟩)).symm
  | h_empty =>
    intro _ _ h
    exact h.elim fun i => i.elim
  | @h_option I _ ih =>
    intro hf _ _ A U h
    classical
    obtain rfl : hf = instFintypeOption := Subsingleton.elim _ _
    rcases isEmpty_or_nonempty I with hI | hI
    · let e : (Σ i, A i) ≃ A none :=
        { toFun := fun | ⟨none, a⟩ => a | ⟨some i, _⟩ => isEmptyElim i
          invFun := fun a => ⟨none, a⟩
          left_inv := by
            rintro ⟨_ | i, a⟩
            · rfl
            exact (IsEmpty.false i).elim
          right_inv := fun _ => rfl }
      refine ((h none).wires (B := Ports.of (Σ i, A i)) e).of_eq ?_
      ext y x
      refine (Fintype.prod_option _).trans ?_
      rw [Fintype.prod_empty, mul_one]
      rfl
    let e : (Σ i, A i) ≃ (A none ⊕ Σ i, A (some i)) :=
      { toFun := fun | ⟨none, a⟩ => .inl a | ⟨some i, a⟩ => .inr ⟨i, a⟩
        invFun := fun | .inl a => ⟨none, a⟩ | .inr ⟨i, a⟩ => ⟨some i, a⟩
        left_inv := by rintro ⟨_ | i, a⟩ <;> rfl
        right_inv := by rintro (a | ⟨i, a⟩) <;> rfl }
    refine (((h none).beside (ih (fun i => A (some i)) (fun i => U (some i))
      fun i => h (some i))).wires (B := Ports.of (Σ i, A i)) e).of_eq ?_
    ext y x
    exact Fintype.prod_option _

/-- One wire waits. -/
theorem wait_of_card (h : Fintype.card A = 1) : Computes q 1 (1 : Act Q A A) := by
  let e : A ≃ Unit := Fintype.equivOfCardEq (h.trans Fintype.card_unit.symm)
  refine ((wait (q := q)).wires (B := A) e).of_eq ?_
  exact (Matrix.submatrix_one_equiv _).symm

/-- A gate on two wires. -/
theorem gate_of_card (h : Fintype.card A = 2) (g : Matrix.unitaryGroup (Wire A Q) ℂ) :
    Computes q 1 g.val := by
  let e : A ≃ Bool := Fintype.equivOfCardEq (h.trans Fintype.card_bool.symm)
  let f : Wire (Ports.of Bool) Q ≃ Wire A Q := move Q e.symm
  refine ((gate (q := q) (GateDensity.relabel f g)).wires (B := A) e).of_eq ?_
  rw [GateDensity.relabel_apply]
  ext y x
  exact congrArg₂ g.val (f.apply_symm_apply y).symm (f.apply_symm_apply x).symm

/-- All wires wait. -/
theorem idle [Nonempty A] : Computes q 1 (1 : Act Q A A) := by
  let e : A ≃ Σ _ : A, Unit := (Equiv.sigmaPUnit A).symm
  refine ((blocks (fun _ : A => one) (fun _ => (1 : Act Q one one)) fun _ =>
    wait (q := q)).wires (B := A) e).of_eq ?_
  rw [joined, piKronecker_one]
  exact (Matrix.submatrix_one (fun (y : A → Q) (a : A) (_ : Unit) => y a) fun y z h =>
    funext fun a => congrFun (congrFun h a) ()).symm

abbrev tensor (u : A → Matrix.unitaryGroup Q ℂ) : Act Q A A := piKronecker fun a => (u a).val

theorem tensor_mul (u v : A → Matrix.unitaryGroup Q ℂ) : tensor u * tensor v = tensor (u * v) :=
  piKronecker_mul _ _

/-- Gates on two of three wires. -/
theorem two_of_three (u : A → Matrix.unitaryGroup Q ℂ) (e : A ≃ Bool ⊕ Unit)
    (hu : u (e.symm (.inr ())) = 1) : Computes q 1 (tensor u) := by
  have hg := gate (q := q) ⟨tensor (A := Ports.of Bool) fun i => u (e.symm (.inl i)),
    piKronecker_mem_unitaryGroup fun i => (u (e.symm (.inl i))).property⟩
  refine ((hg.beside wait).wires (B := A) e).of_eq ?_
  ext y x
  refine (Equiv.prod_comp e.symm fun a => (u a).val (y a) (x a)).symm.trans ?_
  rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
  refine congrArg₂ (· * ·) rfl ?_
  change (u (e.symm (.inr ()))).val _ _ = _
  rw [hu]
  exact (congrFun (congrFun (Matrix.submatrix_one_equiv (Equiv.funUnique Unit Q).symm) _) _).symm

/-- Any gates on single wires take two time steps, if there are at least two wires. -/
theorem singles : ∀ (n : ℕ) (A : Ports), Fintype.card A = n → 2 ≤ n →
    ∀ u : A → Matrix.unitaryGroup Q ℂ, Computes q 2 (tensor u)
  | 0, _, _, h, _ => absurd h (by norm_num)
  | 1, _, _, h, _ => absurd h (by norm_num)
  | 2, A, hA, _, u => by
    have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    have h := (gate_of_card (q := q) hA ⟨tensor u,
      piKronecker_mem_unitaryGroup fun i => (u i).property⟩).mul idle
    rwa [one_mul] at h
  | 3, A, hA, _, u => by
    let e : A ≃ Bool ⊕ Unit := Fintype.equivOfCardEq (hA.trans (by simp))
    let c := e.symm (.inr ())
    have h₁ := two_of_three (q := q) (Function.update u c 1) e (Function.update_self ..)
    have h₂ := two_of_three (q := q) (Pi.mulSingle c (u c))
      (e.trans (Equiv.swap (.inl true) (.inr ()))) (by
        rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right]
        exact Pi.mulSingle_eq_of_ne (e.symm.injective.ne (by simp)) _)
    have h := h₁.mul h₂
    rw [tensor_mul] at h
    convert h using 2
    funext a
    by_cases ha : a = c
    · subst ha; simp
    · simp [ha]
  | n + 4, A, hA, _, u => by
    let e : A ≃ Bool ⊕ Fin (n + 2) := Fintype.equivOfCardEq (hA.trans (by simp; omega))
    have h₁ := singles 2 (Ports.of Bool) rfl le_rfl fun i => u (e.symm (.inl i))
    have h₂ := singles (n + 2) (Ports.of (Fin (n + 2))) (Fintype.card_fin _) (by omega)
      fun i => u (e.symm (.inr i))
    refine ((h₁.beside h₂).wires (B := A) e).of_eq ?_
    ext y x
    refine (Equiv.prod_comp e.symm fun a => (u a).val (y a) (x a)).symm.trans ?_
    rw [Fintype.prod_sum_type]
    rfl

/-- Unitaries on disjoint blocks of one or two wires take three time steps. -/
theorem layer {I : Type} [Fintype I] [DecidableEq I] (A : I → Ports)
    (hA : ∀ i, Fintype.card (A i) = 1 ∨ Fintype.card (A i) = 2)
    (h : 2 ≤ Fintype.card (Σ i, A i)) (U : ∀ i, Matrix.unitaryGroup (Wire (A i) Q) ℂ) :
    Computes q (A := Ports.of (Σ i, A i)) 3 (joined fun i => (U i).val) := by
  have : Nonempty I := (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (Σ i, A i))).map
    Sigma.fst
  have hs : ∀ i, ∃ (M : Act Q (A i) (A i)) (w : Matrix.unitaryGroup Q ℂ),
      Computes q 1 M ∧ (U i).val = tensor (fun _ : A i => w) * M := by
    intro i
    rcases hA i with h | h
    · obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp h
      let : Unique (A i) := ⟨⟨x⟩, hx⟩
      refine ⟨1, GateDensity.relabel (Equiv.funUnique (A i) Q).symm (U i), wait_of_card h, ?_⟩
      ext y z
      rw [mul_one, tensor, piKronecker_apply, Fintype.prod_unique, GateDensity.relabel_apply]
      exact congrArg₂ _ ((Equiv.funUnique (A i) Q).symm_apply_apply y).symm
        ((Equiv.funUnique (A i) Q).symm_apply_apply z).symm
    exact ⟨_, 1, gate_of_card h (U i), (by
      rw [show tensor (fun _ : A i => (1 : Matrix.unitaryGroup Q ℂ)) = 1 from piKronecker_one,
        one_mul])⟩
  choose M w hM hw using hs
  have hN := singles (q := q) _ (Ports.of (Σ i, A i)) rfl h fun p => w p.1
  have hh := (blocks A M hM).mul hN
  refine hh.of_eq ?_
  rw [show (fun i => (U i).val) = fun i => tensor (fun _ : A i => w i) * M i from funext hw,
    ← joined_mul]
  refine congrArg (· * joined M) ?_
  ext y x
  exact (Fintype.prod_sigma fun p : Σ i, A i => (w p.1).val (y p) (x p)).symm

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : Geometry V}

/-- A layer of unitary gates on cells of one or two qudits takes three time steps. -/
theorem of_layer (hV : 2 ≤ Fintype.card V) (hΓ : ∀ b, (Γ.cell b).card = 1 ∨ (Γ.cell b).card = 2)
    (L : Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type))
    (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) (i : L.Index) :
    Computes q (A := Ports.of V) 3 (L.kraus KrausGate.ev i) := by
  let A : L.cells ⊕ L.Free → Ports := Sum.elim (fun b => Ports.of (Γ.cell b)) fun _ => one
  let f : (Σ i, A i) → V := fun | ⟨.inl _, v⟩ => v.val | ⟨.inr s, _⟩ => s.val
  have hf : Function.Bijective f := by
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
  let e := (Equiv.ofBijective f hf).symm
  let U : ∀ j, Matrix.unitaryGroup (Wire (A j) Q) ℂ
    | .inl b => ⟨(L.gate b).op (i.1 b), mem_unitaryGroup_iff'.mpr ((hL.1 b).2 (i.1 b)).1⟩
    | .inr s => GateDensity.relabel (Equiv.funUnique Unit Q)
        ⟨(L.onsite s).op (i.2 s), mem_unitaryGroup_iff'.mpr ((hL.2 s).2 (i.2 s)).1⟩
  have h := layer (q := q) A (by
    rintro (b | s)
    · exact (hΓ b).imp (Fintype.card_coe _).trans (Fintype.card_coe _).trans
    exact .inl rfl) (hV.trans_eq (Fintype.card_congr e)) U
  refine (h.wires (B := Ports.of V) e).of_eq ?_
  ext y x
  refine ((Fintype.prod_sum_type _).trans ?_).symm
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun s _ => ?_)
  change (GateDensity.relabel (Equiv.funUnique Unit Q) _).val _ _ = _
  rw [GateDensity.relabel_apply]
  rfl

/-- A circuit of `L` layers of unitary gates takes `3 * L + 1` time steps. -/
theorem of_layers (hV : 2 ≤ Fintype.card V)
    (hΓ : ∀ b, (Γ.cell b).card = 1 ∨ (Γ.cell b).card = 2) :
    ∀ (Ls : List (Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type)))
      (_ : ∀ L ∈ Ls, L.Forall KrausGate.ev KrausFamily.IsUnitary) (p : (Circuit.seq Ls).Index),
      Computes q (A := Ports.of V) (3 * Ls.length + 1) ((Circuit.seq Ls).kraus KrausGate.ev p)
  | [], _, _ => by
    have : Nonempty (Ports.of V) := Fintype.card_pos_iff.mp (by
      change 0 < Fintype.card V
      omega)
    exact idle
  | L :: Ls, h, ⟨i, p⟩ => by
    have h₁ := of_layer (q := q) hV hΓ L (h L List.mem_cons_self) i
    have h₂ := of_layers hV hΓ Ls (fun M hM => h M (List.mem_cons_of_mem _ hM)) p
    have hh := h₁.mul h₂
    rwa [show 3 + (3 * Ls.length + 1) = 3 * (L :: Ls).length + 1 by
      rw [List.length_cons]; ring] at hh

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

/-- Theorem 14 of Aharonov and Ben-Or for the unitary circuits of `QICLean` on `n ≥ 2` qudits,
with arbitrary unitary gates on cells of one or two qudits. Every universal gate set `Y` has a
threshold `μ > 0` such that a circuit `c` of `L` layers has, for every `ε > 0`, a fault-tolerant
circuit over `Y` with polylogarithmic overhead over `n` qudits, `3 * L + 1` time steps and
`n * (3 * L + 1)` locations. On every input word `x`, under every adversarial local stochastic
noise with rates at most `μ`, its output law is within `ε` in statistical distance of the
distribution `y ↦ ‖⟨y| c |x⟩‖ ^ 2` of the measured output of `c`. -/
theorem theorem14_unitaryCircuit {Y : SetUp Q} (hw : Y.Valid) :
    ∃ (μ : ℝ) (R : VotingRule Q Q) (C : Launch.Cost), 0 < μ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (Γ : Geometry V), 2 ≤ Fintype.card V →
      (∀ b, (Γ.cell b).card = 1 ∨ (Γ.cell b).card = 2) →
      ∀ (c : UnitaryCircuit Γ fun _ => (Q : Type)) (ε : ℝ), 0 < ε →
        let n := Fintype.card V
        let t := 3 * c.layers.length + 1
        ∃ z : Seam.Panel (alphabet Y) (Ports.of V) (Ports.of V),
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost (n * t) ε ∧
          (z.rows.net.ticks : ℝ) ≤ t * C.program.time.cost (n * t) ε ∧
          (z.rows.net.events.length : ℝ) ≤ (n * t : ℕ) * C.program.size.cost (n * t) ε ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost (n * t) ε ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost (n * t) ε ∧
          (∃ r, R.Reads r z.read) ∧
          ∀ (x : V → Q) (I : Type) [Fintype I]
            (ν : AdvNoise (z.rows.noisyCircuit (x ∘ z.source) z.read) I),
            (∀ l, ν.rate l ≤ μ) → statDist ν.out (fun y => ‖c.op y x‖ ^ 2) ≤ ε := by
  obtain ⟨μ, R, hμ, h⟩ := theorem14_advNoise hw
  have := hw.alphabet_size
  obtain ⟨C, hC⟩ := h (allPairs Y.blank) (allPairs_valid _)
  refine ⟨μ, R, C, hμ, fun V _ _ Γ hV hΓ c ε hε => ?_⟩
  intro n t
  let p : c.toCircuit.Index := default
  obtain ⟨u, ht, hk, hv, hb⟩ :=
    Computes.of_layers (q := Y.blank) hV hΓ c.layers c.isUnitary p
  obtain ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hz⟩ := hC Unit _ _ u ht ε hε
  have hm (P : Entrance.Polylog) : P.cost u.events.length ε ≤ P.cost (n * t) ε :=
    P.cost_mono u.events_pos hv hε
  refine ⟨z, h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg _)),
    ?_, ?_, h₆.trans (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg _)),
    h₇.trans (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg _)), h₈, fun x I _ ν hν => ?_⟩
  · rw [hk] at h₄
    exact h₄.trans (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg _))
  · have hn : (u.events.length : ℝ) ≤ (n * t : ℕ) := by exact_mod_cast hv
    exact h₅.trans (mul_le_mul hn (hm _) (Entrance.Polylog.cost_nonneg _ u.events_pos hε)
      (Nat.cast_nonneg _))
  have hc := c.kraus_eq_smul_op p
  have hU : (c.toCircuit.kraus KrausGate.ev p)ᴴ * c.toCircuit.kraus KrausGate.ev p = 1 := by
    rw [hc, conjTranspose_smul, smul_mul_smul_comm, c.conjTranspose_op_mul_op, star_star,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, c.norm_phase]
    simp
  have he := Computes.expected hU hb x
  refine (congrArg (statDist ν.out) (funext fun y => ?_)).trans_le (hz x (V → Q) id I ν hν)
  have hy : ‖c.toCircuit.kraus KrausGate.ev p y x‖ = ‖c.op y x‖ := by
    refine (congrArg norm (congrFun (congrFun hc y) x)).trans ((norm_mul _ _).trans ?_)
    rw [norm_star, c.norm_phase, one_mul]
  exact (congrArg (· ^ 2) hy.symm).trans (congrFun he y).symm

end

end FTQCLean.AharonovBenOr.Network
