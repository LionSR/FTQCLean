/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.SharedNoise
import FTQCLean.FT.AharonovBenOr.Lattice.Layers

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

variable {Q A : Ports}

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

namespace PairGates

/-- Two-qudit gates and waits at any sites. -/
abbrev anywhere (q : Q) (X : Type) : Shape (source (allPairs q)) X := fun _ _ _ => True

variable {X : Type} {p : A → X} (hp : p.Injective)

include hp

theorem gate_of_card (h : Fintype.card A = 2) (g : Matrix.unitaryGroup (Wire A Q) ℂ) :
    ComputesMatrix (anywhere q X) p 1 g.val := by
  let e : A ≃ Ports.of Bool := Fintype.equivOfCardEq (h.trans Fintype.card_bool.symm)
  let f : Wire (Ports.of Bool) Q ≃ Wire A Q := move Q e.symm
  let u : Script (source (allPairs q)) (Ports.of Bool) (Ports.of Bool) :=
    Net.gate (G := source (allPairs q)) () (some ⟨GateDensity.relabel f g, Set.mem_univ _⟩)
  have hq := hp.comp e.symm.injective
  have hu : ComputesMatrix (anywhere q X) (p ∘ e.symm) 1 (GateDensity.relabel f g).val := by
    refine ⟨u, trivial, (max_self _).le, rfl, ?_,
      ⟨trivial, hq, hq, Set.mem_range_self, Set.mem_range_self⟩,
      Equiv.refl _, fun _ => rfl⟩
    change 1 ≤ Fintype.card Bool * 1
    simp
  refine (hu.wires e).of_eq ?_
  rw [GateDensity.relabel_apply]
  ext y x
  exact congrArg₂ g.val (f.apply_symm_apply y).symm (f.apply_symm_apply x).symm

theorem wait_of_card (h : Fintype.card A = 1) :
    ComputesMatrix (anywhere q X) p 1 (1 : Act Q A A) := by
  let e : A ≃ one := Fintype.equivOfCardEq (h.trans Fintype.card_unit.symm)
  let u : Script (source (allPairs q)) one one := Net.gate (G := source (allPairs q)) () none
  have hq := hp.comp e.symm.injective
  have hu : ComputesMatrix (anywhere q X) (p ∘ e.symm) 1 (1 : Act Q one one) := by
    refine ⟨u, trivial, (max_self _).le, rfl, ?_,
      ⟨trivial, hq, hq, Set.mem_range_self, Set.mem_range_self⟩,
      Equiv.refl _, fun _ => rfl⟩
    change 1 ≤ Fintype.card Unit * 1
    simp
  exact (hu.wires e).of_eq (Matrix.submatrix_one_equiv _).symm

theorem idle [Nonempty A] : ComputesMatrix (anywhere q X) p 1 (1 : Act Q A A) :=
  ComputesMatrix.idle hp fun _ => wait_of_card (A := one) (fun _ _ _ => rfl) rfl

omit hp in
/-- Gates on the single wires. -/
abbrev tensor (u : A → Matrix.unitaryGroup Q ℂ) : Act Q A A := piKronecker fun a => (u a).val

omit hp in
theorem tensor_mul (u v : A → Matrix.unitaryGroup Q ℂ) : tensor u * tensor v = tensor (u * v) :=
  piKronecker_mul _ _

theorem two_of_three (u : A → Matrix.unitaryGroup Q ℂ) (e : A ≃ side (Ports.of Bool) one)
    (hu : u (e.symm (.inr ())) = 1) : ComputesMatrix (anywhere q X) p 1 (tensor u) := by
  have hq := hp.comp e.symm.injective
  have hg := gate_of_card (q := q) (A := Ports.of Bool) (hq.comp Sum.inl_injective) rfl
    ⟨tensor fun i => u (e.symm (.inl i)),
      piKronecker_mem_unitaryGroup fun i => (u (e.symm (.inl i))).property⟩
  refine (ComputesMatrix.wires e (ComputesMatrix.beside hq hg
    (wait_of_card (A := one) (hq.comp Sum.inr_injective) rfl))).of_eq ?_
  ext y x
  refine (Equiv.prod_comp e.symm fun a => (u a).val (y a) (x a)).symm.trans ?_
  refine (Fintype.prod_sum_type _).trans ?_
  refine congrArg₂ (· * ·) rfl ((Fintype.prod_unique (ι := Unit) _).trans ?_)
  change (u (e.symm (.inr ()))).val _ _ = _
  rw [hu]
  exact (congrFun (congrFun (Matrix.submatrix_one_equiv (Equiv.funUnique Unit Q).symm) _) _).symm

omit hp in
/-- Any gates on single wires take two time steps, if there are at least two wires. -/
theorem singles : ∀ (n : ℕ) (A : Ports) (p : A → X) (_ : p.Injective), Fintype.card A = n →
    2 ≤ n → ∀ u : A → Matrix.unitaryGroup Q ℂ, ComputesMatrix (anywhere q X) p 2 (tensor u)
  | 0, _, _, _, _, h, _ => absurd h (by norm_num)
  | 1, _, _, _, _, h, _ => absurd h (by norm_num)
  | 2, A, p, hp, hA, _, u => by
    have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    have h := (gate_of_card (q := q) hp hA ⟨tensor u,
      piKronecker_mem_unitaryGroup fun i => (u i).property⟩).mul (idle hp)
    rwa [one_mul] at h
  | 3, A, p, hp, hA, _, u => by
    let e : A ≃ side (Ports.of Bool) one := Fintype.equivOfCardEq (hA.trans rfl)
    let c := e.symm (.inr ())
    have hs : (Equiv.swap (α := Bool ⊕ Unit) (.inl true) (.inr ())).symm (.inr ()) =
        .inl true := by decide
    have h₁ := two_of_three (q := q) hp (Function.update u c 1) e (Function.update_self ..)
    have h₂ := two_of_three (q := q) hp (Pi.mulSingle c (u c))
      (e.trans (Equiv.swap (α := Bool ⊕ Unit) (.inl true) (.inr ())))
      ((congrArg (fun a : Bool ⊕ Unit =>
          (Pi.mulSingle c (u c) : A → Matrix.unitaryGroup Q ℂ) (e.symm a)) hs).trans
        (Pi.mulSingle_eq_of_ne (e.symm.injective.ne Sum.inl_ne_inr) _))
    have h := h₁.mul h₂
    rw [tensor_mul] at h
    convert h using 2
    funext a
    by_cases ha : a = c
    · subst ha; simp
    · simp [ha]
  | n + 4, A, p, hp, hA, _, u => by
    let e : A ≃ side (Ports.of Bool) (Ports.of (Fin (n + 2))) := Fintype.equivOfCardEq
      (hA.trans (by
        change n + 4 = Fintype.card (Bool ⊕ Fin (n + 2))
        simp
        omega))
    have hq := hp.comp e.symm.injective
    have h₁ := singles 2 (Ports.of Bool) _ (hq.comp Sum.inl_injective) rfl le_rfl
      fun i => u (e.symm (.inl i))
    have h₂ := singles (n + 2) (Ports.of (Fin (n + 2))) _ (hq.comp Sum.inr_injective)
      (Fintype.card_fin _) (by omega) fun i => u (e.symm (.inr i))
    refine (ComputesMatrix.wires e (ComputesMatrix.beside hq h₁ h₂)).of_eq ?_
    ext y x
    refine (Equiv.prod_comp e.symm fun a => (u a).val (y a) (x a)).symm.trans ?_
    exact Fintype.prod_sum_type _

omit hp in
/-- One time step of gates on blocks of one or two wires, with the gates on single wires left over
and applied first. -/
theorem blocks_step {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A : I → Ports)
    (hA : ∀ i, Fintype.card (A i) = 1 ∨ Fintype.card (A i) = 2) {p : (Σ i, A i) → X}
    (hp : p.Injective) (U : ∀ i, Matrix.unitaryGroup (Wire (A i) Q) ℂ) :
    ∃ (P : Act Q (Ports.of (Σ i, A i)) (Ports.of (Σ i, A i)))
      (w : (Σ i, A i) → Matrix.unitaryGroup Q ℂ),
      ComputesMatrix (anywhere q X) p 1 P ∧ joined (fun i => (U i).val) = P * tensor w ∧
      ((∀ i, Fintype.card (A i) = 1) → P = 1) := by
  have hs : ∀ i, ∃ (M : Act Q (A i) (A i)) (w : Matrix.unitaryGroup Q ℂ),
      ComputesMatrix (anywhere q X) (fun a => p ⟨i, a⟩) 1 M ∧
        (U i).val = M * tensor (fun _ : A i => w) ∧ (Fintype.card (A i) = 1 → M = 1) := by
    intro i
    have hq : (fun a => p ⟨i, a⟩).Injective := hp.comp sigma_mk_injective
    rcases hA i with h | h
    · obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp h
      let : Unique (A i) := ⟨⟨x⟩, hx⟩
      refine ⟨1, GateDensity.relabel (Equiv.funUnique (A i) Q).symm (U i),
        wait_of_card hq h, ?_, fun _ => rfl⟩
      ext y z
      rw [one_mul, tensor, piKronecker_apply, Fintype.prod_unique, GateDensity.relabel_apply]
      exact congrArg₂ _ ((Equiv.funUnique (A i) Q).symm_apply_apply y).symm
        ((Equiv.funUnique (A i) Q).symm_apply_apply z).symm
    refine ⟨_, 1, gate_of_card hq h (U i), ?_, fun h' => absurd (h.symm.trans h') (by decide)⟩
    rw [show tensor (fun _ : A i => (1 : Matrix.unitaryGroup Q ℂ)) = 1 from piKronecker_one,
      mul_one]
  choose M w hM hw h1 using hs
  refine ⟨joined M, fun a => w a.1, ComputesMatrix.blocks A p hp M hM, ?_, fun h => ?_⟩
  · rw [show (fun i => (U i).val) = fun i => M i * tensor (fun _ : A i => w i) from funext hw,
      ← joined_mul]
    refine congrArg (joined M * ·) ?_
    ext y x
    exact (Fintype.prod_sigma fun a : Σ i, A i => (w a.1).val (y a) (x a)).symm
  rw [show M = fun _ => 1 from funext fun i => h1 i (h i)]
  exact joined_one

omit hp in
/-- Unitaries on disjoint blocks of one or two wires take three time steps. -/
theorem blocks {I : Type} [Fintype I] [DecidableEq I] (A : I → Ports)
    (hA : ∀ i, Fintype.card (A i) = 1 ∨ Fintype.card (A i) = 2)
    (h : 2 ≤ Fintype.card (Σ i, A i)) {p : (Σ i, A i) → X} (hp : p.Injective)
    (U : ∀ i, Matrix.unitaryGroup (Wire (A i) Q) ℂ) :
    ComputesMatrix (A := Ports.of (Σ i, A i)) (anywhere q X) p 3 (joined fun i => (U i).val) := by
  have : Nonempty I := (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (Σ i, A i))).map
    Sigma.fst
  obtain ⟨P, w, hP, hw, -⟩ := blocks_step (q := q) A hA hp U
  rw [hw]
  exact (singles _ (Ports.of (Σ i, A i)) p hp rfl h w).mul hP

omit hp in
/-- A circuit of `L` layers of unitary gates on cells of one or two qudits takes `3 * L + 1` time
steps. -/
theorem of_layers {V : Type} [Fintype V] [DecidableEq V] {Γ : Geometry V}
    (hV : 2 ≤ Fintype.card V) (hΓ : ∀ b, (Γ.cell b).card = 1 ∨ (Γ.cell b).card = 2)
    (Ls : List (Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type)))
    (hL : ∀ L ∈ Ls, L.Forall KrausGate.ev KrausFamily.IsUnitary) :
    Computes (A := Ports.of V) (anywhere q V) id (3 * Ls.length + 1)
      ((Circuit.seq Ls).krausFamily KrausGate.ev) := by
  have : Nonempty (Ports.of V) := Fintype.card_pos_iff.mp (two_pos.trans_le hV)
  refine Computes.layers (idle Function.injective_id) Ls fun L h => ?_
  choose U hU using fun j => SameOps.of_isUnitary (LayerBlocks.family_unitary L (hL L h) j)
  refine (Computes.wires (LayerBlocks.equiv L) (((blocks (LayerBlocks.ports L) ?_
    (hV.trans_eq (Fintype.card_congr (LayerBlocks.equiv L)))
    (LayerBlocks.equiv L).symm.injective U).of_same (L := joinedFamily fun j =>
      KrausFamily.single (U j).val) ⟨Equiv.ofUnique (∀ _, Unit) Unit, fun _ => rfl⟩).of_same
        (.joined hU))).of_same (LayerBlocks.sameOps L)
  rintro (b | s)
  · exact (hΓ b).imp (Fintype.card_coe _).trans (Fintype.card_coe _).trans
  exact .inl rfl

end PairGates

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
  obtain ⟨u, ht, -, hk, hv, -, hb⟩ :=
    PairGates.of_layers (q := Y.blank) hV hΓ c.layers c.isUnitary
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
  exact (congrArg (statDist ν.out) ((hb.expected x).trans (funext fun y =>
    law_unitaryCircuit c y x))).symm.trans_le
    (hz x (V → Q) id I ν hν)

end

end FTQCLean.AharonovBenOr.Network
