/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.UnitaryCircuits
import QICLean.Circuit.Compile.Universality

/-!
# The threshold theorem for unitary circuits with gates on bounded cells

Theorem 14 of Aharonov and Ben-Or for the unitary circuits of `QICLean` whose gates act on cells of
at most `w` qudits. Every gate is written exactly as a product of unitaries on one or two of its
qudits (`QuantumCircuit.isGateProduct_sitesAndPairs`), at most `6 |Q| ^ (4 w)` of them. Gates on
single qudits are collected and applied together, two time steps at a time; so a layer takes
`3 K + 4` time steps, `K = 6 |Q| ^ (4 w)`.
-/

open Matrix Finset QuantumCircuit ManyBody

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

open ComputationCode Target

variable {Q A : Ports} {q : Q}

namespace PairGates

variable {X : Type}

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

/-- Renaming the wires of gates on single wires. -/
theorem rename_tensor {B : Ports} (e : B ≃ A) (w : A → Matrix.unitaryGroup Q ℂ) :
    rename e e (tensor w) = tensor fun b => w (e b) := by
  ext y x
  simp only [rename, Matrix.submatrix_apply, tensor, piKronecker_apply, move, Equiv.coe_fn_mk]
  exact (Finset.prod_congr rfl fun a _ => by rw [Equiv.apply_symm_apply]).trans
    (Equiv.prod_comp e.symm fun b => (w (e b)).val (y b) (x b))

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : Geometry V}

/-- A layer of unitary gates on cells of one or two qudits is one time step of two-qudit gates
after gates on single qudits. A layer without gates of positive cost has only the latter. -/
theorem layer_step [Nonempty V] (hΓ : ∀ b, (Γ.cell b).card = 1 ∨ (Γ.cell b).card = 2)
    (hc : ∀ b, 0 < Γ.cost b) {p : V → X} (hp : p.Injective)
    (L : Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type))
    (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) :
    ∃ (P : Act Q (Ports.of V) (Ports.of V)) (s : V → Matrix.unitaryGroup Q ℂ),
      ComputesMatrix (A := Ports.of V) (anywhere q X) p 1 P ∧
      SameOps (L.krausFamily KrausGate.ev) (KrausFamily.single (P * tensor s)) ∧
      (L.depth = 0 → P = 1) := by
  have : Nonempty (Ports.of V) := ‹Nonempty V›
  have : Nonempty (L.cells ⊕ L.Free) :=
    ((LayerBlocks.equiv L).nonempty_congr.mp this).map Sigma.fst
  let e := LayerBlocks.equiv L
  choose U hU using fun j => SameOps.of_isUnitary (LayerBlocks.family_unitary L hL j)
  have hA : ∀ j, Fintype.card (LayerBlocks.ports L j) = 1 ∨
      Fintype.card (LayerBlocks.ports L j) = 2 := by
    rintro (b | s)
    · exact (hΓ b).imp (Fintype.card_coe _).trans (Fintype.card_coe _).trans
    exact .inl rfl
  obtain ⟨P, w, hP, hw, h1⟩ := blocks_step (q := q) (LayerBlocks.ports L) hA
    (hp.comp e.symm.injective) U
  refine ⟨rename e e P, fun v => w (e v), hP.wires e, ?_, fun h => ?_⟩
  · refine ((LayerBlocks.sameOps L).trans ((SameOps.joined hU).reindex _ _)).trans ?_
    refine ⟨Equiv.ofUnique (∀ _ : L.cells ⊕ L.Free, Unit) Unit, fun f => ?_⟩
    change rename e e P * tensor (fun v => w (e v)) = rename e e (joined fun j => (U j).val)
    rw [hw]
    exact (congrArg (rename e e P * ·) (rename_tensor e w).symm).trans
      (rename_mul e e e P (tensor w))
  have hcells : L.cells = ∅ := by
    unfold Layer.depth at h
    split_ifs at h with h'
    refine Finset.eq_empty_of_forall_notMem fun b hb => h' ⟨b, ?_⟩
    exact Finset.mem_filter.mpr ⟨hb, hc b⟩
  rw [h1 fun j => ?_]
  · exact Matrix.submatrix_one_equiv _
  rcases j with b | s
  · exact absurd b.property (Finset.eq_empty_iff_forall_notMem.mp hcells b.val)
  rfl

/-- A sequence of layers of unitary gates on cells of one or two qudits, followed by gates `v` on
single qudits, takes three time steps for every layer with a gate of positive cost, and two more. -/
theorem seq_step (hV : 2 ≤ Fintype.card V) (hΓ : ∀ b, (Γ.cell b).card = 1 ∨ (Γ.cell b).card = 2)
    (hc : ∀ b, 0 < Γ.cost b) {p : V → X} (hp : p.Injective) :
    ∀ (Ls : List (Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type))),
      (∀ L ∈ Ls, L.Forall KrausGate.ev KrausFamily.IsUnitary) →
      ∀ v : V → Matrix.unitaryGroup Q ℂ, ∃ M : Act Q (Ports.of V) (Ports.of V),
        SameOps ((Circuit.seq Ls).krausFamily KrausGate.ev) (KrausFamily.single M) ∧
        ComputesMatrix (A := Ports.of V) (anywhere q X) p (3 * (Ls.map Layer.depth).sum + 2)
          (M * tensor v)
  | [], _, v => ⟨1, SameOps.refl _, by
      rw [one_mul]
      exact singles _ (Ports.of V) p hp rfl hV v⟩
  | L :: Ls, hL, v => by
    have : Nonempty V := Fintype.card_pos_iff.mp (two_pos.trans_le hV)
    obtain ⟨P, s, hP, hS, h0⟩ := layer_step (q := q) hΓ hc hp L (hL L List.mem_cons_self)
    have hr := seq_step hV hΓ hc hp Ls fun M hM => hL M (List.mem_cons_of_mem _ hM)
    have hseq (M : Act Q (Ports.of V) (Ports.of V))
        (hM : SameOps ((Circuit.seq Ls).krausFamily KrausGate.ev) (KrausFamily.single M)) :
        SameOps ((Circuit.seq (L :: Ls)).krausFamily KrausGate.ev)
          (KrausFamily.single (M * (P * tensor s))) :=
      ((SameOps.seq L Ls).trans (hM.comp hS)).trans (SameOps.comp_single _ _)
    rw [List.map_cons, List.sum_cons]
    by_cases hd : L.depth = 0
    · obtain ⟨M, hM, hC⟩ := hr (s * v)
      refine ⟨M * (P * tensor s), hseq M hM, ?_⟩
      rw [hd, zero_add]
      refine hC.of_eq ?_
      rw [h0 hd, one_mul, mul_assoc]
      exact congrArg (M * ·) (tensor_mul (A := Ports.of V) s v)
    obtain ⟨M, hM, hC⟩ := hr fun _ => 1
    have h1 : tensor (fun _ : Ports.of V => (1 : Matrix.unitaryGroup Q ℂ)) = 1 := piKronecker_one
    replace hC := hC.of_eq (V := M) ((mul_one M).symm.trans (congrArg (M * ·) h1.symm))
    have hl : L.depth = 1 := by
      unfold Layer.depth at hd ⊢
      split_ifs at hd ⊢ <;> first | rfl | exact absurd rfl hd
    have h3 := (singles _ (Ports.of V) p hp rfl hV (s * v)).mul hP
    refine ⟨M * (P * tensor s), hseq M hM, ?_⟩
    rw [hl, show 3 * (1 + (Ls.map Layer.depth).sum) + 2 = 2 + 1 + (3 * (Ls.map Layer.depth).sum + 2)
      by ring]
    refine (h3.mul hC).of_eq ?_
    rw [mul_assoc, mul_assoc]
    exact congrArg (fun T => M * (P * T)) (tensor_mul (A := Ports.of V) s v)

/-- A unitary on at least two wires is, up to a phase, a product of gates on one or two of them, in
`3 K + 2` time steps for every `K` at least the gate count of `QICLean`. -/
theorem cell_unitary {A : Ports} (hA : 2 ≤ Fintype.card A) {p : A → X} (hp : p.Injective)
    (U : Matrix.unitaryGroup (Wire A Q) ℂ) {K : ℕ}
    (hK : unitaryGateCount A (fun _ => (Q : Type)) ≤ K) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ComputesMatrix (anywhere q X) p (3 * K + 2) (θ • U.val) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (two_pos.trans_le hA)
  obtain ⟨c, hc, hop⟩ :=
    isGateProduct_sitesAndPairs (S := A) (X := fun _ => (Q : Type)) 1 1 U.property
  have hΓ : ∀ b, ((Geometry.sitesAndPairs A 1 1).cell b).card = 1 ∨
      ((Geometry.sitesAndPairs A 1 1).cell b).card = 2 := by
    rintro (a | ⟨⟨a, b⟩, hab⟩)
    · exact .inl (Finset.card_singleton a)
    · exact .inr ((congrArg Finset.card (Finset.insert_eq a {b}).symm).trans
        (Finset.card_pair hab))
  have hc' : ∀ b, 0 < (Geometry.sitesAndPairs A 1 1).cost b := by
    rintro (_ | _) <;> exact one_pos
  obtain ⟨M, ⟨e, he⟩, hC⟩ := seq_step (q := q) (V := A) hA hΓ hc' hp c.layers c.isUnitary
    fun _ => 1
  have h1 : tensor (fun _ : A => (1 : Matrix.unitaryGroup Q ℂ)) = 1 := piKronecker_one
  let i₀ : c.toCircuit.Index := default
  have hM : M = star c.phase • U.val :=
    (he i₀).trans ((c.kraus_eq_smul_op i₀).trans (congrArg _ hop))
  have hd : (c.layers.map Layer.depth).sum ≤ K := by
    rw [← c.depth_eq_sum]
    exact (c.depth_le_gateCount.trans hc).trans (by rw [mul_one]; exact hK)
  refine ⟨star c.phase, by rw [norm_star, c.norm_phase], ?_⟩
  have h₁ : ∀ i, ComputesMatrix (anywhere q X) (fun _ : one => p i) 1 (1 : Act Q one one) :=
    fun i => wait_of_card (A := one) (fun _ _ _ => rfl) rfl
  have hC' := ComputesMatrix.pad hp h₁
    (hC.of_eq (V := M) ((mul_one M).symm.trans (congrArg (M * ·) h1.symm)))
    (3 * (K - (c.layers.map Layer.depth).sum))
  rw [show 3 * (c.layers.map Layer.depth).sum + 2 + 3 * (K - (c.layers.map Layer.depth).sum) =
    3 * K + 2 by omega, hM] at hC'
  exact hC'

/-- A layer of unitary gates on cells of `1` to `w` qudits takes `3 K + 4` time steps, up to a
phase, `K = 6 |Q| ^ (4 w)`. -/
theorem local_layer [Nontrivial Q] {w : ℕ} (hV : 2 ≤ Fintype.card V)
    (hΓ : ∀ b, 0 < (Γ.cell b).card ∧ (Γ.cell b).card ≤ w) {p : V → X} (hp : p.Injective)
    (L : Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type))
    (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) :
    ∃ (θ : ℂ) (M : Act Q (Ports.of V) (Ports.of V)), ‖θ‖ = 1 ∧
      SameOps (L.krausFamily KrausGate.ev) (KrausFamily.single (θ • M)) ∧
      ComputesMatrix (A := Ports.of V) (anywhere q X) p (3 * (6 * Fintype.card Q ^ (4 * w)) + 4)
        M := by
  have : Nonempty V := Fintype.card_pos_iff.mp (two_pos.trans_le hV)
  have : Nonempty (Ports.of V) := ‹Nonempty V›
  have : Nonempty (L.cells ⊕ L.Free) :=
    ((LayerBlocks.equiv L).nonempty_congr.mp this).map Sigma.fst
  let e := LayerBlocks.equiv L
  set K := 6 * Fintype.card Q ^ (4 * w)
  have hq : (p ∘ e.symm).Injective := hp.comp e.symm.injective
  choose U hU using fun j => SameOps.of_isUnitary (LayerBlocks.family_unitary L hL j)
  have hA : ∀ j, 0 < Fintype.card (LayerBlocks.ports L j) ∧
      Fintype.card (LayerBlocks.ports L j) ≤ w ∨ Fintype.card (LayerBlocks.ports L j) = 1 := by
    rintro (b | s)
    · exact .inl ((Fintype.card_coe (Γ.cell b)).symm ▸ hΓ b)
    exact .inr rfl
  have hs : ∀ j, ∃ (θ : ℂ) (M : Act Q (LayerBlocks.ports L j) (LayerBlocks.ports L j))
      (v : Matrix.unitaryGroup Q ℂ), ‖θ‖ = 1 ∧
      ComputesMatrix (anywhere q X) (fun a => (p ∘ e.symm) ⟨j, a⟩) (3 * K + 2) M ∧
      (U j).val = θ • (M * tensor fun _ => v) := by
    intro j
    have hj : (fun a => (p ∘ e.symm) ⟨j, a⟩).Injective := hq.comp sigma_mk_injective
    have h1 : ∀ i, ComputesMatrix (anywhere q X) (fun _ : one => (p ∘ e.symm) ⟨j, i⟩) 1
        (1 : Act Q one one) := fun i => wait_of_card (A := one) (fun _ _ _ => rfl) rfl
    by_cases hc : Fintype.card (LayerBlocks.ports L j) = 1
    · obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hc
      let : Unique (LayerBlocks.ports L j) := ⟨⟨x⟩, hx⟩
      have hw := ComputesMatrix.pad hj h1 (wait_of_card (q := q) hj hc) (3 * K + 1)
      rw [show 1 + (3 * K + 1) = 3 * K + 2 by ring] at hw
      refine ⟨1, 1, GateDensity.relabel (Equiv.funUnique _ Q).symm (U j), norm_one, hw, ?_⟩
      ext y z
      rw [one_smul, one_mul, tensor, piKronecker_apply, Fintype.prod_unique,
        GateDensity.relabel_apply]
      exact congrArg₂ _ ((Equiv.funUnique _ Q).symm_apply_apply y).symm
        ((Equiv.funUnique _ Q).symm_apply_apply z).symm
    have hk : 2 ≤ Fintype.card (LayerBlocks.ports L j) ∧
        Fintype.card (LayerBlocks.ports L j) ≤ w := by
      rcases hA j with h | h
      · omega
      exact absurd h hc
    have hK : unitaryGateCount (LayerBlocks.ports L j) (fun _ => (Q : Type)) ≤ K := by
      refine (unitaryGateCount_le fun _ => Fintype.one_lt_card).trans ?_
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm _ 4]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (by omega))
    obtain ⟨θ, hθ, hC⟩ := cell_unitary (q := q) hk.1 hj (U j) hK
    refine ⟨star θ, θ • (U j).val, 1, by rw [norm_star, hθ], hC, ?_⟩
    rw [show tensor (fun _ : LayerBlocks.ports L j => (1 : Matrix.unitaryGroup Q ℂ)) = 1 from
      piKronecker_one, mul_one, smul_smul, Complex.star_mul_self_of_norm_eq_one hθ, one_smul]
  choose θ M v hθ hM hU' using hs
  have hB := ComputesMatrix.blocks (LayerBlocks.ports L) (p ∘ e.symm) hq M hM
  have hS := singles (q := q) _ (Ports.of V) p hp rfl hV fun a => v (e a).1
  refine ⟨∏ j, θ j, rename e e (joined M) * tensor (fun a => v (e a).1), ?_, ?_, ?_⟩
  · rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => hθ j
  · refine ((LayerBlocks.sameOps L).trans ((SameOps.joined hU).reindex _ _)).trans ?_
    refine ⟨Equiv.ofUnique (∀ _ : L.cells ⊕ L.Free, Unit) Unit, fun f => ?_⟩
    change (∏ j, θ j) • (rename e e (joined M) * tensor fun a => v (e a).1) =
      rename e e (joined fun j => (U j).val)
    rw [show (fun j => (U j).val) = fun j => θ j • (M j * tensor fun _ => v j) from funext hU',
      joined_smul, ← joined_mul]
    have ht : joined (fun j => tensor fun _ : LayerBlocks.ports L j => v j) =
        tensor (A := Ports.of (Σ j, LayerBlocks.ports L j)) fun a => v a.1 := by
      ext y x
      exact (Fintype.prod_sigma fun a : Σ j, LayerBlocks.ports L j =>
        (v a.1).val (y a) (x a)).symm
    have hr (T : Act Q (Ports.of (Σ j, LayerBlocks.ports L j))
        (Ports.of (Σ j, LayerBlocks.ports L j))) :
        rename e e ((∏ i, θ i) • T) = (∏ i, θ i) • rename e e T := by
      ext y x
      rfl
    rw [ht]
    refine Eq.trans ?_ (hr _).symm
    refine congrArg ((∏ i, θ i) • ·) ?_
    exact (congrArg (rename e e (joined M) * ·) (rename_tensor e
      (A := Ports.of (Σ j, LayerBlocks.ports L j)) fun a => v a.1).symm).trans
      (rename_mul e e e (joined M) (tensor (A := Ports.of (Σ j, LayerBlocks.ports L j))
        fun a => v a.1))
  rw [show 3 * K + 4 = 2 + (3 * K + 2) by ring]
  exact hS.mul (hB.wires e)

/-- A circuit of `L` layers of unitary gates on cells of `1` to `w` qudits takes
`(3 K + 4) L + 1` time steps, up to a phase, `K = 6 |Q| ^ (4 w)`. -/
theorem local_seq [Nontrivial Q] {w : ℕ} (hV : 2 ≤ Fintype.card V)
    (hΓ : ∀ b, 0 < (Γ.cell b).card ∧ (Γ.cell b).card ≤ w) {p : V → X} (hp : p.Injective) :
    ∀ (Ls : List (Layer Γ KrausGate (fun _ => (Q : Type)) fun _ => (Q : Type))),
      (∀ L ∈ Ls, L.Forall KrausGate.ev KrausFamily.IsUnitary) →
      ∃ (θ : ℂ) (M : Act Q (Ports.of V) (Ports.of V)), ‖θ‖ = 1 ∧
        SameOps ((Circuit.seq Ls).krausFamily KrausGate.ev) (KrausFamily.single (θ • M)) ∧
        ComputesMatrix (A := Ports.of V) (anywhere q X) p
          ((3 * (6 * Fintype.card Q ^ (4 * w)) + 4) * Ls.length + 1) M
  | [], _ => by
    have : Nonempty V := Fintype.card_pos_iff.mp (two_pos.trans_le hV)
    have : Nonempty (Ports.of V) := ‹Nonempty V›
    refine ⟨1, 1, norm_one, ⟨Equiv.refl _, fun _ => one_smul ℂ _⟩, ?_⟩
    rw [List.length_nil, mul_zero, zero_add]
    exact idle hp
  | L :: Ls, hL => by
    obtain ⟨θ₁, M₁, hθ₁, hS₁, hC₁⟩ := local_layer (q := q) hV hΓ hp L (hL L List.mem_cons_self)
    obtain ⟨θ₂, M₂, hθ₂, hS₂, hC₂⟩ := local_seq hV hΓ hp Ls fun M hM =>
      hL M (List.mem_cons_of_mem _ hM)
    refine ⟨θ₂ * θ₁, M₂ * M₁, by rw [norm_mul, hθ₁, hθ₂, one_mul], ?_, ?_⟩
    · refine (((SameOps.seq L Ls).trans (hS₂.comp hS₁)).trans (SameOps.comp_single _ _)).trans ?_
      exact ⟨Equiv.refl _, fun _ => (smul_mul_smul_comm θ₂ M₂ θ₁ M₁).symm⟩
    rw [List.length_cons, show (3 * (6 * Fintype.card Q ^ (4 * w)) + 4) * (Ls.length + 1) + 1 =
      (3 * (6 * Fintype.card Q ^ (4 * w)) + 4) + ((3 * (6 * Fintype.card Q ^ (4 * w)) + 4) *
        Ls.length + 1) by ring]
    exact hC₁.mul hC₂

end PairGates

/-- The law of the measured output of a unitary circuit whose family has the operator `θ • M`. -/
theorem law_of_smul {V : Type} [Fintype V] [DecidableEq V] {Γ : Geometry V}
    (c : UnitaryCircuit Γ fun _ => (Q : Type)) {θ : ℂ} (hθ : ‖θ‖ = 1)
    {M : Act Q (Ports.of V) (Ports.of V)}
    (h : SameOps (c.toCircuit.krausFamily KrausGate.ev) (KrausFamily.single (θ • M)))
    (x : V → Q) : (fun y => ∑ i, ‖(KrausFamily.single M).op i y x‖ ^ 2) =
      fun y => ‖c.op y x‖ ^ 2 := by
  funext y
  obtain ⟨e, he⟩ := h
  let i₀ : c.toCircuit.Index := default
  have h1 : θ • M = star c.phase • c.op := (he i₀).trans (c.kraus_eq_smul_op i₀)
  have h2 : θ * M y x = star c.phase * c.op y x := congrFun (congrFun h1 y) x
  have hn : ‖M y x‖ = ‖c.op y x‖ := by
    have := congrArg norm h2
    rwa [norm_mul, norm_mul, hθ, norm_star, c.norm_phase, one_mul, one_mul] at this
  exact (Fintype.sum_unique (ι := Unit) _).trans (congrArg (· ^ 2) hn)

/-- **Theorem 14 of Aharonov and Ben-Or for the unitary circuits of `QICLean` with gates on at most
`w` qudits**, on `n ≥ 2` qudits. Every universal gate set `Y` has a threshold `μ > 0` such that a
circuit `c` of `L` layers of unitaries on cells of `1` to `w` qudits has, for every `ε > 0`, a
fault-tolerant circuit over `Y` with polylogarithmic overhead over `n` qudits,
`t = (3 K + 4) L + 1` time steps and `n t` locations, where `K = 6 |Q| ^ (4 w)`. On every input
word `x`, under every adversarial local stochastic noise with rates at most `μ`, its output law is
within `ε` in statistical distance of the distribution `y ↦ ‖⟨y| c |x⟩‖ ^ 2`. -/
theorem theorem14_unitaryCircuit_local {Y : SetUp Q} (hw : Y.Valid) :
    ∃ (μ : ℝ) (R : VotingRule Q Q) (C : Launch.Cost), 0 < μ ∧
      ∀ (w : ℕ) (V : Type) [Fintype V] [DecidableEq V] (Γ : Geometry V), 2 ≤ Fintype.card V →
      (∀ b, 0 < (Γ.cell b).card ∧ (Γ.cell b).card ≤ w) →
      ∀ (c : UnitaryCircuit Γ fun _ => (Q : Type)) (ε : ℝ), 0 < ε →
        let n := Fintype.card V
        let t := (3 * (6 * Fintype.card Q ^ (4 * w)) + 4) * c.layers.length + 1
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
  refine ⟨μ, R, C, hμ, fun w V _ _ Γ hV hΓ c ε hε => ?_⟩
  intro n t
  obtain ⟨θ, M, hθ, hS, u, ht, -, hk, hv, -, hb⟩ :=
    PairGates.local_seq (q := Y.blank) (X := V) hV hΓ Function.injective_id c.layers c.isUnitary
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
  exact (congrArg (statDist ν.out) ((hb.expected x).trans (law_of_smul c hθ hS x))).symm.trans_le
    (hz x (V → Q) id I ν hν)


end

end FTQCLean.AharonovBenOr.Network
