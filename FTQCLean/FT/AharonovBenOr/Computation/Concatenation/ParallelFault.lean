/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.SingleFault
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ParallelBranches
import FTQCLean.FT.AharonovBenOr.Network.Implementation.ExactBook

/-!
# One faulty gate in a circuit repeated on every block, and in an implementation

If one gate of a circuit that acts in parallel on several blocks is faulty, the circuit acts as the
product of one run with a fault and of faultless runs. If one gate of an exact implementation is
faulty, the implementation acts as the implemented circuit with one faulty gate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D F S X : Ports} {G K : Alphabet Q} {J : Type} {m s : ℕ}

/-! ### Implementations -/

/-- Two devices with the same channel have the same pullback of observables. -/
theorem adjoint_map_of_map {N N' : Device Q A B} (h : N.map = N'.map) :
    N.adjoint.map = N'.adjoint.map := by
  refine LinearMap.ext fun M => ?_
  refine Matrix.ext_iff_trace_mul_left.mpr fun ρ => ?_
  rw [← N.trace_map_mul, h, N'.trace_map_mul]

/-- A run of an exact implementation with one fault is a run of the circuit with one fault. -/
theorem Implementation.Exact.hit {L : Implementation G K s} (hx : L.Exact) {u : Script G A B}
    {M : Pull Q A B} (h : Net.Hit (L.script u) M) : Net.Hit u M := by
  rw [script, Net.hit_forget] at h
  induction u with
  | gate j g => exact ((Net.hit_index _ _ _).mp h).device
  | thenDo u v hu hv =>
    rcases h with ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩
    · exact .inl ⟨M, hu hm, by rw [adjoint_map_of_map (hx.expand_ideal v)]⟩
    exact .inr ⟨M, hv hm, by rw [adjoint_map_of_map (hx.expand_ideal u)]⟩
  | both u v hu hv =>
    rcases h with ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩
    · exact .inl ⟨M, hu hm, by rw [adjoint_map_of_map (hx.expand_ideal v)]⟩
    exact .inr ⟨M, hv hm, by rw [adjoint_map_of_map (hx.expand_ideal u)]⟩
  | wires u i o hu =>
    obtain ⟨M, hm, rfl⟩ := h
    exact ⟨M, hu hm, rfl⟩

/-! ### Circuits on several blocks -/

/-- Pullbacks that agree on products over the blocks are equal. -/
theorem pull_rows_ext {L R : Pull Q X (grid A S)}
    (h : ∀ y : A → Act Q S S, L (tensorRows y) = R (tensorRows y)) : L = R := by
  refine LinearMap.ext fun M => ?_
  refine Submodule.span_induction (p := fun M _ => L M = R M) ?_ ?_ ?_ ?_
    (seenBy_all (o := fun _ => True) (fun _ => trivial) M)
  · rintro _ ⟨Y, -, rfl⟩
    rw [show bank Y = tensorRows fun a => bank fun s => Y (a, s) from
      (tensorRows_bank fun a s => Y (a, s)).symm, h]
  · rw [map_zero, map_zero]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  intro a x _ hx
  rw [map_smul, map_smul, hx]

/-- A device on every block. -/
def rowsDevice (N : A → Device Q F C) : Device Q (grid A F) (grid A C) :=
  (ManyBody.prodFamily fun a => (N a : KrausFamily (words F Q) (words C Q))).reindex
    (collect A F Q) (collect A C Q)

theorem rowsDevice_op (N : A → Device Q F C) (j : (rowsDevice N).Index) :
    (rowsDevice N).op j = tensorRows fun a => (N a).op (j a) := rfl

theorem rowsDevice_tp {N : A → Device Q F C} (h : ∀ a, (N a).IsTP) : (rowsDevice N).IsTP :=
  (KrausFamily.IsTP.prodFamily (K := fun a => (N a : KrausFamily (words F Q) (words C Q)))
      h).reindex _ _

theorem tensorRows_star (T : A → Act Q F C) : (tensorRows T)ᴴ = tensorRows fun a => (T a)ᴴ := by
  ext x y
  exact map_prod (starRingEnd ℂ) _ _

theorem tensorRows_sum {ι : A → Type} [∀ a, Fintype (ι a)] (T : ∀ a, ι a → Act Q F C) :
    ∑ j : ∀ a, ι a, tensorRows (fun a => T a (j a)) = tensorRows fun a => ∑ i, T a i := by
  ext x y
  simp only [Matrix.sum_apply, tensorRows, Matrix.of_apply]
  exact (Fintype.prod_sum fun a i => T a i _ _).symm

theorem rowsDevice_pull (N : A → Device Q F C) (y : A → Act Q C C) :
    (rowsDevice N).adjoint.map (tensorRows y) = tensorRows fun a => (N a).adjoint.map (y a) := by
  simp only [pull_sum, LinearMap.sum_apply, sandwich_apply]
  rw [← tensorRows_sum fun a i => ((N a).op i)ᴴ * y a * (N a).op i]
  refine sum_congr rfl fun j _ => ?_
  rw [rowsDevice_op, tensorRows_star, tensorRows_mul, tensorRows_mul]

/-- The circuit `w` acts as `u` on every block; one faulty gate belongs to one block. -/
structure ParallelHits (u : Script G S S) (w : Script G (grid A S) (grid A S)) : Prop where
  ideal : ∀ y : A → Act Q S S,
    w.ideal.adjoint.map (tensorRows y) = tensorRows fun a => u.ideal.adjoint.map (y a)
  hit : ∀ L, Net.Hit w L → ∃ a M, Net.Hit u M ∧ ∀ y : A → Act Q S S,
    L (tensorRows y) = tensorRows fun i => if i = a then M (y i) else u.ideal.adjoint.map (y i)

theorem rename_oneRow (M : Act Q C F) :
    rename (Panel.oneRow C) (Panel.oneRow F) M = tensorRows fun _ : one => M := by
  ext x y
  exact (Fintype.prod_unique fun _ : Unit =>
    M (fun f => x ((), f)) fun f => y ((), f)).symm

theorem rename_splitGrid (y : A → Act Q C F) (z : B → Act Q C F) :
    rename (splitGrid A B C) (splitGrid A B F) (beside (tensorRows y) (tensorRows z)) =
      tensorRows (A := side A B) (Sum.elim y z) := by
  ext x x'
  exact (Fintype.prod_sum_type fun c : A ⊕ B => (Sum.elim y z : A ⊕ B → Act Q C F) c
    (fun f => x (c, f)) fun f => x' (c, f)).symm

theorem rename_gridMove (e : B ≃ A) (y : A → Act Q C F) :
    rename (gridMove C e) (gridMove F e) (tensorRows y) = tensorRows fun b => y (e b) := by
  ext x x'
  change ∏ a, y a (fun f => x (e.symm a, f)) (fun f => x' (e.symm a, f)) = _
  refine (Fintype.prod_equiv e _ _ fun b => ?_).symm
  change y (e b) (fun f => x (b, f)) (fun f => x' (b, f)) = _
  rw [Equiv.symm_apply_apply]

/-- Two choices with equivalent conditions, for any two procedures that decide them. -/
theorem choice_iff {α : Type} {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} (h : P ↔ P')
    {x y : α} : (if P then x else y) = if P' then x else y :=
  ite_congr (propext h) (fun _ => rfl) fun _ => rfl

theorem choice_not {α : Type} {P : Prop} {_ : Decidable P} (h : ¬P) {x y : α} :
    (if P then x else y) = y := ite_eq_right h

variable {u : Net G (Fin m) S S}

theorem single_hits (u : Net G (Fin m) S S) :
    ParallelHits u.forget (Panel.single u (fun _ _ => ())).net := by
  constructor
  · intro y
    change ((u.index fun _ => ()).wires _ _).ideal.adjoint.map _ = _
    rw [show y = fun _ => y () from rfl, ← rename_oneRow, Net.ideal_ports, realign_eq,
      rename_oneRow]
    rfl
  rintro _ ⟨M, hm, rfl⟩
  refine ⟨(), M, hm, fun y => ?_⟩
  rw [show y = fun _ => y () from rfl, ← rename_oneRow, realign_eq, rename_oneRow]
  rfl

theorem ParallelHits.pair
    {v : Panel u (B := A) (J := Unit) (fun _ _ => ())}
    {z : Panel u (B := B) (J := Unit) (fun _ _ => ())}
    (hv : ParallelHits u.forget v.net) (hz : ParallelHits u.forget z.net) :
    ParallelHits u.forget (Panel.pair (B := A) (C := B) (fun _ _ => ()) v z).net := by
  have hy (y : side A B → Act Q S S) : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) :=
    (Sum.elim_comp_inl_inr y).symm
  constructor
  · intro y
    change ((v.net.both z.net).wires _ _).ideal.adjoint.map _ = _
    rw [hy y, ← rename_splitGrid, Net.ideal_ports, realign_eq, Net.ideal_par, pullPair_apply,
      hv.ideal, hz.ideal, rename_splitGrid]
    exact congrArg _ (funext fun x => by rcases x with a | b <;> rfl)
  rintro _ ⟨_, ⟨M, hm, rfl⟩ | ⟨M, hm, rfl⟩, rfl⟩
  · obtain ⟨a, M', hm', h⟩ := hv.hit M hm
    refine ⟨.inl a, M', hm', fun y => ?_⟩
    rw [hy y, ← rename_splitGrid, realign_eq, pullPair_apply, h, hz.ideal, rename_splitGrid]
    refine congrArg _ (funext fun x => ?_)
    rcases x with a' | b
    · exact choice_iff Sum.inl_injective.eq_iff.symm
    exact (choice_not Sum.inr_ne_inl).symm
  obtain ⟨a, M', hm', h⟩ := hz.hit M hm
  refine ⟨.inr a, M', hm', fun y => ?_⟩
  rw [hy y, ← rename_splitGrid, realign_eq, pullPair_apply, h, hv.ideal, rename_splitGrid]
  refine congrArg _ (funext fun x => ?_)
  rcases x with a' | b
  · exact (choice_not Sum.inl_ne_inr).symm
  exact choice_iff Sum.inr_injective.eq_iff.symm

theorem stripe_hits (u : Net G (Fin m) S S) (n : ℕ) :
    ParallelHits u.forget (Panel.stripes u n (fun _ _ => ())).net := by
  induction n with
  | zero => exact single_hits u
  | succ n ih => exact ih.pair (single_hits u)

theorem assemble_hits (u : Net G (Fin m) S S) (A : Ports) [Nonempty A] :
    ParallelHits u.forget (Panel.assemble u (B := A) (fun _ _ => ())).net := by
  let e := stripeOrder A
  have hs := stripe_hits u (Fintype.card A - 1)
  have hy (y : A → Act Q S S) : tensorRows y =
      rename (gridMove S e) (gridMove S e) (tensorRows (y ∘ e.symm)) := by
    rw [rename_gridMove]
    exact congrArg _ (funext fun a => congrArg y (e.symm_apply_apply a).symm)
  constructor
  · intro y
    change ((Panel.stripes u _ _).net.wires (gridMove S e) (gridMove S e)).ideal.adjoint.map _ = _
    rw [hy, Net.ideal_ports, realign_eq]
    refine (congrArg _ (hs.ideal _)).trans ?_
    rw [rename_gridMove]
    exact congrArg _ (funext fun a => congrArg _ (congrArg y (e.symm_apply_apply a)))
  rintro _ ⟨M, hm, rfl⟩
  obtain ⟨a, M', hm', h⟩ := hs.hit M hm
  refine ⟨e.symm a, M', hm', fun y => ?_⟩
  rw [hy]
  refine (realign_eq _ _ _ _).trans ?_
  rw [h, rename_gridMove]
  refine congrArg _ (funext fun b => ?_)
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact ite_congr (propext (Equiv.eq_symm_apply e).symm) (fun _ => rfl) fun _ => rfl

namespace ComputationCode

theorem parallel_hits (u : Script G S S) (A : Ports) [Nonempty A] :
    ParallelHits u (parallelRecovery u A) := by
  have h := assemble_hits (Script.place u le_rfl) A
  rw [Script.place_forget] at h
  exact h

/-- The faultless parallel circuit is the product of the faultless circuits. -/
theorem parallel_ideal (u : Script G S S) (A : Ports) [Nonempty A] :
    (parallelRecovery u A).ideal.adjoint.map =
      (rowsDevice fun _ : A => u.ideal).adjoint.map :=
  pull_rows_ext fun y => by rw [(parallel_hits u A).ideal, rowsDevice_pull]

/-- The parallel circuit with one faulty gate is a product in which one factor has a fault. -/
theorem parallel_hit {u : Script G S S} [Nonempty A] {L : Pull Q (grid A S) (grid A S)}
    (h : Net.Hit (parallelRecovery u A) L) :
    ∃ (a : A) (M : Pull Q S S), Net.Hit u M ∧ ∀ N : Device Q S S, M = N.adjoint.map →
      L = (rowsDevice fun i => if i = a then N else u.ideal).adjoint.map := by
  obtain ⟨a, M, hm, hy⟩ := (parallel_hits u A).hit L h
  refine ⟨a, M, hm, fun N hN => pull_rows_ext fun y => ?_⟩
  rw [hy, rowsDevice_pull, hN]
  refine congrArg _ (funext fun i => ?_)
  by_cases hi : i = a
  · rw [ite_eq_left hi, ite_eq_left hi]
  rw [ite_eq_right hi, ite_eq_right hi]

end ComputationCode

end

end FTQCLean.AharonovBenOr.Network
