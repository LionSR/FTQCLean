/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.SafeSwap.Frames
import FTQCLean.FT.NearestNeighbor.SafeSwap.Route
import FTQCLean.FT.Universal.Schedule.ParAbsorb

/-!
# Circuits that move their qubits with safe SWAPs

Gottesman, Sections 15.2.1 and 15.2.2. A circuit `C` on data qubits is run on wires that hold these
qubits and ancillas. Its locations are run in order; before a location its qubits are moved by SWAPs
to wires where the location can act, and moved back after it. A SWAP is three `CNOT`s, and every
wire that no other location acts on waits.

An *entry* is a location on the wires with its time step and the location of `C` its faults are
charged to: the location of `C` it runs, or, for a SWAP or a wait location, the last location of `C`
on the data qubit it touches. A SWAP is *safe*, one of its wires holds an ancilla, so it touches at
most one data qubit. The faults of an entry that touches only ancillas are charged to nothing.

## Main definitions

* `HilbertMB.MemTower.Entry`, `HilbertMB.MemTower.charge`: the entries, the location charged with
  the faults on a wire.
* `HilbertMB.MemTower.QSpec.Pass`: the fault runs through a list of entries take the vectors that
  `C` reaches after some locations to those it reaches after others.

## Main statements

* `HilbertMB.MemTower.QSpec.pass_wait`, `HilbertMB.MemTower.QSpec.pass_swapEnt`,
  `HilbertMB.MemTower.QSpec.pass_gate`: **wait locations and safe SWAPs do nothing, a location of
  `C` on the wires that hold its qubits is this location**, for faults charged as above.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 15.2.1 and 15.2.2.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip MemEC BlockCode Kit SafeSwap

namespace MemTower

/-- **A location on the wires** with its time step and the location of the original circuit that its
faults are charged to. -/
abbrev Entry (W : Type) (n : ℕ) : Type := QK W × ℕ × Option (Fin (n + 2))

variable {W D A : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] {n : ℕ}
  {Out : Type}

/-- A list related to a composite list is composite. -/
theorem exists_append_of_forall₂ {α β : Type*} {R : α → β → Prop} : ∀ {L L' : List α}
    {s : List β}, List.Forall₂ R (L ++ L') s →
      ∃ s₁ s₂, List.Forall₂ R L s₁ ∧ List.Forall₂ R L' s₂ ∧ s = s₁ ++ s₂
  | [], _, s, h => ⟨[], s, .nil, h, rfl⟩
  | _ :: _, _, _, .cons h hs => by
    obtain ⟨s₁, s₂, h₁, h₂, rfl⟩ := exists_append_of_forall₂ hs
    exact ⟨_ :: s₁, s₂, .cons h h₁, h₂, rfl⟩

/-- **A step of a run fits an entry**: it is the location of the entry, with a bit it can show, and
if it is faulty then the location charged is in `Ω`. -/
def StepOf (Ω : Finset (Fin (n + 2))) (x : Entry W n) (s : MemEC.Step W (W → F2)) : Prop :=
  s.1 = x.1.op ∧ (s.2.1 → ∀ y, x.2.2 = some y → y ∈ Ω) ∧ s.1.CanShow s.2.2

/-- **The location charged with the faults on the wire `w`**, the wires holding `e` after the
locations `l` of `C`: the last one on the data qubit on `w`, none for an ancilla. -/
def charge (C : QSpec D n Out) (l : List (Fin (n + 2))) (e : W ≃ D ⊕ A) (w : W) :
    Option (Fin (n + 2)) :=
  (e w).elim (C.lastOn l) fun _ => none

namespace QSpec

variable (C : QSpec D n Out) (Ω : Finset (Fin (n + 2))) (hm : D → W)

/-- **The fault runs through the entries `L`** take the vectors that `C` reaches after the
locations `l`, the wires holding `e`, to those it reaches after `l'`, the wires holding `e'`, if the
locations charged with the faults are in `Ω`. The memory slot of the data qubit `d` is that of the
wire `hm d`. -/
def Pass (L : List (Entry W n)) (e : W ≃ D ⊕ A) (l : List (Fin (n + 2))) (e' : W ≃ D ⊕ A)
    (l' : List (Fin (n + 2))) : Prop :=
  ∀ s : List (MemEC.Step W (W → F2)), List.Forall₂ (StepOf Ω) L s → ∀ m : W → F2,
    ∀ v ∈ slc e (C.reach Ω l (m ∘ hm)), ∀ N ∈ runOps s m,
      N *ᵥ v ∈ slc e' (C.reach Ω l' (runMem s m ∘ hm))

variable {C Ω hm} {e e' e'' : W ≃ D ⊕ A} {l l' l'' : List (Fin (n + 2))}

theorem Pass.nil : C.Pass Ω hm [] e l e l := by
  rintro s (_ | _) m v hv N hN
  obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hN
  rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  exact Submodule.smul_mem _ c hv

/-- **One list of entries after another.** -/
theorem Pass.append {L L' : List (Entry W n)} (h : C.Pass Ω hm L e l e' l')
    (h' : C.Pass Ω hm L' e' l' e'' l'') : C.Pass Ω hm (L ++ L') e l e'' l'' := by
  intro s hs m v hv N hN
  obtain ⟨s₁, s₂, h₁, h₂, rfl⟩ := exists_append_of_forall₂ hs
  rw [runOps_append] at hN
  rw [runMem_append]
  refine Submodule.mul_induction_on hN (fun N₂ hN₂ N₁ hN₁ => ?_) fun A B hA hB => ?_
  · rw [← mulVec_mulVec]
    exact h' s₂ h₂ _ _ (h s₁ h₁ m v hv N₁ hN₁) N₂ hN₂
  · rw [add_mulVec]
    exact Submodule.add_mem _ hA hB

theorem Pass.flatMap {ι : Type} {L : ι → List (Entry W n)} : ∀ {I : List ι},
    (∀ i ∈ I, C.Pass Ω hm (L i) e l e l) → C.Pass Ω hm (I.flatMap L) e l e l
  | [], _ => Pass.nil
  | i :: I, h => by
    rw [List.flatMap_cons]
    exact (h i List.mem_cons_self).append
      (Pass.flatMap fun i' hi' => h i' (List.mem_cons_of_mem _ hi'))

/-- An operator on wires whose data qubits have their last locations in `Ω`. -/
theorem mulVec_mem_slc_reach {T : Finset W}
    (h : ∀ w ∈ T, ∀ y, charge C l e w = some y → y ∈ Ω) {m : D → F2}
    {N : Matrix (W → F2) (W → F2) ℂ} (hN : Matrix.IsSupportedOn (X := fun _ : W => F2) N T)
    {v : (W → F2) → ℂ} (hv : v ∈ slc e (C.reach Ω l m)) : N *ᵥ v ∈ slc e (C.reach Ω l m) := by
  refine mulVec_mem_slc (fun w hw d hd => closedAt_reach (fun y hy => h w hw y ?_) m) hN hv
  rw [charge, hd]
  exact hy

/-- **A location before the first location of `C`** on wires whose data qubits no location has
touched yet: any vector is allowed. -/
theorem pass_nil {a : QK W} (ha : a.wr = ∅) (t : ℕ) (y : Option (Fin (n + 2))) :
    C.Pass Ω hm [(a, t, y)] e [] e [] := by
  rintro s hs m v hv N hN
  obtain ⟨b, s', h1, hs', rfl⟩ := List.forall₂_cons_left_iff.1 hs
  obtain rfl := List.forall₂_nil_left_iff.1 hs'
  rw [runOps_singleton] at hN
  have hmem : runMem [b] m = m := runMem_of_noMeas (fun s' hs' => by
    rw [List.mem_singleton.1 hs', h1.1]
    cases a <;> first | trivial | simp [QK.wr] at ha) m
  rw [hmem]
  exact mulVec_mem_slc_reach (T := univ) (fun w _ y hy => by
    rw [charge] at hy
    rcases hw : e w with d | a <;> rw [hw] at hy <;> cases hy) (Matrix.isSupportedOn_univ N) hv

/-- **A wait location does nothing**, its faults charged to the last location of `C` on the data
qubit that waits. -/
theorem pass_wait (w : W) (t : ℕ) :
    C.Pass Ω hm [(QK.idle w, t, charge C l e w)] e l e l := by
  rintro s hs m v hv N hN
  obtain ⟨b, s', h1, hs', rfl⟩ := List.forall₂_cons_left_iff.1 hs
  obtain rfl := List.forall₂_nil_left_iff.1 hs'
  obtain ⟨a, F, x⟩ := b
  obtain ⟨rfl, hF, hx⟩ := h1
  rw [runOps_singleton] at hN
  change N ∈ (QK.idle w).op.sp F m x at hN
  change N *ᵥ v ∈ slc e (C.reach Ω l (m ∘ hm))
  induction hN using Submodule.span_induction with
  | mem N hN =>
    rcases hN with ⟨hF', hN⟩ | ⟨o, -, rfl⟩
    · refine mulVec_mem_slc_reach (T := {w}) (fun w' hw' y hy => hF hF' y ?_) hN hv
      rwa [mem_singleton.1 hw'] at hy
    · rw [QK.gate_idle, one_mulVec]
      exact hv
  | zero =>
    rw [zero_mulVec]
    exact Submodule.zero_mem _
  | add N N' _ _ h h' =>
    rw [add_mulVec]
    exact Submodule.add_mem _ h h'
  | smul c N _ h =>
    rw [smul_mulVec]
    exact Submodule.smul_mem _ c h

/-! ### SWAP gates -/

omit [Fintype W] [Fintype D] in
/-- The entries of a SWAP gate on the wires `g`: three `CNOT`s at three time steps. -/
def _root_.HilbertMB.MemTower.swapEnt (g : W × W) (t : ℕ) (y : Option (Fin (n + 2))) :
    List (Entry W n) :=
  [(.cx g.1 g.2, t, y), (.cx g.2 g.1, t + 1, y), (.cx g.1 g.2, t + 2, y)]

theorem _root_.HilbertMB.MemTower.sp_cx_le {u v : W} {F : Prop} (hF : ¬ F) (m : W → F2) (x : F2) :
    (QK.cx u v).op.sp F m x ≤ Submodule.span ℂ {cxQ u v} := by
  refine Submodule.span_le.2 ?_
  rintro _ (⟨h, -⟩ | ⟨o, -, rfl⟩)
  · exact absurd h hF
  · exact Submodule.mem_span_singleton_self _

/-- **A safe SWAP gate moves the contents of its wires and does nothing else**, its faults charged
to the last location of `C` on the data qubit it moves. -/
theorem pass_swapEnt {g : W × W} (hne : g.1 ≠ g.2) (hs : (e g.1).isRight ∨ (e g.2).isRight)
    (t : ℕ) : C.Pass Ω hm (swapEnt g t ((charge C l e g.1).or (charge C l e g.2))) e l
      ((Equiv.swap g.1 g.2).trans e) l := by
  obtain ⟨u, v⟩ := g
  rintro s hsf m φ hφ N hN
  obtain ⟨⟨a₁, F₁, x₁⟩, _, h1, hs1, rfl⟩ := List.forall₂_cons_left_iff.1 hsf
  obtain ⟨⟨a₂, F₂, x₂⟩, _, h2, hs2, rfl⟩ := List.forall₂_cons_left_iff.1 hs1
  obtain ⟨⟨a₃, F₃, x₃⟩, _, h3, hs3, rfl⟩ := List.forall₂_cons_left_iff.1 hs2
  obtain rfl := List.forall₂_nil_left_iff.1 hs3
  obtain ⟨rfl, hF₁, hx₁⟩ := h1
  obtain ⟨rfl, hF₂, hx₂⟩ := h2
  obtain ⟨rfl, hF₃, hx₃⟩ := h3
  change N *ᵥ φ ∈ slc _ (C.reach Ω l (m ∘ hm))
  have hsw := swapM_mulVec_mem_slc (R := C.reach Ω l (m ∘ hm)) hne hφ
  by_cases hF : F₁ ∨ F₂ ∨ F₃
  · have hy : ∀ y, (charge C l e u).or (charge C l e v) = some y → y ∈ Ω := by
      rcases hF with hF | hF | hF
      · exact hF₁ hF
      · exact hF₂ hF
      · exact hF₃ hF
    have hN' : Matrix.IsSupportedOn (X := fun _ : W => F2) N {u, v} := by
      refine isSupportedOn_of_mem_runOps (fun s hs => ?_) hN
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact Subset.rfl
      · exact (Finset.pair_comm v u).le
      · exact Subset.rfl
    have h4 : N *ᵥ φ = (N * swapM u v) *ᵥ (swapM u v *ᵥ φ) := by
      rw [mulVec_mulVec, Matrix.mul_assoc, swapM_mul_self hne, Matrix.mul_one]
    rw [h4]
    refine mulVec_mem_slc_reach (fun w hw y hy' => hy y ?_)
      (hN'.mul (isSupportedOn_swapM u v)) hsw
    have hor : ∀ a b : Option (Fin (n + 2)), a = none ∨ b = none → a = some y ∨ b = some y →
        a.or b = some y := by
      rintro _ _ (rfl | rfl) (h | h) <;> simp_all
    refine hor _ _ ?_ ?_
    · refine hs.imp (fun h => ?_) fun h => ?_
      · obtain ⟨a, ha⟩ := Sum.isRight_iff.1 h
        change (e u).elim _ _ = none
        rw [show e u = Sum.inr a from ha]
        rfl
      · obtain ⟨a, ha⟩ := Sum.isRight_iff.1 h
        change (e v).elim _ _ = none
        rw [show e v = Sum.inr a from ha]
        rfl
    · rw [charge, Equiv.trans_apply] at hy'
      rcases mem_insert.1 hw with rfl | hw
      · rw [Equiv.swap_apply_left] at hy'
        exact Or.inr hy'
      · rw [mem_singleton.1 hw, Equiv.swap_apply_right] at hy'
        exact Or.inl hy'
  · push Not at hF
    have hle : N ∈ Submodule.span ℂ {swapM u v} := by
      have h1 : N ∈ (Submodule.span ℂ {cxQ u v} * Submodule.span ℂ {cxQ v u}) *
          Submodule.span ℂ {cxQ u v} := by
        rw [runOps_cons, runOps_cons, runOps_singleton] at hN
        have a₁ := sp_cx_le (u := u) (v := v) hF.1 m x₁
        have a₂ := sp_cx_le (u := v) (v := u) hF.2.1 m x₂
        have a₃ := sp_cx_le (u := u) (v := v) hF.2.2 m x₃
        exact (mul_le_mul' (mul_le_mul' a₃ a₂) a₁) hN
      rwa [Submodule.span_mul_span, Submodule.span_mul_span, Set.singleton_mul_singleton,
        Set.singleton_mul_singleton, Matrix.mul_assoc] at h1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hle
    rw [smul_mulVec]
    exact Submodule.smul_mem _ c hsw

/-! ### The locations of the circuit -/

/-- **The next location of `C` on the wires that hold its qubits.** -/
theorem pass_gate [Finite A] (hhm : Function.Injective hm) {j : Fin (n + 2)}
    (h : (C.kind j).wr.Nonempty → ∀ q ∈ (C.kind j).supp, e.symm (Sum.inl q) = hm q) (t : ℕ) :
    C.Pass Ω hm [((C.kind j).at (fun d => e.symm (Sum.inl d)) hm, t, some j)] e l e (j :: l) := by
  rintro s hs m v hv N hN
  obtain ⟨b, s', h1, hs', rfl⟩ := List.forall₂_cons_left_iff.1 hs
  obtain rfl := List.forall₂_nil_left_iff.1 hs'
  obtain ⟨a, F, x⟩ := b
  obtain ⟨rfl, hF, hx⟩ := h1
  let ι : D ↪ W := ⟨fun d => e.symm (Sum.inl d), e.symm.injective.comp Sum.inl_injective⟩
  have hp : (C.kind j).op.IsPlaced ι (fun m : W → F2 => m ∘ hm) ((C.kind j).at ι hm).op :=
    QK.isPlaced_at hhm h
  rw [runOps_singleton] at hN
  change N ∈ ((C.kind j).at ι hm).op.sp F m x at hN
  rw [hp.sp] at hN
  obtain ⟨N₀, hN₀, rfl⟩ := hN
  change lift ι N₀ *ᵥ v ∈ slc e (C.reach Ω (j :: l) ((((C.kind j).at ι hm).op.next m x) ∘ hm))
  have hn : (((C.kind j).at ι hm).op.next m x) ∘ hm = (C.kind j).op.next (m ∘ hm) x := hp.next m x
  rw [hn]
  obtain ⟨o, rfl⟩ := QOp.exists_bit_of_canShow (hp.canShow hx)
  exact lift_mulVec_mem_slc (fun d => e.apply_symm_apply _) (fun v hv =>
    mulVec_mem_reach_cons hv o (QOp.sp_mono (fun hF' => hF hF' j rfl) _ _ hN₀)) hv

end QSpec

end MemTower

end HilbertMB
