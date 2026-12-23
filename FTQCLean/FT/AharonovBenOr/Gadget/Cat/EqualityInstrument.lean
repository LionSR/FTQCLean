/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualitySchedule

/-!
# Native preparation and readout of the dit comparison registers

The input and output ports keep the candidate in its original computational
basis. Preparation and readout occur only on the addressed verifier
registers. The complete raw report selects a diagonal candidate projector.
-/

open Matrix ManyBody QuantumCircuit
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

abbrev Ports (I K : Type) (p : ℕ) : Site I K → Type
  | .inl _ => ZMod p
  | .inr _ => PUnit

instance (s : Site I K) : Fintype (Ports I K p s) := by
  cases s
  · exact inferInstanceAs (Fintype (ZMod p))
  · exact inferInstanceAs (Fintype PUnit)

instance (s : Site I K) : DecidableEq (Ports I K p s) := by
  cases s
  · exact inferInstanceAs (DecidableEq (ZMod p))
  · exact inferInstanceAs (DecidableEq PUnit)

def port (x : Candidate I p) : Config (Ports I K p) := fun
  | .inl i => x i
  | .inr _ => PUnit.unit

private abbrev freshAt (s : Site I K) : KrausFamily (Ports I K p s) (System I K p s) :=
  match s with
  | .inl _ => KrausFamily.single (1 : Matrix (ZMod p) (ZMod p) ℂ)
  | .inr _ => KrausFamily.prepare (0 : ZMod p)

private abbrev readAt (s : Site I K) : KrausFamily (System I K p s) (Ports I K p s) :=
  match s with
  | .inl _ => KrausFamily.single (1 : Matrix (ZMod p) (ZMod p) ℂ)
  | .inr _ => KrausFamily.discard (ZMod p)

abbrev freshLayer (edges : Addresses I K) :
    Layer (geometry edges) KrausGate (Ports I K p) (System I K p) :=
  Layer.ofOnsite (freshAt p)

abbrev readLayer (edges : Addresses I K) :
    Layer (geometry edges) KrausGate (System I K p) (Ports I K p) :=
  Layer.ofOnsite (readAt p)

def readValue {edges : Addresses I K} (q : (readLayer p edges).Index) : Record K p :=
  fun k => q.2 ⟨.inr k, by simp [Layer.ofOnsite]⟩

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fact p.Prime] in
private theorem pack_inj (x y : Candidate I p) (r s : Record K p) :
    pack p x r = pack p y s ↔ x = y ∧ r = s := by
  change (split p) (x,r) = (split p) (y,s) ↔ _
  rw [(split p).injective.eq_iff, Prod.mk.injEq]

theorem freshLayer_kraus {edges : Addresses I K} (q : (freshLayer p edges).Index)
    (z : Packet I K p) (x : Candidate I p) :
    (freshLayer p edges).kraus KrausGate.ev q z (port p x) =
      if z = pack p x 0 then 1 else 0 := by
  obtain ⟨⟨y,r⟩, rfl⟩ := (split p).surjective z
  rw [Layer.kraus_ofOnsite, piKronecker_apply, Fintype.prod_sum_type]
  change (∏ i, (1 : Matrix (ZMod p) (ZMod p) ℂ) (y i) (x i)) *
    (∏ k, (Matrix.single (0 : ZMod p) PUnit.unit (1 : ℂ)) (r k) PUnit.unit) =
      if pack p y r = pack p x 0 then 1 else 0
  simp only [Matrix.single_apply, and_true, Matrix.one_apply, Fintype.prod_boole,
    ← funext_iff, pack_inj]
  by_cases h : y = x
  · simp only [h, ite_true, true_and, one_mul]
    change (if (0 : Record K p) = r then (1 : ℂ) else 0) = if r = 0 then 1 else 0
    exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
  · simp [h]

theorem readLayer_kraus {edges : Addresses I K} (q : (readLayer p edges).Index)
    (y : Candidate I p) (z : Packet I K p) :
    (readLayer p edges).kraus KrausGate.ev q (port p y) z =
      if z = pack p y (readValue p q) then 1 else 0 := by
  obtain ⟨⟨x,r⟩, rfl⟩ := (split p).surjective z
  rw [Layer.kraus_ofOnsite, piKronecker_apply, Fintype.prod_sum_type]
  change (∏ i, (1 : Matrix (ZMod p) (ZMod p) ℂ) (y i) (x i)) *
    (∏ k, (Matrix.single PUnit.unit (readValue p q k) (1 : ℂ)) PUnit.unit (r k)) =
      if pack p x r = pack p y (readValue p q) then 1 else 0
  simp only [Matrix.single_apply, true_and, Matrix.one_apply, Fintype.prod_boole,
    ← funext_iff, pack_inj]
  by_cases h : x = y
  · subst x
    simp [eq_comm]
  · have hy : y ≠ x := fun he => h he.symm
    simp [h, hy]

noncomputable abbrev openProbe (edges : Addresses I K) (ks : List K) :
    Circuit (geometry edges) KrausGate (Ports I K p) (System I K p) :=
  (Circuit.ofLayer (freshLayer p edges)).comp (core p edges ks).toCircuit

noncomputable abbrev schedule (edges : Addresses I K) (ks : List K) :
    Circuit (geometry edges) KrausGate (Ports I K p) (Ports I K p) :=
  (openProbe p edges ks).comp (Circuit.ofLayer (readLayer p edges))

noncomputable def outcome (edges : Addresses I K) (ks : List K)
    (q : (schedule p edges ks).Index) : Record K p :=
  readValue p (((openProbe p edges ks).compIndexEquiv (Circuit.ofLayer (readLayer p edges)) q).2.1)

/-- Choose the branch for a full, unnormalized verifier record. -/
noncomputable def selected (edges : Addresses I K) (ks : List K) (r : Record K p) :
    (schedule p edges ks).Index := by
  let b : (freshLayer p edges).Index :=
    ⟨fun c => (Finset.notMem_empty _ c.property).elim, fun ⟨s, _⟩ => by cases s <;> exact ()⟩
  let o : (readLayer p edges).Index :=
    ⟨fun c => (Finset.notMem_empty _ c.property).elim, fun ⟨s, _⟩ => by
      cases s with
      | inl _ => exact ()
      | inr k => exact r k⟩
  let e := (Circuit.ofLayer (freshLayer p edges)).compIndexEquiv (core p edges ks).toCircuit
  let first := e.symm ⟨⟨b, ()⟩, default⟩
  exact ((openProbe p edges ks).compIndexEquiv (Circuit.ofLayer (readLayer p edges))).symm
    ⟨first, ⟨o, ()⟩⟩

omit [Fintype I] [Fintype K] in
private theorem freshIndex_eq {edges : Addresses I K} (q q' : (freshLayer p edges).Index) :
    q = q' := by
  apply Prod.ext
  · funext c
    exact (Finset.notMem_empty _ c.property).elim
  · funext ⟨s, _⟩
    cases s <;> exact Subsingleton.elim (α := Unit) _ _

omit [Fintype I] [Fintype K] in
private theorem readValue_inj {edges : Addresses I K} (q q' : (readLayer p edges).Index)
    (h : readValue p q = readValue p q') : q = q' := by
  apply Prod.ext
  · funext c
    exact (Finset.notMem_empty _ c.property).elim
  · funext ⟨s, _⟩
    cases s with
    | inl i => exact Subsingleton.elim (α := Unit) _ _
    | inr k => exact congrFun h k

/-- Distinct complete records label distinct physical branches. -/
noncomputable def outcomeEquiv (edges : Addresses I K) (ks : List K) :
    (schedule p edges ks).Index ≃ Record K p where
  toFun := outcome p edges ks
  invFun := selected p edges ks
  right_inv r := by
    simp only [outcome, selected, Equiv.apply_symm_apply]
    rfl
  left_inv q := by
    have hr : outcome p edges ks (selected p edges ks (outcome p edges ks q)) =
        outcome p edges ks q := by
      simp only [outcome, selected, Equiv.apply_symm_apply]
      rfl
    have hopen (a b : (openProbe p edges ks).Index) : a = b := by
      let e := (Circuit.ofLayer (freshLayer p edges)).compIndexEquiv (core p edges ks).toCircuit
      apply e.injective
      apply Prod.ext
      · have h (a b : (Circuit.ofLayer (freshLayer p edges)).Index) : a = b := by
          rcases a with ⟨a, u⟩
          rcases b with ⟨b, v⟩
          cases u
          cases v
          rw [freshIndex_eq p a b]
        exact h _ _
      · exact Subsingleton.elim _ _
    have hread (a b : (Circuit.ofLayer (readLayer p edges)).Index)
        (h : readValue p a.1 = readValue p b.1) : a = b := by
      rcases a with ⟨a, u⟩
      rcases b with ⟨b, v⟩
      cases u
      cases v
      rw [readValue_inj p a b h]
    apply ((openProbe p edges ks).compIndexEquiv (Circuit.ofLayer (readLayer p edges))).injective
    exact Prod.ext (hopen _ _) (hread _ _ hr)

private theorem core_kraus (edges : Addresses I K) (ks : List K)
    (q : (core p edges ks).toCircuit.Index) :
    (core p edges ks).toCircuit.kraus KrausGate.ev q = (core p edges ks).op := by
  have hp : (core p edges ks).phase = 1 := by
    clear q
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp [core, addGate, UnitaryCircuit.comp, UnitaryCircuit.adjoint, UnitaryCircuit.gate,
        UnitaryCircuit.ofLayer, ih]
  rw [UnitaryCircuit.kraus_eq_smul_op, hp, star_one, one_smul]

private theorem openProbe_kraus (edges : Addresses I K) (ks : List K)
    (q : (openProbe p edges ks).Index) (y : Packet I K p) (x : Candidate I p) :
    (openProbe p edges ks).kraus KrausGate.ev q y (port p x) =
      (core p edges ks).op y (pack p x 0) := by
  rw [Circuit.kraus_comp, core_kraus, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, freshLayer_kraus, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A physical branch expressed on the unchanged candidate basis. -/
noncomputable def physicalBranch (edges : Addresses I K) (ks : List K)
    (q : (schedule p edges ks).Index) : Matrix (Candidate I p) (Candidate I p) ℂ :=
  fun y x => (schedule p edges ks).kraus KrausGate.ev q (port p y) (port p x)

private theorem physicalBranch_on_record (edges : Addresses I K) (ks : List K)
    (q : (schedule p edges ks).Index) (y x : Candidate I p) :
    physicalBranch p edges ks q y x =
      (core p edges ks).op (pack p y (outcome p edges ks q)) (pack p x 0) := by
  unfold physicalBranch
  rw [Circuit.kraus_comp, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, readLayer_kraus, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, openProbe_kraus, outcome]

/-- Projection onto the candidate words with exactly the reported
differences. -/
noncomputable def branch (edges : Addresses I K) (r : Record K p) :
    Matrix (Candidate I p) (Candidate I p) ℂ :=
  Matrix.diagonal fun x => if diff p edges x = r then 1 else 0

theorem physicalBranch_eq (edges : Addresses I K) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks) (q : (schedule p edges ks).Index) :
    physicalBranch p edges ks q = branch p edges (outcome p edges ks q) := by
  ext y x
  rw [physicalBranch_on_record]
  let r := outcome p edges ks q
  have h := congrFun (core_mulVec p edges ks hn
    (Pi.single (pack p x 0) (1 : ℂ))) (pack p y r)
  rw [mulVec_single_one] at h
  change (core p edges ks).op (pack p y r) (pack p x 0) = _ at h
  rw [h, branch, diagonal_apply]
  have hp : before p edges ks.toFinset (pack p y r) = pack p y (r - diff p edges y) := by
    funext s
    cases s with
    | inl i => rfl
    | inr k => simp [before, pack, hall]
  rw [hp, Pi.single_apply]
  simp only [pack_inj, sub_eq_zero]
  by_cases he : y = x
  · subst x
    simp [r, eq_comm]
  · simp [he]

theorem selectedBranch_eq (edges : Addresses I K) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks) (r : Record K p) :
    physicalBranch p edges ks (selected p edges ks r) = branch p edges r := by
  rw [physicalBranch_eq p edges ks hn hall]
  exact congrArg (branch p edges) ((outcomeEquiv p edges ks).apply_symm_apply r)

end FTQCLean.AharonovBenOr.Cat.Equality
