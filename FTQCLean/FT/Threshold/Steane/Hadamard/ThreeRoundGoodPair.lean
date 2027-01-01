/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Hadamard.ThreeRoundWitness

/-!
# From unflagged physical supports to the joint Hadamard branch

The same two flags used for the stochastic bound classify the physical supports
of the good circuit. A shared fault leaves both outer arms ideal. Otherwise
each outer arm contains at most one fault and the shared EC is ideal.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.HadamardRect

namespace Steane713.Syndrome.Layout.ThreeRound.Hadamard

private theorem physical_counts (Φ : Finset PairSite) :
    (Φ ∩ fullLeft).card = Φ.toLeft.card + Φ.toRight.toLeft.card ∧
    (Φ ∩ fullRight).card = Φ.toRight.toLeft.card + Φ.toRight.toRight.card := by
  have left : Φ ∩ fullLeft = Φ.toLeft.disjSum (Φ.toRight.toLeft.disjSum (∅ : Finset ArmSite)) := by
    ext (i | (i | i)) <;> simp [fullLeft, outerLeft, middleEC, sharedAt, Function.Embedding.trans]
  have right : Φ ∩ fullRight = (∅ : Finset ArmSite).disjSum Φ.toRight := by
    ext (i | i) <;> simp [fullRight]
  simp [left, right, card_toLeft_add_card_toRight]

private theorem no_flags (Φ : Finset PairSite) : bad Φ = ∅ ↔
    Φ.toLeft.card + Φ.toRight.toLeft.card ≤ 1 ∧
    Φ.toRight.toLeft.card + Φ.toRight.toRight.card ≤ 1 := by
  have ⟨hl,hr⟩ := physical_counts Φ
  constructor
  · intro h
    have good (b : Bool) : ¬ overloaded Φ (retained Φ b) := fun hb => by
      simpa [h] using (mem_bad Φ b).mpr hb
    have hR : ¬ overloaded Φ fullRight := good true
    have hL : ¬ overloaded Φ fullLeft := by simpa [retained, hR] using good false
    simp only [overloaded, hl, hr] at hR hL
    omega
  · rintro ⟨hL,hR⟩
    have nr : ¬ overloaded Φ fullRight := by simp only [overloaded, hr]; omega
    have nl : ¬ overloaded Φ fullLeft := by simp only [overloaded, hl]; omega
    ext b
    cases b <;> simp [retained, nr, nl]

inductive GoodPath
  | separate (left right : Option ArmSite)
  | shared (site : Address)

def GoodPath.sites : GoodPath → Finset PairSite
  | .separate l r => l.toFinset.disjSum ((∅ : Finset Address).disjSum r.toFinset)
  | .shared i => {sharedAt i}

private theorem optional {X : Type*} (s : Finset X) (h : s.card ≤ 1) :
    ∃ i : Option X, i.toFinset = s := by
  by_cases hz : s = ∅
  · exact ⟨none, hz.symm⟩
  · obtain ⟨x, hx⟩ := card_eq_one.mp (show s.card = 1 by
      have := card_pos.mpr (ne_empty_iff_nonempty.mp hz)
      omega)
    exact ⟨some x, hx.symm⟩

/-- Every unflagged fault set has exactly one of the hardware shapes used in the
branch proof, and conversely every such shape leaves both rectangles good. -/
theorem good_iff (Φ : Finset PairSite) : bad Φ = ∅ ↔ ∃ p : GoodPath, p.sites = Φ := by
  rw [no_flags]
  constructor
  · rintro ⟨hl,hr⟩
    have parts : Φ.toLeft.disjSum (Φ.toRight.toLeft.disjSum Φ.toRight.toRight) = Φ := by
      rw [toLeft_disjSum_toRight, toLeft_disjSum_toRight]
    by_cases h : Φ.toRight.toLeft = ∅
    · obtain ⟨l,el⟩ := optional Φ.toLeft (by omega)
      obtain ⟨r,er⟩ := optional Φ.toRight.toRight (by omega)
      refine ⟨.separate l r, ?_⟩
      simpa only [GoodPath.sites, el, er, h] using parts
    · have hm := card_pos.mpr (ne_empty_iff_nonempty.mp h)
      obtain ⟨i,ei⟩ := card_eq_one.mp (show Φ.toRight.toLeft.card = 1 by omega)
      have el : Φ.toLeft = ∅ := card_eq_zero.mp (by omega)
      have er : Φ.toRight.toRight = ∅ := card_eq_zero.mp (by omega)
      refine ⟨.shared i, ?_⟩
      rw [el,er,ei] at parts
      rw [← parts]
      ext (j | (j | j)) <;> simp [GoodPath.sites, sharedAt]
  · rintro ⟨p,rfl⟩
    cases p with
    | separate l r =>
      simp only [GoodPath.sites, toLeft_disjSum, toRight_disjSum, card_empty, add_zero, zero_add]
      cases l <;> cases r <;> simp
    | shared i =>
      have eq : (GoodPath.shared i).sites =
          (∅ : Finset ArmSite).disjSum (({i} : Finset Address).disjSum (∅ : Finset ArmSite)) := by
        ext (j | (j | j)) <;> simp [GoodPath.sites, sharedAt]
      rw [eq]
      simp only [toLeft_disjSum, toRight_disjSum, card_empty, card_singleton, add_zero, zero_add,
        le_refl, and_self]

def PairSite.Error : PairSite → Type
  | .inl i => i.Error
  | .inr i => i.Error

def selectedArm (F : (i : ArmSite) → i.Error) : Option ArmSite → Arm
  | none => .ec .ideal
  | some i => i.fault (F i)

/-- The operator at a physical address stays at that address when a good support
is assembled into a branch. The middle EC is present in both cases. -/
noncomputable def GoodPath.run (p : GoodPath) (F : (i : PairSite) → i.Error)
    (l m r : Transcript) : Ket →ₗ[ℂ] Ket := match p with
  | .separate x y => adjacent (selectedArm (fun i => F (.inl i)) x) .ideal
      (selectedArm (fun i => F (.inr (.inr i))) y) l m r
  | .shared i => adjacent (.ec .ideal) (.fault i.1 i.2.1 i.2.2 (F (sharedAt i)))
      (.ec .ideal) l m r

/-- If the successor is flagged and the predecessor is good, the retained prefix
really contains at most one physical fault. Any linear realization of the entire
successor, even with multiple faults, receives the unrecovered residual ket. -/
theorem flagged_successor_replacement (Φ : Finset PairSite) (hr : true ∈ bad Φ)
    (hl : false ∉ bad Φ) :
    ∃ i : Option ArmSite, i.toFinset = Φ.toLeft ∧
      ∀ (F : (j : PairSite) → j.Error) (l : Transcript), ∃ a : Shift → ℂ,
        ∀ (next : Ket →ₗ[ℂ] Ket) ψ, ψ ∈ code.codeSpace →
          next ((selectedArm (fun j => F (.inl j)) i).prefix l ψ) =
            ∑ e, a e • next (act e.pauli (H *ᵥ ψ)) := by
  have over : overloaded Φ fullRight := (mem_bad Φ true).mp hr
  have safe : ¬ overloaded Φ outerLeft := by simpa [retained, over] using hl
  have eq : Φ ∩ outerLeft = Φ.toLeft.disjSum (∅ : Finset RightSite) := by
    ext (x | x) <;> simp [outerLeft]
  simp only [overloaded, eq, card_disjSum, card_empty, add_zero] at safe
  obtain ⟨i,hi⟩ := optional Φ.toLeft (by omega)
  exact ⟨i,hi,fun F l => truncate_before (V := Ket) (selectedArm (fun j => F (.inl j)) i) l⟩

/-- From an actual unflagged support and its local matrices to one residual
operator on the encoded double Hadamard. The coefficients are common to every
logical superposition and depend on the entire fixed physical transcript. -/
theorem good_replacement (Φ : Finset PairSite) (h : bad Φ = ∅) :
    ∃ p : GoodPath, p.sites = Φ ∧ ∀ (F : (i : PairSite) → i.Error) (l m r : Transcript),
      ∃ a : Shift → ℂ, ∀ ψ ∈ code.codeSpace,
        p.run F l m r ψ = ∑ e, a e • act e.pauli (H *ᵥ (H *ᵥ ψ)) := by
  obtain ⟨p,hp⟩ := (good_iff Φ).mp h
  refine ⟨p,hp,fun F l m r => ?_⟩
  cases p with
  | separate x y =>
    obtain ⟨k,a,ha⟩ := separate_replacement (selectedArm (fun i => F (.inl i)) x)
      (selectedArm (fun i => F (.inr (.inr i))) y) l m r
    refine ⟨fun e => k * a e, fun ψ hψ => ?_⟩
    rw [GoodPath.run, ha ψ hψ, Finset.smul_sum]
    simp only [smul_smul]
  | shared i =>
    let c := Circuit.fault i.1 i.2.1 i.2.2 (F (sharedAt i))
    let P := (Arm.ec .ideal).prefix l
    obtain ⟨k,hk⟩ := uniform_scalar P (fun ψ hψ => ideal_prefix_corrects l hψ (self_mem ψ))
    let L := ((Arm.ec .ideal).suffix r).comp (m.branch c)
    have near (ψ : Ket) (hψ : ψ ∈ code.codeSpace) : L ψ ∈ errorSpan (H *ᵥ ψ) := by
      change r.branch .ideal (H *ᵥ m.branch c ψ) ∈ _
      apply (Submodule.span_singleton_le_iff_mem (H *ᵥ ψ) _).mpr (self_mem _)
      exact r.corrects (hadamard_encoded hψ) (hadamard_preserves_errors (m.clean c hψ))
    obtain ⟨a,ha⟩ := common_error L near
    refine ⟨fun e => k*a e, fun ψ hψ => ?_⟩
    change L (P ψ) = _
    rw [hk ψ hψ, map_smul, ha _ (hadamard_encoded hψ), Finset.smul_sum]
    simp only [smul_smul]

end Steane713.Syndrome.Layout.ThreeRound.Hadamard
