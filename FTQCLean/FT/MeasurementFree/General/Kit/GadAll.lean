/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.Gad
/-!
# Every location of a circuit without measurement has a gadget (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291). For every kit with measurements the gadgets
`MeasKit.gadBody` without measurement satisfy the GPP and the GCP on runs, for every location of a
circuit with classical wires (`MeasKit.runsOK_gadBody`): `CNOT`, `H`, powers of the phase gate,
preparations of `|0⟩` and of the magic state `T|+⟩`, Pauli and phase gates controlled by bits,
copies of qubits onto bits, reversible gates on bits, resets, and waiting qubits and bits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun KitCode MFGad

namespace MeasKit

variable {t : ℕ} (K : MeasKit t) {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool}

/-- A reversible gate on bits. -/
theorem isBitGate_bgate {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] {qw : A ↪ V}
    {S : Finset V} (π : Equiv.Perm (Lab S)) (hq : ∀ a, qw a ∉ S) :
    IsBitGate qw (WLoc.bgate S π) (bgMap S π) where
  off := hq
  step _ hz hz₁ h := bsl_bgate hq π hz hz₁ h
  on {z y} h v hv := by
    rw [bgMap, bgMap, show labOf S z = labOf S y from labOf_eq_labOf_iff.2 h, h v hv]
  out _ _ hv := ite_eq_right hv

omit [Fintype W] in
/-- The two qubits of a pair. -/
theorem pair_eq_univ (a b : W) :
    ({⟨a, mem_insert_self a {b}⟩, ⟨b, mem_insert_of_mem (mem_singleton_self b)⟩} :
      Finset {w // w ∈ ({a, b} : Finset W)}) = univ := by
  refine eq_univ_iff_forall.2 fun w => ?_
  rcases mem_insert.1 w.property with h | h
  · exact mem_insert.2 (Or.inl (Subtype.ext h))
  · exact mem_insert_of_mem (mem_singleton.2 (Subtype.ext (mem_singleton.1 h)))

omit [Fintype W] in
/-- The gadget of the preparation of a magic state. -/
theorem gadBody_prepT (q : W) : K.gadBody (MFGad.prepT q) =
    K.runs {q} ∅ q (.prepT ⟨q, mem_singleton_self _⟩) := by
  have h : ∃ a, WLoc.prep {q} (MFGad.tState q) = MFGad.prepT a := ⟨q, rfl⟩
  have h1 : ∀ a, a = q → K.runs {a} ∅ a (.prepT ⟨a, mem_singleton_self _⟩) =
      K.runs {q} ∅ q (.prepT ⟨q, mem_singleton_self _⟩) := by
    rintro _ rfl
    rfl
  exact (dite_eq_left h).trans (h1 _ (prepT_injective h.choose_spec).symm)

/-- The preparation of `|0⟩` as a location of a circuit. -/
theorem prep_eq_prep0 {W : Type} {S : Finset W} {ζ : Lab S → ℂ} {q : W} (hS : S = {q})
    (hζ : ∀ s, ζ s = if s.val q = 0 then 1 else 0) : WLoc.prep S ζ = MFGad.prep0 q := by
  subst hS
  exact congrArg (WLoc.prep {q}) (funext hζ)

/-- The gadget of the preparation of `|0⟩`. -/
theorem gadBody_prep0 {q : W} (hq : MFGad.prep0 q ∈ mfDom bit) : K.gadBody (MFGad.prep0 q) =
    K.runs {q} ∅ q (.prep0 ⟨q, mem_singleton_self _⟩) := by
  have h : ¬∃ a, MFGad.prep0 q = MFGad.prepT a := fun ⟨a, ha⟩ =>
    prepT_notMem_mfDom bit a (ha ▸ hq)
  have h1 : ∀ a, a = q → K.runs {a} ∅ a (.prep0 ⟨a, mem_singleton_self _⟩) =
      K.runs {q} ∅ q (.prep0 ⟨q, mem_singleton_self _⟩) := by
    rintro _ rfl
    rfl
  have h2 : ({q} : Finset W).Nonempty := singleton_nonempty q
  exact (dite_eq_right h).trans ((dite_eq_left h2).trans
    (h1 _ (mem_singleton.1 h2.choose_spec)))

/-- **The gadget of every location satisfies the GPP and the GCP on runs** with at most `t`
faults, that of the preparation of a magic state without fault (Gottesman, Section 15.3.1,
Definitions 10.10, 10.11). -/
theorem runsOK_gadBody {k : WLoc W} (hk : k ∈ mfDomT bit) {m : ℕ}
    (hT : k ∈ (tFr : Set (WLoc W)) → m = 0) :
    ∃ (qs : Finset W) (hqs : qs ⊆ k.supp), (∀ w ∈ k.supp, bit w = false ↔ w ∈ qs) ∧
      RunsOK (cpB K.L) K.code bit K.pass t m k hqs (K.gadBody k) := by
  have hft : true ≠ false := Bool.false_ne_true.symm
  rcases hk with ⟨hk, hp⟩ | ⟨a, ha, rfl⟩
  · cases k with
    | idle S => exact ⟨S, subset_rfl, fun w hw => iff_of_true (hk w hw) hw, K.runsOK_idle hk⟩
    | hold S =>
      refine ⟨∅, empty_subset _, fun w hw => iff_of_false
        (fun h => hft ((hk w hw).symm.trans h)) (notMem_empty _), ?_⟩
      refine K.runsOK_bits (k₀ := .hold S) (f₀ := id) hk (fun h => h) (isReal_hold hk)
        (g := fun i => (WLoc.hold S).map (wx (.inr (.inl i)))) (fun i => rfl) (f := fun _ => id)
        (fun i => isBitGate_hold fun p => absurd p.1.property (notMem_empty _))
        fun _ _ _ _ => rfl
    | cnot a b =>
      have hb : ∀ w ∈ (WLoc.cnot a b).supp, bit w = false := fun w hw => by
        rcases mem_insert.1 hw with rfl | hw
        · exact hk.2.1
        · rw [mem_singleton.1 hw]; exact hk.2.2
      exact ⟨{a, b}, subset_rfl, fun w hw => iff_of_true (hb w hw) hw,
        K.runsOK_runs (k₀ := .cnot a b) subset_rfl (empty_subset _)
          (disjoint_empty_right _) (fun w hw h => absurd ((hb w hw).symm.trans h) hft.symm)
          (fun w hw => absurd hw (notMem_empty _))
          (k := .cnot ⟨a, _⟩ ⟨b, _⟩) (fun h => hk.1 (congrArg Subtype.val h)) (fun _ => nofun)
          (pair_eq_univ a b) (fun ⟨_, h⟩ => nomatch h) fun l o M hM => isReal_cnot hk _ l hM⟩
    | had a =>
      have hb : ∀ w ∈ (WLoc.had a).supp, bit w = false := fun w hw => by
        rw [mem_singleton.1 hw]; exact hk
      exact ⟨{a}, subset_rfl, fun w hw => iff_of_true (hb w hw) hw,
        K.runsOK_runs (k₀ := .had a) subset_rfl (empty_subset _)
          (disjoint_empty_right _) (fun w hw h => absurd ((hb w hw).symm.trans h) hft.symm)
          (fun w hw => absurd hw (notMem_empty _))
          (k := .had ⟨a, _⟩) trivial (fun _ => nofun) (singleton_eq_univ a)
          (fun ⟨_, h⟩ => nomatch h) fun l o M hM => isReal_had hk _ l hM⟩
    | prep S ζ =>
      obtain ⟨q, rfl, hζ⟩ := hp S ζ rfl
      have he := prep_eq_prep0 rfl hζ
      have hb : ∀ w ∈ (WLoc.prep {q} ζ).supp, bit w = false := hk.1
      have hq : MFGad.prep0 q ∈ mfDom bit := he ▸ ⟨hk, hp⟩
      refine ⟨{q}, subset_rfl, fun w hw => iff_of_true (hb w hw) hw, ?_⟩
      rw [show K.gadBody (WLoc.prep {q} ζ) = _ from
        (congrArg K.gadBody he).trans (K.gadBody_prep0 hq)]
      refine K.runsOK_runs (k₀ := .prep {q} ζ) subset_rfl (empty_subset _)
          (disjoint_empty_right _) (fun w hw h => absurd ((hb w hw).symm.trans h) hft.symm)
          (fun w hw => absurd hw (notMem_empty _))
          (k := .prep0 ⟨q, _⟩) trivial (fun _ => nofun) (singleton_eq_univ q)
          (fun ⟨_, h⟩ => nomatch h) ?_
      rintro l o M ⟨r, ⟨-, x, rfl⟩, -⟩
      exact isReal_prep hζ (hb q (mem_singleton_self q)) x l
    | reset c =>
      have hb : ∀ w ∈ (WLoc.reset c).supp, bit w = true := fun w hw => by
        rw [mem_singleton.1 hw]; exact hk
      refine ⟨∅, empty_subset _, fun w hw => iff_of_false
        (fun h => hft ((hb w hw).symm.trans h)) (notMem_empty _), ?_⟩
      refine K.runsOK_bits (k₀ := .reset c) (f₀ := fun σ => Function.update σ c 0) hb
        (fun {z y} _ w hw => ?_) (isReal_reset hk)
        (g := fun i => (WLoc.reset c).map (wx (.inr (.inl i)))) (fun i => ?_)
        (f := fun i σ => Function.update σ (c, .inr (.inl i)) 0)
        (fun i => isBitGate_reset fun p => absurd p.1.property (notMem_empty _))
        fun i z w hw => ?_
      · rw [mem_singleton.1 hw, Function.update_self, Function.update_self]
      · exact (map_singleton _ _).symm
      · rw [mem_singleton.1 hw, Function.update_self, Function.update_self]
    | copy q c =>
      refine ⟨{q}, singleton_subset_iff.2 (mem_insert_self _ _), fun w hw => ?_,
        K.runsOK_copy hk⟩
      rcases mem_insert.1 hw with rfl | hw
      · exact iff_of_true hk.1 (mem_singleton_self _)
      · rw [mem_singleton.1 hw]
        refine iff_of_false (fun h => hft (hk.2.symm.trans h)) fun h => ?_
        have h' := hk.2
        rw [mem_singleton.1 h, hk.1] at h'
        exact hft.symm h'
    | bgate S g =>
      refine ⟨∅, empty_subset _, fun w hw => iff_of_false
        (fun h => hft ((hk w hw).symm.trans h)) (notMem_empty _), ?_⟩
      refine K.runsOK_bits (k₀ := .bgate S g) (f₀ := bgMap S g) hk
        (fun {z y} h w hw => ?_) (isReal_bgate hk)
        (g := fun i => (WLoc.bgate S g).map (wx (.inr (.inl i)))) (fun i => rfl)
        (f := fun i => bgMap (S.map (wx (Y := K.X) (.inr (.inl i))))
          ((labEquiv (wx (Y := K.X) (.inr (.inl i))) S).permCongr g))
        (fun i => isBitGate_bgate _ fun p => absurd p.1.property (notMem_empty _))
        fun i z w _ => congrFun (bgMap_comp (wx (Y := K.X) (.inr (.inl i))) S g z) w
      exact (isBitGate_bgate (qw := Function.Embedding.ofIsEmpty (α := Empty)) g
        fun p => p.elim).on h w hw
    | cpauli S q a b =>
      have hqS : q ∉ S := fun h => hft ((hk.1 q h).symm.trans hk.2)
      have hb : ∀ w ∈ (WLoc.cpauli S q a b).supp, bit w = true → w ∈ S := fun w hw h => by
        refine (mem_insert.1 hw).resolve_left fun h' => ?_
        rw [h', hk.2] at h
        exact hft h.symm
      refine ⟨{q}, singleton_subset_iff.2 (mem_insert_self _ _), fun w hw => ?_,
        K.runsOK_runs (k₀ := .cpauli S q a b) _ (subset_insert _ _)
          (disjoint_singleton_left.2 hqS) hb hk.1 (k := .pauli ⟨q, _⟩ _ _) trivial
          (fun _ => nofun) (singleton_eq_univ q) (fun ⟨_, h⟩ => nomatch h)
          fun l o M hM => isReal_cpauli hk l hM⟩
      rcases mem_insert.1 hw with rfl | hw
      · exact iff_of_true hk.2 (mem_singleton_self _)
      · exact iff_of_false (fun h => hft ((hk.1 w hw).symm.trans h))
          fun h => hqS (mem_singleton.1 h ▸ hw)
    | cphase c q j =>
      cases c with
      | none =>
        have hb : ∀ w ∈ (WLoc.cphase none q j).supp, bit w = false := fun w hw => by
          rw [mem_singleton.1 hw]; exact hk.2
        exact ⟨{q}, singleton_subset_iff.2 (mem_insert_self _ _),
          fun w hw => iff_of_true (hb w hw) hw,
          K.runsOK_runs (k₀ := .cphase none q j) _ (empty_subset _)
            (disjoint_empty_right _) (fun w hw h => absurd ((hb w hw).symm.trans h) hft.symm)
            (fun w hw => absurd hw (notMem_empty _)) (k := .phase ⟨q, _⟩ j) trivial
            (fun _ => nofun) (singleton_eq_univ q) (fun ⟨_, h⟩ => nomatch h)
            fun l o M hM => isReal_phase hk _ l hM⟩
      | some c =>
        have hc : bit c = true := hk.1 c (mem_singleton_self _)
        have hcq : q ≠ c := fun h => hft (hc.symm.trans (h ▸ hk.2))
        have hb : ∀ w ∈ (WLoc.cphase (some c) q j).supp, bit w = true → w ∈ ({c} : Finset W) :=
          fun w hw h => by
            refine (mem_insert.1 hw).resolve_left fun h' => ?_
            rw [h', hk.2] at h
            exact hft h.symm
        refine ⟨{q}, singleton_subset_iff.2 (mem_insert_self _ _), fun w hw => ?_,
          K.runsOK_runs (k₀ := .cphase (some c) q j) _ (subset_insert _ _)
            (disjoint_singleton.2 hcq) hb hk.1 (k := .cphase ⟨c, _⟩ ⟨q, _⟩ j) trivial
            (fun _ => nofun) (singleton_eq_univ q) (fun ⟨_, h⟩ => nomatch h)
            fun l o M hM => isReal_cphase hk l hM⟩
        rcases mem_insert.1 hw with rfl | hw
        · exact iff_of_true hk.2 (mem_singleton_self _)
        · rw [mem_singleton.1 hw]
          exact iff_of_false (fun h => hft (hc.symm.trans h))
            fun h => hcq (mem_singleton.1 h).symm
  · have hb : ∀ w ∈ (MFGad.prepT a).supp, bit w = false := fun w hw => by
      rw [mem_singleton.1 hw]; exact ha
    refine ⟨{a}, subset_rfl, fun w hw => iff_of_true (hb w hw) hw, ?_⟩
    rw [K.gadBody_prepT]
    refine K.runsOK_runs (k₀ := MFGad.prepT a) subset_rfl (empty_subset _)
        (disjoint_empty_right _) (fun w hw h => absurd ((hb w hw).symm.trans h) hft.symm)
        (fun w hw => absurd hw (notMem_empty _))
        (k := .prepT ⟨a, _⟩) trivial (fun _ => nofun) (singleton_eq_univ a)
        (fun _ => ⟨hT (prepT_mem_tFr a), rfl⟩) ?_
    rintro l o M ⟨r, ⟨-, x, rfl⟩, -⟩
    exact isReal_prep (ζ := MFGad.tState a) (ψ := MLoc.tAmp) (fun _ => rfl) ha x l

end MeasKit

end HilbertMB
