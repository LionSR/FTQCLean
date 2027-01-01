/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Measured.Gadgets
/-!
# Ideal logical operators as Kraus operators (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291). A location of a circuit with classical wires acts on
its qubits, for given values of its bits, as the ideal logical operator of a location of a
program with measurements: every such operator is a Kraus operator of the location
(`KitCode.IsReal`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun KitCode

namespace KitCode

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The entries of a gate reading wires. -/
theorem labFam_op_apply (U : Matrix (W → F2) (W → F2) ℂ) (D : Finset W) (g : Lab D)
    (σ τ : W → F2) : (labFam U D).op g σ τ = if labOf D τ = g then U σ τ else 0 := by
  change (U * projOn D g) σ τ = _
  rw [projOn, mul_diagonal, mul_ite, mul_one, mul_zero]

omit [Fintype W] in
/-- A configuration extended by `0` on its own wires. -/
theorem ext0_apply {S : Finset W} (σ : {w // w ∈ S} → F2) {w : W} (h : w ∈ S) :
    ext0 σ w = σ ⟨w, h⟩ :=
  dite_eq_left h

omit [Fintype W] in
/-- A configuration extended by `0` on the other wires. -/
theorem ext0_of_notMem {S : Finset W} (σ : {w // w ∈ S} → F2) {w : W} (h : w ∉ S) :
    ext0 σ w = 0 :=
  dite_eq_right h

variable {bit : W → Bool} {k : WLoc W} {qs D : Finset W}

/-- **A gate that acts on the qubits `qs` as `M` for the value `l` of the bits `D` it reads**
has `M` as a Kraus operator between `l` and `l`. -/
theorem isReal_of_labFam (hqs : qs ⊆ k.supp) (hD : D ⊆ k.supp)
    (hb : ∀ w ∈ k.supp, bit w = true ↔ w ∈ D) (hc : ∀ w ∈ k.supp, w ∉ D → w ∈ qs)
    (hd : Disjoint qs D) {U : Matrix (W → F2) (W → F2) ℂ} {l : {w // w ∈ k.supp} → F2}
    {M : Matrix ({w // w ∈ qs} → F2) ({w // w ∈ qs} → F2) ℂ}
    (hk : ∃ g : (resFam k).idx, ∀ x' x, (resFam k).op g x' x =
      (labFam U D).op (labOf D (ext0 l)) (ext0 x') (ext0 x))
    (hU : ∀ σ τ : W → F2, (∀ w ∈ D, τ w = ext0 l w) → U σ τ =
      if ∀ w, w ∉ qs → σ w = τ w then M (fun b => σ b.val) (fun b => τ b.val) else 0) :
    IsReal bit hqs (resFam k) l l M := by
  obtain ⟨g, hg⟩ := hk
  refine ⟨g, fun x' x => ?_⟩
  rw [hg, labFam_op_apply]
  by_cases h1 : ∀ w ∈ D, ext0 x w = ext0 l w
  · rw [ite_eq_left (labOf_eq_labOf_iff.2 h1), hU _ _ h1]
    refine ite_congr (propext ⟨fun h w hw => ?_, fun h w hw => ?_⟩) (fun _ => ?_) fun _ => rfl
    · have hwD := (hb _ w.property).1 hw
      have h2 := h1 w.val hwD
      have h3 := h w.val fun hq => disjoint_left.1 hd hq hwD
      rw [ext0_apply x w.property, ext0_apply l w.property] at h2
      rw [ext0_apply x' w.property, ext0_apply x w.property] at h3
      exact ⟨h3.trans h2, h2⟩
    · by_cases hS : w ∈ k.supp
      · have hwD : w ∈ D := by
          by_contra hn
          exact hw (hc w hS hn)
        have h2 := h ⟨w, hS⟩ ((hb _ hS).2 hwD)
        rw [ext0_apply x' hS, ext0_apply x hS, h2.1, h2.2]
      · rw [ext0, ext0, dite_eq_right hS, dite_eq_right hS]
    · congr 1 <;> funext b
      · exact ext0_apply x' (hqs b.property)
      · exact ext0_apply x (hqs b.property)
  · rw [ite_eq_right fun h => h1 (labOf_eq_labOf_iff.1 h)]
    refine (ite_eq_right fun h => h1 fun w hw => ?_).symm
    rw [ext0_apply x (hD hw), ext0_apply l (hD hw)]
    exact (h ⟨w, hD hw⟩ ((hb _ (hD hw)).2 hw)).2

/-- An operator on one qubit, on the register of this qubit. -/
theorem on1_singleton_apply {W : Type} [DecidableEq W] {q : W} (e : Matrix F2 F2 ℂ)
    (x' x : {w // w ∈ ({q} : Finset W)} → F2) :
    on1 (⟨q, mem_singleton_self q⟩ : {w // w ∈ ({q} : Finset W)}) e x' x =
      e (x' ⟨q, mem_singleton_self q⟩) (x ⟨q, mem_singleton_self q⟩) :=
  ite_eq_left fun w hw => absurd (Subtype.ext (mem_singleton.1 w.property)) hw

/-- An operator on one qubit, among the operators on this qubit. -/
theorem on1_eq_ite {q : W} (e : Matrix F2 F2 ℂ) (σ τ : W → F2) :
    (if ∀ w, w ≠ q → σ w = τ w then e (σ q) (τ q) else 0) =
      if ∀ w, w ∉ ({q} : Finset W) → σ w = τ w then
        on1 (⟨q, mem_singleton_self q⟩ : {w // w ∈ ({q} : Finset W)}) e (fun b => σ b.val)
          (fun b => τ b.val) else 0 := by
  rw [on1_singleton_apply]
  simp only [mem_singleton]

/-- **The `CNOT` gate.** -/
theorem isReal_cnot {a b : W} (hk : (WLoc.cnot a b).Ok bit) (θ : {w // w ∈ (∅ : Finset W)} → F2)
    {o : F2} (l : {w // w ∈ (WLoc.cnot a b).supp} → F2)
    {M : Matrix ({w // w ∈ ({a, b} : Finset W)} → F2) ({w // w ∈ ({a, b} : Finset W)} → F2) ℂ}
    (hM : M ∈ (MLoc.cnot ⟨a, mem_insert_self _ _⟩
      ⟨b, mem_insert_of_mem (mem_singleton_self _)⟩).logSet θ o) :
    IsReal (S := (WLoc.cnot a b).supp) bit subset_rfl (resFam (WLoc.cnot a b)) l l M := by
  obtain ⟨r, ⟨-, rfl⟩, -⟩ := hM
  refine isReal_of_labFam (k := WLoc.cnot a b) (qs := {a, b}) (D := ∅) subset_rfl
    (empty_subset _) (fun w hw => ?_)
    (fun w hw _ => hw) (disjoint_empty_right _) ⟨labOf ∅ (ext0 l), fun _ _ => rfl⟩
    fun σ τ _ => ?_
  · refine iff_of_false ?_ (notMem_empty _)
    rcases mem_insert.1 hw with rfl | hw
    · rw [hk.2.1]; exact Bool.false_ne_true
    · rw [mem_singleton.1 hw, hk.2.2]; exact Bool.false_ne_true
  · refine (DepthOne.permM_apply _ _ _).trans ?_
    by_cases h : ∀ w, w ∉ ({a, b} : Finset W) → σ w = τ w
    · refine Eq.trans ?_ (ite_eq_left h).symm
      refine Eq.trans ?_ (DepthOne.permM_apply _ _ _).symm
      refine ite_congr (propext ⟨fun h' => ?_, fun h' => funext fun w => ?_⟩) (fun _ => rfl)
        fun _ => rfl
      · rw [h']
        exact cnotMap_comp (Function.Embedding.subtype _) ⟨a, _⟩ ⟨b, _⟩ τ
      · have hb : b ∈ ({a, b} : Finset W) := mem_insert_of_mem (mem_singleton_self _)
        by_cases hw : w ∈ ({a, b} : Finset W)
        · have h2 := cnotMap_comp (Function.Embedding.subtype (· ∈ ({a, b} : Finset W)))
            ⟨a, mem_insert_self _ _⟩ ⟨b, mem_insert_of_mem (mem_singleton_self _)⟩ τ
          exact (congrFun h' ⟨w, hw⟩).trans (congrFun h2 ⟨w, hw⟩).symm
        · rw [h w hw]
          exact (Function.update_of_ne (ne_of_mem_of_not_mem hb hw).symm _ _).symm
    · refine (ite_eq_right fun h' => h fun w hw => ?_).trans (ite_eq_right h).symm
      rw [h']
      have hb : b ∈ ({a, b} : Finset W) := mem_insert_of_mem (mem_singleton_self _)
      exact Function.update_of_ne (ne_of_mem_of_not_mem hb hw).symm _ _

/-- **The Hadamard gate.** -/
theorem isReal_had {a : W} (hk : (WLoc.had a).Ok bit) (θ : {w // w ∈ (∅ : Finset W)} → F2)
    {o : F2} (l : {w // w ∈ (WLoc.had a).supp} → F2)
    {M : Matrix ({w // w ∈ ({a} : Finset W)} → F2) ({w // w ∈ ({a} : Finset W)} → F2) ℂ}
    (hM : M ∈ (MLoc.had ⟨a, mem_singleton_self _⟩).logSet θ o) :
    IsReal (S := (WLoc.had a).supp) bit subset_rfl (resFam (WLoc.had a)) l l M := by
  obtain ⟨r, ⟨-, rfl⟩, -⟩ := hM
  refine isReal_of_labFam (D := ∅) subset_rfl (empty_subset _) (fun w hw => ?_)
    (fun w hw _ => hw) (disjoint_empty_right _) ⟨labOf ∅ (ext0 l), fun _ _ => rfl⟩
    fun σ τ _ => on1_eq_ite hadM σ τ
  refine iff_of_false ?_ (notMem_empty _)
  rw [mem_singleton.1 hw, show bit a = false from hk]
  exact Bool.false_ne_true

/-- **The Pauli gate controlled by bits.** -/
theorem isReal_cpauli {S : Finset W} {q : W} {a b : Lab S → F2}
    (hk : (WLoc.cpauli S q a b).Ok bit) {o : F2} (l : {w // w ∈ (WLoc.cpauli S q a b).supp} → F2)
    {M : Matrix ({w // w ∈ ({q} : Finset W)} → F2) ({w // w ∈ ({q} : Finset W)} → F2) ℂ}
    (hM : M ∈ (MLoc.pauli (⟨q, mem_singleton_self _⟩ : {w // w ∈ ({q} : Finset W)})
      (fun _ θ => a (labOf S fun w => if h : w ∈ S then θ ⟨w, h⟩ else 0))
      fun _ θ => b (labOf S fun w => if h : w ∈ S then θ ⟨w, h⟩ else 0)).logSet
        (fun w : {w // w ∈ S} => l ⟨w.val, mem_insert_of_mem w.property⟩) o) :
    IsReal (S := (WLoc.cpauli S q a b).supp) bit
      (singleton_subset_iff.2 (mem_insert_self _ _)) (resFam (WLoc.cpauli S q a b)) l l M := by
  obtain ⟨r, ⟨-, rfl⟩, -⟩ := hM
  have hqS : q ∉ S := fun h => by
    have := hk.1 q h
    rw [hk.2] at this
    exact Bool.false_ne_true this
  refine isReal_of_labFam (D := S) _ (subset_insert _ _) (fun w hw => ⟨fun h => ?_, hk.1 w⟩)
    (fun w hw hn => mem_singleton.2 ((mem_insert.1 hw).resolve_right hn))
    (disjoint_singleton_left.2 hqS) ⟨labOf S (ext0 l), fun _ _ => rfl⟩ fun σ τ hτ => ?_
  · refine (mem_insert.1 hw).resolve_left fun h' => ?_
    rw [h', hk.2] at h
    exact Bool.false_ne_true h
  · have h1 : labOf S τ = labOf S fun w => if h : w ∈ S then
        l ⟨w, mem_insert_of_mem h⟩ else 0 := labOf_eq_labOf_iff.2 fun w hw => by
      rw [hτ w hw, dite_eq_left hw]
      exact ext0_apply l _
    refine Eq.trans ?_ (on1_eq_ite _ σ τ)
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    exact congrArg (fun s => pauli1 (a s) (b s) (σ q) (τ q)) h1

/-- **The power of the phase gate.** -/
theorem isReal_phase {q : W} {j : ZMod 4} (hk : (WLoc.cphase none q j).Ok bit)
    (θ : {w // w ∈ (∅ : Finset W)} → F2) {o : F2}
    (l : {w // w ∈ (WLoc.cphase none q j).supp} → F2)
    {M : Matrix ({w // w ∈ ({q} : Finset W)} → F2) ({w // w ∈ ({q} : Finset W)} → F2) ℂ}
    (hM : M ∈ (MLoc.phase (⟨q, mem_singleton_self _⟩ : {w // w ∈ ({q} : Finset W)}) j).logSet
      θ o) :
    IsReal (S := (WLoc.cphase none q j).supp) bit
      (singleton_subset_iff.2 (mem_insert_self _ _)) (resFam (WLoc.cphase none q j)) l l M := by
  obtain ⟨r, ⟨-, rfl⟩, -⟩ := hM
  refine isReal_of_labFam (k := WLoc.cphase none q j) (qs := {q}) (D := ∅) _
    (empty_subset _) (fun w hw => ?_)
    (fun w hw _ => hw) (disjoint_empty_right _) ⟨labOf ∅ (ext0 l), fun _ _ => rfl⟩
    fun σ τ _ => ?_
  · refine iff_of_false ?_ (notMem_empty _)
    rw [mem_singleton.1 hw, hk.2]
    exact Bool.false_ne_true
  · refine Eq.trans ?_ (on1_eq_ite _ σ τ)
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    exact congrArg (fun i => phaseM i (σ q) (τ q))
      (ite_eq_left fun w hw => absurd hw (notMem_empty w))

/-- **The power of the phase gate controlled by a bit.** -/
theorem isReal_cphase {c q : W} {j : ZMod 4} (hk : (WLoc.cphase (some c) q j).Ok bit) {o : F2}
    (l : {w // w ∈ (WLoc.cphase (some c) q j).supp} → F2)
    {M : Matrix ({w // w ∈ ({q} : Finset W)} → F2) ({w // w ∈ ({q} : Finset W)} → F2) ℂ}
    (hM : M ∈ (MLoc.cphase (⟨c, mem_singleton_self _⟩ : {w // w ∈ ({c} : Finset W)})
      (⟨q, mem_singleton_self _⟩ : {w // w ∈ ({q} : Finset W)}) j).logSet
        (fun w : {w // w ∈ ({c} : Finset W)} => l ⟨w.val, mem_insert_of_mem w.property⟩) o) :
    IsReal (S := (WLoc.cphase (some c) q j).supp) bit (singleton_subset_iff.2 (mem_insert_self _ _))
      (resFam (WLoc.cphase (some c) q j)) l l M := by
  obtain ⟨r, ⟨-, rfl⟩, -⟩ := hM
  have hc : bit c = true := hk.1 c (mem_singleton_self _)
  have hcq : c ≠ q := fun h => by
    rw [h, hk.2] at hc
    exact Bool.false_ne_true hc
  refine isReal_of_labFam (D := {c}) _ (subset_insert _ _) (fun w hw => ⟨fun h => ?_, fun h => ?_⟩)
    (fun w hw hn => mem_singleton.2 ((mem_insert.1 hw).resolve_right hn))
    (disjoint_singleton.2 hcq.symm) ⟨labOf {c} (ext0 l), fun _ _ => rfl⟩ fun σ τ hτ => ?_
  · refine (mem_insert.1 hw).resolve_left fun h' => ?_
    rw [h', hk.2] at h
    exact Bool.false_ne_true h
  · rw [mem_singleton.1 h, hc]
  · refine Eq.trans ?_ (on1_eq_ite _ σ τ)
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    refine congrArg (fun i => phaseM i (σ q) (τ q))
      (ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl)
    have h1 : (labOf (some c).toFinset τ).val c = l ⟨c, mem_insert_of_mem
        (mem_singleton_self _)⟩ := (ite_eq_left (mem_singleton_self c)).trans
      ((hτ c (mem_singleton_self c)).trans (ext0_apply l _))
    refine ⟨fun h => h1.symm.trans (h c (mem_singleton_self c)), fun h w hw => ?_⟩
    rw [mem_singleton.1 hw, h1]
    exact h

/-- **Waiting qubits.** -/
theorem isReal_idle {S : Finset W} (hk : (WLoc.idle S).Ok bit)
    (l : {w // w ∈ (WLoc.idle S).supp} → F2) :
    IsReal (S := (WLoc.idle S).supp) bit subset_rfl (resFam (WLoc.idle S)) l l
      (1 : Matrix ({w // w ∈ S} → F2) ({w // w ∈ S} → F2) ℂ) := by
  refine isReal_of_labFam (k := WLoc.idle S) (qs := S) (D := ∅) subset_rfl (empty_subset _)
    (fun w hw => ?_) (fun w hw _ => hw) (disjoint_empty_right _)
    ⟨labOf ∅ (ext0 l), fun _ _ => rfl⟩ fun σ τ _ => ?_
  · refine iff_of_false ?_ (notMem_empty _)
    rw [hk w hw]
    exact Bool.false_ne_true
  · refine (Matrix.one_apply).trans ?_
    by_cases h : ∀ w, w ∉ S → σ w = τ w
    · refine Eq.trans ?_ (ite_eq_left h).symm
      refine Eq.trans ?_ (Matrix.one_apply).symm
      refine ite_congr (propext ⟨fun h' => by rw [h'], fun h' => funext fun w => ?_⟩)
        (fun _ => rfl) fun _ => rfl
      by_cases hw : w ∈ S
      · exact congrFun h' ⟨w, hw⟩
      · exact h w hw
    · exact (ite_eq_right fun h' => h fun w _ => by rw [h']).trans (ite_eq_right h).symm

/-- **The preparation of a qubit.** -/
theorem isReal_prep {q : W} {ζ : Lab ({q} : Finset W) → ℂ} {ψ : F2 → ℂ}
    (hζ : ∀ s, ζ s = ψ (s.val q)) (hb : bit q = false) (v : F2)
    (l : {w // w ∈ (WLoc.prep {q} ζ).supp} → F2) :
    IsReal (S := (WLoc.prep {q} ζ).supp) bit subset_rfl (resFam (WLoc.prep {q} ζ)) l l
      (on1 (⟨q, mem_singleton_self _⟩ : {w // w ∈ ({q} : Finset W)}) (Matrix.ketbra ψ v)) := by
  have hq := mem_singleton_self q
  refine ⟨labOf {q} fun _ => v, fun x' x => ?_⟩
  refine Eq.trans ?_ (ite_eq_left fun w hw => absurd hw ?_).symm
  swap
  · rw [mem_singleton.1 w.property, hb]
    exact Bool.false_ne_true
  refine Eq.trans ?_ (on1_singleton_apply _ _ _).symm
  change (if (∀ w, w ∉ ({q} : Finset W) → ext0 x' w = ext0 x w) ∧
    labOf {q} (ext0 x) = labOf {q} fun _ => v then ζ (labOf {q} (ext0 x')) else 0) =
      if x ⟨q, hq⟩ = v then ψ (x' ⟨q, hq⟩) else 0
  refine ite_congr (propext ⟨fun h => ?_, fun h => ⟨fun w hw => ?_, ?_⟩⟩) (fun _ => ?_)
    fun _ => rfl
  · exact (ext0_apply x hq).symm.trans (labOf_eq_labOf_iff.1 h.2 q hq)
  · exact (ext0_of_notMem _ hw).trans (ext0_of_notMem _ hw).symm
  · refine labOf_eq_labOf_iff.2 fun w hw => ?_
    rw [mem_singleton.1 hw]
    exact (ext0_apply x hq).trans h
  · rw [hζ]
    exact congrArg ψ ((ite_eq_left hq).trans (ext0_apply x' hq))

/-- **Gates on bits.** -/
theorem isReal_bits {k : WLoc W} (hb : ∀ w ∈ k.supp, bit w = true) {l : {w // w ∈ k.supp} → F2}
    {y : W → F2} (hy : ∀ w, w ∉ k.supp → y w = 0)
    (h : ∃ g : (resFam k).idx, ∀ x' x, (resFam k).op g x' x =
      if ext0 x' = y ∧ ext0 x = ext0 l then 1 else 0) :
    IsReal bit (empty_subset _) (resFam k) (fun w => y w.val) l
      (1 : Matrix ({w // w ∈ (∅ : Finset W)} → F2) ({w // w ∈ (∅ : Finset W)} → F2) ℂ) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun x' x => ?_⟩
  rw [hg, Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _)]
  refine ite_congr (propext ⟨fun h w _ => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩) (fun _ => rfl)
    fun _ => rfl
  · exact (ext0_apply x' w.property).symm.trans (congrFun h.1 w.val)
  · rw [← ext0_apply x w.property, h.2, ext0_apply l w.property]
  · funext w
    by_cases hw : w ∈ k.supp
    · rw [ext0_apply x' hw, (h ⟨w, hw⟩ (hb w hw)).1]
    · rw [ext0, dite_eq_right hw, hy w hw]
  · funext w
    by_cases hw : w ∈ k.supp
    · rw [ext0_apply x hw, ext0_apply l hw, (h ⟨w, hw⟩ (hb w hw)).2]
    · rw [ext0, ext0, dite_eq_right hw, dite_eq_right hw]

omit [Fintype W] in
/-- Two configurations on `S` agree if their values on `S` do. -/
theorem labOf_ext0_eq_iff {S : Finset W} {x l : {w // w ∈ S} → F2} :
    labOf S (ext0 x) = labOf S (ext0 l) ↔ ext0 x = ext0 l := by
  refine ⟨fun h => funext fun w => ?_, fun h => by rw [h]⟩
  by_cases hw : w ∈ S
  · exact labOf_eq_labOf_iff.1 h w hw
  · rw [ext0, ext0, dite_eq_right hw, dite_eq_right hw]

/-- **Waiting bits.** -/
theorem isReal_hold {S : Finset W} (hk : (WLoc.hold S).Ok bit)
    (l : {w // w ∈ (WLoc.hold S).supp} → F2) :
    IsReal (S := (WLoc.hold S).supp) bit (empty_subset _) (resFam (WLoc.hold S))
      (fun w => ext0 l w.val) l
      (1 : Matrix ({w // w ∈ (∅ : Finset W)} → F2) ({w // w ∈ (∅ : Finset W)} → F2) ℂ) := by
  refine isReal_bits (k := WLoc.hold S) hk (fun w hw => dite_eq_right hw)
    ⟨labOf S (ext0 l), fun x' x => ?_⟩
  refine (labFam_op_apply 1 S _ (ext0 x') (ext0 x)).trans ?_
  rw [Matrix.one_apply]
  by_cases h : labOf S (ext0 x) = labOf S (ext0 l)
  · have h' := labOf_ext0_eq_iff.1 h
    refine (ite_eq_left h).trans (ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl)
    exact ⟨fun h1 => ⟨h1.trans h', h'⟩, fun h1 => h1.1.trans h'.symm⟩
  · exact (ite_eq_right h).trans (ite_eq_right fun h' => h (labOf_ext0_eq_iff.2 h'.2)).symm

/-- **Reversible gates on bits.** -/
theorem isReal_bgate {S : Finset W} {g : Equiv.Perm (Lab S)} (hk : (WLoc.bgate S g).Ok bit)
    (l : {w // w ∈ (WLoc.bgate S g).supp} → F2) :
    IsReal (S := (WLoc.bgate S g).supp) bit (empty_subset _) (resFam (WLoc.bgate S g))
      (fun w => bgMap S g (ext0 l) w.val) l
      (1 : Matrix ({w // w ∈ (∅ : Finset W)} → F2) ({w // w ∈ (∅ : Finset W)} → F2) ℂ) := by
  refine isReal_bits (k := WLoc.bgate S g) hk
    (fun w hw => (ite_eq_right hw).trans (dite_eq_right hw)) ⟨labOf S (ext0 l), fun x' x => ?_⟩
  refine (labFam_op_apply _ S _ (ext0 x') (ext0 x)).trans ?_
  rw [DepthOne.permM_apply]
  by_cases h : labOf S (ext0 x) = labOf S (ext0 l)
  · have h' := labOf_ext0_eq_iff.1 h
    refine (ite_eq_left h).trans (ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl)
    exact ⟨fun h1 => ⟨h1.trans (congrArg (bgMap S g) h'), h'⟩,
      fun h1 => h1.1.trans (congrArg (bgMap S g) h').symm⟩
  · exact (ite_eq_right h).trans (ite_eq_right fun h' => h (labOf_ext0_eq_iff.2 h'.2)).symm

/-- **The reset of a bit.** -/
theorem isReal_reset {c : W} (hk : (WLoc.reset c).Ok bit)
    (l : {w // w ∈ (WLoc.reset c).supp} → F2) :
    IsReal (S := (WLoc.reset c).supp) bit (empty_subset _) (resFam (WLoc.reset c))
      (fun w => Function.update (ext0 l) c 0 w.val) l
      (1 : Matrix ({w // w ∈ (∅ : Finset W)} → F2) ({w // w ∈ (∅ : Finset W)} → F2) ℂ) := by
  have hc := mem_singleton_self c
  refine isReal_bits (k := WLoc.reset c) (fun w hw => by rw [mem_singleton.1 hw]; exact hk)
    (fun w hw => (Function.update_of_ne (fun h => hw (mem_singleton.2 h)) _ _).trans
      (dite_eq_right hw)) ⟨labOf {c} (ext0 l), fun x' x => ?_⟩
  change (if (∀ w, w ∉ ({c} : Finset W) → ext0 x' w = ext0 x w) ∧
    labOf {c} (ext0 x) = labOf {c} (ext0 l) then
      if (labOf {c} (ext0 x')).val c = 0 then (1 : ℂ) else 0 else 0) = _
  rw [← ite_and, show (labOf {c} (ext0 x')).val c = ext0 x' c from ite_eq_left hc]
  refine ite_congr (propext ⟨fun h => ⟨funext fun w => ?_, labOf_ext0_eq_iff.1 h.1.2⟩,
    fun h => ⟨⟨fun w hw => ?_, labOf_ext0_eq_iff.2 h.2⟩, ?_⟩⟩) (fun _ => rfl) fun _ => rfl
  · by_cases hw : w = c
    · rw [hw, h.2, Function.update_self]
    · rw [Function.update_of_ne hw]
      have hw' : w ∉ ({c} : Finset W) := fun h' => hw (mem_singleton.1 h')
      exact (ext0_of_notMem _ hw').trans (ext0_of_notMem _ hw').symm
  · exact (ext0_of_notMem _ hw).trans (ext0_of_notMem _ hw).symm
  · rw [h.1, Function.update_self]

/-- **The copy of a qubit onto a bit** (Gottesman, Section 15.3.1): the measurement of the qubit
`q` with the outcome `b`, which is added to the bit `c`. -/
theorem isReal_copy {q c : W} (hk : (WLoc.copy q c).Ok bit)
    (θ : {w // w ∈ (∅ : Finset W)} → F2) {b : F2} (l : {w // w ∈ (WLoc.copy q c).supp} → F2)
    {M : Matrix ({w // w ∈ ({q} : Finset W)} → F2) ({w // w ∈ ({q} : Finset W)} → F2) ℂ}
    (hM : M ∈ (MLoc.meas (⟨q, mem_singleton_self _⟩ : {w // w ∈ ({q} : Finset W)})).logSet
      θ b) :
    IsReal (S := (WLoc.copy q c).supp) bit (singleton_subset_iff.2 (mem_insert_self _ _))
      (resFam (WLoc.copy q c)) (fun w => if w.val = c then l w + b else l w) l M := by
  obtain ⟨r, ⟨b', rfl, rfl⟩, hb⟩ := hM
  rw [Function.update_self] at hb
  obtain rfl := hb rfl
  have hqc : q ≠ c := fun h => by
    have := hk.1
    rw [h, hk.2] at this
    exact Bool.false_ne_true this.symm
  have hqS : q ∈ (WLoc.copy q c).supp := mem_insert_self _ _
  have hcS : c ∈ (WLoc.copy q c).supp := mem_insert_of_mem (mem_singleton_self _)
  set y : W → F2 := fun w => if w = q then b' else ext0 l w
  refine ⟨labOf {q, c} y, fun x' x => ?_⟩
  refine (labFam_op_apply _ {q, c} _ (ext0 x') (ext0 x)).trans ?_
  rw [DepthOne.permM_apply, ← ite_and]
  have h1 : labOf {q, c} (ext0 x) = labOf {q, c} y ↔
      x ⟨q, hqS⟩ = b' ∧ x ⟨c, hcS⟩ = l ⟨c, hcS⟩ := by
    rw [labOf_eq_labOf_iff, forall_mem_insert]
    simp only [mem_singleton, forall_eq]
    rw [ext0_apply x hqS, ext0_apply x hcS]
    refine and_congr (by rw [show y q = b' from ite_eq_left rfl]) ?_
    rw [show y c = l ⟨c, hcS⟩ from (ite_eq_right hqc.symm).trans (ext0_apply l hcS)]
  have h2 : ext0 x' = F2.cnotMap q c (ext0 x) ↔
      x' ⟨q, hqS⟩ = x ⟨q, hqS⟩ ∧ x' ⟨c, hcS⟩ = x ⟨c, hcS⟩ + x ⟨q, hqS⟩ := by
    have hv : ∀ w, F2.cnotMap q c (ext0 x) w =
        if w = c then ext0 x c + ext0 x q else ext0 x w := fun w => by
      rw [F2.cnotMap, Function.update_apply]
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => funext fun w => ?_⟩
    · have h3 := (congrFun h q).trans ((hv q).trans (ite_eq_right hqc))
      rwa [ext0_apply x' hqS, ext0_apply x hqS] at h3
    · have h3 := (congrFun h c).trans ((hv c).trans (ite_eq_left rfl))
      rwa [ext0_apply x' hcS, ext0_apply x hcS, ext0_apply x hqS] at h3
    · rw [hv]
      split_ifs with hw
      · rw [hw, ext0_apply x' hcS, ext0_apply x hcS, ext0_apply x hqS, h.2]
      · by_cases hw' : w = q
        · rw [hw', ext0_apply x' hqS, ext0_apply x hqS, h.1]
        · have hwS : w ∉ (WLoc.copy q c).supp := fun h' => by
            rcases mem_insert.1 h' with h' | h'
            · exact hw' h'
            · exact hw (mem_singleton.1 h')
          exact (ext0_of_notMem _ hwS).trans (ext0_of_notMem _ hwS).symm
  have h3 : on1 (⟨q, mem_singleton_self q⟩ : {w // w ∈ ({q} : Finset W)})
      (Matrix.single b' b' 1) (fun b => x' ⟨b.val, singleton_subset_iff.2 hqS b.property⟩)
        (fun b => x ⟨b.val, singleton_subset_iff.2 hqS b.property⟩) =
      if x' ⟨q, hqS⟩ = b' ∧ x ⟨q, hqS⟩ = b' then (1 : ℂ) else 0 := by
    rw [on1_singleton_apply, Matrix.single_apply]
    exact ite_congr (propext ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩)
      (fun _ => rfl) fun _ => rfl
  refine Eq.trans ?_ (ite_congr rfl (fun _ => h3) fun _ => rfl).symm
  rw [← ite_and]
  refine ite_congr (propext ((and_congr h1 h2).trans ⟨fun h => ⟨fun w hw => ?_, ?_, h.1.1⟩,
    fun h => ?_⟩)) (fun _ => rfl) fun _ => rfl
  · have hwc : w = ⟨c, hcS⟩ := by
      rcases mem_insert.1 w.property with h' | h'
      · rw [h', hk.1] at hw
        exact absurd hw Bool.false_ne_true
      · exact Subtype.ext (mem_singleton.1 h')
    rw [hwc, h.2.2, h.1.1, h.1.2]
    exact ⟨(ite_eq_left rfl).symm, rfl⟩
  · rw [h.2.1, h.1.1]
  · have h4 := h.1 ⟨c, hcS⟩ hk.2
    refine ⟨⟨h.2.2, h4.2⟩, h.2.1.trans h.2.2.symm, ?_⟩
    rw [h4.1, h4.2, h.2.2]
    exact ite_eq_left rfl

end KitCode

end HilbertMB
