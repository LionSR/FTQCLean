/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.Reduce
import FTQCLean.FT.MeasurementFree.Universal.Wires.Waiting

/-!
# Runs that end with waits (Sections 10.1.3, 15.3.1)

Gottesman, Section 10.1.3: a qubit that waits is a location, and a fault at a wait is a fault of the
circuit. If at the end of a gadget the wires of its blocks wait, the same wire of every block at a
time, every faulty wait adds at most one error to every block. So a gadget with correct runs keeps
correct runs.

## Main statements

* `WRun.of_waits`: a run of waits with `s` faults changes `s` wires of every block.
* `KitCode.RunsOK.append_waits`: **a gadget followed by waits has correct runs**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 10.1.3, 15.3.1, Definitions 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun

/-- **A run of waits** with `s` faults (Gottesman, Section 10.1.3): if all wires of a location have
the same value of `c`, the wires outside `s` values of `c` keep their bits, and the operator on the
qubits acts on the qubits with these values of `c`. -/
theorem WRun.of_waits {V Y : Type} [Fintype V] [DecidableEq V] [DecidableEq Y] (c : V → Y)
    {A : Type} [Fintype A] [DecidableEq A] {qw : A ↪ V} {bit : V → Bool}
    (hq : ∀ a, bit (qw a) = false) {L : List (WLoc V)}
    (hL : ∀ k ∈ L, WLoc.IsWait bit k ∧ ∃ y, ∀ v ∈ k.supp, c v = y) {s : ℕ} {z z' : V → F2}
    {B : Matrix (A → F2) (A → F2) ℂ} (hz : IsCl qw z) (h : WRun qw L s z z' B) :
    ∃ F : Finset Y, F.card ≤ s ∧ (∀ v, c v ∉ F → z' v = z v) ∧
      Matrix.IsSupportedOn (X := fun _ : A => F2) B (univ.filter fun a => c (qw a) ∈ F) := by
  induction L generalizing s z B with
  | nil =>
    cases h
    exact ⟨∅, Nat.zero_le _, fun _ _ => rfl, isSupportedOn_one _⟩
  | cons k L ih =>
    obtain ⟨hk, y, hy⟩ := hL k List.mem_cons_self
    have hL' : ∀ k ∈ L, WLoc.IsWait bit k ∧ ∃ y, ∀ v ∈ k.supp, c v = y :=
      fun k h => hL k (List.mem_cons_of_mem _ h)
    cases h with
    | @ok _ _ _ _ z₁ _ B g h₁ hne hr =>
      obtain ⟨d, hd, hd'⟩ := hk.exists_diagonal g
      have hb : bsl qw z₁ z (k.fam.op g) =
          (if z₁ = z then d z else 0) • (1 : Matrix (A → F2) (A → F2) ℂ) := by
        ext q' q
        rw [hd, bsl, of_apply, diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        simp only [ext_eq_iff h₁ hz]
        by_cases h1 : z₁ = z
        · by_cases h2 : q' = q
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, mul_one]
            refine hd' _ _ fun w _ hw => ?_
            rw [h1]
            exact ext_off _ _ fun a ha => by
              rw [← ha, hq a] at hw
              exact Bool.noConfusion hw
          · rw [ite_eq_right fun h => h2 h.2, ite_eq_right h2, mul_zero]
        · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1, zero_mul]
      have hzz : z₁ = z := by
        by_contra h1
        rw [hb, ite_eq_right h1, zero_smul] at hne
        exact hne rfl
      subst hzz
      obtain ⟨F, hF, h2, h3⟩ := ih hL' h₁ hr
      refine ⟨F, hF, h2, ?_⟩
      rw [hb, Matrix.mul_smul, Matrix.mul_one]
      exact h3.smul _
    | @fault _ _ s _ z₁ _ B B₁ h₁ ho hB hr =>
      obtain ⟨F, hF, h2, h3⟩ := ih hL' h₁ hr
      refine ⟨insert y F, (card_insert_le _ _).trans (Nat.succ_le_succ hF), fun v hv => ?_, ?_⟩
      · rw [mem_insert, not_or] at hv
        exact (h2 v hv.2).trans (ho v fun h => hv.1 (hy v h))
      · refine Matrix.IsSupportedOn.mul (h3.mono fun a ha => ?_) (hB.mono fun a ha => ?_)
        · exact mem_filter.2 ⟨mem_univ _, mem_insert_of_mem (mem_filter.1 ha).2⟩
        · exact mem_filter.2 ⟨mem_univ _, mem_insert.2 (Or.inl (hy _ (mem_filter.1 ha).2))⟩

namespace KitCode

variable {A Bt P Rq W : Type} [Fintype A] [DecidableEq A] [Fintype Bt] [DecidableEq Bt]
  [Fintype P] [Fintype Rq] [DecidableEq Rq] [Fintype W] [DecidableEq W]
variable (cp : P ↪ Bt) (Cq : BlockCode (A → F2) F2 Rq)

/-- **A gadget followed by waits has correct runs** (Gottesman, Sections 10.1.3, 15.3.1), if an
operator on the same `s` qubits of several blocks adds at most `s` errors to each: at the end of
the gadget the wires of its blocks wait, the same wire of every block at a time. -/
theorem RunsOK.append_waits {bit : W → Bool} {pass : ℕ → Rq → Prop} {t m : ℕ}
    (hmono : ∀ r r' x, r ≤ r' → pass r x → pass r' x) {k : WLoc W} {qs : Finset W}
    {hqs : qs ⊆ k.supp} {L : List (WLoc (W × (A ⊕ Bt)))} (hL : RunsOK cp Cq bit pass t m k hqs L)
    (hwait : ∀ (r : {w // w ∈ qs} → ℕ) (F : Finset A), (∀ b, r b + F.card ≤ t) →
      ∀ ρ : {w // w ∈ qs} → Rq, (∀ b, pass (r b) (ρ b)) →
        ∀ M : Matrix ({w // w ∈ qs} × A → F2) ({w // w ∈ qs} × A → F2) ℂ,
          Matrix.IsSupportedOn (X := fun _ : {w // w ∈ qs} × A => F2) M (univ ×ˢ F) →
            M * encCol Cq ρ ∈ outs Cq pass (fun b => r b + F.card) {1})
    {bit' : W × (A ⊕ Bt) → Bool} (hbit : ∀ p, bit' (qwB Bt qs p) = false)
    {L' : List (WLoc (W × (A ⊕ Bt)))}
    (hL' : ∀ k ∈ L', WLoc.IsWait bit' k ∧ ∃ x, ∀ v ∈ k.supp, v.2 = x) :
    RunsOK cp Cq bit pass t m k hqs (L ++ L') := by
  classical
  intro r s hs hrs l z z' hz hzl ρ hρ B hB
  obtain ⟨s₁, s₂, z₁, B₁, B₂, rfl, h₁, h₂, rfl⟩ := hB.of_append
  obtain ⟨F, hF, hzF, hS⟩ := WRun.of_waits Prod.snd hbit hL' (h₁.isCl hz) h₂
  set FA : Finset A := univ.filter fun a => (.inl a : A ⊕ Bt) ∈ F
  have hFA : FA.card ≤ s₂ :=
    (card_le_card_of_injOn Sum.inl (fun a ha => (mem_filter.1 ha).2)
      fun _ _ _ _ h => Sum.inl_injective h).trans hF
  have hS' : Matrix.IsSupportedOn (X := fun _ : {w // w ∈ qs} × A => F2) B₂ (univ ×ˢ FA) :=
    hS.mono fun p hp => mem_product.2 ⟨mem_univ _,
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩⟩
  have h := hL r s₁ (by omega) (by omega) l z z₁ hz hzl ρ hρ B₁ h₁
  rw [Matrix.mul_assoc]
  generalize B₁ * encCol Cq ρ = N at h
  induction h using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨ρ₁, hρ₁, J, ⟨l', hl', hJ⟩, rfl⟩ := hN
    have h := hwait (fun _ => ∑ w, r w + s₁) FA (fun _ => by omega) ρ₁ hρ₁ B₂ hS'
    rw [← Matrix.mul_assoc]
    generalize B₂ * encCol Cq ρ₁ = M at h
    induction h using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨ρ₂, hρ₂, _, rfl, rfl⟩ := hM
      rw [Matrix.mul_one]
      refine Submodule.subset_span ⟨ρ₂, fun b => hmono _ _ _ (by dsimp only; omega) (hρ₂ b), J,
        ⟨l', fun w hw => ?_, hJ⟩, rfl⟩
      -- a faulty wait changes at most one copy of a bit
      have hsub : (univ.filter fun i => copies cp (fun x => z' (w, x)) i ≠ l' w) ⊆
          (univ.filter fun i => copies cp (fun x => z₁ (w, x)) i ≠ l' w) ∪
            univ.filter fun i => (.inr (cp i) : A ⊕ Bt) ∈ F := by
        intro i hi
        by_cases hiF : (.inr (cp i) : A ⊕ Bt) ∈ F
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hiF⟩)
        · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
          have h := (mem_filter.1 hi).2
          rwa [show copies cp (fun x => z' (w, x)) i = copies cp (fun x => z₁ (w, x)) i from
            hzF _ hiF] at h
      have h3 : (univ.filter fun i => (.inr (cp i) : A ⊕ Bt) ∈ F).card ≤ s₂ :=
        (card_le_card_of_injOn (fun i => (.inr (cp i) : A ⊕ Bt)) (fun i hi => (mem_filter.1 hi).2)
          fun i _ j _ hij => cp.injective (Sum.inr_injective hij)).trans hF
      have h4 := hl' w hw
      have h5 := (card_le_card hsub).trans (card_union_le _ _)
      simp only [wrongW, wrongAt] at h4 ⊢
      omega
    | zero => exact (Matrix.zero_mul J).symm ▸ Submodule.zero_mem _
    | add M M' _ _ h h' => exact (Matrix.add_mul M M' J).symm ▸ Submodule.add_mem _ h h'
    | smul c M _ h => exact (Matrix.smul_mul c M J).symm ▸ Submodule.smul_mem _ c h
  | zero => exact (Matrix.mul_zero B₂).symm ▸ Submodule.zero_mem _
  | add N N' _ _ h h' => exact (Matrix.mul_add B₂ N N').symm ▸ Submodule.add_mem _ h h'
  | smul c N _ h => exact (Matrix.mul_smul B₂ c N).symm ▸ Submodule.smul_mem _ c h

end KitCode

end HilbertMB
