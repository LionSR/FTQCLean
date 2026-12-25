/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.MeasSim
import FTQCLean.FT.MFGeneral.StabRun
/-!
# Runs of the translation of a program (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291). A run of the translation of a location of a program
with measurements is a run of the location with at most as many faults, up to a scalar
(`Prog.compile_sim`), and a run of the translation of a program is a run of the program with at
most as many faults (`Prog.compileP_sim`). A wrong view of the outcomes or of the parameters is
counted as a fault of the location that uses it.

## Main statements

* `Prog.compile_sim`: one location.
* `Prog.compileP_sim`: a program.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun

namespace Prog

variable {A Bc O V : Type} {L : ℕ} {w : GWire A Bc O L ↪ V} [Fintype O]
variable [DecidableEq V] [Fintype V] [Fintype A] [DecidableEq A]
variable {μ : ℕ → Bool} {θ : Bc → F2} {z z₁ : V → F2} {r : ℕ → F2}

/-- **The translation of a measurement**: without a fault in the copies it is a measurement
whose outcome is wrong at as many processors as there are faults; a fault in the copies is a
fault of the measurement. -/
theorem stepSim_meas {n t : ℕ} (ht : 2 * t < L + Fintype.card O) (hn : t ≤ n) {l : Fin L} (a : A)
    (hz : IsCl (qw w) z) {s : ℕ} (hs : s ≤ t) {B : Matrix (A → F2) (A → F2) ℂ} (hB0 : B ≠ 0)
    (h : WRun (qw w) ((univ : Finset (Fin L ⊕ O)).toList.map (fun p => WLoc.reset (w (.o l p))) ++
      ((univ : Finset (Fin L ⊕ O)).toList.map (fun p => WLoc.copy (w (.q a)) (w (.o l p))) ++
        (votes w l).rounds n)) s z z₁ B) :
    StepSim w μ θ l (MLoc.meas a : MLoc A Bc) s z z₁ r B := by
  classical
  have hqo : ∀ a p, qw w a ≠ (votes w l).o p := (votes w l).qo
  obtain ⟨s₁, _, y₁, B₁, _, rfl, h₁, hr, rfl⟩ := h.of_append
  obtain ⟨s₂, s₃, y₂, B₂, B₃, rfl, h₂, h₃, rfl⟩ := hr.of_append
  have hy₁ := h₁.isCl hz
  have hy₂ := h₂.isCl hy₁
  obtain ⟨⟨c₁, rfl⟩, f₁, G, hG, g₁⟩ := IsBitGate.layer
    (fun p => isBitGate_reset fun a => hqo a p)
    (fun x y hxy => disjoint_singleton.2 ((votes w l).o.injective.ne hxy)) (nodup_toList _) hz h₁
  simp only [mem_toList, mem_univ, forall_true_left] at f₁ g₁
  obtain ⟨f₂, hB₂⟩ := copies_supp (votes w l).o hqo a hy₁ h₂
  obtain ⟨⟨c₃, rfl⟩, f₃, g₃, a₃⟩ := (votes w l).of_rounds (t := t)
    (by rwa [Fintype.card_sum, Fintype.card_fin]) hy₂ (by omega) h₃
  have hfr : ∀ x, ¬ (votes w l).IsBit x → z₁ x = z x := fun x hx => by
    rw [f₃ x hx, f₂ x fun p hp => hx (Or.inl ⟨p, hp⟩),
      f₁ x fun p hp => hx (Or.inl ⟨p, (mem_singleton.1 hp).symm⟩)]
  have ho : ∀ i p, i ≠ l → p ≠ .inl l → z₁ (w (.o i p)) = z (w (.o i p)) := fun i p hi _ =>
    hfr _ fun h => by
      rcases h with ⟨p', hp⟩ | ⟨y, hy⟩
      · have := w.injective hp
        simp only [GWire.o.injEq] at this
        exact hi this.1.symm
      · simpa using w.injective hy
  have hc : ∀ b m, z₁ (w (.c b m)) = z (w (.c b m)) := fun b m => hfr _ fun h => by
    rcases h with ⟨p', hp⟩ | ⟨y, hy⟩
    · simpa using w.injective hp
    · simpa using w.injective hy
  have hbad : ∀ b, (bad w μ θ z₁ (Function.update r l b) (l.val + 1)).card ≤
      (bad w μ θ z r l).card + ((votes w l).wrong z₁ b).card := fun b => by
    refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
    rcases (of_mem_bad_succ ho (fun b m _ => hc b m)
      (fun i hi => Function.update_of_ne hi _ _) hp).2 with h | ⟨-, h⟩
    · exact mem_union_left _ h
    · rw [Function.update_self] at h
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
  refine ⟨?_, fun b m h => absurd (hc b m) h, fun x hx => hfr x fun h => ?_⟩
  · by_cases h0 : s₂ = 0
    · subst h0
      have hB₂0 : B₂ ≠ 0 := fun h => hB0 (by simp [h])
      rcases of_copies (votes w l).o hqo a (nodup_toList _) hy₁ hB₂0 h₂ with ⟨h, -⟩ | ⟨b, rfl, hb⟩
      · exact absurd (h ▸ mem_toList.2 (mem_univ (Sum.inl l : Fin L ⊕ O))) List.not_mem_nil
      · have hw : ((votes w l).wrong y₂ b).card ≤ s₁ := by
          refine (card_le_card fun p hp => ?_).trans hG
          by_contra hpG
          refine (mem_filter.1 hp).2 ?_
          rw [hb p (mem_toList.2 (mem_univ p)),
            g₁ p hpG _ (mem_singleton_self _), Function.update_self, zero_add]
        have h4 := g₃ b (by omega)
        have h5 := hbad b
        refine ⟨c₃ * c₁, _, 0, _, ?_, .ok ⟨b, rfl, rfl⟩, ?_⟩
        · simp [smul_smul, mul_comm]
        · split_ifs at h4 <;> omega
    · obtain ⟨b, hb⟩ := a₃ (by omega)
      have h5 := hbad b
      refine ⟨c₃ * c₁, B₂, 1, _, ?_, .fault (hB₂.mono (subset_spread id _))
        (Or.inr ⟨rfl, b, rfl⟩), by omega⟩
      simp [smul_smul, mul_comm]
  · rcases h with ⟨p, hp⟩ | ⟨y, hy⟩
    · exact hx _ hp
    · exact hx _ hy

variable [Fintype Bc]

/-- **A run of the translation of the location `l`** (Gottesman, Section 15.3.1) is a run of the
location with at most as many faults. -/
theorem compile_sim {n t : ℕ} (ht : 2 * t < L + Fintype.card O) (hn : t ≤ n) {l : Fin L}
    {k : MLoc A Bc} (hμ : μ l = k.isMeas) (hr : ∀ i, ¬ (i < l.val ∧ μ i = true) → r i = 0)
    (hz : IsCl (qw w) z) {s : ℕ} (hs : s ≤ t) {B : Matrix (A → F2) (A → F2) ℂ} (hB0 : B ≠ 0)
    (h : WRun (qw w) (compile w μ n l k) s z z₁ B) : StepSim w μ θ l k s z z₁ r B := by
  cases k with
  | meas a => exact stepSim_meas ht hn a hz hs hB0 h
  | idle a =>
    refine stepSim_of_single rfl hμ (fun x hx => Or.inl ⟨a, mem_singleton_self _,
      (mem_singleton.1 hx).symm⟩) (fun g z₁ hz₁ hne => ?_) hz h
    obtain ⟨h1, h2⟩ := bsl_hold (D := ∅) (fun _ => notMem_empty _) hz hz₁ hne
    exact ⟨h1, fun _ => ⟨rfl, h2⟩⟩
  | cnot a b =>
    refine stepSim_of_single rfl hμ (fun x hx => Or.inl ?_) (fun g z₁ hz₁ hne => ?_) hz h
    · rcases mem_insert.1 hx with rfl | hx
      · exact ⟨a, mem_insert_self _ _, rfl⟩
      · exact ⟨b, mem_insert_of_mem (mem_singleton_self _), (mem_singleton.1 hx).symm⟩
    · obtain ⟨h1, h2⟩ := bsl_cnot a b hz hz₁ hne
      exact ⟨h1, fun _ => ⟨rfl, h2⟩⟩
  | had a =>
    refine stepSim_of_single rfl hμ (fun x hx => Or.inl ⟨a, mem_singleton_self _,
      (mem_singleton.1 hx).symm⟩) (fun g z₁ hz₁ hne => ?_) hz h
    obtain ⟨h1, h2⟩ := bsl_had a hz hz₁ hne
    exact ⟨h1, fun _ => ⟨rfl, h2⟩⟩
  | prep0 a =>
    refine stepSim_of_single rfl hμ (fun x hx => Or.inl ⟨a, mem_singleton_self _,
      (mem_singleton.1 hx).symm⟩) (fun g z₁ hz₁ hne => ?_) hz h
    obtain ⟨h1, x, h2⟩ := bsl_prep a _ hz hz₁ hne
    refine ⟨h1, fun _ => ⟨rfl, x, h2.trans ?_⟩⟩
    congr 1
    ext y y'
    have h : (labOf {qw w a} fun _ => y).val (w (.q a)) = y := ite_eq_left (mem_singleton_self _)
    simp only [of_apply, MLoc.ketbra, h]
  | prepT a =>
    refine stepSim_of_single rfl hμ (fun x hx => Or.inl ⟨a, mem_singleton_self _,
      (mem_singleton.1 hx).symm⟩) (fun g z₁ hz₁ hne => ?_) hz h
    obtain ⟨h1, x, h2⟩ := bsl_prep a _ hz hz₁ hne
    refine ⟨h1, fun _ => ⟨rfl, x, h2.trans ?_⟩⟩
    congr 1
    ext y y'
    have h : MFGad.tState (w (.q a)) (labOf {qw w a} fun _ => y) = MLoc.tAmp y := tState_eq a y
    simp only [of_apply, MLoc.ketbra, h]
  | phase a j =>
    refine stepSim_of_single rfl hμ (fun x hx => Or.inl ⟨a, mem_singleton_self _, ?_⟩)
      (fun g z₁ hz₁ hne => ?_) hz h
    · rcases mem_insert.1 hx with rfl | hx
      · rfl
      · exact absurd hx (notMem_empty _)
    · obtain ⟨h1, h2⟩ := bsl_ctl (S := (none : Option V).toFinset) (fun _ => notMem_empty _) a _
        hz hz₁ hne
      refine ⟨h1, fun _ => ⟨rfl, h2.trans ?_⟩⟩
      simp
  | cphase c a j =>
    refine stepSim_of_single rfl hμ (fun x hx => ?_) (fun g z₁ hz₁ hne => ?_) hz h
    · rcases mem_insert.1 hx with rfl | hx
      · exact Or.inl ⟨a, mem_singleton_self _, rfl⟩
      · exact Or.inr (Or.inr ⟨c, (mem_singleton.1 hx).symm⟩)
    · obtain ⟨h1, h2⟩ := bsl_ctl (S := (some (w (.c c l))).toFinset)
        (fun a' h => by simpa [qw] using w.injective (mem_singleton.1 h)) a _ hz hz₁ hne
      refine ⟨h1, fun hb => ⟨rfl, h2.trans ?_⟩⟩
      have h3 : z (w (.c c l)) = θ c := by
        have := mem_bad.not.1 hb
        push Not at this
        exact (this fun m hm => (congrArg Fin.val (Sum.inl.inj hm)).le).2 l c rfl
      congr 2
      refine if_congr ⟨fun h => ?_, fun h w' hw' => ?_⟩ rfl rfl
      · rw [← h3, ← h _ (mem_singleton_self _)]
        exact (ite_eq_left (mem_singleton_self _)).symm
      · obtain rfl := mem_singleton.1 hw'
        exact (ite_eq_left (mem_singleton_self _)).trans (h3.trans h)
  | pauli a f g =>
    refine stepSim_of_single rfl hμ (fun x hx => ?_) (fun g z₁ hz₁ hne => ?_) hz h
    · rcases mem_insert.1 hx with rfl | hx
      · exact Or.inl ⟨a, mem_singleton_self _, rfl⟩
      · rcases mem_union.1 hx with hx | hx
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
          exact Or.inr (Or.inl ⟨i, rfl⟩)
        · obtain ⟨b, -, rfl⟩ := mem_image.1 hx
          exact Or.inr (Or.inr ⟨b, rfl⟩)
    · obtain ⟨h1, h2⟩ := bsl_ctl (S := reads w μ l) (fun a' h => by
        rcases mem_union.1 h with hx | hx
        · obtain ⟨i, -, hi⟩ := mem_image.1 hx
          simpa [qw] using w.injective hi
        · obtain ⟨b, -, hi⟩ := mem_image.1 hx
          simpa [qw] using w.injective hi) a _ hz hz₁ hne
      refine ⟨h1, fun hb => ⟨rfl, h2.trans ?_⟩⟩
      obtain ⟨h3, h4⟩ := view_eq hb hr
      simp only [h3, h4]

/-- **A run of the translation of a program is a run of the program** (Gottesman, Section
15.3.1): a run of the translation with `s ≤ t` faults is, up to a scalar, a run of the program
whose number of faults, together with the number of processors with a wrong view after it, is at
most `s` and the number of processors with a wrong view before it. At most `s` copies of the
parameters change, and the wires that are not in the translation do not change. -/
theorem compileP_sim {n t : ℕ} (ht : 2 * t < L + Fintype.card O) (hn : t ≤ n)
    (ks : List (MLoc A Bc)) {l : ℕ} (hl : l + ks.length ≤ L)
    (hμ : ∀ i k, ks[i]? = some k → μ (l + i) = k.isMeas)
    (hr : ∀ i, ¬ (i < l ∧ μ i = true) → r i = 0) (hz : IsCl (qw w) z) {s : ℕ} (hs : s ≤ t)
    {B : Matrix (A → F2) (A → F2) ℂ} (hB0 : B ≠ 0)
    (h : WRun (qw w) (compileP w μ n l ks) s z z₁ B) :
    ∃ (c : ℂ) (B' : Matrix (A → F2) (A → F2) ℂ) (s' : ℕ) (r' : ℕ → F2), B = c • B' ∧
      MRun id θ l ks s' r r' B' ∧
      s' + (bad w μ θ z₁ r' (l + ks.length)).card ≤ s + (bad w μ θ z r l).card ∧
      (∀ i, ¬ (i < l + ks.length ∧ μ i = true) → r' i = 0) ∧
      (∃ M : Finset (Fin L), M.card ≤ s ∧ ∀ b m, m ∉ M → z₁ (w (.c b m)) = z (w (.c b m))) ∧
      ∀ x, (∀ y, w y ≠ x) → z₁ x = z x := by
  classical
  induction ks generalizing l s z r B with
  | nil =>
    cases h
    exact ⟨1, 1, 0, r, (one_smul _ _).symm, .nil l r, by simp, hr,
      ⟨∅, Nat.zero_le _, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  | cons k ks ih =>
    rw [List.length_cons] at hl
    have hlL : l < L := by omega
    rw [compileP, dite_eq_left hlL] at h
    obtain ⟨s₁, s₂, y, B₁, B₂, rfl, h₁, h₂, rfl⟩ := h.of_append
    have hB₁ : B₁ ≠ 0 := fun h => hB0 (by rw [h, Matrix.mul_zero])
    have hB₂ : B₂ ≠ 0 := fun h => hB0 (by rw [h, Matrix.zero_mul])
    have hμl : μ l = k.isMeas := hμ 0 k rfl
    obtain ⟨⟨c₁, B₁', s₁', r₁, rfl, hst, hc₁⟩, hp₁, hx₁⟩ :=
      compile_sim (θ := θ) (l := ⟨l, hlL⟩) ht hn hμl hr hz (by omega) hB₁ h₁
    have hr₁ : ∀ i, ¬ (i < l + 1 ∧ μ i = true) → r₁ i = 0 := by
      intro i hi
      by_cases hil : i = l
      · subst hil
        have hk : ¬ k.isMeas = true := fun h => hi ⟨Nat.lt_succ_self _, hμl.trans h⟩
        have h0 : r₁ = r := by
          cases hst with
          | ok h => cases k <;> first | exact h.1 | exact absurd rfl hk
          | fault _ h => exact h.resolve_right fun h => hk h.1
        rw [h0]
        exact hr i fun h => absurd h.1 (Nat.lt_irrefl _)
      · rw [hst.agree hil]
        exact hr i fun h => hi ⟨by omega, h.2⟩
    obtain ⟨c₂, B₂', s₂', r', rfl, hrun, hc₂, hr', ⟨M, hM, hp₂⟩, hx₂⟩ :=
      ih (l := l + 1) (by omega)
        (fun i k' h => by rw [add_right_comm, add_assoc]; exact hμ (i + 1) k' h) hr₁
        (h₁.isCl hz) (by omega) hB₂ h₂
    have e : l + 1 + ks.length = l + (k :: ks).length := by rw [List.length_cons]; omega
    rw [e] at hc₂ hr'
    refine ⟨c₂ * c₁, B₂' * B₁', s₁' + s₂', r', by simp [smul_smul, mul_comm], .cons hst hrun,
      by simp only at hc₁; omega, hr',
      ⟨if s₁ = 0 then M else insert ⟨l, hlL⟩ M, ?_, fun b m hm => ?_⟩,
      fun x hx => (hx₂ x hx).trans (hx₁ x hx)⟩
    · split_ifs with h0
      · omega
      · exact (card_insert_le _ _).trans (by omega)
    · rw [hp₂ b m fun h => hm (by split_ifs <;> simp [h])]
      by_contra hne
      obtain ⟨rfl, hs₁⟩ := hp₁ b m hne
      exact hm (by rw [ite_eq_right (by omega)]; exact mem_insert_self _ _)

end Prog

end HilbertMB
