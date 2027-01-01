/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Blossom.RunLength

/-!
# A quadratic bound on the number of steps of Edmonds' algorithm

`FTQCLean.Binary.Matching.Blossom.RunLength` bounds the number of steps of Algorithm 17.6 by
encoding its lexicographic termination measure; the bound is cubic. A linear combination of the same
five coordinates decreases by at least one in every step, and it is quadratic in `n = |V|`:
`(12 n + 4) |U| + (6 n + 2) ρ + 2 o + 2 b + ε`, where `U` is the set of unmatched vertices of
positive weight, `ρ` the flag of an inadmissible root, `o` the number of vertices outside outer
nodes, `b` the number of blossoms outside the outer part of the tree, and `ε` the flag of an
adjustment that is due. The reason is that inside one tree (between two changes of `U` or `ρ`)
the counts `o` and `b` never increase, and an adjustment is always followed by another step.

The same analysis gives the two facts that the operation count of an implementation needs
(`FTQCLean.Binary.Matching.Blossom.Run`): `2 |U| + ρ` never increases and drops when a tree is
abandoned or started, and `o` never increases while the tree stays admissible.

## Main statements

* `Edmonds.Blossom.potential_step`: every step decreases `phi` by at least one, never increases
  `rank2 = 2 |U| + ρ` and decreases it unless the root stays admissible, and does not increase
  `outN` while the root stays admissible.
* `Edmonds.Blossom.phi_le`: `phi ≤ 12 n² + 16 n + 3`.
* `Edmonds.Blossom.run_length_le_sq`: every run has at most `12 n² + 16 n + 3` steps.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.2 (Algorithm 17.6); the analysis follows the termination measure of
`FTQCLean.Binary.Matching.Blossom.Termination`.
-/

namespace Edmonds

namespace Blossom

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {E : Finset (Sym2 V)} {w : Sym2 V → ℚ}

/-- `2 |U| + ρ`: twice the number of unmatched vertices of positive weight, plus the flag of an
inadmissible root. -/
noncomputable def rank2 (σ : State V) : ℕ := 2 * (unmatchedPos σ).card + rootFlag σ

variable (E w) in
/-- The potential `(12 n + 4) |U| + (6 n + 2) ρ + 2 o + 2 b + ε`. -/
noncomputable def phi (σ : State V) : ℕ :=
  (12 * Fintype.card V + 4) * (unmatchedPos σ).card + (6 * Fintype.card V + 2) * rootFlag σ +
    2 * outN σ + 2 * blN σ + evFlag E w σ

omit [Fintype V] in
theorem rootFlag_le_one (σ : State V) : rootFlag σ ≤ 1 := by
  unfold rootFlag; split_ifs <;> omega

omit [Fintype V] in
theorem evFlag_le_one (σ : State V) : evFlag E w σ ≤ 1 := by
  unfold evFlag; split_ifs <;> omega

theorem outN_le_card (σ : State V) : outN σ ≤ Fintype.card V := card_le_univ _

theorem blN_le (hE : Loopless E) {σ : State V} (hinv : Inv E w σ) :
    blN σ ≤ 2 * Fintype.card V := by
  unfold blN
  exact (card_filter_le _ _).trans (card_Ω_le hE hinv)

/-- **The potential is quadratic.** -/
theorem phi_le (hE : Loopless E) {σ : State V} (hinv : Inv E w σ) :
    phi E w σ ≤ 12 * Fintype.card V ^ 2 + 16 * Fintype.card V + 3 := by
  have h1 : (unmatchedPos σ).card ≤ Fintype.card V := card_le_univ _
  have h2 := rootFlag_le_one σ
  have h3 := outN_le_card σ
  have h4 := blN_le hE hinv
  have h5 := evFlag_le_one (E := E) (w := w) σ
  unfold phi
  have : (12 * Fintype.card V + 4) * (unmatchedPos σ).card ≤
      (12 * Fintype.card V + 4) * Fintype.card V := Nat.mul_le_mul_left _ h1
  have : (6 * Fintype.card V + 2) * rootFlag σ ≤ 6 * Fintype.card V + 2 := by
    nlinarith
  nlinarith

theorem rank2_le (σ : State V) : rank2 σ ≤ 2 * Fintype.card V + 1 := by
  have := rootFlag_le_one σ
  have : (unmatchedPos σ).card ≤ Fintype.card V := card_le_univ _
  unfold rank2; omega

private theorem root_mem_unmatchedPos {σ : State V} (hinv : Inv E w σ) (hv : Valid σ) :
    σ.r ∈ unmatchedPos σ := by
  obtain ⟨X, hX, -⟩ := State.mem_Overt.mp hv.1
  exact mem_unmatchedPos.mpr ⟨hinv.root ⟨X, hX⟩, hv.2⟩

set_option linter.longDeclaration false in
/-- **The potential of a step.** Every step decreases `phi` by at least one; it never increases
`2 |U| + ρ`, and decreases it unless the root is admissible before and after the step; and while
the root stays admissible it does not increase the number of vertices outside outer nodes. -/
theorem potential_step (hE : Loopless E) {σ τ : State V} (hinv : Inv E w σ)
    (h : Step E w σ τ) :
    phi E w τ + 1 ≤ phi E w σ ∧ rank2 τ ≤ rank2 σ ∧
      (¬ (Valid σ ∧ Valid τ) → rank2 τ + 1 ≤ rank2 σ) ∧
      (Valid σ → Valid τ → outN τ ≤ outN σ) := by
  classical
  have hinvτ := h.inv hE hinv
  have hbσ := blN_le hE hinv
  have hbτ := blN_le hE hinvτ
  have hoτ := outN_le_card τ
  have heσ := evFlag_le_one (E := E) (w := w) σ
  have heτ := evFlag_le_one (E := E) (w := w) τ
  have hrτ := rootFlag_le_one τ
  cases h with
  | augment hv M' hm ht hf hc =>
    have hlt : (unmatchedPos { σ with M := M', O := ∅, I := ∅ }).card <
        (unmatchedPos σ).card := by
      refine card_lt_card ⟨fun v hv' => ?_, fun hsub => ?_⟩
      · obtain ⟨h1, h2⟩ := mem_unmatchedPos.mp hv'
        refine mem_unmatchedPos.mpr ⟨fun h => ?_, h2⟩
        rcases hc v (Or.inl h) with h' | h'
        · exact h1 h'
        · exact absurd h' h2.ne'
      · obtain ⟨h1, h2⟩ := mem_unmatchedPos.mp (hsub (root_mem_unmatchedPos hinv hv))
        rcases hc σ.r (Or.inr rfl) with h' | h'
        · exact h1 h'
        · exact absurd h' h2.ne'
    have hnv : ¬ Valid ({ σ with M := M', O := ∅, I := ∅ } : State V) := fun h' => by
      simpa [Valid, State.Overt] using h'.1
    have hr0 := rootFlag_of_valid hv
    have hr1 := rootFlag_of_not_valid hnv
    refine ⟨?_, ?_, fun _ => ?_, fun _ h' => absurd h' hnv⟩
    · unfold phi
      rw [hr0, hr1]
      have : (12 * Fintype.card V + 4) * (unmatchedPos { σ with M := M', O := ∅, I := ∅ }).card +
          (12 * Fintype.card V + 4) ≤ (12 * Fintype.card V + 4) * (unmatchedPos σ).card := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
      omega
    · simp only [rank2, hr0, hr1]; omega
    · simp only [rank2, hr0, hr1]; omega
  | grow hv hX hY hYO hYI ha hb hab ht hZ hc hd hYZ hcd =>
    rename_i X Y Z a b c d
    have hZO : Z ∉ σ.O := fun h' =>
      hYI ((hinv.medge hcd hZ hY (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) hd hc
        (Ne.symm hYZ)).1 h')
    have hsub : σ.Overt ⊆ (State.Overt { σ with O := insert Z σ.O, I := insert Y σ.I }) :=
      Overt_mono (subset_insert _ _)
    have h3 := outN_lt hsub (State.mem_Overt.mpr ⟨Z, mem_insert_self _ _, hd⟩)
      (fun h' => hZO ((hinv.mem_Overt_iff hZ hd).mp h'))
    have hv' : Valid ({ σ with O := insert Z σ.O, I := insert Y σ.I } : State V) :=
      ⟨hsub hv.1, hv.2⟩
    have hb : blN ({ σ with O := insert Z σ.O, I := insert Y σ.I } : State V) ≤ blN σ :=
      card_le_card fun B hB => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hB
        exact mem_filter.mpr ⟨h1, fun hs => h2 (hs.trans hsub)⟩
    have hU : unmatchedPos ({ σ with O := insert Z σ.O, I := insert Y σ.I } : State V) =
        unmatchedPos σ := rfl
    have h2 := rootFlag_of_valid hv'
    have h2' := rootFlag_of_valid hv
    refine ⟨?_, ?_, fun h' => absurd ⟨hv, hv'⟩ h', fun _ _ => h3.le⟩
    · unfold phi; rw [hU, h2, h2']; omega
    · simp only [rank2, hU, h2, h2']; omega
  | shrink hv c hodd h3 hC hC0 hinj ha hb he ht halt p A hp hA hAs =>
    have hd : ShrinkData E w σ c := ⟨hodd, h3, hC, hC0, hinj, ha, hb, he, ht, halt⟩
    have hn' := hd.n_pos
    have hsub : σ.Overt ⊆ (shrunk σ c).Overt := by
      intro v hv'
      obtain ⟨X, hX, hvX⟩ := State.mem_Overt.mp hv'
      by_cases hXN : X ∈ cycNodes c
      · obtain ⟨i, hi, rfl⟩ := mem_cycNodes.mp hXN
        exact State.mem_Overt.mpr ⟨_, mem_insert_self _ _, hd.C_sub hi hvX⟩
      · exact State.mem_Overt.mpr ⟨X, mem_insert_of_mem (mem_sdiff.mpr ⟨hX, hXN⟩), hvX⟩
    obtain ⟨k, hk, hkI⟩ : ∃ k < c.n, c.C k ∈ σ.I := by
      have h1 : 1 < c.n := by omega
      have h2 : nxt c.n 1 < c.n := nxt_lt hn'
      have hM := (halt 1 h1).mpr odd_one
      have hne : c.C 1 ≠ c.C (nxt c.n 1) := fun h' => by
        have := hinj 1 h1 _ h2 h'
        exact nxt_ne_self (by omega) h1 this.symm
      have hm := hinv.medge hM (hd.C_S hinv h1) (hd.C_S hinv h2) (Sym2.mem_mk_left _ _)
        (Sym2.mem_mk_right _ _) (ha 1 h1) (hb 1 h1) hne
      rcases hC 1 h1 with h' | h'
      · exact ⟨_, h2, hm.1 h'⟩
      · exact ⟨1, h1, h'⟩
    have hy := ha k hk
    have h3' := outN_lt hsub (State.mem_Overt.mpr ⟨_, mem_insert_self _ _, hd.C_sub hk hy⟩)
      (fun h' => hinv.OI _ ((hinv.mem_Overt_iff (hd.C_S hinv hk) hy).mp h') hkI)
    have hv' : Valid (shrunk σ c) := ⟨hsub hv.1, hv.2⟩
    have hb : blN (shrunk σ c) ≤ blN σ := by
      unfold blN
      refine card_le_card fun B hB => ?_
      obtain ⟨h1, h2⟩ := mem_filter.mp hB
      rcases mem_insert.mp h1 with rfl | h1
      · exact absurd (fun v hv'' => State.mem_Overt.mpr ⟨_, mem_insert_self _ _, hv''⟩) h2
      · exact mem_filter.mpr ⟨h1, fun hs => h2 (hs.trans hsub)⟩
    have hU : unmatchedPos (shrunk σ c) = unmatchedPos σ := rfl
    have h2 := rootFlag_of_valid hv'
    have h2' := rootFlag_of_valid hv
    refine ⟨?_, ?_, fun h' => absurd ⟨hv, hv'⟩ h', fun _ _ => h3'.le⟩
    · unfold phi; rw [hU, h2, h2']; omega
    · simp only [rank2, hU, h2, h2']; omega
  | expand hv hB hBI hz q W hq hWB hWs m π ps pt hπ hπinj hπ0 hps hpt hpe hptt hpalt hend =>
    rename_i B
    have hsub : σ.Overt ⊆ (expanded σ B m π).Overt := Overt_mono (subset_union_left)
    have h3 := outN_le hsub
    have hBS := hinv.I_sub hBI
    have h4 : blN (expanded σ B m π) < blN σ := by
      unfold blN
      have hBmem : B ∈ σ.Ω.filter fun B => ¬ B ⊆ σ.Overt := by
        refine mem_filter.mpr ⟨hB, fun hs => ?_⟩
        obtain ⟨y, hy⟩ := hinv.wf.node_nonempty (Or.inl hB)
        exact hinv.OI B ((hinv.mem_Overt_iff hBS hy).mp (hs hy)) hBI
      refine lt_of_le_of_lt (card_le_card fun B' hB' => ?_) (card_erase_lt_of_mem hBmem)
      obtain ⟨h1, h2⟩ := mem_filter.mp hB'
      exact mem_erase.mpr ⟨(mem_erase.mp h1).1, mem_filter.mpr ⟨(mem_erase.mp h1).2,
        fun hs => h2 (hs.trans hsub)⟩⟩
    have hv' : Valid (expanded σ B m π) := ⟨hsub hv.1, hv.2⟩
    have hU : unmatchedPos (expanded σ B m π) = unmatchedPos σ := rfl
    have h2 := rootFlag_of_valid hv'
    have h2' := rootFlag_of_valid hv
    refine ⟨?_, ?_, fun h' => absurd ⟨hv, hv'⟩ h', fun _ _ => h3⟩
    · unfold phi; rw [hU, h2, h2']; omega
    · simp only [rank2, hU, h2, h2']; omega
  | adjust hv h1 h2 h3 h4 =>
    have hΔ := delta_nonneg hinv hv
    have hU : unmatchedPos (adjusted E w σ) ⊆ unmatchedPos σ := by
      intro v hv'
      obtain ⟨hc, hx⟩ := mem_unmatchedPos.mp hv'
      refine mem_unmatchedPos.mpr ⟨hc, ?_⟩
      change 0 < σ.x v + dx E w σ v at hx
      unfold dx at hx
      split_ifs at hx with ha hb
      · linarith
      · obtain ⟨Y, hY, hvY⟩ := State.mem_Ivert.mp hb
        exact absurd (hinv.inner_cover Y hY hvY) hc
      · linarith
    have hO : outN (adjusted E w σ) = outN σ := rfl
    have hb : blN (adjusted E w σ) = blN σ := rfl
    have he1 : evFlag E w σ = 1 := by
      have : ¬ (Ev1 σ ∨ Ev2 E w σ ∨ Ev3 E w σ ∨ Ev4 σ) := by tauto
      simp only [evFlag, this, ↓reduceIte]
    have hc := card_le_card hU
    have h2' := rootFlag_of_valid hv
    by_cases hr : 0 < (adjusted E w σ).x σ.r
    · have hv' : Valid (adjusted E w σ) := ⟨hv.1, hr⟩
      have he0 : evFlag E w (adjusted E w σ) = 0 := by
        simp only [evFlag, event_adjusted hinv hv hr, ↓reduceIte]
      have h2 := rootFlag_of_valid hv'
      refine ⟨?_, ?_, fun h' => absurd ⟨hv, hv'⟩ h', fun _ _ => hO.le⟩
      · unfold phi; rw [h2, h2', hO, hb, he0, he1]
        have := Nat.mul_le_mul_left (12 * Fintype.card V + 4) hc
        omega
      · simp only [rank2, h2, h2']; omega
    · have hnv : ¬ Valid (adjusted E w σ) := fun h' => hr h'.2
      have hlt : (unmatchedPos (adjusted E w σ)).card < (unmatchedPos σ).card := by
        refine card_lt_card ⟨hU, fun hs => hr ?_⟩
        exact (mem_unmatchedPos.mp (hs (root_mem_unmatchedPos hinv hv))).2
      have h2 := rootFlag_of_not_valid hnv
      refine ⟨?_, ?_, fun _ => ?_, fun _ h' => absurd h' hnv⟩
      · unfold phi; rw [h2, h2', hO, hb, he1]
        have : (12 * Fintype.card V + 4) * (unmatchedPos (adjusted E w σ)).card +
            (12 * Fintype.card V + 4) ≤ (12 * Fintype.card V + 4) * (unmatchedPos σ).card := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
      · simp only [rank2, h2, h2']; omega
      · simp only [rank2, h2, h2']; omega
  | reroot hv r' hr' hx X hX hrX =>
    have hv' : Valid ({ σ with r := r', O := {X}, I := ∅ } : State V) :=
      ⟨State.mem_Overt.mpr ⟨X, mem_singleton_self _, hrX⟩, hx⟩
    have h2 := rootFlag_of_valid hv'
    have h2' := rootFlag_of_not_valid hv
    have hU : unmatchedPos ({ σ with r := r', O := {X}, I := ∅ } : State V) =
        unmatchedPos σ := rfl
    refine ⟨?_, ?_, fun _ => ?_, fun h' => absurd h' hv⟩
    · unfold phi; rw [hU, h2, h2']; omega
    · simp only [rank2, hU, h2, h2']; omega
    · simp only [rank2, hU, h2, h2']; omega

/-- **A quadratic number of steps.** Every run of Algorithm 17.6 from step 1 that makes `k`
steps has `k ≤ 12 n² + 16 n + 3`, `n = |V|`. -/
theorem run_length_le_sq (hE : Loopless E) (r : V) (f : ℕ → State V) (h0 : f 0 = init E w r)
    {k : ℕ} (hf : ∀ i < k, Step E w (f i) (f (i + 1))) :
    k ≤ 12 * Fintype.card V ^ 2 + 16 * Fintype.card V + 3 := by
  have hinv : ∀ i ≤ k, Inv E w (f i) := by
    intro i hi
    induction i with
    | zero => exact h0 ▸ inv_init hE r
    | succ i ih => exact (hf i (by omega)).inv hE (ih (by omega))
  have hdec : ∀ i ≤ k, phi E w (f i) + i ≤ phi E w (f 0) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have := (potential_step hE (hinv i (by omega)) (hf i (by omega))).1
      have := ih (by omega)
      omega
  have := hdec k le_rfl
  have := phi_le hE (hinv 0 (Nat.zero_le _))
  omega

end Blossom

end Edmonds
