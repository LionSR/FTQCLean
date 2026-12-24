/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ParallelFault
import FTQCLean.FT.AharonovBenOr.Computation.Code.UnitSpread
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.PolynomialCode
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.SparseFaults
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerProcedures
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Factorization

/-!
# Gates followed by two corrections

A procedure for a gate that tolerates one fault leaves at most one damaged site in every block, but
the damaged site can depend on what is measured. Two corrections of every block follow. The first
removes the damage of the gate and leaves at most one damaged site if it is faulty itself. The
second removes this damage, and one faulty gate in it damages one fixed site. The whole procedure
therefore satisfies the condition of Definition 17 of Aharonov and Ben-Or for one fault: the damaged
site is determined by the fault.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B S X : Ports} {G : Alphabet Q} {m k l n : ℕ}

/-- Writing with `E` before a rule between correctable blocks gives correctable blocks. -/
theorem Boundary.through_code {b : Boundary Q X} {E : Mat X Q} (hE : b.write E) {U : Space Q B A}
    {M : Act X B A} (hM : M ∈ b.through (Clean A) (Clean B) U) :
    M * bank (fun _ : A => E) ∈ b.sent U := by
  refine Submodule.span_induction (p := fun M _ => M * bank (fun _ : A => E) ∈ b.sent U)
    ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨L, R, G, hL, hR, hG, rfl⟩
    choose z hz using fun i => b.pair (hL i rfl) hE
    rw [Matrix.mul_assoc, bank_mul, funext hz, bank_scalar, Matrix.mul_smul, Matrix.mul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨R, G, fun j => hR j rfl, hG, rfl⟩)
  · rw [Matrix.zero_mul]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact Submodule.add_mem _ hx hy
  intro a x _ hx
  rw [Matrix.smul_mul]
  exact Submodule.smul_mem _ a hx

namespace ComputationCode

variable {c : Code Q S}

/-! ### Exact channels, for observables -/

/-- A channel whose operators act as `V` on `E`, up to factors, pulls observables back by `V`. -/
theorem exact_pull {N : Device Q A B} (hN : N.IsTP) {E : Act Q A X} {V : Act Q B X}
    (hE : Eᴴ * E = 1) (hV : Vᴴ * V = 1) (h : ∀ i, N.op i * E ∈ Submodule.span ℂ {V})
    (M : Act Q B B) : Eᴴ * N.adjoint.map M * E = Vᴴ * M * V := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun ρ => ?_
  have h₁ : (ρ * (Eᴴ * N.adjoint.map M * E)).trace = (E * ρ * Eᴴ * N.adjoint.map M).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h₂ : (ρ * (Vᴴ * M * V)).trace = (V * ρ * Vᴴ * M).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h₁, h₂, ← N.trace_map_mul, exact_channel hN hE hV h]

/-- A circuit that pulls observables back by `V` performs `V`. -/
theorem performs_of_pull {u : Script G A B} {E : Act Q A X} {V : Act Q B X}
    (h : ∀ M, Eᴴ * u.ideal.adjoint.map M * E = Vᴴ * M * V) : Performs u E V := by
  intro ρ
  refine Matrix.ext_iff_trace_mul_right.mpr fun M => ?_
  have h₁ : (E * ρ * Eᴴ * u.ideal.adjoint.map M).trace =
      (ρ * (Eᴴ * u.ideal.adjoint.map M * E)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h₂ : (V * ρ * Vᴴ * M).trace = (ρ * (Vᴴ * M * V)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [u.ideal.trace_map_mul, h₁, h, h₂]

/-- The circuit `u` acts as `V` on states encoded by `E`, and one faulty gate in it changes the
state only on one site, which is fixed by the fault. -/
structure OneSite (u : Script G A B) (E : Act Q A X) (V : Act Q B X) : Prop where
  exact : ∀ M, Eᴴ * u.ideal.adjoint.map M * E = Vᴴ * M * V
  hit : ∀ L, Net.Hit u L → ∃ t : Finset B, t.card ≤ 1 ∧
    ∀ M ∈ seenBy Q (fun s => s ∉ t), Eᴴ * L M * E = Vᴴ * M * V

namespace OneSite

variable {C D : Ports} {u : Script G A B} {E : Act Q A X} {V : Act Q B X}

theorem performs (h : OneSite u E V) : Performs u E V := performs_of_pull h.exact

/-- Definition 17 for one fault and spread one, whatever the blocks are. -/
theorem stepwise [Nonempty Q] {J O : Type} (h : OneSite u E V) (ht : u.Timed) (p : A → J)
    (s : B → O) : StepwiseSpread 1 1 p s E u := by
  refine spread_of_hits ht h.performs p s fun L hL => ?_
  obtain ⟨t, hc, hm⟩ := h.hit L hL
  exact ⟨t, fun o => (@card_filter_le _ t _ (_)).trans hc, hm⟩

theorem wires (h : OneSite u E V) (i : C ≃ A) (o : D ≃ B) :
    OneSite (u.wires i o) (rename i (Equiv.refl _) E) (rename o (Equiv.refl _) V) := by
  classical
  have hs {A C : Ports} (i : C ≃ A) (T : Act Q A X) (M : Act Q A A) :
      (rename i (Equiv.refl _) T)ᴴ * rename i i M * rename i (Equiv.refl _) T = Tᴴ * M * T := by
    rw [show (rename i (Equiv.refl _) T)ᴴ = rename (Equiv.refl _) i Tᴴ from rfl, rename_mul,
      rename_mul]
    rfl
  constructor
  · intro M
    rw [← move_back o M, Net.ideal_ports, realign_eq, hs, hs, h.exact]
  rintro _ ⟨K, hK, rfl⟩
  obtain ⟨t, ht, hk⟩ := h.hit K hK
  refine ⟨t.map o.symm.toEmbedding, (card_map _).trans_le ht, fun M hM => ?_⟩
  refine Submodule.span_induction (p := fun M _ => (rename i (Equiv.refl _) E)ᴴ *
    realign i o K M * rename i (Equiv.refl _) E =
      (rename o (Equiv.refl _) V)ᴴ * M * rename o (Equiv.refl _) V) ?_ (by simp) ?_ ?_ hM
  · rintro _ ⟨Y, hY, rfl⟩
    rw [show bank Y = rename o o (bank (Y ∘ o.symm)) by rw [rename_bank]; simp,
      realign_eq, hs, hs]
    refine hk _ (Submodule.subset_span ⟨_, fun b hb => hY _ (not_not.mpr ?_), rfl⟩)
    exact mem_map_of_mem _ (not_not.mp hb)
  · intro x y _ _ hx hy
    rw [map_add, Matrix.mul_add, Matrix.add_mul, hx, hy, Matrix.mul_add, Matrix.add_mul]
  intro a x _ hx
  rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, hx, Matrix.mul_smul, Matrix.smul_mul]

end OneSite

/-! ### Damage in the blocks of a register -/

/-- Operators on the blocks that turn at most `k` damaged sites into at most `l`. -/
theorem rows_sent {H : B → Act Q S S} (h : ∀ b, ∀ T ∈ sector c k, H b * T ∈ sector c l)
    {Y : Space Q B A} {T : Act Q (grid B S) A} (ht : groupOutputs T ∈ (cut c k).sent Y) :
    groupOutputs (tensorRows H * T) ∈ (cut c l).sent Y := by
  let H' : B → Mat (words S Q) (words S Q) := H
  rw [group_mul, show blocks (tensorRows H) = bank H' from rfl]
  refine Submodule.span_induction (p := fun M _ => bank H' * M ∈ (cut c l).sent Y)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨R, F, hr, hg, rfl⟩
    rw [← Matrix.mul_assoc, bank_mul]
    refine Submodule.subset_span ⟨_, F, fun j => ?_, hg, rfl⟩
    obtain ⟨T, ht, he⟩ := hr j
    refine ⟨H j * T, h j T ht, ?_⟩
    rw [he]
    rfl
  · rw [Matrix.mul_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ hx hy
  intro a x _ hx
  rw [Matrix.mul_smul]
  exact Submodule.smul_mem _ a hx

/-- Blocks without damage are encoded letters. -/
theorem sent_zero {V : Act Q B A} {T : Act Q (grid B S) A}
    (ht : groupOutputs T ∈ (cut c 0).sent (Submodule.span ℂ {V})) :
    T ∈ Submodule.span ℂ {c.columns B * V} := by
  rw [← flat_group T]
  refine Submodule.span_induction
    (p := fun M _ => flattenOutputs M ∈ Submodule.span ℂ {c.columns B * V}) ?_
    (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
    (fun a _ _ => Submodule.smul_mem _ a) ht
  rintro _ ⟨R, F, hr, hg, rfl⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hg
  have hz (j : B) : ∃ z : ℂ, R j = (z • (1 : Mat (words S Q) (words S Q))) *
      outputBlock c.embed := by
    obtain ⟨H, hh, he⟩ := hr j
    obtain ⟨z, rfl⟩ := Reserve.sector_zero hh
    refine ⟨z, ?_⟩
    rw [he, Matrix.smul_mul, Matrix.one_mul]
    rfl
  choose z hz using hz
  have he : bank R * (a • V) = ((∏ j, z j) * a) • groupOutputs (c.columns B * V) := by
    rw [funext hz, ← bank_mul, bank_scalar, group_right, group_columns, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [he]
  change ((∏ j, z j) * a) • flattenOutputs (groupOutputs (c.columns B * V)) ∈ _
  rw [flat_group]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- A gadget with at most one faulty gate leaves at most one damaged site in every block. -/
theorem book_sent {P : Book G S m} (hP : P.LocalRule (cut c 1) 1) {g : G.Symbol} (hn : n ≤ 1)
    {M : Act Q (grid (G.output g) S) (grid (G.input g) S)}
    (hm : Branch (P.recipe g).forget n M) :
    groupOutputs (M * c.columns (G.input g)) ∈ (cut c 1).sent (alphabetSpace G g) := by
  classical
  obtain ⟨E, he, hE⟩ := (P.recipe g).branch_marks hm
  rw [group_mul, group_columns]
  refine Boundary.through_code (b := cut c 1) ⟨_, sector_own c 1, rfl⟩ (hP g _ ?_ (blocks_mem hE))
  rw [tally_card]
  refine le_trans (le_of_eq ?_) (he.trans hn)
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i =>
    ⟨fun h => @of_decide_eq_true _ (_) h, fun h => @decide_eq_true _ (_) h⟩)

/-! ### Two corrections -/

/-- What is required of two corrections `v` and `r` in sequence. Both remove one damaged site. A
fault in `v` leaves at most one damaged site, and a fault in `r` damages one fixed site. -/
structure Renewal (c : Code Q S) (v r : Script G S S) : Prop where
  first : ∀ i, ∀ T ∈ sector c 1, v.ideal.op i * T ∈ sector c 0
  first_hit : ∀ L, Net.Hit v L → ∃ N : Device Q S S, N.IsTP ∧ L = N.adjoint.map ∧
    ∀ i, ∀ T ∈ sector c 1, N.op i * T ∈ sector c 1
  second : ∀ i, ∀ T ∈ sector c 1, r.ideal.op i * T ∈ sector c 0
  second_hit : ∀ L, Net.Hit r L → ∃ t : Finset S, t.card ≤ 1 ∧
    ∀ M ∈ seenBy Q (fun s => s ∉ t), c.embedᴴ * L M * c.embed = c.embedᴴ * M * c.embed

theorem near_code {T : Act Q S one} (h : T ∈ sector c 0) : T ∈ Submodule.span ℂ {c.embed} := by
  obtain ⟨z, rfl⟩ := Reserve.sector_zero h
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable {v r : Script G S S}

theorem Renewal.first_pull (h : Renewal c v r) (M : Act Q S S) :
    c.embedᴴ * v.ideal.adjoint.map M * c.embed = c.embedᴴ * M * c.embed :=
  exact_pull v.ideal_tp c.gram c.gram (fun i => near_code (h.first i _ (sector_own c 1))) M

theorem Renewal.second_pull (h : Renewal c v r) (M : Act Q S S) :
    c.embedᴴ * r.ideal.adjoint.map M * c.embed = c.embedᴴ * M * c.embed :=
  exact_pull r.ideal_tp c.gram c.gram (fun i => near_code (h.second i _ (sector_own c 1))) M

/-- A device that leaves one damaged site in every block, followed by a device on every block. -/
theorem follow_sent {F : Device Q A (grid B S)} {E : Act Q A X} {Y : Space Q B X}
    (hF : ∀ i, groupOutputs (F.op i * E) ∈ (cut c k).sent Y) {N : B → Device Q S S}
    (hN : ∀ b i, ∀ T ∈ sector c k, (N b).op i * T ∈ sector c l)
    (i : ((rowsDevice N).comp F).Index) :
    groupOutputs (((rowsDevice N).comp F).op i * E) ∈ (cut c l).sent Y := by
  change groupOutputs (tensorRows (fun a => (N a).op (i.1 a)) * F.op i.2 * E) ∈ _
  rw [Matrix.mul_assoc]
  exact rows_sent (fun b => hN b (i.1 b)) (hF i.2)

variable {V : Act Q B X}

theorem columns_isometry (hV : Vᴴ * V = 1) : (c.columns B * V)ᴴ * (c.columns B * V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (c.columns B),
    c.columns_gram, Matrix.one_mul, hV]

/-- A last correction restores the register. -/
theorem follow_exact {F : Device Q A (grid B S)} (hf : F.IsTP) {E : Act Q A X} (hE : Eᴴ * E = 1)
    (hV : Vᴴ * V = 1)
    (hF : ∀ i, groupOutputs (F.op i * E) ∈ (cut c k).sent (Submodule.span ℂ {V}))
    {u : Script G S S} (hu : ∀ i, ∀ T ∈ sector c k, u.ideal.op i * T ∈ sector c 0) [Nonempty B]
    (M : Act Q (grid B S) (grid B S)) :
    Eᴴ * F.adjoint.map ((parallelRecovery u B).ideal.adjoint.map M) * E =
      (c.columns B * V)ᴴ * M * (c.columns B * V) := by
  rw [parallel_ideal, ← pull_comp]
  exact exact_pull ((rowsDevice_tp fun _ => u.ideal_tp).comp hf) hE (columns_isometry hV)
    (fun i => sent_zero (follow_sent hF (fun _ => hu) i)) M

theorem columns_rows_pull (y : B → Act Q S S) :
    (c.columns B)ᴴ * tensorRows y * c.columns B =
      rename (withOne B) (withOne B) (tensorRows fun a => c.embedᴴ * y a * c.embed) := by
  have h : (c.columns B)ᴴ = rename (withOne B) (Equiv.refl _) (tensorRows fun _ => c.embedᴴ) := by
    rw [← tensorRows_star]
    rfl
  rw [Matrix.mul_assoc, mul_rows, h, rename_mul, tensorRows_mul, tensorRows_mul]
  simp only [Matrix.mul_assoc]

/-- Observables of a register are determined by products over the blocks. -/
theorem Renewal.last_pull (h : Renewal c v r) [Nonempty B] (M : Act Q (grid B S) (grid B S)) :
    (c.columns B)ᴴ * (parallelRecovery r B).ideal.adjoint.map M * c.columns B =
      (c.columns B)ᴴ * M * c.columns B := by
  refine Submodule.span_induction (p := fun M _ => (c.columns B)ᴴ *
    (parallelRecovery r B).ideal.adjoint.map M * c.columns B =
      (c.columns B)ᴴ * M * c.columns B) ?_ (by simp) ?_ ?_
      (seenBy_all (o := fun _ => True) (fun _ => trivial) M)
  · rintro _ ⟨Y, -, rfl⟩
    rw [show bank Y = tensorRows fun a => bank fun s => Y (a, s) from
      (tensorRows_bank fun a s => Y (a, s)).symm, (parallel_hits r B).ideal, columns_rows_pull,
      columns_rows_pull]
    exact congrArg _ (congrArg _ (funext fun a => h.second_pull _))
  · intro x y _ _ hx hy
    rw [map_add, Matrix.mul_add, Matrix.add_mul, hx, hy, Matrix.mul_add, Matrix.add_mul]
  intro a x _ hx
  rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, hx, Matrix.mul_smul, Matrix.smul_mul]

/-- One faulty gate in the second correction of a register of code words damages one site. -/
theorem Renewal.last_hit (h : Renewal c v r) [Nonempty B] {L : Pull Q (grid B S) (grid B S)}
    (hL : Net.Hit (parallelRecovery r B) L) :
    ∃ t : Finset (grid B S), t.card ≤ 1 ∧ ∀ M ∈ seenBy Q (fun s => s ∉ t),
      (c.columns B)ᴴ * L M * c.columns B = (c.columns B)ᴴ * M * c.columns B := by
  classical
  obtain ⟨b, K, hK, hy⟩ := (parallel_hits r B).hit L hL
  obtain ⟨t, ht, hk⟩ := h.second_hit K hK
  refine ⟨t.map ⟨fun s => (b, s), Prod.mk_right_injective b⟩, (card_map _).trans_le ht,
    fun M hM => ?_⟩
  refine Submodule.span_induction (p := fun M _ => (c.columns B)ᴴ * L M * c.columns B =
    (c.columns B)ᴴ * M * c.columns B) ?_ (by simp) ?_ ?_ hM
  · rintro _ ⟨Y, hY, rfl⟩
    rw [show bank Y = tensorRows fun a => bank fun s => Y (a, s) from
      (tensorRows_bank fun a s => Y (a, s)).symm, hy, columns_rows_pull, columns_rows_pull]
    refine congrArg _ (congrArg _ (funext fun a => ?_))
    by_cases ha : a = b
    · subst ha
      rw [ite_eq_left rfl]
      refine hk _ (Submodule.subset_span ⟨_, fun s hs => hY _ ?_, rfl⟩)
      exact not_not.mpr (mem_map_of_mem _ (not_not.mp hs))
    rw [ite_eq_right ha, h.second_pull]
  · intro x y _ _ hx hy
    rw [map_add, Matrix.mul_add, Matrix.add_mul, hx, hy, Matrix.mul_add, Matrix.add_mul]
  intro a x _ hx
  rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, hx, Matrix.mul_smul, Matrix.smul_mul]

/-! ### The gate -/

/-- The gadget of the gate `g`, followed by the two corrections of every block. -/
def renewed (P : Book G S m) (v r : Script G S S) (g : G.Symbol) [Nonempty (G.output g)] :
    Script G (grid (G.input g) S) (grid (G.output g) S) :=
  ((P.recipe g).forget.thenDo (parallelRecovery v _)).thenDo (parallelRecovery r _)

variable {P : Book G S m} {g : G.Symbol} [Nonempty (G.output g)]

theorem _root_.FTQCLean.AharonovBenOr.LevelReduction.Net.Spot.branch {u : Script G A B}
    {T : Set (Act Q B A)} (h : Net.Spot u T) {M : Act Q B A} (hm : M ∈ T) : Branch u 1 M := by
  induction u with
  | gate => exact .inr rfl
  | thenDo u v hu hv =>
    rcases h with ⟨T, ht, rfl⟩ | ⟨T, ht, rfl⟩ <;> obtain ⟨a, ha, b, hb, rfl⟩ := hm
    · exact ⟨1, 0, a, b, rfl, hu ht ha, hb, rfl⟩
    exact ⟨0, 1, b, a, rfl, hb, hv ht ha, rfl⟩
  | both u v hu hv =>
    rcases h with ⟨T, ht, rfl⟩ | ⟨T, ht, rfl⟩ <;> obtain ⟨a, ha, b, hb, rfl⟩ := hm
    · exact ⟨1, 0, a, b, rfl, hu ht ha, hb, rfl⟩
    exact ⟨0, 1, b, a, rfl, hb, hv ht ha, rfl⟩
  | wires u i o hu =>
    obtain ⟨T, ht, rfl⟩ := h
    obtain ⟨a, ha, rfl⟩ := hm
    exact ⟨a, hu ht ha, rfl⟩

/-- A device in the place of a circuit with one faulty gate. -/
theorem hit_branches {u : Script G A B} {L : Pull Q A B} (h : Net.Hit u L) :
    ∃ N : Device Q A B, N.IsTP ∧ L = N.adjoint.map ∧ ∀ i, Branch u 1 (N.op i) := by
  obtain ⟨T, N, hs, hn, rfl, hi⟩ := h.spot
  exact ⟨N, hn, rfl, fun i => hs.branch (hi i)⟩

/-- The renewed gate acts exactly, and one faulty gate in it damages one fixed site. -/
theorem renewed_oneSite (hP : P.LocalRule (cut c 1) 1) (h : Renewal c v r)
    {V : Act Q (G.output g) (G.input g)} (hg : alphabetSpace G g = Submodule.span ℂ {V})
    (hV : Vᴴ * V = 1) :
    OneSite (renewed P v r g) (c.columns (G.input g)) (c.columns (G.output g) * V) := by
  let E := c.columns (G.input g)
  let D := c.columns (G.output g)
  let u := (P.recipe g).forget
  have hE : Eᴴ * E = 1 := c.columns_gram (G.input g)
  have hc (i) : groupOutputs (u.ideal.op i * E) ∈ (cut c 1).sent (Submodule.span ℂ {V}) :=
    hg ▸ book_sent hP (Nat.zero_le 1) (ideal_branch _ i)
  have hf (M) : Eᴴ * u.ideal.adjoint.map ((parallelRecovery v _).ideal.adjoint.map M) * E =
      (D * V)ᴴ * M * (D * V) :=
    follow_exact (Net.ideal_tp _) hE hV hc h.first M
  have hmid {R M : Act Q (grid (G.output g) S) (grid (G.output g) S)}
      (hr : Dᴴ * R * D = Dᴴ * M * D) : (D * V)ᴴ * R * (D * V) = (D * V)ᴴ * M * (D * V) := by
    have := congrArg (fun R => Vᴴ * R * V) hr
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using this
  have hb {F : Device Q (grid (G.input g) S) (grid (G.output g) S)} (hF : F.IsTP)
      (hs : ∀ i, groupOutputs (F.op i * E) ∈ (cut c 1).sent (Submodule.span ℂ {V}))
      {N : G.output g → Device Q S S} (hN : ∀ b, (N b).IsTP)
      (hn : ∀ b i, ∀ T ∈ sector c 1, (N b).op i * T ∈ sector c 1) (M) :
      Eᴴ * F.adjoint.map ((rowsDevice N).adjoint.map
        ((parallelRecovery r _).ideal.adjoint.map M)) * E = (D * V)ᴴ * M * (D * V) := by
    rw [← pull_comp]
    exact follow_exact ((rowsDevice_tp hN).comp hF) hE hV (follow_sent hs hn) h.second M
  have hv (i) (T) (hT : T ∈ sector c 1) : v.ideal.op i * T ∈ sector c 1 :=
    sector_mono c (Nat.zero_le 1) (h.first i T hT)
  constructor
  · intro M
    rw [renewed, Net.ideal_seq, Net.ideal_seq, LinearMap.comp_apply, LinearMap.comp_apply]
    exact (hf _).trans (hmid (h.last_pull M))
  rintro _ (⟨_, ⟨K, hK, rfl⟩ | ⟨K, hK, rfl⟩, rfl⟩ | ⟨K, hK, rfl⟩)
  · obtain ⟨F, hF, rfl, hi⟩ := hit_branches hK
    refine ⟨∅, Nat.zero_le 1, fun M _ => ?_⟩
    rw [parallel_ideal v]
    exact hb hF (fun i => hg ▸ book_sent hP le_rfl (hi i)) (fun _ => v.ideal_tp) (fun _ => hv) M
  · obtain ⟨a, K', hK', hy⟩ := parallel_hit hK
    obtain ⟨N, hN, hN', hn⟩ := h.first_hit K' hK'
    refine ⟨∅, Nat.zero_le 1, fun M _ => ?_⟩
    rw [hy N hN']
    have ht (b) : (if b = a then N else v.ideal).IsTP := by
      split_ifs
      exacts [hN, v.ideal_tp]
    have hs (b) : ∀ i, ∀ T ∈ sector c 1,
        (if b = a then N else v.ideal).op i * T ∈ sector c 1 := by
      by_cases hba : b = a
      · rw [show (if b = a then N else v.ideal) = N from ite_eq_left hba]
        exact hn
      rw [show (if b = a then N else v.ideal) = v.ideal from ite_eq_right hba]
      exact hv
    exact hb (Net.ideal_tp _) hc ht hs M
  obtain ⟨t, ht, hk⟩ := h.last_hit hK
  refine ⟨t, ht, fun M hM => ?_⟩
  rw [Net.ideal_seq, LinearMap.comp_apply, LinearMap.comp_apply]
  exact (hf (K M)).trans (hmid (hk M hM))

theorem renewed_timed {w p : ℕ} (hP : P.Schedule w p) (hv : v.Timed) (hr : r.Timed)
    (g : G.Symbol) [Nonempty (G.output g)] : (renewed P v r g).Timed :=
  ⟨⟨(Net.forget_timed _).mpr (hP.timed g), parallel_timed hv _⟩, parallel_timed hr _⟩

/-! ### The correction of the code -/

/-- The two corrections together. -/
theorem Renewal.oneSite (h : Renewal c v r) : OneSite (v.thenDo r) c.embed c.embed := by
  have hs (M) : c.embedᴴ * v.ideal.adjoint.map (r.ideal.adjoint.map M) * c.embed =
      c.embedᴴ * M * c.embed := (h.first_pull _).trans (h.second_pull M)
  constructor
  · intro M
    rw [Net.ideal_seq, LinearMap.comp_apply]
    exact hs M
  rintro _ (⟨K, hK, rfl⟩ | ⟨K, hK, rfl⟩)
  · obtain ⟨N, hN, rfl, hn⟩ := h.first_hit K hK
    refine ⟨∅, Nat.zero_le 1, fun M _ => ?_⟩
    rw [LinearMap.comp_apply, ← pull_comp]
    refine exact_pull (r.ideal_tp.comp hN) c.gram c.gram (fun i => ?_) M
    have h₁ := near_code (h.second i.1 _ (hn i.2 _ (sector_own c 1)))
    rwa [← Matrix.mul_assoc] at h₁
  obtain ⟨t, ht, hk⟩ := h.second_hit K hK
  refine ⟨t, ht, fun M hM => ?_⟩
  rw [LinearMap.comp_apply]
  exact (h.first_pull (K M)).trans (hk M hM)

theorem Renewal.corrects [Nonempty Q] (h : Renewal c v r) : Corrects c 1 (v.thenDo r) := by
  refine corrects_of_sector fun i T hT => ?_
  have h₁ := Reserve.sector_zero
    (h.second i.1 _ (sector_mono c (Nat.zero_le 1) (h.first i.2 T hT)))
  rwa [← Matrix.mul_assoc] at h₁

theorem Renewal.range (h : Renewal c v r) (hv : RecoveryRange c v) :
    RecoveryRange c (v.thenDo r) := by
  intro ρ hp ht
  obtain ⟨σ, hσ, hs, he⟩ := hv ρ hp ht
  refine ⟨σ, hσ, hs, ?_⟩
  change (r.ideal.comp v.ideal).map ρ = _
  rw [KrausFamily.map_comp, he]
  exact performs_of_pull h.second_pull σ

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
