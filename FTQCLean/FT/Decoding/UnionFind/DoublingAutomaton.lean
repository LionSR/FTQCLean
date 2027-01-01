/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Automaton
import FTQCLean.FT.Decoding.UnionFind.DoublingPath

/-!
# Union-find with doubling growth as a cellular automaton

The process of `FTQCLean/Binary/UnionFind/DoublingGrowth.lean`, on a graph without open vertices,
run by one processor on each vertex. The stage `j` consists of

* `3R + 4` steps of `ClusterAutomaton.comm`, which find the parities of the clusters;
* a step `seed`: the wave variable is `0` in active clusters and `|V|` elsewhere;
* `R` steps `wave`: the wave variable becomes the minimum over the neighbours, plus one for an edge
  that is not grown yet;
* a step `grow`: every edge is grown that has an end where the wave variable is less than `2^j`.

So a stage takes `4R + 6` steps, although the clusters may grow by `2^j` edges in it. After `J`
stages the correction is read off from the clusters. As in `UnionFind.Automaton`, a short epoch is
followed by one that suffices for every input.

* `run_out_final`: after the second epoch the output is the correction `corrFinal`, always.
* `run_out_early`: if all depths and all paths to active clusters have at most `R` edges and the
  growth takes at most `J` stages, the output is final after the first epoch.
* `run_same`: after `n` steps the state at `v` depends only on the input within distance `n`.
* `run_lab_le`, `run_wave_le`: labels are at most `|V| (|V| + 1)`, wave variables at most `|V|`.
-/

open Finset Peeling

namespace UnionFind.DoublingAutomaton

open ClusterAutomaton Doubling
open Automaton (Within)

variable {V E : Type*}

/-- The states of all processors and the output. -/
@[ext] structure State (V E : Type*) where
  /-- label, pointer and parities -/
  cell : Cell V E
  /-- the wave variable -/
  wave : V → ℕ
  /-- the grown edges -/
  edges : Finset E
  /-- the output -/
  out : E → F2

/-- The instructions. -/
inductive Instr
  | comm | seed | wave | grow (b : ℕ) | save | rest

section Rule

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O] (num : V → ℕ)
variable (σ : V → F2) (ε : Finset E)

/-- The new wave variable. -/
def newWave (X : Finset E) (d : V → ℕ) (v : V) : ℕ :=
  (insert (d v) ((univ.filter fun h : E × Bool => endOf ends h = v).image fun h =>
    d (endOf ends (mirror h)) + if h.1 ∈ X then 0 else 1)).min' (insert_nonempty _ _)

/-- The initial wave variable. -/
def seedWave (act : V → F2) (v : V) : ℕ := if act v = 1 then 0 else Fintype.card V

/-- The grown edges after a stage. -/
def growEdges (X : Finset E) (d : V → ℕ) (b : ℕ) : Finset E :=
  univ.filter fun e => e ∈ X ∨ ∃ c : Bool, d (endOf ends (e, c)) < b ∧
    d (endOf ends (e, c)) < Fintype.card V

/-- One step of the machine. -/
noncomputable def step : Instr → State V E → State V E
  | .comm, s => { s with cell := comm ends O num s.edges σ s.cell }
  | .seed, s => { s with wave := seedWave s.cell.act }
  | .wave, s => { s with wave := newWave ends s.edges s.wave }
  | .grow b, s => { s with edges := growEdges ends s.edges s.wave b }
  | .save, s => ⟨start O num, fun _ => 0, ε, corr ends s.cell⟩
  | .rest, s => s

/-- The machine with the program `P` from the state `s`. -/
noncomputable def exec (P : ℕ → Instr) (s : State V E) : ℕ → State V E
  | 0 => s
  | n + 1 => step ends O num σ ε (P n) (exec P s n)

/-- The number of steps of an epoch. -/
def len (R J : ℕ) : ℕ := (4 * R + 6) * J + (3 * R + 5)

/-- The program of the stage `j`. -/
def stageInstr (R j i : ℕ) : Instr :=
  if i < 3 * R + 4 then .comm else if i = 3 * R + 4 then .seed
  else if i < 4 * R + 5 then .wave else .grow (2 ^ j)

/-- The program of an epoch. -/
def epoch (R J n : ℕ) : Instr :=
  if n < (4 * R + 6) * J then stageInstr R (n / (4 * R + 6)) (n % (4 * R + 6))
  else if n < (4 * R + 6) * J + (3 * R + 4) then .comm else .save

/-- The program of two epochs. -/
def program (R J R' J' n : ℕ) : Instr :=
  if n < len R J then epoch R J n
  else if n - len R J < len R' J' then epoch R' J' (n - len R J) else .rest

/-- The initial state. -/
def init : State V E := ⟨start O num, fun _ => 0, ε, 0⟩

/-- **The decoder**: the state after `n` steps on the syndrome `σ` and the erasure `ε`. -/
noncomputable def run (R J : ℕ) : ℕ → State V E :=
  exec ends O num σ ε (program R J (Fintype.card V) (Fintype.card E)) (init O num ε)

/-- The correction read off from the final erasure. -/
noncomputable def corrFinal : E → F2 := corr ends (fix ends O num (final ends O σ ε) σ)

variable {ends O num σ ε}

theorem exec_add (P : ℕ → Instr) (s : State V E) (a b : ℕ) :
    exec ends O num σ ε P s (a + b) =
      exec ends O num σ ε (fun i => P (a + i)) (exec ends O num σ ε P s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← add_assoc, exec, ih]; rfl

theorem exec_congr {P Q : ℕ → Instr} (s : State V E) {n : ℕ} (h : ∀ i < n, P i = Q i) :
    exec ends O num σ ε P s n = exec ends O num σ ε Q s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [exec, exec, ih fun i hi => h i (by omega), h n (by omega)]

theorem exec_comm {P : ℕ → Instr} (s : State V E) {n : ℕ} (h : ∀ i < n, P i = .comm) :
    exec ends O num σ ε P s n =
      { s with cell := (comm ends O num s.edges σ)^[n] s.cell } := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exec, ih fun i hi => h i (by omega), h n (by omega), Function.iterate_succ_apply']
    rfl

theorem exec_wave {P : ℕ → Instr} (s : State V E) {n : ℕ} (h : ∀ i < n, P i = .wave) :
    exec ends O num σ ε P s n = { s with wave := (newWave ends s.edges)^[n] s.wave } := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exec, ih fun i hi => h i (by omega), h n (by omega), Function.iterate_succ_apply']
    rfl

/-! ### The wave -/

omit [Fintype V] in
theorem newWave_le_self (X : Finset E) (d : V → ℕ) (v : V) :
    newWave ends X d v ≤ d v := min'_le _ _ (mem_insert_self _ _)

omit [Fintype V] in
theorem newWave_le (X : Finset E) (d : V → ℕ) (h : E × Bool) :
    newWave ends X d (endOf ends h) ≤
      d (endOf ends (mirror h)) + if h.1 ∈ X then 0 else 1 := by
  unfold newWave
  apply min'_le
  apply mem_insert_of_mem
  apply mem_image_of_mem (fun h : E × Bool =>
    d (endOf ends (mirror h)) + if h.1 ∈ X then 0 else 1)
  simp only [mem_filter, mem_univ, true_and]

omit [Fintype V] in
theorem newWave_cases (X : Finset E) (d : V → ℕ) (v : V) : newWave ends X d v = d v ∨
    ∃ h : E × Bool, endOf ends h = v ∧
      newWave ends X d v = d (endOf ends (mirror h)) + if h.1 ∈ X then 0 else 1 := by
  have h := min'_mem (insert (d v) ((univ.filter fun h : E × Bool => endOf ends h = v).image
    fun h => d (endOf ends (mirror h)) + if h.1 ∈ X then 0 else 1)) (insert_nonempty _ _)
  rcases mem_insert.1 h with h | h
  · exact Or.inl h
  · obtain ⟨g, hg, h⟩ := mem_image.1 h
    exact Or.inr ⟨g, (mem_filter.1 hg).2, h.symm⟩

/-- A value of the wave below `|V|` comes from a path. -/
theorem reach_of_wave (X : Finset E) (act : V → F2) (k : ℕ) : ∀ v,
    (newWave ends X)^[k] (seedWave act) v < Fintype.card V →
      ∃ a, act a = 1 ∧ Reach ends X k ((newWave ends X)^[k] (seedWave act) v) v a := by
  induction k with
  | zero =>
    intro v hv
    change seedWave act v < _ at hv
    unfold seedWave at hv
    split_ifs at hv with h
    · exact ⟨v, h, .nil⟩
    · exact absurd hv (lt_irrefl _)
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv ⊢
    rcases newWave_cases (ends := ends) X ((newWave ends X)^[k] (seedWave act)) v with
      h | ⟨g, hg, h⟩
    · rw [h] at hv ⊢
      obtain ⟨a, ha, hr⟩ := ih v hv
      exact ⟨a, ha, hr.mono (Nat.le_succ k) le_rfl⟩
    · rw [h] at hv ⊢
      obtain ⟨a, ha, hr⟩ := ih _ (lt_of_le_of_lt (Nat.le_add_right _ _) hv)
      exact ⟨a, ha, hg ▸ .step hr⟩

/-- A path bounds the wave. -/
theorem wave_le_of_reach {X : Finset E} {act : V → F2} {k c : ℕ} {v a : V} (ha : act a = 1)
    (h : Reach ends X k c v a) : (newWave ends X)^[k] (seedWave act) v ≤ c := by
  have h0 : ∀ k, (newWave ends X)^[k] (seedWave act) a = 0 := fun k => by
    induction k with
    | zero => exact ite_eq_left ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Nat.le_zero.1 ((newWave_le_self _ _ _).trans ih.le)
  induction h with
  | nil => rw [h0]; exact Nat.zero_le _
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact (newWave_le _ _ _).trans (Nat.add_le_add_right (ih ha h0) _)

/-! ### One stage -/

/-- The parameter `R` suffices for the stage `j`. -/
def Suffices (ends : E → V × V) (O : V → Prop) [DecidablePred O] (num : V → ℕ) (σ : V → F2)
    (ε : Finset E) (R j : ℕ) : Prop :=
  (∀ v, dep ends O num (grown ends O σ ε (Doubling.start j)) v ≤ R) ∧
    ∀ i < 2 ^ j, ∀ v, Hot ends O σ (grown ends O σ ε (Doubling.start j))
      (grown ends O σ ε (Doubling.start j + i)) v →
        ∃ a, IsActive O σ (cluster ends (grown ends O σ ε (Doubling.start j)) a) ∧
          Reach ends (grown ends O σ ε (Doubling.start j)) R (min i (Fintype.card V - 1)) v a

/-- The step `grow` completes the rounds of the stage. -/
theorem growEdges_eq (hnum : Function.Injective num) {R j : ℕ}
    (h : Suffices ends O num σ ε R j) :
    growEdges ends (grown ends O σ ε (Doubling.start j))
      ((newWave ends (grown ends O σ ε (Doubling.start j)))^[R] (seedWave
        (fix ends O num (grown ends O σ ε (Doubling.start j)) σ).act)) (2 ^ j) =
      grown ends O σ ε (Doubling.start (j + 1)) := by
  classical
  set X := grown ends O σ ε (Doubling.start j) with hX
  set A := (fix ends O num X σ).act with hA
  have hact : ∀ a, A a = 1 ↔ IsActive O σ (cluster ends X a) := fun a => fix_act_iff hnum a
  ext e
  rw [growEdges, mem_filter]
  constructor
  · rintro ⟨-, he | ⟨c, hc, hcV⟩⟩
    · exact grown_mono (by rw [start_succ]; exact Nat.le_add_right _ _) he
    · obtain ⟨a, ha, hr⟩ := reach_of_wave (ends := ends) X A R _ hcV
      have hhot := hot_of_reach ((hact a).1 ha) hr le_rfl hc.le
      set i := (newWave ends X)^[R] (seedWave A) (endOf ends (e, c))
      have h1 : e ∈ grown ends O σ ε (Doubling.start j + i + 1) := by
        have hhot' : Hot ends O σ (base ends O σ ε (Doubling.start j + i))
            (grown ends O σ ε (Doubling.start j + i)) (endOf ends (e, c)) := by
          rw [base_eq j hc]; exact hhot
        simp only [grown_succ, expand, mem_union, mem_filter, mem_univ, true_and]
        right
        cases c
        · exact Or.inl hhot'
        · exact Or.inr hhot'
      exact grown_mono (by rw [start_succ]; omega) h1
  · intro he
    refine ⟨mem_univ _, ?_⟩
    by_cases heX : e ∈ X
    · exact Or.inl heX
    right
    -- the round in which the edge is grown
    obtain ⟨i, hi, h1, h2⟩ : ∃ i < 2 ^ j, e ∈ grown ends O σ ε (Doubling.start j + i + 1) ∧
        e ∉ grown ends O σ ε (Doubling.start j + i) := by
      rw [start_succ] at he
      generalize 2 ^ j = n at he
      induction n with
      | zero => exact absurd he heX
      | succ n ih =>
        by_cases h' : e ∈ grown ends O σ ε (Doubling.start j + n)
        · obtain ⟨i, hi, h''⟩ := ih h'
          exact ⟨i, by omega, h''⟩
        · exact ⟨n, Nat.lt_succ_self n, he, h'⟩
    have h3 := hot_of_new h1 h2
    rw [base_eq j hi] at h3
    obtain ⟨c, hc⟩ : ∃ c : Bool, Hot ends O σ X (grown ends O σ ε (Doubling.start j + i))
        (endOf ends (e, c)) := h3.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    obtain ⟨a, ha, hr⟩ := h.2 i hi _ hc
    have h4 : (newWave ends X)^[R] (seedWave A) (endOf ends (e, c)) ≤ _ :=
      wave_le_of_reach ((hact a).2 ha) hr
    have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨a⟩
    exact ⟨c, by omega, by omega⟩

theorem stage_comm {R j i : ℕ} (hi : i < 3 * R + 4) : stageInstr R j i = .comm := ite_eq_left hi

theorem stage_seed {R j : ℕ} : stageInstr R j (3 * R + 4) = .seed := by
  rw [stageInstr, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

theorem stage_wave {R j i : ℕ} (hi : i < R) : stageInstr R j (3 * R + 4 + 1 + i) = .wave := by
  rw [stageInstr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem stage_grow {R j : ℕ} : stageInstr R j (3 * R + 4 + 1 + R) = .grow (2 ^ j) := by
  rw [stageInstr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **One stage of the machine** carries out all rounds of a stage of the process. -/
theorem exec_stage (hnum : Function.Injective num) {R j : ℕ} (h : Suffices ends O num σ ε R j)
    {s : State V E} (hs : s.edges = grown ends O σ ε (Doubling.start j))
    (hsound : Sound ends O num s.edges s.cell) :
    let s' := exec ends O num σ ε (stageInstr R j) s (4 * R + 6)
    s'.edges = grown ends O σ ε (Doubling.start (j + 1)) ∧ Sound ends O num s'.edges s'.cell ∧
      s'.out = s.out := by
  set X := grown ends O σ ε (Doubling.start j) with hX
  have h1 : exec ends O num σ ε (stageInstr R j) s (3 * R + 4) =
      { s with cell := fix ends O num X σ } := by
    rw [exec_comm s fun i hi => stage_comm hi]
    have := iterate_comm (σ := σ) h.1 (hs ▸ hsound)
    rw [← hX, ← hs] at this
    rw [this, hs]
  have h2 : exec ends O num σ ε (stageInstr R j) s (3 * R + 4 + 1) =
      { s with cell := fix ends O num X σ, wave := seedWave (fix ends O num X σ).act } := by
    rw [exec, h1, stage_seed]; rfl
  have h3 : exec ends O num σ ε (stageInstr R j) s (3 * R + 4 + 1 + R) =
      { s with
        cell := fix ends O num X σ
        wave := (newWave ends X)^[R] (seedWave (fix ends O num X σ).act) } := by
    rw [exec_add, h2, exec_wave _ fun i hi => stage_wave hi]
    simp only [hs]
  have h4 : exec ends O num σ ε (stageInstr R j) s (4 * R + 6) =
      { s with
        cell := fix ends O num X σ
        wave := (newWave ends X)^[R] (seedWave (fix ends O num X σ).act)
        edges := grown ends O σ ε (Doubling.start (j + 1)) } := by
    rw [show 4 * R + 6 = 3 * R + 4 + 1 + R + 1 by ring, exec, h3, stage_grow]
    simp only [step, hs]
    rw [growEdges_eq hnum h]
  rw [h4]
  refine ⟨rfl, fun v => ?_, rfl⟩
  change _ ≤ (fix ends O num X σ).lab v
  rw [fix_lab]
  exact pot_anti (grown_mono (by rw [start_succ]; exact Nat.le_add_right _ _)) v

/-! ### One epoch -/

theorem epoch_stage {R J j i : ℕ} (hj : j < J) (hi : i < 4 * R + 6) :
    epoch R J ((4 * R + 6) * j + i) = stageInstr R j i := by
  have h1 : (4 * R + 6) * j + i < (4 * R + 6) * J := by
    calc (4 * R + 6) * j + i < (4 * R + 6) * (j + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hj
  rw [epoch, ite_eq_left h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem epoch_stages (hnum : Function.Injective num) {R J : ℕ}
    (h : ∀ j < J, Suffices ends O num σ ε R j) {s : State V E} (hs : s.edges = ε)
    (hsound : Sound ends O num ε s.cell) {j : ℕ} (hj : j ≤ J) :
    let s' := exec ends O num σ ε (epoch R J) s ((4 * R + 6) * j)
    s'.edges = grown ends O σ ε (Doubling.start j) ∧ Sound ends O num s'.edges s'.cell := by
  induction j with
  | zero => exact ⟨hs, by change Sound ends O num s.edges s.cell; rw [hs]; exact hsound⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    simp only
    rw [mul_add, mul_one, exec_add, exec_congr _ fun i hi => epoch_stage (by omega) hi]
    obtain ⟨h3, h4, -⟩ := exec_stage hnum (h j (by omega)) h1 h2
    exact ⟨h3, h4⟩

/-- The end of an epoch whose parameters suffice. -/
theorem epoch_end (hnum : Function.Injective num) {R J : ℕ}
    (h : ∀ j ≤ J, Suffices ends O num σ ε R j) {s : State V E} (hs : s.edges = ε)
    (hsound : Sound ends O num ε s.cell) :
    exec ends O num σ ε (epoch R J) s (len R J) = ⟨start O num, fun _ => 0, ε,
      corr ends (fix ends O num (grown ends O σ ε (Doubling.start J)) σ)⟩ := by
  obtain ⟨h1, h2⟩ := epoch_stages hnum (fun j hj => h j hj.le) hs hsound le_rfl
  set s' := exec ends O num σ ε (epoch R J) s ((4 * R + 6) * J)
  have h3 : ∀ i < 3 * R + 4, epoch R J ((4 * R + 6) * J + i) = .comm := fun i hi => by
    rw [epoch, ite_eq_right (by omega), ite_eq_left (by omega)]
  have h4 : epoch R J ((4 * R + 6) * J + (3 * R + 4)) = .save := by
    rw [epoch, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [show len R J = (4 * R + 6) * J + (3 * R + 4) + 1 by unfold len; ring, exec, h4, exec_add,
    exec_comm _ h3]
  change State.mk _ _ _ (corr ends ((comm ends O num s'.edges σ)^[3 * R + 4] s'.cell)) = _
  rw [h1] at h2 ⊢
  rw [iterate_comm (h J le_rfl).1 h2]

/-- The output does not change before the end of an epoch. -/
theorem epoch_out {R J n : ℕ} (hn : n < len R J) (s : State V E) :
    (exec ends O num σ ε (epoch R J) s n).out = s.out := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exec]
    have h1 := ih (by omega)
    have h2 : epoch R J n ≠ .save := by
      unfold epoch stageInstr
      unfold len at hn
      split_ifs <;> first | exact Instr.noConfusion | (exfalso; omega)
    cases hP : epoch R J n with
    | save => exact absurd hP h2
    | comm => exact h1
    | seed => exact h1
    | wave => exact h1
    | grow b => exact h1
    | rest => exact h1

theorem epoch_reset {R J : ℕ} (s : State V E) :
    (exec ends O num σ ε (epoch R J) s (len R J)).cell = start O num ∧
      (exec ends O num σ ε (epoch R J) s (len R J)).edges = ε := by
  have h4 : epoch R J ((4 * R + 6) * J + (3 * R + 4)) = .save := by
    rw [epoch, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [show len R J = (4 * R + 6) * J + (3 * R + 4) + 1 by unfold len; ring, exec, h4]
  exact ⟨rfl, rfl⟩

/-! ### The two epochs -/

theorem run_len (R J : ℕ) : run ends O num σ ε R J (len R J) =
    exec ends O num σ ε (epoch R J) (init O num ε) (len R J) :=
  exec_congr _ fun i hi => by rw [program, ite_eq_left hi]

theorem run_second {R J n : ℕ} (hn : n ≤ len (Fintype.card V) (Fintype.card E)) :
    run ends O num σ ε R J (len R J + n) =
      exec ends O num σ ε (epoch (Fintype.card V) (Fintype.card E))
        (run ends O num σ ε R J (len R J)) n := by
  unfold run
  rw [exec_add]
  refine exec_congr _ fun i hi => ?_
  rw [program, ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left (by omega)]

/-- The parameter `|V|` suffices for every stage. -/
theorem suffices_card (hO : ∀ v, ¬ O v) (z : E → F2) (ε : Finset E) (j : ℕ) :
    Suffices ends O num (relBd ends O z) ε (Fintype.card V) j := by
  refine ⟨fun v => (dep_lt v).le, fun i hi v hv => ?_⟩
  obtain ⟨a, k, ha, hr, hk, -⟩ := exists_reach hO hi.le hv
  exact ⟨a, ha, hr.mono hk le_rfl⟩

theorem grown_start_eq (hO : ∀ v, ¬ O v) (z : E → F2) (ε : Finset E) {J : ℕ}
    (hJ : stages ends O (relBd ends O z) ε ≤ J) :
    grown ends O (relBd ends O z) ε (Doubling.start J) = final ends O (relBd ends O z) ε :=
  grown_eq_final hO rfl (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hJ) 1)

/-- **After the second epoch the output is the final correction**, for every input. -/
theorem run_out_final (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) (z : E → F2) (R J : ℕ)
    {n : ℕ} (hn : len R J + len (Fintype.card V) (Fintype.card E) ≤ n) :
    (run ends O num (relBd ends O z) ε R J n).out = corrFinal ends O num (relBd ends O z) ε := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨h1, h2⟩ := epoch_reset (ends := ends) (O := O) (num := num) (σ := relBd ends O z)
      (ε := ε) (R := R) (J := J) (init O num ε)
    rw [← run_len] at h1 h2
    rw [run_second le_rfl, epoch_end hnum (fun j _ => suffices_card hO z ε j) h2
      (by rw [h1]; exact sound_start), grown_start_eq hO z ε (stages_le hO rfl ε)]
    rfl
  | succ n hn ih =>
    unfold run at ih ⊢
    rw [exec, program, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ih

/-- **For inputs with small clusters the output is final after the first epoch.** -/
theorem run_out_early (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) (z : E → F2) {R J : ℕ}
    (h : ∀ j ≤ J, Suffices ends O num (relBd ends O z) ε R j)
    (hJ : stages ends O (relBd ends O z) ε ≤ J) {n : ℕ} (hn : len R J ≤ n) :
    (run ends O num (relBd ends O z) ε R J n).out = corrFinal ends O num (relBd ends O z) ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  by_cases hk : k < len (Fintype.card V) (Fintype.card E)
  · rw [run_second hk.le, epoch_out hk, run_len, epoch_end hnum h rfl sound_start,
      grown_start_eq hO z ε hJ]
    rfl
  · exact run_out_final hO hnum z R J (by omega)

/-! ### Locality and memory -/

/-- The two states agree at `v` and on the edges at `v`. -/
structure Same (ends : E → V × V) (v : V) (s s' : State V E) : Prop where
  lab : s.cell.lab v = s'.cell.lab v
  par : s.cell.par v = s'.cell.par v
  y : s.cell.y v = s'.cell.y v
  act : s.cell.act v = s'.cell.act v
  wave : s.wave v = s'.wave v
  edges : ∀ h, endOf ends h = v → (h.1 ∈ s.edges ↔ h.1 ∈ s'.edges)
  out : ∀ h, endOf ends h = v → s.out h.1 = s'.out h.1

theorem run_par (R J n : ℕ) {v : V} {h : E × Bool}
    (hh : (run ends O num σ ε R J n).cell.par v = some h) : endOf ends h = v := by
  unfold run at hh
  induction n generalizing h with
  | zero => exact absurd hh (by simp [exec, init, ClusterAutomaton.start])
  | succ n ih =>
    rw [exec] at hh
    cases hP : program R J (Fintype.card V) (Fintype.card E) n <;> rw [hP] at hh
    · change newPar ends O num _ _ v = _ at hh
      unfold newPar at hh
      split_ifs at hh
      exact (mem_links.1 (mem_filter.1 (pick_mem hh)).1).2
    · exact ih hh
    · exact ih hh
    · exact ih hh
    · exact absurd hh (by simp [step, ClusterAutomaton.start])
    · exact ih hh

/-- **Bounded signal speed**: one site per step. -/
theorem run_same (hO : ∀ v, ¬ O v) (R J : ℕ) {σ' : V → F2} {ε' : Finset E} (n : ℕ) :
    ∀ v, (∀ w, Within ends O n v w → σ w = σ' w ∧
      ∀ h, endOf ends h = w → (h.1 ∈ ε ↔ h.1 ∈ ε')) →
      Same ends v (run ends O num σ ε R J n) (run ends O num σ' ε' R J n) := by
  induction n with
  | zero =>
    intro v hv
    exact ⟨rfl, rfl, rfl, rfl, rfl, (hv v (.refl _ _)).2, fun _ _ => rfl⟩
  | succ n ih =>
    intro v hv
    have hS := ih v fun w hw => hv w hw.succ
    have hN : ∀ h, endOf ends h = v → Same ends (endOf ends (mirror h))
        (run ends O num σ ε R J n) (run ends O num σ' ε' R J n) := fun h hh =>
      ih _ fun w hw => hv w (hh ▸ .step (hO _) hw)
    have hpar := fun h => run_par (ends := ends) (O := O) (num := num) (σ := σ') (ε := ε') R J n
      (v := v) (h := h)
    obtain ⟨hσ, hε⟩ := hv v (.refl _ _)
    unfold run at hS hN hpar ⊢
    rw [exec, exec]
    set P := program R J (Fintype.card V) (Fintype.card E)
    set s := exec ends O num σ ε P (init O num ε) n
    set s' := exec ends O num σ' ε' P (init O num ε') n
    cases P n with
    | rest => exact hS
    | seed =>
      refine ⟨hS.lab, hS.par, hS.y, hS.act, ?_, hS.edges, hS.out⟩
      change seedWave s.cell.act v = seedWave s'.cell.act v
      unfold seedWave
      rw [hS.act]
    | wave =>
      refine ⟨hS.lab, hS.par, hS.y, hS.act, ?_, hS.edges, hS.out⟩
      change newWave ends s.edges s.wave v = newWave ends s'.edges s'.wave v
      unfold newWave
      congr 1
      rw [hS.wave]
      congr 1
      refine image_congr fun h hh => ?_
      have hh' := (mem_filter.1 hh).2
      simp only [(hN h hh').wave, hS.edges h hh']
    | grow b =>
      refine ⟨hS.lab, hS.par, hS.y, hS.act, hS.wave, fun h hh => ?_, hS.out⟩
      change h.1 ∈ growEdges ends s.edges s.wave b ↔ h.1 ∈ growEdges ends s'.edges s'.wave b
      have hw : ∀ c, s.wave (endOf ends (h.1, c)) = s'.wave (endOf ends (h.1, c)) := by
        intro c
        obtain ⟨e, b'⟩ := h
        by_cases hc : c = b'
        · subst hc; rw [hh]; exact hS.wave
        · obtain rfl : c = !b' := by cases b' <;> cases c <;> simp_all
          exact (hN _ hh).wave
      simp only [growEdges, mem_filter, mem_univ, true_and, hS.edges h hh, hw]
    | save =>
      refine ⟨rfl, rfl, rfl, rfl, rfl, hε, fun h hh => ?_⟩
      have h1 := hN h hh
      obtain ⟨e, b⟩ := h
      change corr ends s.cell e = corr ends s'.cell e
      unfold corr
      refine sum_congr rfl fun c _ => ?_
      by_cases hc : c = b
      · subst hc; rw [hh, hS.par, hS.y]
      · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
        have h2 : s.cell.par (endOf ends (e, !b)) = s'.cell.par (endOf ends (e, !b)) := h1.par
        have h3 : s.cell.y (endOf ends (e, !b)) = s'.cell.y (endOf ends (e, !b)) := h1.y
        rw [h2, h3]
    | comm =>
      have hlinks : links ends s.edges v = links ends s'.edges v := by
        ext h
        rw [mem_links, mem_links]
        exact and_congr_left fun hh => hS.edges h hh
      refine ⟨?_, ?_, ?_, ?_, hS.wave, hS.edges, hS.out⟩
      · change newLab ends O num _ s.cell.lab v = newLab ends O num _ s'.cell.lab v
        unfold newLab
        congr 2
        rw [hlinks]
        exact image_congr fun h hh => by rw [(hN h (mem_links.1 hh).2).lab]
      · change newPar ends O num _ s.cell.lab v = newPar ends O num _ s'.cell.lab v
        unfold newPar
        rw [hlinks, hS.lab]
        congr 2
        exact filter_congr fun h hh => by rw [(hN h (mem_links.1 hh).2).lab]
      · change newY ends O σ s.cell.par s.cell.y v = newY ends O σ' s'.cell.par s'.cell.y v
        unfold newY
        rw [hσ, sum_filter, sum_filter]
        congr 2
        refine sum_congr rfl fun h _ => ?_
        by_cases hh : endOf ends h = v
        · rw [(hN h hh).par, (hN h hh).y]
        · simp [hh]
      · change newAct ends O s.cell.par s.cell.y s.cell.act v =
          newAct ends O s'.cell.par s'.cell.y s'.cell.act v
        unfold newAct
        rw [hS.par, hS.y]
        cases hp : s'.cell.par v with
        | none => rfl
        | some h => simp only [(hN h (hpar h hp)).act]

theorem run_lab_le (hnum : ∀ v, num v < Fintype.card V) (R J n : ℕ) (v : V) :
    (run ends O num σ ε R J n).cell.lab v ≤ Fintype.card V * (Fintype.card V + 1) := by
  have hbase : ClusterAutomaton.base O num v ≤ Fintype.card V * (Fintype.card V + 1) := by
    unfold ClusterAutomaton.base
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_right _ (hnum v)
  unfold run
  induction n with
  | zero => exact hbase
  | succ n ih =>
    rw [exec]
    cases program R J (Fintype.card V) (Fintype.card E) n with
    | comm => exact (newLab_le_base _ _ v).trans hbase
    | save => exact hbase
    | seed => exact ih
    | wave => exact ih
    | grow b => exact ih
    | rest => exact ih

theorem run_wave_le (R J n : ℕ) (v : V) :
    (run ends O num σ ε R J n).wave v ≤ Fintype.card V := by
  unfold run
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [exec]
    cases program R J (Fintype.card V) (Fintype.card E) n with
    | comm => exact ih
    | save => exact Nat.zero_le _
    | seed =>
      change seedWave _ v ≤ _
      unfold seedWave
      split_ifs
      · exact Nat.zero_le _
      · exact le_rfl
    | wave => exact (newWave_le_self _ _ v).trans ih
    | grow b => exact ih
    | rest => exact ih

end Rule

end UnionFind.DoublingAutomaton
