/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Interface

/-!
# The selector followed by a circuit

One schedule for every raw input, stochastic and signed noise on it, and the theorem that a single
circuit selects its prepared input from a classical word.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

/-!
## Projecting arbitrary marked replacements through the real selection circuit
-/

section

variable (z : Relay x t) [DecidableEq J] [Fintype J] (u : Net G J C (grid Q S))
    (hg : G.Bounded w) (hu : u.events.Nodup)

def project (hg : G.Bounded w) (hu : u.events.Nodup) (F : Finset (Names z S J)) :=
  (graph u hg hu).mark ((partition z S J).flags F)

theorem project_self (F : Finset (Names z S J)) (j : J) (hj : Sum.inl j ∈ F) :
    j ∈ project z u hg hu F :=
  self_reached u hg hu _ j ((ordinary_flag z S J F j).mpr hj)

theorem project_output (F : Finset (Names z S J)) (i : grid Q S) :
    u.struck (fun j => decide (j ∈ project z u hg hu F)) i = false →
      alarm z S J F i.2 = false := by
  rw [producer_flag]
  intro hi
  exact Bool.eq_false_iff.mpr fun ha => of_decide_eq_false hi
    (last_reached u hg hu _ i ((control_flag z S J F i.2).mpr ha))

theorem project_full [Nonempty S] (b : Wire S Q) {F : Finset (Names z S J)}
    {h : Names z S J → Bool} (hd : Hits F h) :
    (board z S J u).full ((menu G x).intact _) h ≤
      ((selected x b u).full (G.intact J) (fun j => decide (j ∈ project z u hg hu F))).comap
        (cascade (atWords C (z.coding S b) (z.coding S b))) :=
  board_full z S J hd b u _
    (fun j hj he => of_decide_eq_false hj (project_self z u hg hu F j he))
    (project_output z u hg hu F)

end

/-!
## Uniform effective noise for a single physical selection interface
-/

section

open SignedClock RecordChronology

def tolerance (Q : Ports) (w : ℕ) (η : ℝ) :=
  min Stored.ceiling ((η / 4 ^ (w + 1)) ^ (Fintype.card Q + 1) / 256)

theorem tolerance_pos (Q : Ports) (w : ℕ) {η : ℝ} (h : 0 < η) :
    0 < tolerance Q w η :=
  lt_min ceiling_pos (by positivity)

theorem tolerance_small (Q : Ports) (w : ℕ) (η : ℝ) :
    tolerance Q w η ≤ Stored.ceiling := min_le_left _ _

variable {Z : Type} [AddCommGroup Z] {g : Gauge Z} {c δ η : ℝ}
    [Fintype J] [DecidableEq J] (z : Relay x t)
    {W : Finset (Names z S J) → Z}

theorem projected_bound (u : Net G J C (grid Q S)) (hg : G.Bounded w)
    (hu : u.events.Nodup) (hz : Charge z.alarm δ (256 * δ))
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (h1 : η ≤ 1) (hp : δ ≤ tolerance Q w η)
    (hc : 0 ≤ c) (hw : Bounded g W c δ) :
    Bounded g (push (project z u hg hu) W) c η := by
  let ρ := η / 4 ^ (w + 1)
  have he : 256 * δ ≤ ρ ^ (Fintype.card Q + 1) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mp (hp.trans (min_le_right _ _))
  have hr : 0 ≤ ρ := by unfold ρ; positivity
  have hr' : ρ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (4 : ℝ) ^ (w + 1))).mpr
    rw [one_mul]
    exact h1.trans (one_le_pow₀ (by norm_num))
  have hh := (partition z S J).parallel (sensor_charge z S J hz hδ) hδ
    (by positivity) hc hw
  have h := (graph u hg hu).charge (Nat.succ_pos _) hc (by positivity) hr hr' he hh
  have hm : 4 ^ (w + 1) * ρ = η := by
    unfold ρ
    field_simp
  rw [push_comp, hm] at h
  exact h

end

/-!
## Inserting raw symbols without changing a quantum spectator
-/

section

open Entrance

def insertion (C : Ports) (y : Wire A Q) : Wire C Q ↪ Wire (side A C) Q where
  toFun := Sum.elim y
  inj' := fun _ _ he => funext fun i => congrFun he (.inr i)

def feed (C : Ports) (y : Wire A Q) : Device Q C (side A C) :=
  (SupportedChannel.embed (insertion C y)).channel

theorem feed_tp (C : Ports) (y : Wire A Q) : (feed C y).IsTP :=
  (SupportedChannel.embed (insertion C y)).tp

theorem feed_pull (C : Ports) (y : Wire A Q) :
    (feed C y).adjoint.map = atWords C y y := by
  apply LinearMap.ext
  intro M
  ext i j
  rw [pull_sum]
  change ((∑ _ : Unit, sandwich
    (Matrix.of fun z v => if z = insertion C y v then (1 : ℂ) else 0)
    (Matrix.of fun z v => if z = insertion C y v then (1 : ℂ) else 0)) M) i j = _
  rw [Fintype.sum_unique, sandwich_apply]
  simp [Matrix.mul_apply, atWords]
  rfl

theorem feed_density (y : Wire A Q) (v : Wire C Q) :
    (feed C y).map (density v) = density (Sum.elim y v : Wire (side A C) Q) := by
  let M : Act Q (side A C) C :=
    Matrix.of fun z w => if z = insertion C y w then 1 else 0
  let w : Wire (side A C) Q := Sum.elim y v
  have he : M * loadWord v = loadWord w := by
    ext i j
    simp [M, Matrix.mul_apply, loadWord]
    rfl
  change (KrausFamily.single M).map (density v) = density w
  rw [density_formula v, density_formula w, KrausFamily.map_single, ← he,
    Matrix.conjTranspose_mul, ← Matrix.mul_assoc M, Matrix.mul_assoc (M * loadWord v)]

end

section

variable (z : Relay x t) [DecidableEq J] [Fintype J] [Nonempty S]
    (u : Net G J C (grid Q S)) (hg : G.Bounded w) (hu : u.events.Nodup)
    {F : Finset (Names z S J)} {h : Names z S J → Bool}

/-!
## The same circuit for every input and an arbitrary following quantum computation
-/

def continueOn (z : Relay x t) (S : Ports) (v : Net G J A B) :=
  (embed x v).index (left z S J)

def chosenRun (x : Q) (b : Wire S Q) (v : Net G J (grid Q S) B) := (selected x b u).thenDo v

def run (v : Net G J (grid Q S) B) := (board z S J u).thenDo (continueOn z S v)

omit [Nonempty S] in
theorem follow (hd : Hits F h) (v : Net G J A B) :
    (continueOn z S v).full ((menu G x).intact _) h ≤
      v.full (G.intact J) (fun j => decide (j ∈ project z u hg hu F)) := by
  rw [continueOn, Net.full_index (embed x v) (left z S J) h (h ∘ left z S J)
    (fun _ _ => rfl), embed_full]
  exact Net.full_widen (fun i hi => Bool.eq_false_iff.mpr fun hj =>
    of_decide_eq_false hi (project_self z u hg hu F i (hd _ hj))) (fun _ _ _ => rfl) _

theorem run_full (b : Wire S Q) (hd : Hits F h) (v : Net G J (grid Q S) B) :
    (run z u v).full ((menu G x).intact _) h ≤
      ((chosenRun (x := x) u b v).full (G.intact J)
        (fun j => decide (j ∈ project z u hg hu F))).comap
        (cascade (atWords C (z.coding S b) (z.coding S b))) := by
  apply paired_le
  intro L hl R hr
  have hl' : (atWords C (z.coding S b) (z.coding S b)).comp L ∈
      (selected x b u).full (G.intact J) (fun j => decide (j ∈ project z u hg hu F)) :=
    project_full z u hg hu b hd hl
  exact Net.full_seq hl' (follow z u hg hu hd v hr)

/-!
## Trace preservation at an independent quantum output or a measured terminal cut
-/

theorem supported (b : Wire S Q) (hd : Hits F h) (v : Net G J (grid Q S) B)
    {K : Device Q (side (grid z.pins S) C) B}
    (hk : (run z u v).Supports ((menu G x).intact _) h K) :
    (chosenRun u x b v).Supports (G.intact J) (fun j => decide (j ∈ project z u hg hu F))
      (K.comp (feed C (z.coding S b))) := by
  refine ⟨hk.tp.comp (feed_tp _ _), ?_⟩
  have he : (K.comp (feed C (z.coding S b))).adjoint.map =
      (feed C (z.coding S b)).adjoint.map.comp K.adjoint.map :=
    LinearMap.ext (pull_comp _ _)
  rw [he, feed_pull]
  exact run_full z u hg hu b hd v hk.mem

def finished (v : Net G J (grid Q S) B) (a : Net G J B R) :=
  (run z u v).thenDo (continueOn z S a)

theorem measured (b : Wire S Q) (hd : Hits F h) (v : Net G J (grid Q S) B)
    (a : Net G J B R) {K : Device Q (side (grid z.pins S) C) R}
    (hk : (finished z u v a).Accounts ((menu G x).intact _) h K) :
    ∃ M, ((chosenRun u x b v).thenDo a).Accounts
      (G.intact J) (fun j => decide (j ∈ project z u hg hu F)) M ∧
        ∀ ρ, M.map ρ = K.map ((feed C (z.coding S b)).map ρ) := by
  obtain ⟨X, hx, hp⟩ := hk.stages
  have hc {T : Ports} (Y : Device Q (side (grid z.pins S) C) T) :
      (Y.comp (feed C (z.coding S b))).adjoint.map =
        (atWords C (z.coding S b) (z.coding S b)).comp Y.adjoint.map := by
    apply LinearMap.ext
    intro M
    rw [pull_comp, feed_pull, LinearMap.comp_apply]
  have hm : ((X.comp (feed C (z.coding S b))).adjoint.map,
      (K.comp (feed C (z.coding S b))).adjoint.map) ∈
        cutPairs ((chosenRun u x b v).full (G.intact J)
          (fun j => decide (j ∈ project z u hg hu F)))
          (a.full (G.intact J) (fun j => decide (j ∈ project z u hg hu F))) := by
    rw [hc, hc]
    exact cut_map (cascade (atWords C (z.coding S b) (z.coding S b)))
      (cascade (atWords C (z.coding S b) (z.coding S b))) hp fun L hl R hr h₁ =>
        cut_mem (run_full z u hg hu b hd v hl) (follow z u hg hu hd a hr) h₁
  exact ⟨K.comp (feed C (z.coding S b)),
    ⟨⟨hk.tp.comp (feed_tp _ _), (Net.cut_full hm).2⟩, _, supported z u hg hu b hd v hx, hm⟩,
    KrausFamily.map_comp _ _⟩

theorem measured_basis (b : Wire S Q) (hd : Hits F h) (v : Net G J (grid Q S) B)
    (a : Net G J B R) {K : Device Q (side (grid z.pins S) C) R}
    (hk : (finished z u v a).Accounts ((menu G x).intact _) h K) (y : Wire C Q) :
    ∃ M, ((chosenRun u x b v).thenDo a).Accounts
      (G.intact J) (fun j => decide (j ∈ project z u hg hu F)) M ∧
        M.map (Entrance.density y) =
          K.map (Entrance.density (Sum.elim (z.coding S b) y :
            Wire (side (grid z.pins S) C) Q)) := by
  obtain ⟨M, hm, he⟩ := measured z u hg hu b hd v a hk
  exact ⟨M, hm, (he _).trans (congrArg K.map (feed_density _ _))⟩

end

section

variable (z : Relay x t) [Nonempty S] (u : Net G J C (grid Q S))
    (v : Net G J (grid Q S) B) (a : Net G J B R)

/-!
## Disjointness and occupancy with the following circuit and terminal
-/

theorem board_active {j : J} (hj : Sum.inl j ∈ (board z S J u).events) : j ∈ u.events := by
  rw [board, junction, Net.events, Net.events, Net.events, wireIn, wireOut,
    Net.events_index, Net.events_index, Net.events_index, (embed_clock _ _).events] at hj
  rcases List.mem_append.mp hj with hh | hh
  · rcases List.mem_append.mp hh with hc | hc
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hc
      exact False.elim (Sum.inr_ne_inl he)
    obtain ⟨_, h, he⟩ := List.mem_map.mp hc
    exact Sum.inl.inj he ▸ h
  obtain ⟨_, _, he⟩ := List.mem_map.mp hh
  exact False.elim (Sum.inr_ne_inl he)

def original (u : Net G J C (grid Q S)) (v : Net G J (grid Q S) B) (a : Net G J B R) :=
  (u.thenDo v).thenDo a

theorem order_events : (finished z u v a).events =
    (board z S J u).events ++ (v.events ++ a.events).map (left z S J) := by
  rw [finished, run, Net.events, Net.events, continueOn, continueOn, Net.events_index,
    Net.events_index, (embed_clock _ _).events, (embed_clock _ _).events,
    List.map_append, List.append_assoc]

theorem finished_once (hn : (original u v a).events.Nodup) :
    (finished z u v a).events.Nodup := by
  rw [original, Net.events, Net.events, List.append_assoc, List.nodup_append] at hn
  rw [order_events, List.nodup_append]
  refine ⟨board_once _ _ _ _ hn.1, hn.2.1.map (left z S J).injective, ?_⟩
  intro i hi j hj he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
  subst i
  exact hn.2.2 _ (board_active z u hi) _ hk rfl

theorem finished_size :
    (finished z u v a).events.length ≤
      (original u v a).events.length + Fintype.card S * (Stored.allowance t + 1) := by
  rw [order_events, List.length_append, List.length_map, List.length_append,
    original, Net.events, Net.events, List.length_append, List.length_append]
  have := board_size z S J u
  omega

/-!
## A one-tick increase in the complete physical schedule
-/

theorem finished_time (ht : (original u v a).Timed) (he : u.ticks = t) :
    (finished z u v a).Timed ∧ (finished z u v a).ticks = (original u v a).ticks + 1 := by
  obtain ⟨hb, hc⟩ := board_timed z S J u ht.1.1 he
  refine ⟨⟨⟨hb, (Net.timed_index _ _).mpr ((embed_clock x v).timed ht.1.2)⟩,
    (Net.timed_index _ _).mpr ((embed_clock x a).timed ht.2)⟩, ?_⟩
  rw [finished, run, Net.ticks, Net.ticks, hc, continueOn, continueOn, Net.ticks_index,
    Net.ticks_index, (embed_clock _ _).ticks, (embed_clock _ _).ticks, original, Net.ticks,
    Net.ticks, he]
  omega

theorem finished_space :
    (finished z u v a).space ≤ (original u v a).space +
      Fintype.card S * (Stored.allowance t + (1 + Fintype.card Q)) := by
  rw [finished, run, Net.space, Net.space, continueOn, continueOn, Net.space_index,
    Net.space_index, (embed_clock _ _).space, (embed_clock _ _).space, original, Net.space,
    Net.space]
  have := board_space z S J u
  omega

omit [Nonempty S] in
theorem prefix_once (hn : (original u v a).events.Nodup) : u.events.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp hn).1).1

end

/-!
## Transporting inclusive estimates through packing and selection
-/

section

open PhysicalClock SignedClock RecordChronology

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {φ : Finset I → Finset J} {δ η μ : ℝ}

/-- The transformation applies to group-valued weights and, separately,
to the marginal of a classical fault law. It does not stipulate success
of any gate or any logical chain. -/
def Converts (φ : Finset I → Finset J) (δ η : ℝ) :=
  ∀ (Z : Type) [AddCommGroup Z] (g : Gauge Z) (W : Finset I → Z) {b : ℝ},
    0 ≤ b → Bounded g W b δ → Bounded g (push φ W) b η

theorem Converts.thenMap [Fintype L] [DecidableEq L] {ψ : Finset J → Finset L}
    (h : Converts φ δ η) (k : Converts ψ η μ) :
    Converts (fun F => ψ (φ F)) δ μ := by
  intro Z _ g W b hb hw
  rw [← push_comp]
  exact k Z g _ hb (h Z g _ hb hw)

theorem Converts.lift (wire : J → Option I) (hw : ReuseLE wire 1)
    (hδ : 0 ≤ δ) (h1 : δ ≤ 1) : Converts (pull wire) δ δ := by
  intro Z _ g W b hb hp
  exact Bounded.pull wire hw hb hδ h1 (by rwa [pow_one])

def live (u : Net G J A B) (j : J) : Option u.Live :=
  if h : j ∈ u.events.toFinset then some ⟨j, h⟩ else none

omit [Fintype J] in
theorem live_iff (u : Net G J A B) (j : J) (i : u.Live) :
    live u j = some i ↔ j = i.val := by
  constructor
  · unfold live
    split
    · exact fun he => congrArg Subtype.val (Option.some.inj he)
    simp
  rintro rfl
  simp [live, i.property]

theorem packed_cut (u : Net G J A B) (F : Finset u.Live) (i : J)
    (hi : i ∈ u.events) : u.enumerate i ∈ F ↔ i ∈ pull (live u) F := by
  rw [mem_pull]
  refine ⟨fun h => ⟨_, h, (live_iff _ _ _).mpr (Net.enumerate_val hi).symm⟩, ?_⟩
  rintro ⟨j, hj, he⟩
  have hh : u.enumerate i = j := Subtype.ext
    ((Net.enumerate_val hi).trans ((live_iff _ _ _).mp he))
  rwa [hh]

theorem packed_bound (u : Net G J A B) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    Converts (pull (live u)) δ δ :=
  Converts.lift _ (reuseLE_one _ fun i j a hi hj =>
    ((live_iff u i a).mp hi).trans ((live_iff u j a).mp hj).symm) hδ h1

end

/-!
## Numbered physical locations and one fixed noise budget
-/

section

variable (z : Relay x t) [DecidableEq J] [Fintype J] [Nonempty S]
    (u : Net G J C (grid Q S)) (hg : G.Bounded w) (hu : u.events.Nodup)
    {F : Finset (Names z S J)} {h : Names z S J → Bool}

open PhysicalClock SignedClock

def projection (hg : G.Bounded w) (hu : u.events.Nodup) (v : Net G J (grid Q S) B)
    (a : Net G J B R) (F : Finset (finished z u v a).Live) :=
  project z u hg hu (pull (live (finished z u v a)) F)

theorem rate {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1)
    (hz : Charge z.alarm (tolerance Q w η) (256 * tolerance Q w η))
    (v : Net G J (grid Q S) B) (a : Net G J B R) :
    Converts (projection z u hg hu v a) (tolerance Q w η) η := by
  have hp := (tolerance_pos Q w hη).le
  have h2 : tolerance Q w η ≤ 1 := by
    have := tolerance_small Q w η
    linarith [ceiling_le]
  exact (packed_bound _ hp h2).thenMap (ψ := project z u hg hu)
    (fun _ _ _ _ _ hc hw => projected_bound z u hg hu hz hp hη.le h1 le_rfl hc hw)

theorem packed_result (b : Wire S Q) (v : Net G J (grid Q S) B)
    (a : Net G J B R) (F : Finset (finished z u v a).Live)
    {K : Device Q (side (grid z.pins S) C) R}
    (hk : (finished z u v a).packed.Accounts
      ((menu G x).intact _) (fun i => decide (i ∈ F)) K) (y : Wire C Q) :
    ∃ M, ((chosenRun u x b v).thenDo a).Accounts (G.intact J)
      (fun j => decide (j ∈ projection z u hg hu v a F)) M ∧
        M.map (Entrance.density y) =
          K.map (Entrance.density (Sum.elim (z.coding S b) y :
            Wire (side (grid z.pins S) C) Q)) := by
  let r := finished z u v a
  let E := pull (live r) F
  have hh : Hits E (fun j => decide (j ∈ E)) := fun _ h => of_decide_eq_true h
  have he (j) (hj : j ∈ r.events) : decide (r.enumerate j ∈ F) = decide (j ∈ E) :=
    decide_eq_decide.mpr (packed_cut r F j hj)
  exact measured_basis z u hg hu b hh v a (Net.index_accounts r _ _ _ he hk) y

end

/-!
## A single circuit choosing a bank for any raw classical input
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S]

def memory (x : Q) (t : ℕ) (ht : 0 < t) : Relay x t := (plan_at t ht).some.relay x

theorem memory_charge (x : Q) (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ Stored.ceiling) :
    Charge (memory x t ht).alarm δ (256 * δ) :=
  (memory x t ht).alarm_charge ((plan_at t ht).some.stable x hδ h1) hδ h1

/-- Selection applies to every candidate preparation, following
computation and terminal. The ordered choice of a candidate is
used only in the comparison. The executed circuit contains a
measured selector in each column, with one control memory per
column for exactly the duration of preparation. -/
theorem connected_input (x : Q) (hg : G.Bounded w)
    (u : Net G J C (grid Q S)) (v : Net G J (grid Q S) B) (a : Net G J B R)
    (hn : (original u v a).events.Nodup) (ht : (original u v a).Timed) :
    let z := memory x u.ticks u.ticks_pos
    let r := (finished z u v a).packed
    let φ := projection z u hg (prefix_once u v a hn) v a
    r.Numbered ∧ r.Timed ∧ r.ticks = (original u v a).ticks + 1 ∧
    r.space ≤ (original u v a).space +
      Fintype.card S * (Stored.allowance u.ticks + (1 + Fintype.card Q)) ∧
    r.events.length ≤ (original u v a).events.length +
      Fintype.card S * (Stored.allowance u.ticks + 1) ∧
    Fintype.card (side (grid z.pins S) C) ≤
      Fintype.card C + Fintype.card S * Stored.allowance u.ticks ∧
    (∀ η : ℝ, 0 < η → η ≤ 1 → 0 < tolerance Q w η ∧ Converts φ (tolerance Q w η) η) ∧
    ∀ (b : Wire S Q) (y : Wire C Q) F K,
      r.Accounts ((menu G x).intact _) (fun i => decide (i ∈ F)) K →
      ∃ M, ((chosenRun u x b v).thenDo a).Accounts (G.intact J)
        (fun j => decide (j ∈ φ F)) M ∧ M.map (Entrance.density y) =
          K.map (Entrance.density (Sum.elim (z.coding S b) y :
            Wire (side (grid z.pins S) C) Q)) := by
  intro z r φ
  have hh := finished_time z u v a ht rfl
  refine ⟨Net.packed_numbered (finished_once z u v a hn), (Net.packed_timed _).mpr hh.1,
    (Net.packed_ticks _).trans hh.2, (Net.packed_space _).trans_le (finished_space z u v a),
    (Net.packed_length _).trans_le (finished_size z u v a), board_pins z S, ?_,
    fun b y F _ hk => packed_result z u hg (prefix_once u v a hn) b v a F hk y⟩
  intro η hp he
  have h := tolerance_pos Q w hp
  exact ⟨h, rate z u hg _ hp he (memory_charge x _ h.le (tolerance_small Q w η)) v a⟩

end

section

open PhysicalClock SignedClock RecordChronology

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {φ : Finset I → Finset J} {δ η μ : ℝ}

/-!
## Testing two signed trajectories through a common selector projection
-/

section

variable [Fintype L] [DecidableEq L] {U : Finset L} {Z : Type} [AddCommGroup Z]

theorem Converts.estimate (h : Converts φ δ (Seam.strength m w)) (c : Seam.Chain m w r U)
    (wire : L × Address m r → Option J) (hw : ReuseLE wire 1)
    {g : Gauge Z} {W : Finset I → Z} (hp : Bounded g W 1 δ) :
    g.size (∑ F with (c.coarse wire (φ F)).Nonempty, W F) ≤
      Seam.amount m w r (Fintype.card L) := by
  have hh := c.estimate wire hw (h Z g W zero_le_one hp)
  rw [push_sum] at hh
  exact hh

variable [Fintype O]

theorem Converts.distance (h : Converts φ δ (Seam.strength m w))
    (c : Seam.Chain m w r U) (wire : L × Address m r → Option J)
    (hw : ReuseLE wire 1) (T U : (I → Mode) → O → ℝ)
    (ht : SignedClock.Bounded (variation O) (paths T (Seam.active I)) 1 δ)
    (hu : SignedClock.Bounded (variation O) (paths U (Seam.active I)) 1 δ)
    (he : ∀ F, c.coarse wire (φ F) = ∅ →
      ∀ E ⊆ F, T (mask (Seam.active I) E) = U (mask (Seam.active I) E)) :
    totalVariationDistance (T (Seam.active I)) (U (Seam.active I)) ≤ Seam.amount m w r (Fintype.card
        L) := by
  rw [totalVariationDistance_eq_half_mul]
  change 1 / 2 * (variation O).size (T (Seam.active I) - U (Seam.active I)) ≤ _
  rw [Seam.cancellation T U (fun F => (c.coarse wire (φ F)).Nonempty)
    (fun F hF => he F (not_nonempty_iff_eq_empty.mp hF))]
  have hh (X Y : O → ℝ) :
      (variation O).size (X - Y) ≤ (variation O).size X + (variation O).size Y := by
    simpa using variation_le 1 X Y zero_le_one
  have hh' := (hh _ _).trans (add_le_add (h.estimate c wire hw ht) (h.estimate c wire hw hu))
  exact (mul_le_mul_of_nonneg_left hh' (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith)

end

/-!
## Testing the two failure sets on the same physical sample
-/

section

variable {N Ω : Type} [Fintype N] [DecidableEq N] [Fintype Ω] [Fintype O]
    [Fintype L] [DecidableEq L] {U V : Finset L}

theorem Converts.parents (h : Converts φ δ (Seam.strength m w))
    (t : Seam.Chain m w r U) (s : Seam.Chain m w r V)
    (law : FaultRecordLaw N Ω) (owner : N → I)
    (hb : ∀ j, ∑ i with owner i = j, law.rates i ≤ δ)
    (wire : L × Address m r → Option J) (hw : ReuseLE wire 1)
    (out : Finset N × Ω → O → ℝ)
    (hout : ∀ x, IsProbDist (out x)) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (he : ∀ x, t.coarse wire (φ (x.1.image owner)) = ∅ →
      s.coarse wire (φ (x.1.image owner)) = ∅ → out x = ideal) :
    totalVariationDistance (mix law out) ideal ≤ 2 * Seam.amount m w r (Fintype.card L) := by
  let p := law.pushLaw (fun F _ => F.image owner) (fun _ => δ) (Draw.push law owner hb)
  let bad (F : Finset I) := (t.coarse wire (φ F)).Nonempty ∨ (s.coarse wire (φ F)).Nonempty
  have ht := h.estimate t wire hw (Seam.marginal_bound p (fun _ => le_rfl))
  have hs := h.estimate s wire hw (Seam.marginal_bound p (fun _ => le_rfl))
  have hm : (∑ x : Finset N × Ω with bad (x.1.image owner), law.joint x.1 x.2) ≤
      2 * Seam.amount m w r (Fintype.card L) := by
    rw [sum_pairs law (fun F => F.image owner) bad, two_mul]
    refine le_trans ?_ (add_le_add ((le_abs_self _).trans ht) ((le_abs_self _).trans hs))
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun F _ => ?_
    have := p.stochastic.nonneg F
    change (if bad F then ∑ o, p.joint F o else 0) ≤ _
    unfold bad
    split_ifs <;> first | linarith | tauto
  refine le_trans (totalVariationDistance_mixture_le (fun _ => law.joint_nonneg _ _)
    (by rw [Fintype.sum_prod_type]; exact law.stochastic.sum_eq_one) hout hi _ ?_) hm
  intro x hx
  unfold bad at hx
  rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hx
  exact he x hx.1 hx.2

end

end

end Selector

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
