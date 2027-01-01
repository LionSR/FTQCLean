/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.ClusterAutomaton

/-!
# The union-find decoder as a cellular automaton

The decoder of Delfosse–Nickerson run by one processor on each vertex of the detector graph, with
signals between neighbours only.

The state (`Machine`) consists of the state `Cell` of `ClusterAutomaton`, the grown half-edges and
an output bit on every edge. All processors carry out the same instruction at the same time:

* `comm`: a step of `ClusterAutomaton.comm` on the edges grown completely;
* `grow`: a vertex with `act v = 1` grows a half-edge along each of its edges;
* `save`: write the correction to the output and restart from the input.

An *epoch* with parameters `R`, `T` consists of `T` times `3R + 4` steps `comm` and a step `grow`,
followed by `3R + 4` steps `comm` and a step `save`: `(3R + 5)(T + 1)` steps. The program has two
epochs: a short one, and a long one whose parameters `|V|` and `2|E|` suffice for every input.

## Main results

* `run_out_final`: after the second epoch the output is the union-find correction `ufCorr`, always.
* `run_out_early`: if all depths are at most `R` and the growth takes at most `T` rounds, the output
  equals `ufCorr` from the end of the first epoch on, and never changes again.
* `run_same`: after `n` steps the state at `v` depends only on the input within distance `n` of `v`,
  where paths do not pass through open vertices. So this is a decoder with bounded signal speed.
* `run_lab_le`: labels are at most `|V| (|V| + 1)`.

The common clock is an assumption: the instruction is a function of the number of steps.

Sources: N. Delfosse and N. H. Nickerson, arXiv:1709.06218v3, Algorithm 1, for the decoder.
Strictly local implementations exist: T. Chan and S. C. Benjamin, *Actis: a strictly local
union-find decoder*, arXiv:2305.18534, also flood identity numbers and send the syndrome along
pointers to the root of each cluster; N. Liyanage, Y. Wu, A. Deters and L. Zhong, arXiv:2301.08419,
use a central controller. Their running times are worst-case bounds and simulations. The machine
here is a simplified version made for proofs, and the statements proved about it are not in these
sources.
-/

open Finset Peeling

namespace UnionFind.Automaton

open ClusterAutomaton

variable {V E : Type*}

/-- The states of all processors and the output. -/
@[ext] structure Machine (V E : Type*) where
  /-- label, pointer and parities -/
  cell : Cell V E
  /-- the grown half-edges -/
  half : Finset (E × Bool)
  /-- the output -/
  out : E → F2

/-- The instructions. -/
inductive Instr
  | comm | grow | save | rest

section Rule

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O] (num : V → ℕ)
variable (σ : V → F2) (ε : Finset E)

/-- Vertices with `act v = 1` grow. -/
def growHalf (act : V → F2) (H : Finset (E × Bool)) : Finset (E × Bool) :=
  univ.filter fun h => h ∈ H ∨ act (endOf ends h) = 1 ∨
    (mirror h ∈ H ∧ act (endOf ends (mirror h)) = 1)

/-- One step of the machine. -/
noncomputable def step : Instr → Machine V E → Machine V E
  | .comm, s => { s with cell := comm ends O num (grownEdges s.half) σ s.cell }
  | .grow, s => { s with half := growHalf ends s.cell.act s.half }
  | .save, s => ⟨start O num, initHalves ε, corr ends s.cell⟩
  | .rest, s => s

/-- The machine with the program `P` from the state `s`. -/
noncomputable def exec (P : ℕ → Instr) (s : Machine V E) : ℕ → Machine V E
  | 0 => s
  | n + 1 => step ends O num σ ε (P n) (exec P s n)

/-- The number of steps of an epoch. -/
def len (R T : ℕ) : ℕ := (3 * R + 5) * (T + 1)

/-- The program of an epoch. -/
def epoch (R T n : ℕ) : Instr :=
  if n % (3 * R + 5) < 3 * R + 4 then .comm else if n / (3 * R + 5) < T then .grow else .save

/-- The program of two epochs. -/
def program (R T R' T' n : ℕ) : Instr :=
  if n < len R T then epoch R T n
  else if n - len R T < len R' T' then epoch R' T' (n - len R T) else .rest

/-- The initial state. -/
def init : Machine V E := ⟨start O num, initHalves ε, 0⟩

/-- **The decoder**: the state after `n` steps on the syndrome `σ` and the erasure `ε`. The first
epoch has parameters `R`, `T`; the second is long enough for every input. -/
noncomputable def run (R T : ℕ) : ℕ → Machine V E :=
  exec ends O num σ ε (program R T (Fintype.card V) (Fintype.card (E × Bool))) (init O num ε)

/-- **The correction of the union-find decoder** which the automaton computes. -/
noncomputable def ufCorr : E → F2 := corr ends (fix ends O num (ufErasure ends O σ ε) σ)

variable {ends O num σ ε}

theorem exec_add (P : ℕ → Instr) (s : Machine V E) (a b : ℕ) :
    exec ends O num σ ε P s (a + b) =
      exec ends O num σ ε (fun i => P (a + i)) (exec ends O num σ ε P s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← add_assoc, exec, ih]; rfl

theorem exec_congr {P Q : ℕ → Instr} (s : Machine V E) {n : ℕ} (h : ∀ i < n, P i = Q i) :
    exec ends O num σ ε P s n = exec ends O num σ ε Q s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [exec, exec, ih fun i hi => h i (by omega), h n (by omega)]

theorem exec_comm {P : ℕ → Instr} (s : Machine V E) {n : ℕ} (h : ∀ i < n, P i = .comm) :
    exec ends O num σ ε P s n =
      { s with cell := (comm ends O num (grownEdges s.half) σ)^[n] s.cell } := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exec, ih fun i hi => h i (by omega), h n (by omega), Function.iterate_succ_apply']
    rfl

/-! ### One epoch -/

theorem epoch_comm {R T t i : ℕ} (hi : i < 3 * R + 4) :
    epoch R T ((3 * R + 5) * t + i) = .comm := by
  rw [epoch, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), ite_eq_left hi]

theorem epoch_last {R T t : ℕ} :
    epoch R T ((3 * R + 5) * t + (3 * R + 4)) = if t < T then .grow else .save := by
  rw [epoch, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), ite_eq_right (lt_irrefl _),
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

/-- One growth step on the limit state is a round of the union-find growth. -/
theorem growHalf_fix (hnum : Function.Injective num) (t : ℕ) :
    growHalf ends (fix ends O num (grownAt ends O σ ε t) σ).act (halves ends O σ ε t) =
      halves ends O σ ε (t + 1) := by
  ext ⟨e, b⟩
  rw [mem_halves_succ, growHalf, mem_filter, fix_act_iff hnum, fix_act_iff hnum]
  simp [mirror]

/-- During an epoch in which all depths are at most `R` the automaton follows the growth. -/
theorem epoch_grown (hnum : Function.Injective num) {R T : ℕ}
    (hR : ∀ t ≤ T, ∀ v, dep ends O num (grownAt ends O σ ε t) v ≤ R) {s : Machine V E}
    (hs : Sound ends O num ε s.cell) (hH : s.half = initHalves ε) {t : ℕ} (ht : t ≤ T) :
    let s' := exec ends O num σ ε (epoch R T) s ((3 * R + 5) * t)
    s'.half = halves ends O σ ε t ∧ Sound ends O num (grownAt ends O σ ε t) s'.cell := by
  induction t with
  | zero => exact ⟨hH, by rw [grownAt_zero]; exact hs⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    set s' := exec ends O num σ ε (epoch R T) s ((3 * R + 5) * t)
    have h3 : exec ends O num σ ε (epoch R T) s ((3 * R + 5) * (t + 1)) =
        ⟨fix ends O num (grownAt ends O σ ε t) σ, halves ends O σ ε (t + 1), s'.out⟩ := by
      rw [show (3 * R + 5) * (t + 1) = (3 * R + 5) * t + (3 * R + 4) + 1 by ring, exec,
        epoch_last, ite_eq_left (by omega), exec_add, exec_comm _ fun i hi => epoch_comm hi]
      change Machine.mk ((comm ends O num (grownEdges s'.half) σ)^[3 * R + 4] s'.cell)
        (growHalf ends ((comm ends O num (grownEdges s'.half) σ)^[3 * R + 4] s'.cell).act
          s'.half) s'.out = _
      rw [h1, show grownEdges (halves ends O σ ε t) = grownAt ends O σ ε t from rfl,
        iterate_comm (hR t (by omega)) h2, growHalf_fix hnum]
    rw [h3]
    refine ⟨rfl, fun v => ?_⟩
    change _ ≤ (fix ends O num _ σ).lab v
    rw [fix_lab]
    exact pot_anti (grownAt_mono (Nat.le_succ t)) v

/-- The state at the end of an epoch in which all depths are at most `R`. -/
theorem epoch_end (hnum : Function.Injective num) {R T : ℕ}
    (hR : ∀ t ≤ T, ∀ v, dep ends O num (grownAt ends O σ ε t) v ≤ R) {s : Machine V E}
    (hs : Sound ends O num ε s.cell) (hH : s.half = initHalves ε) :
    exec ends O num σ ε (epoch R T) s (len R T) =
      ⟨start O num, initHalves ε, corr ends (fix ends O num (grownAt ends O σ ε T) σ)⟩ := by
  obtain ⟨h1, h2⟩ := epoch_grown hnum hR hs hH le_rfl
  set s' := exec ends O num σ ε (epoch R T) s ((3 * R + 5) * T)
  rw [show len R T = (3 * R + 5) * T + (3 * R + 4) + 1 by unfold len; ring, exec,
    epoch_last, ite_eq_right (lt_irrefl _), exec_add, exec_comm _ fun i hi => epoch_comm hi]
  change Machine.mk _ _ (corr ends ((comm ends O num (grownEdges s'.half) σ)^[3 * R + 4]
    s'.cell)) = _
  rw [h1, show grownEdges (halves ends O σ ε T) = grownAt ends O σ ε T from rfl,
    iterate_comm (hR T le_rfl) h2]

/-- The output does not change before the end of an epoch. -/
theorem epoch_out {R T n : ℕ} (hn : n < len R T) (s : Machine V E) :
    (exec ends O num σ ε (epoch R T) s n).out = s.out := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exec]
    have h1 := ih (by omega)
    have h2 : epoch R T n = .comm ∨ epoch R T n = .grow := by
      unfold epoch
      split_ifs with h h'
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have h3 := Nat.div_add_mod n (3 * R + 5)
        have h4 := Nat.mod_lt n (show 0 < 3 * R + 5 by omega)
        have h5 : (3 * R + 5) * T ≤ (3 * R + 5) * (n / (3 * R + 5)) :=
          Nat.mul_le_mul_left _ (not_lt.1 h')
        have h6 : len R T = (3 * R + 5) * T + (3 * R + 5) := by unfold len; ring
        omega
    rcases h2 with h2 | h2 <;> rw [h2] <;> exact h1

/-- The state after an epoch, whatever happened during it, is initial up to the output. -/
theorem epoch_reset {R T : ℕ} (s : Machine V E) :
    (exec ends O num σ ε (epoch R T) s (len R T)).cell = start O num ∧
      (exec ends O num σ ε (epoch R T) s (len R T)).half = initHalves ε := by
  rw [show len R T = (3 * R + 5) * T + (3 * R + 4) + 1 by unfold len; ring, exec,
    epoch_last, ite_eq_right (lt_irrefl _)]
  exact ⟨rfl, rfl⟩

/-! ### The two epochs -/

theorem run_len (R T : ℕ) : run ends O num σ ε R T (len R T) =
    exec ends O num σ ε (epoch R T) (init O num ε) (len R T) :=
  exec_congr _ fun i hi => by rw [program, ite_eq_left hi]

theorem run_second {R T n : ℕ} (hn : n ≤ len (Fintype.card V) (Fintype.card (E × Bool))) :
    run ends O num σ ε R T (len R T + n) =
      exec ends O num σ ε (epoch (Fintype.card V) (Fintype.card (E × Bool)))
        (run ends O num σ ε R T (len R T)) n := by
  unfold run
  rw [exec_add]
  refine exec_congr _ fun i hi => ?_
  rw [program, ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left (by omega)]

/-- **After the second epoch the output is the union-find correction**, for every input. -/
theorem run_out_final (hnum : Function.Injective num) (R T : ℕ) {n : ℕ}
    (hn : len R T + len (Fintype.card V) (Fintype.card (E × Bool)) ≤ n) :
    (run ends O num σ ε R T n).out = ufCorr ends O num σ ε := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨h1, h2⟩ := epoch_reset (ends := ends) (O := O) (num := num) (σ := σ) (ε := ε)
      (R := R) (T := T) (init O num ε)
    rw [← run_len] at h1 h2
    rw [run_second le_rfl, epoch_end hnum (fun t _ v => (dep_lt v).le)
      (by rw [h1]; exact sound_start) h2]
    rfl
  | succ n hn ih =>
    unfold run at ih ⊢
    rw [exec, program, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ih

/-- **For inputs with small clusters the output is final after the first epoch.** -/
theorem run_out_early (hnum : Function.Injective num) {R T : ℕ}
    (hR : ∀ t ≤ T, ∀ v, dep ends O num (grownAt ends O σ ε t) v ≤ R)
    (hT : grownAt ends O σ ε T = ufErasure ends O σ ε) {n : ℕ} (hn : len R T ≤ n) :
    (run ends O num σ ε R T n).out = ufCorr ends O num σ ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  by_cases hk : k < len (Fintype.card V) (Fintype.card (E × Bool))
  · rw [run_second hk.le, epoch_out hk, run_len, epoch_end hnum hR sound_start rfl, hT]
    rfl
  · exact run_out_final hnum R T (by omega)

/-! ### Locality and memory -/

/-- `w` can be reached from `v` by at most `n` edges without passing through an open vertex. -/
inductive Within (ends : E → V × V) (O : V → Prop) : ℕ → V → V → Prop
  | refl (n : ℕ) (v : V) : Within ends O n v v
  | step {n : ℕ} {h : E × Bool} {w : V} : ¬ O (endOf ends (mirror h)) →
      Within ends O n (endOf ends (mirror h)) w → Within ends O (n + 1) (endOf ends h) w

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidablePred O] in
theorem Within.succ {n : ℕ} {v w : V} (h : Within ends O n v w) : Within ends O (n + 1) v w := by
  induction h with
  | refl n v => exact .refl _ _
  | step hO _ ih => exact .step hO ih

/-- The two states agree at the vertex `v` and on the edges at `v`. -/
structure Same (ends : E → V × V) (v : V) (s s' : Machine V E) : Prop where
  lab : s.cell.lab v = s'.cell.lab v
  par : s.cell.par v = s'.cell.par v
  y : s.cell.y v = s'.cell.y v
  act : s.cell.act v = s'.cell.act v
  half : ∀ h, endOf ends h = v →
    (h ∈ s.half ↔ h ∈ s'.half) ∧ (mirror h ∈ s.half ↔ mirror h ∈ s'.half)
  out : ∀ h, endOf ends h = v → s.out h.1 = s'.out h.1

omit [Fintype V] [DecidableEq V] [DecidablePred O] in
theorem mem_grownEdges_half {H : Finset (E × Bool)} (h : E × Bool) :
    h.1 ∈ grownEdges H ↔ h ∈ H ∧ mirror h ∈ H := by
  obtain ⟨e, b⟩ := h
  cases b
  · simp [grownEdges, mirror]
  · simp [grownEdges, mirror, and_comm]

/-- A pointer of `v` is a half-edge at `v`. -/
theorem run_par (R T n : ℕ) {v : V} {h : E × Bool}
    (hh : (run ends O num σ ε R T n).cell.par v = some h) : endOf ends h = v := by
  unfold run at hh
  induction n generalizing h with
  | zero => exact absurd hh (by simp [exec, init, start])
  | succ n ih =>
    rw [exec] at hh
    cases hP : program R T (Fintype.card V) (Fintype.card (E × Bool)) n <;> rw [hP] at hh
    · change newPar ends O num _ _ v = _ at hh
      unfold newPar at hh
      split_ifs at hh
      exact (mem_links.1 (mem_filter.1 (pick_mem hh)).1).2
    · exact ih hh
    · exact absurd hh (by simp [step, start])
    · exact ih hh

/-- Open vertices do not take part: their state is constant. -/
theorem run_open (R T n : ℕ) {v : V} (hv : O v) :
    (run ends O num σ ε R T n).cell.lab v = 0 ∧ (run ends O num σ ε R T n).cell.par v = none ∧
      (run ends O num σ ε R T n).cell.y v = 0 ∧ (run ends O num σ ε R T n).cell.act v = 0 := by
  have hbase : base O num v = 0 := ite_eq_left hv
  have hstart : (start O num : Cell V E).lab v = 0 ∧ (start O num : Cell V E).par v = none ∧
      (start O num : Cell V E).y v = 0 ∧ (start O num : Cell V E).act v = 0 :=
    ⟨hbase, rfl, rfl, rfl⟩
  unfold run
  induction n with
  | zero => exact hstart
  | succ n ih =>
    rw [exec]
    cases program R T (Fintype.card V) (Fintype.card (E × Bool)) n with
    | comm =>
      exact ⟨Nat.le_zero.1 ((newLab_le_base _ _ v).trans hbase.le),
        ite_eq_left (ih.1.trans hbase.symm), ite_eq_left hv, ite_eq_left hv⟩
    | grow => exact ih
    | save => exact hstart
    | rest => exact ih

/-- **Bounded signal speed.** After `n` steps the state at a vertex that is not open, and the
output on its edges, depend only on the syndrome and the erasure within distance `n`, where paths do
not pass through open vertices. -/
theorem run_same (R T : ℕ) {σ' : V → F2} {ε' : Finset E} (n : ℕ) :
    ∀ v, ¬ O v → (∀ w, Within ends O n v w → σ w = σ' w ∧
      ∀ h, endOf ends h = w → (h.1 ∈ ε ↔ h.1 ∈ ε')) →
      Same ends v (run ends O num σ ε R T n) (run ends O num σ' ε' R T n) := by
  have hinit : ∀ v, (∀ h, endOf ends h = v → (h.1 ∈ ε ↔ h.1 ∈ ε')) →
      ∀ h, endOf ends h = v → (h ∈ initHalves ε ↔ h ∈ initHalves ε') ∧
        (mirror h ∈ initHalves ε ↔ mirror h ∈ initHalves ε') :=
    fun v hv h hh => by simp [initHalves, hv h hh]
  induction n with
  | zero =>
    intro v _ hv
    obtain ⟨-, h2⟩ := hv v (.refl _ _)
    exact ⟨rfl, rfl, rfl, rfl, hinit v h2, fun _ _ => rfl⟩
  | succ n ih =>
    intro v hO hv
    have hS := ih v hO fun w hw => hv w hw.succ
    -- the state at the other end of an edge
    have hN : ∀ h, endOf ends h = v →
        (run ends O num σ ε R T n).cell.lab (endOf ends (mirror h)) =
          (run ends O num σ' ε' R T n).cell.lab (endOf ends (mirror h)) ∧
        (run ends O num σ ε R T n).cell.par (endOf ends (mirror h)) =
          (run ends O num σ' ε' R T n).cell.par (endOf ends (mirror h)) ∧
        (run ends O num σ ε R T n).cell.y (endOf ends (mirror h)) =
          (run ends O num σ' ε' R T n).cell.y (endOf ends (mirror h)) ∧
        (run ends O num σ ε R T n).cell.act (endOf ends (mirror h)) =
          (run ends O num σ' ε' R T n).cell.act (endOf ends (mirror h)) := by
      intro h hh
      by_cases hO' : O (endOf ends (mirror h))
      · obtain ⟨a1, a2, a3, a4⟩ := run_open (ends := ends) (num := num) (σ := σ) (ε := ε) R T n hO'
        obtain ⟨b1, b2, b3, b4⟩ := run_open (ends := ends) (num := num) (σ := σ') (ε := ε')
          R T n hO'
        exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm⟩
      · have := ih _ hO' fun w hw => hv w (hh ▸ .step hO' hw)
        exact ⟨this.lab, this.par, this.y, this.act⟩
    obtain ⟨hσ, hε⟩ := hv v (.refl _ _)
    unfold run at hS hN ⊢
    rw [exec, exec]
    set P := program R T (Fintype.card V) (Fintype.card (E × Bool))
    set s := exec ends O num σ ε P (init O num ε) n
    set s' := exec ends O num σ' ε' P (init O num ε') n
    cases P n with
    | rest => exact hS
    | save =>
      refine ⟨rfl, rfl, rfl, rfl, hinit v hε, fun h hh => ?_⟩
      have h1 := hN h hh
      obtain ⟨e, b⟩ := h
      change corr ends s.cell e = corr ends s'.cell e
      unfold corr
      refine sum_congr rfl fun c _ => ?_
      by_cases hc : c = b
      · subst hc; rw [hh, hS.par, hS.y]
      · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
        have h2 : s.cell.par (endOf ends (e, !b)) = s'.cell.par (endOf ends (e, !b)) := h1.2.1
        have h3 : s.cell.y (endOf ends (e, !b)) = s'.cell.y (endOf ends (e, !b)) := h1.2.2.1
        rw [h2, h3]
    | grow =>
      refine ⟨hS.lab, hS.par, hS.y, hS.act, fun h hh => ?_, hS.out⟩
      obtain ⟨h1, h2⟩ := hS.half h hh
      have h3 := (hN h hh).2.2.2
      have h4 := hS.act
      change (h ∈ growHalf ends s.cell.act s.half ↔ h ∈ growHalf ends s'.cell.act s'.half) ∧
        (mirror h ∈ growHalf ends s.cell.act s.half ↔ mirror h ∈ growHalf ends s'.cell.act s'.half)
      simp only [growHalf, mem_filter, mem_univ, true_and, mirror_mirror, h1, h2, h3, hh, h4]
    | comm =>
      have hlinks : links ends (grownEdges s.half) v = links ends (grownEdges s'.half) v := by
        ext h
        rw [mem_links, mem_links]
        refine and_congr_left fun hh => ?_
        rw [mem_grownEdges_half, mem_grownEdges_half, (hS.half h hh).1, (hS.half h hh).2]
      refine ⟨?_, ?_, ?_, ?_, hS.half, hS.out⟩
      · change newLab ends O num _ s.cell.lab v = newLab ends O num _ s'.cell.lab v
        unfold newLab
        congr 2
        rw [hlinks]
        exact image_congr fun h hh => by rw [(hN h (mem_links.1 hh).2).1]
      · change newPar ends O num _ s.cell.lab v = newPar ends O num _ s'.cell.lab v
        unfold newPar
        rw [hlinks, hS.lab]
        congr 2
        exact filter_congr fun h hh => by rw [(hN h (mem_links.1 hh).2).1]
      · change newY ends O σ s.cell.par s.cell.y v = newY ends O σ' s'.cell.par s'.cell.y v
        unfold newY
        rw [hσ, sum_filter, sum_filter]
        congr 2
        refine sum_congr rfl fun h _ => ?_
        by_cases hh : endOf ends h = v
        · rw [(hN h hh).2.1, (hN h hh).2.2.1]
        · simp [hh]
      · change newAct ends O s.cell.par s.cell.y s.cell.act v =
          newAct ends O s'.cell.par s'.cell.y s'.cell.act v
        unfold newAct
        rw [hS.par, hS.y]
        cases hp : s'.cell.par v with
        | none => rfl
        | some h => simp only [(hN h (run_par R T n hp)).2.2.2]

/-- The labels need at most `2 log₂ (|V| + 1)` bits if the identity numbers are below `|V|`. -/
theorem run_lab_le (hnum : ∀ v, num v < Fintype.card V) (R T n : ℕ) (v : V) :
    (run ends O num σ ε R T n).cell.lab v ≤ Fintype.card V * (Fintype.card V + 1) := by
  have hbase : base O num v ≤ Fintype.card V * (Fintype.card V + 1) := by
    unfold base
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_right _ (hnum v)
  unfold run
  induction n with
  | zero => exact hbase
  | succ n ih =>
    rw [exec]
    cases program R T (Fintype.card V) (Fintype.card (E × Bool)) n with
    | comm => exact (newLab_le_base _ _ v).trans hbase
    | grow => exact ih
    | save => exact hbase
    | rest => exact ih

end Rule

end UnionFind.Automaton
