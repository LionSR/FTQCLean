/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Schedule.ParTower
import FTQCLean.FT.NearestNeighbor.Routed.Realize
import FTQCLean.FT.NearestNeighbor.Routed.Live

/-!
# Towers of routed circuits with sites, and their level reduction with CP faults

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): concatenation when only gates between neighbouring sites are allowed.
One level (`LevelLayout.next`) is

1. the Steane compilation `compile` of the scheduled circuit of the level below, every step of it a
   window of steps in which each segment has its place (`QSpec.pctime`);
2. the routing of the `CNOT`s along paths of ancillas (`QSpec.rconv`), every block of `7 K + 1`
   steps run in the time of one step of the compiled circuit (`QSpec.rtime`);
3. the filling of the idle steps with wait locations (`wfill`).

What depends on the geometry is a `LevelLayout`: the windows, the paths and the sites of a level as
functions of the sites of the level below. The two geometries are two lines
(`FTQCLean.FT.LocalCP`) and the square grid (`FTQCLean.FT.GridCP`).

One level maps adversarial noise of rates `r` to noise on the level below with the rates
`fragStep (rC K G) (20 (7 K + 1) (rD K G)) 1 r` (`LevelLayout.profileReduces_next`): the waits, then
the routed gates, then the level reduction of the Steane compilation (Theorem 14.6, Section 14.7.2).

The class of noise: block-local CP faults seeing the selected gate, every qubit with its own
environment, the ancillas of a path those of the moved qubit (see
`FTQCLean.FT.NearestNeighbor.Routed.Realize`). It contains the independent stochastic error model of
Definitions 10.2 and 10.3, every location a separate channel on its qubits, so it assumes nothing
beyond the book.

## Main definitions

* `SiteSpec`, `SiteSpec.Placed`: a scheduled circuit with a site for every qubit; it is placed if
  `CNOT`s act on neighbours and a site holds one qubit in use at a time.
* `QSpec.routed`: a scheduled circuit, its `CNOT`s routed, filled with wait locations.
* `LevelLayout`, `LevelLayout.next`, `rtowerQ`, `LevelLayout.tower`: the layout of a level, one
  level, the tower.
* `rtowerOwner`: the qubit of the level `0` a qubit of a level descends from.
* `rD`, `rF`, `rC`, `rInj`: waits, size factor, constant of the level reduction, factor of the rate
  of an injection.

## Main statements

* `LevelLayout.isSched_tower`, `LevelLayout.isFull_tower`, `LevelLayout.resetFirst_tower`: every
  level is a valid schedule without idle steps that resets every qubit before using it.
* `LevelLayout.tower_card_le`: a level multiplies the size by at most `rF R K G`.
* `LevelLayout.exists_advNoise_tower`: noise of rate `p` on the level `l` is noise on the level `0`
  with the rate `(C p) ^ (2 ^ l) / C`, `C = rC K G`, at the ordinary locations and `rInj K G p` at
  the injections.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

/-! ### Circuits with sites -/

/-- **A scheduled circuit with a site for every qubit.** -/
structure SiteSpec (S Q : Type) [Fintype Q] [DecidableEq Q] (Out : Type) extends TSpec Q Out where
  /-- The site of each qubit. -/
  site : Q → S

/-- **A placed circuit** (Section 15.2.2): every `CNOT` acts on neighbours, and two distinct qubits
in use at the same step are at distinct sites. -/
def SiteSpec.Placed {S Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type} (T : SiteSpec S Q Out)
    (Adj : S → S → Prop) : Prop :=
  (∀ j q q', T.spec.kind j = .cx q q' → Adj (T.site q) (T.site q')) ∧
    ∀ q q' t, q ≠ q' → T.spec.Live T.time q t → T.spec.Live T.time q' t → T.site q ≠ T.site q'

variable {S Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type} {n R K G : ℕ}

/-! ### A routed circuit with wait locations -/

/-- **A scheduled circuit with its `CNOT`s routed**: the routed circuit in its schedule, every idle
step filled with a wait location. -/
noncomputable def QSpec.routed (A : QSpec Q n Out) (rt : Routes Q R K) (τ : Fin (n + 2) → ℕ)
    (site : LQ Q R → S) : SiteSpec S (LQ Q R) Out where
  n := (A.rconv rt).wn (A.rtime rt τ)
  spec := (A.rconv rt).wfill (A.rtime rt τ)
  time := (A.rconv rt).wtime (A.rtime rt τ)
  site := site

/-- **The number of locations a location of the routed circuit stands for**, its waits and itself,
if no qubit is idle more than `G` steps before the routing. -/
def rD (K G : ℕ) : ℕ := 2 * (7 * K + 1) * (G + 2) + 1

section Routed

variable {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ}

theorem QSpec.isSched_routed (h : A.IsSched τ) (rt : Routes Q R K) (site : LQ Q R → S) :
    (A.routed rt τ site).spec.IsSched (A.routed rt τ site).time :=
  QSpec.isSched_wfill (QSpec.isSched_rtime h rt)

theorem QSpec.isFull_routed (h : A.IsSched τ) (rt : Routes Q R K) (site : LQ Q R → S) :
    (A.routed rt τ site).spec.IsFull (A.routed rt τ site).time :=
  QSpec.isFull_wfill (QSpec.isSched_rtime h rt)

theorem QSpec.resetFirst_routed (h : A.ResetFirst) (rt : Routes Q R K) (τ : Fin (n + 2) → ℕ)
    (site : LQ Q R → S) : (A.routed rt τ site).spec.ResetFirst :=
  QSpec.resetFirst_wfill (QSpec.resetFirst_rconv h rt) _

omit [DecidableEq Q] in
/-- A data qubit has `2 R` ancillas. -/
theorem card_LQ (R : ℕ) : Fintype.card (LQ Q R) = (2 * R + 1) * Fintype.card Q := by
  simp only [LQ, Lane, Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
  ring

/-- **The size of a routed circuit with wait locations**, its qubits included. -/
theorem QSpec.routed_card_le (hS : A.IsSched τ) (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G)
    (rt : Routes Q R K) (site : LQ Q R → S) :
    (A.routed rt τ site).n + 2 + Fintype.card (LQ Q R) ≤
      (4 * R + 1) * Fintype.card Q + (n + 2) * ((7 * K + 1) * rD K G) := by
  have h : (A.routed rt τ site).n + 2 ≤ _ :=
    A.wn_rconv_add_two_le rt _ (D := rD K G) (QSpec.wlen_rtime_le hS hG rt)
  rw [card_LQ]
  have e : (4 * R + 1) * Fintype.card Q =
      2 * R * Fintype.card Q + (2 * R + 1) * Fintype.card Q := by ring
  omega

/-- **Noise on a routed circuit with wait locations is noise on the circuit** (Theorem 14.6): the
rate of an ordinary location is multiplied by the number `(7 K + 1) rD K G` of locations it stands
for, the rate of an injection is unchanged. -/
theorem QSpec.profileReduces_routed [Nonempty Q] [Fintype Out] [DecidableEq Out]
    (hS : A.IsSched τ) (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G) (rt : Routes Q R K)
    (site : LQ Q R → S) (I : Type) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I
      ((A.routed rt τ site).spec.circuit.noisyViewAny (A.routed rt τ site).spec.layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) (A.routed rt τ site).spec.injKind A.injKind r
      (fun b => if b then r true else ((7 * K + 1) * rD K G : ℕ) * r false) := by
  intro ν hν
  have hr₁ : (0 : Bool → ℝ) ≤ fun b => if b then r true else (rD K G : ℕ) * r false := by
    rintro (_ | _)
    · exact mul_nonneg (by positivity) (hr false)
    · exact hr true
  obtain ⟨ν₂, h2, hν₂⟩ := (A.rconv rt).profileReduces_wfill (A.rtime rt τ) (D := rD K G)
    (QSpec.wlen_rtime_le hS hG rt) I hr ν hν
  obtain ⟨ν₁, h1, hν₁⟩ := A.profileReduces_rconv rt I hr₁ ν₂ hν₂
  refine ⟨ν₁, h1.trans h2, fun L => (hν₁ L).trans_eq ?_⟩
  cases A.injKind L
  · simp only [Bool.false_eq_true, ite_false]
    push_cast
    ring
  · simp only [ite_true]

/-- Wait locations do not extend the steps a qubit of a routed circuit is in use. -/
theorem QSpec.live_of_live_routed {rt : Routes Q R K} {site : LQ Q R → S} {x : LQ Q R} {t : ℕ}
    (h : (A.routed rt τ site).spec.Live (A.routed rt τ site).time x t) :
    (A.rconv rt).Live (A.rtime rt τ) x t :=
  QSpec.live_of_live_wfill h

/-- **A routed circuit is placed** if its paths are walks on sites away from the data, the data
qubits in use at one step are at distinct sites, and so are the ancillas of the paths of two
`CNOT`s run at the same step. -/
theorem QSpec.placed_routed {rt : Routes Q R K} {site : LQ Q R → S} {Adj : S → S → Prop}
    (hsymm : ∀ u v, Adj u v → Adj v u) (hrt : rt.OnSites site)
    (hadj : ∀ j a b, A.kind j = .cx a b → rt.IsWalk site Adj a b)
    (hdata : ∀ q q' t, q ≠ q' → A.Live τ q t → A.Live τ q' t → site (q, none) ≠ site (q', none))
    (hsep : ∀ j j' a a' x x', j ≠ j' → τ j = τ j' → A.kind j = .cx a x.1 →
      A.kind j' = .cx a' x'.1 → x ∈ routePath rt a x.1 → x' ∈ routePath rt a' x'.1 →
      x.2 ≠ none → x'.2 ≠ none → site x ≠ site x') :
    (A.routed rt τ site).Placed Adj := by
  -- a data qubit and an ancilla in use at one step
  have hmix : ∀ {q : Q} {x : LQ Q R} {t : ℕ}, x.2 ≠ none →
      (A.rconv rt).Live (A.rtime rt τ) (q, none) t → (A.rconv rt).Live (A.rtime rt τ) x t →
      site x ≠ site (q, none) := by
    intro q x t hx2 hq hx
    obtain ⟨hP, -⟩ := QSpec.live_of_live_rconv hq
    rcases QSpec.lane_of_live_rconv hx2 hx with ⟨s, hs, -⟩ | ⟨j, a, -, hm, -⟩
    · have : s.val < (lanePrefix Q R).length := s.isLt
      omega
    · exact hrt.ne_data hm hx2 q
  refine ⟨fun y x x' hy => ?_, fun X X' t hne hX hX' he => ?_⟩
  · obtain ⟨j, hj⟩ := QSpec.exists_kind_eq_cx_of_wfill hy
    exact QSpec.adj_rconv hsymm site A rt hadj j x x' hj
  replace hX := QSpec.live_of_live_routed hX
  replace hX' := QSpec.live_of_live_routed hX'
  change site X = site X' at he
  by_cases h1 : X.2 = none <;> by_cases h2 : X'.2 = none
  · obtain ⟨q, o⟩ := X
    obtain ⟨q', o'⟩ := X'
    obtain rfl : o = none := h1
    obtain rfl : o' = none := h2
    exact hdata q q' _ (fun h => hne (by rw [h])) (QSpec.live_of_live_rconv hX).2
      (QSpec.live_of_live_rconv hX').2 he
  · obtain ⟨q, o⟩ := X
    obtain rfl : o = none := h1
    exact hmix h2 hX hX' he.symm
  · obtain ⟨q', o'⟩ := X'
    obtain rfl : o' = none := h2
    exact hmix h1 hX' hX he
  · obtain ⟨j, j', a, a', hjj, hτ, hj, hj', hm, hm'⟩ := QSpec.exists_routes_of_live_rconv hne h1 h2
      (fun a hm hm' => hne (hrt.inj hm hm' h1 h2 he)) hX hX'
    exact hsep j j' a a' X X' hjj hτ hj hj' hm hm' h1 h2 he

end Routed

/-! ### The levels -/

/-- The index of a qubit of a block: `0, …, 48`. -/
def mqIdx : MQ → ℕ
  | .inl p => 7 * p.1.val + p.2.val
  | .inr p => 21 + 14 * p.1.val + 7 * p.2.1.val + p.2.2.val

/-- `mqIdx` takes the values `0, …, 48`. -/
theorem mqIdx_lt (x : MQ) : mqIdx x < 49 := by
  rcases x with ⟨a, b⟩ | ⟨c, d, e⟩
  · have := a.isLt
    have := b.isLt
    simp only [mqIdx]
    omega
  · have := c.isLt
    have := d.isLt
    have := e.isLt
    simp only [mqIdx]
    omega

/-- The qubits of a block have distinct indices. -/
theorem mqIdx_injective : Function.Injective mqIdx := by
  rintro (⟨a, b⟩ | ⟨c, d, e⟩) (⟨a', b'⟩ | ⟨c', d', e'⟩) h <;> simp only [mqIdx] at h
  · have := a.isLt; have := b.isLt; have := a'.isLt; have := b'.isLt
    rw [show a = a' from Fin.ext (by omega), show b = b' from Fin.ext (by omega)]
  · have := a.isLt; have := b.isLt
    omega
  · have := a'.isLt; have := b'.isLt
    omega
  · have := c.isLt; have := d.isLt; have := e.isLt
    have := c'.isLt; have := d'.isLt; have := e'.isLt
    rw [show c = c' from Fin.ext (by omega), show d = d' from Fin.ext (by omega),
      show e = e' from Fin.ext (by omega)]

/-- **The layout of a level**, as a function of the sites of the level below: the paths of the
`CNOT`s, the sites of the qubits, and the place of every segment in the window of its step. `R`, `K`
and `G` bound the ancillas per qubit, the length of a path and the idle steps. -/
structure LevelLayout (S : Type) (R K G : ℕ) where
  /-- The number of steps of the compiled circuit per step of the level below. -/
  window : ℕ
  /-- The first step of the segment of a location in its window. -/
  start : ∀ {Q : Type}, (Q → S) → QK Q → ℕ
  /-- The paths of the `CNOT`s. -/
  routes : ∀ {Q : Type}, (Q → S) → Routes (Q × MQ) R K
  /-- The sites of the qubits. -/
  site : ∀ {Q : Type}, (Q → S) → LQ (Q × MQ) R → S
  /-- Every segment runs in its window. -/
  start_add_le : ∀ {Q : Type} (s : Q → S) (a : QK Q), start s a + 459 ≤ window
  /-- The bound on the idle steps. -/
  window_le : 2 * window ≤ G + 2
  /-- The number of ancillas is small against the number of locations. -/
  lanes_le : 98 * R ≤ 459 * (7 * K + 1)

/-- **The qubits of the level `k`** of a tower with `2 R` ancillas per qubit. -/
def rtowerQ (R : ℕ) (Q : Type) : ℕ → Type
  | 0 => Q
  | k + 1 => LQ (rtowerQ R Q k × MQ) R

instance rtowerQ.instFintype (R : ℕ) (Q : Type) [Fintype Q] : ∀ k, Fintype (rtowerQ R Q k)
  | 0 => inferInstanceAs (Fintype Q)
  | k + 1 =>
    letI := rtowerQ.instFintype R Q k
    inferInstanceAs (Fintype (LQ (rtowerQ R Q k × MQ) R))

instance rtowerQ.instDecidableEq (R : ℕ) (Q : Type) [DecidableEq Q] :
    ∀ k, DecidableEq (rtowerQ R Q k)
  | 0 => inferInstanceAs (DecidableEq Q)
  | k + 1 =>
    letI := rtowerQ.instDecidableEq R Q k
    inferInstanceAs (DecidableEq (LQ (rtowerQ R Q k × MQ) R))

instance rtowerQ.instNonempty (R : ℕ) (Q : Type) [Nonempty Q] : ∀ k, Nonempty (rtowerQ R Q k)
  | 0 => inferInstanceAs (Nonempty Q)
  | k + 1 =>
    letI := rtowerQ.instNonempty R Q k
    inferInstanceAs (Nonempty (LQ (rtowerQ R Q k × MQ) R))

/-- **The qubit of the level `0` a qubit of the level `k` descends from**: every qubit of a level,
data or ancilla, replaces one qubit of the level below. -/
def rtowerOwner (R : ℕ) (Q : Type) : ∀ k, rtowerQ R Q k → Q
  | 0, q => q
  | k + 1, X => rtowerOwner R Q k (Prod.fst (Prod.fst (show LQ (rtowerQ R Q k × MQ) R from X)))

namespace LevelLayout

variable (E : LevelLayout S R K G)

/-- The steps of the compiled circuit of a level. -/
def segTime (T : SiteSpec S Q Out) : Fin (T.spec.nc + 2) → ℕ :=
  T.spec.pctime E.window T.time fun j => E.start T.site (T.spec.kind j)

/-- **One level of a tower**: the Steane compilation, its `CNOT`s routed, filled with wait
locations. -/
noncomputable def next (T : SiteSpec S Q Out) : SiteSpec S (LQ (Q × MQ) R) Out :=
  T.spec.compile.routed (E.routes T.site) (E.segTime T) (E.site T.site)

/-- **The tower**: the scheduled circuit with sites after `k` levels. -/
noncomputable def tower (T : SiteSpec S Q Out) : ∀ k, SiteSpec S (rtowerQ R Q k) Out
  | 0 => T
  | k + 1 => E.next (tower T k)

variable {T : SiteSpec S Q Out}

theorem isSched_segTime (h : T.spec.IsSched T.time) : T.spec.compile.IsSched (E.segTime T) :=
  QSpec.isSched_pctime h fun _ => E.start_add_le _ _

theorem gap_segTime_le (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time)
    (y : Fin (T.spec.nc + 2)) (x : Q × MQ) (hx : x ∈ T.spec.compile.blk y) :
    T.spec.compile.gap (E.segTime T) y x ≤ G :=
  (QSpec.gap_pctime_le hS hF (fun _ => E.start_add_le _ _) y hx).trans
    (by have := E.window_le; omega)

/-- **Every level of the tower is a valid schedule.** -/
theorem isSched_tower (h : T.spec.IsSched T.time) :
    ∀ k, (E.tower T k).spec.IsSched (E.tower T k).time
  | 0 => h
  | k + 1 => QSpec.isSched_routed (E.isSched_segTime (isSched_tower h k)) _ _

/-- **No qubit of a level is idle**, if this holds for the level `0`. -/
theorem isFull_tower (h : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) :
    ∀ k, (E.tower T k).spec.IsFull (E.tower T k).time
  | 0 => hF
  | k + 1 => QSpec.isFull_routed (E.isSched_segTime (E.isSched_tower h k)) _ _

/-- **Every level resets every qubit before using it**, if the level `0` does. -/
theorem resetFirst_tower (h : T.spec.ResetFirst) : ∀ k, (E.tower T k).spec.ResetFirst
  | 0 => h
  | k + 1 => QSpec.resetFirst_routed (resetFirst_tower h k).compile _ _ _

end LevelLayout

/-! ### The size -/

/-- **The factor of the size per level**: the number of locations and the number of qubits are
together multiplied by at most `rF R K G`. -/
def rF (R K G : ℕ) : ℕ := 459 * (7 * K + 1) * rD K G + 49 * (2 * R + 1)

/-- **One level multiplies the number of locations plus the number of qubits by at most
`rF R K G`.** -/
theorem LevelLayout.next_card_le (E : LevelLayout S R K G) {T : SiteSpec S Q Out}
    (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) :
    (E.next T).n + 2 + Fintype.card (LQ (Q × MQ) R) ≤ rF R K G * (T.n + 2 + Fintype.card Q) := by
  have h1 := QSpec.routed_card_le (E.isSched_segTime hS) (E.gap_segTime_le hS hF) (E.routes T.site)
    (E.site T.site)
  have h2 := Nat.mul_le_mul_right ((7 * K + 1) * rD K G) T.spec.nc_add_two_le
  have hc : Fintype.card (Q × MQ) = 49 * Fintype.card Q := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, MQ]
    ring
  have h3 : 98 * R ≤ 459 * (7 * K + 1) * rD K G :=
    E.lanes_le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h4 := Nat.mul_le_mul_right (Fintype.card Q) h3
  rw [hc] at h1
  refine h1.trans ?_
  unfold rF
  generalize Fintype.card Q = q at *
  generalize rD K G = D at *
  nlinarith [Nat.zero_le (49 * (2 * R + 1) * (T.n + 2))]

/-- **The size of the level `l` of the tower.** -/
theorem LevelLayout.tower_card_le (E : LevelLayout S R K G) {T : SiteSpec S Q Out}
    (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) :
    ∀ l, (E.tower T l).n + 2 + Fintype.card (rtowerQ R Q l) ≤
      rF R K G ^ l * (T.n + 2 + Fintype.card Q)
  | 0 => le_of_eq (by rw [pow_zero, one_mul]; rfl)
  | l + 1 => by
    have h := E.next_card_le (E.isSched_tower hS l) (E.isFull_tower hS hF l)
    have ih := tower_card_le E hS hF l
    calc (E.tower T (l + 1)).n + 2 + Fintype.card (rtowerQ R Q (l + 1))
        ≤ rF R K G * ((E.tower T l).n + 2 + Fintype.card (rtowerQ R Q l)) := h
      _ ≤ rF R K G * (rF R K G ^ l * (T.n + 2 + Fintype.card Q)) := Nat.mul_le_mul_left _ ih
      _ = rF R K G ^ (l + 1) * (T.n + 2 + Fintype.card Q) := by ring

/-! ### The level reduction -/

/-- **The constant of the level reduction**: the number of pairs of locations of the largest
extended rectangle, times the square of the largest number of locations (waits, routed gate and
itself) a location stands for. -/
def rC (K G : ℕ) : ℕ := (1363).choose 2 * ((7 * K + 1) * rD K G) ^ 2

/-- **The factor of the rate of an injection**: `2 (20 (7 K + 1) (rD K G) + 1) + 1`. -/
def rInj (K G : ℕ) : ℕ := 2 * (20 * ((7 * K + 1) * rD K G) + 1) + 1

theorem rC_pos (K G : ℕ) : (0 : ℝ) < rC K G :=
  Nat.cast_pos.2 (Nat.mul_pos (Nat.choose_pos (by norm_num))
    (pow_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) 2))

/-- **The factor of the rate of an injection is small** compared with the constant of the level
reduction, so that the raw magic states are good enough for the distillation. -/
theorem rInj_le_rC (K G : ℕ) : 149 * (105 * (rInj K G : ℝ)) ≤ 2 * rC K G := by
  have hM : 1 ≤ (7 * K + 1) * rD K G := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold rInj rC
  generalize (7 * K + 1) * rD K G = M at hM
  have hc : Nat.choose 1363 2 = 928203 := by rw [Nat.choose_two_right]
  rw [hc]
  exact_mod_cast (by nlinarith : 149 * (105 * (2 * (20 * M + 1) + 1)) ≤ 2 * (928203 * M ^ 2))

/-- One level does not shrink the circuit. -/
theorem one_le_rF (R K G : ℕ) : (1 : ℝ) ≤ rF R K G :=
  Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (by simp [rF]))

variable [Fintype Out] [DecidableEq Out]

/-- **One level maps the two rates by `fragStep`** (Theorem 14.6 with routed gates): with
`M = (7 K + 1) rD K G`, noise with the rates `r` on the next level is noise on the level with the
rate `rC K G (r false) ^ 2` at the ordinary locations and
`r true + 20 M r false + rC K G (r false) ^ 2` at the injections. -/
theorem LevelLayout.profileReduces_next [Nonempty Q] (E : LevelLayout S R K G)
    {T : SiteSpec S Q Out} (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) (I : Type)
    [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I ((E.next T).spec.circuit.noisyViewAny (E.next T).spec.layout.blk)
      (T.spec.circuit.noisyViewAny T.spec.layout.blk) (E.next T).spec.injKind T.spec.injKind r
      (fragStep (rC K G : ℝ) (20 * ((7 * K + 1) * rD K G : ℕ)) 1 r) := by
  intro ν hν
  have hr₂ : (0 : Bool → ℝ) ≤
      fun b => if b then r true else ((7 * K + 1) * rD K G : ℕ) * r false := by
    rintro (_ | _)
    · exact mul_nonneg (by positivity) (hr false)
    · exact hr true
  obtain ⟨ν₁, h1, hν₁⟩ := QSpec.profileReduces_routed (E.isSched_segTime hS)
    (E.gap_segTime_le hS hF) (E.routes T.site) (E.site T.site) I hr ν hν
  obtain ⟨ν₀, h0, hν₀⟩ := T.spec.cmLevelF.profileReduces (A := 1363) (N := 20)
    (fun j => (T.spec.cmLevelF.card_exRecPre_le j).trans (T.spec.card_exRec_le j _))
    T.spec.compile.injKind T.spec.injKind
    (fun _ hj => T.spec.cmLevelF_frag_eq_empty hj) (fun _ _ hx hxf => T.spec.cmLevelF_ord hx hxf)
    T.spec.card_fragPre_inj_le T.spec.card_fragPre_ord_le I hr₂ ν₁ hν₁
  refine ⟨ν₀, h0.trans h1, fun L => (hν₀ L).trans_eq ?_⟩
  unfold rC
  generalize (1363).choose (1 + 1) = c
  generalize (7 * K + 1) * rD K G = M
  cases T.spec.injKind L <;> simp only [fragStep, Bool.false_eq_true, ite_false, ite_true,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] <;> ring

/-- **Theorem 10.4 for a tower of routed circuits, level reduction.** If the level `0` is a valid
schedule without idle steps and `C p ≤ 1 / 2`, `C = rC K G`, noise of rate `p` on the level `l`,
wait locations and routed gates included, is noise on the level `0` with the rate
`(C p) ^ (2 ^ l) / C` at the ordinary locations and `rInj K G p` at the injections. -/
theorem LevelLayout.exists_advNoise_tower [Nonempty Q] (E : LevelLayout S R K G)
    {T : SiteSpec S Q Out} (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) {I : Type}
    [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : (rC K G : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((E.tower T l).spec.circuit.noisyViewAny (E.tower T l).spec.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise (T.spec.circuit.noisyViewAny T.spec.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if T.spec.injKind L = true then (rInj K G : ℝ) * p
        else 1 / (rC K G : ℝ) * ((rC K G : ℝ) * p) ^ 2 ^ l := by
  have hC := rC_pos K G
  have hx : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp0
  have hN : (0 : ℝ) ≤ 20 * ((7 * K + 1) * rD K G : ℕ) := by positivity
  obtain ⟨ν₀, h1, h2⟩ := exists_advNoise_zero_of_profileReduces
    (N := fun k => (E.tower T k).spec.circuit.noisyViewAny (E.tower T k).spec.layout.blk)
    (kind := fun k => (E.tower T k).spec.injKind) (mapsTo_fragStep hC.le hN 1)
    (fun k _ hr => E.profileReduces_next (E.isSched_tower hS k) (E.isFull_tower hS hF k) I hr)
    l (fun _ => p) hx ν hν
  refine ⟨ν₀, h1, fun L => (h2 L).trans ?_⟩
  split_ifs with hL
  · rw [show (E.tower T 0).spec.injKind L = true from hL]
    refine (iterate_fragStep_true_le hC hN hx hp l).trans_eq ?_
    simp only [rInj]
    push_cast
    ring
  · rw [show (E.tower T 0).spec.injKind L = false from Bool.eq_false_iff.2 hL]
    exact (iterate_fragStep_false hC.ne' _ l).le

end MemTower

end HilbertMB
