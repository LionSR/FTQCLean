/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.TwoLines.WordPlacement
import FTQCLean.FT.NearestNeighbor.Routed.Rates

/-!
# The threshold theorem with nearest-neighbour gates and the size `T polylog (T / ε)`

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.2.2 with Theorem 10.4.
An adaptive word in time steps whose gates are local on a line of cells (`CRec.WordLocal`) runs on
two lines in parallel: its program with the factories is a circuit in cells
(`CRec.inCells_auProg`), hence a circuit on a line (`QSpec.InCells.onLine`), which is converted to
two lines at its own steps (`QSpec.lineBase`). Its level `0` has

`B (15 ^ r) ^ 7 b ^ 3 (h + 1) ^ 2 W`

locations and qubits, `W` the size of the word, `b` the number of qubits of a cell and `h` the
number of cells a `CNOT` spans (`CRec.lineBase_le`): it is linear in the size of the word. The
levels are those of any layout of sites that contains two lines (`LevelLayout.HostsLines`).

## Main definitions

* `CRec.cellBase`, `CRec.ftL`, `CRec.ftNoisyL`: the level `0`, the fault-tolerant circuit on the
  sites of any layout containing two lines, and under noise.

## Main statements

* `CRec.placed_ftL`: every level is placed.
* `CRec.threshold_aword_layout`: Theorem 10.4 with gates local on the sites of a layout and size
  `K V log (2 + V / ε) ^ A`, `V = b ^ 3 (h + 1) ^ 2 W`.
-/

open Finset

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist MemEC

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R] {k b : ℕ}
  (g : Fin k → ALetter ι R) {Out : Type} (rd : (ι → F2) → (R → F2) → Out)
  (c : ι → ℕ) (idx : ι → Fin b) (h : ℕ) (σ : Fin k → ℕ) (r : ℕ)

/-! ### The level `0` -/

/-- **The steps of the program in cells**: every step of `CRec.cellTime` stretched to one slot per
offset and one for the `CNOT`s between cells. -/
noncomputable def lineTime :=
  QSpec.stretch (cellW b r + 1) (cellTime g rd σ r)
    ((auProg g rd r).cellSlot (cellP g rd c r) (offP g rd idx σ r))

/-- **The columns of the qubits of the program.** -/
noncomputable def lineCol (u : AWQ g rd r) : ℕ :=
  cellW b r * cellP g rd c r u + (offP g rd idx σ r u).val

/-- The lanes of the level `0` have `laneH b h r + 1` ancillas. -/
noncomputable abbrev laneH (b h r : ℕ) : ℕ :=
  cellW b r * (h + 1)

/-- **The program of a local adaptive word on two lines**: all gates of a step of the word at once,
with their factories. -/
noncomputable def cellBase : SiteSpec (ℕ × Bool) (LQ (AWQ g rd r) (laneH b h r + 1)) Out :=
  (auProg g rd r).lineBase (lineTime g rd c idx σ r) (lineCol g rd c idx σ r) (laneH b h r)

variable {g c idx h σ}

theorem isSched_lineTime (hσ : AWSched g σ) :
    (auProg g rd r).IsSched (lineTime g rd c idx σ r) :=
  QSpec.isSched_stretch (isSched_cellTime g rd hσ r) (QSpec.cellSlot_lt _ _ _)

/-- **The program of a local adaptive word is a circuit on a line.** -/
theorem onLine_auProg (hσ : AWSched g σ) (hc : Function.Injective fun j => (c j, idx j))
    (hloc : WordLocal c h (sh g) σ) :
    (auProg g rd r).OnLine (lineTime g rd c idx σ r) (lineCol g rd c idx σ r) (laneH b h r) :=
  (inCells_auProg g rd hσ hc hloc r).onLine

/-! ### The size of the level `0` -/

/-- **The width of a cell**: at most `2400 b (15 ^ r) ^ 2` with its slots. -/
theorem cellW_add_one_le (hb : 0 < b) (r : ℕ) : cellW b r + 1 ≤ 2400 * b * (15 ^ r) ^ 2 := by
  have h1 := card_Q_depth r
  have h2 := card_L_depth r
  have hr : r < 15 ^ r := Nat.lt_pow_self (by norm_num)
  have hG : Fintype.card (GLoc r) ≤ 27 * 15 ^ r := by
    simp only [GLoc, Fintype.card_sum, Fintype.card_fin]
    omega
  have hP : (82 * r + 2) * Fintype.card (GLoc r) ≤ (84 * 15 ^ r) * (27 * 15 ^ r) :=
    Nat.mul_le_mul (by omega) hG
  have hb2 := Nat.mul_le_mul_left b hP
  have hX : 1 ≤ (15 ^ r) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  have hbX : b ≤ b * (15 ^ r) ^ 2 := Nat.le_mul_of_pos_right _ hX
  unfold cellW COff
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit]
  calc _ = 3 * b + b * ((82 * r + 2) * Fintype.card (GLoc r)) + 2 := by ring
    _ ≤ 3 * b + b * ((84 * 15 ^ r) * (27 * 15 ^ r)) + 2 * b := by omega
    _ = 5 * b + 2268 * (b * (15 ^ r) ^ 2) := by ring
    _ ≤ 5 * (b * (15 ^ r) ^ 2) + 2268 * (b * (15 ^ r) ^ 2) := by omega
    _ ≤ 2400 * b * (15 ^ r) ^ 2 := by nlinarith

/-- The number of locations and qubits of the level `0` before its `CNOT`s are routed. -/
noncomputable def lineN (g : Fin k → ALetter ι R) (σ : Fin k → ℕ) (b r : ℕ) : ℕ :=
  2 * (cellW b r + 1) * linN r (awsize g σ)

variable (g) in
/-- The program has at most as many qubits as locations. -/
theorem card_AWQ_le : Fintype.card (AWQ g rd r) ≤
    (progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length := by
  rw [progKs, List.length_append, length_resetKs]
  exact Nat.le_add_right _ _

/-- **The locations of the program and the spans of its qubits** on the line. -/
theorem add_span_lineTime_le [Nonempty ι] (hσ : AWSched g σ) :
    (progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2 +
      ∑ u, (auProg g rd r).span (lineTime g rd c idx σ r) u ≤ lineN g σ b r := by
  have hs : ∀ u, (auProg g rd r).span (lineTime g rd c idx σ r) u ≤
      (cellW b r + 1) * ((auProg g rd r).span (awordTime g rd σ r) u + 1) := by
    intro u
    refine (QSpec.span_stretch_le (QSpec.cellSlot_lt _ _ _) u).trans ?_
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (QSpec.span_retime_le (eq_of_unusedAt (opSched_awLabTime g rd hσ r)) u)) _
  have h1 := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset (AWQ g rd r))) => hs u
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at h1
  have h2 : ∑ u, (auProg g rd r).span (awordTime g rd σ r) u ≤ _ :=
    sum_span_progTime_le (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
      (awLabTime g rd σ r)
  have h3 := length_auProg_le g rd r
  have h4 := locA_add_span_le g rd σ r
  have h5 := card_AWQ_le g rd r
  unfold lineN
  clear hs
  generalize ∑ u, (auProg g rd r).span (awordTime g rd σ r) u = S at h1 h2
  generalize ∑ u, (auProg g rd r).span (lineTime g rd c idx σ r) u = S' at h1 ⊢
  generalize (progKs (awCirc g rd r)
    (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length = n at *
  generalize Fintype.card (AWQ g rd r) = q at *
  generalize linN r (awsize g σ) = L at *
  have h6 : S + q + (n + 2) ≤ 2 * L := by omega
  calc n + 2 + S' ≤ (cellW b r + 1) * (n + 2) + (cellW b r + 1) * (S + q) :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h1
    _ = (cellW b r + 1) * (S + q + (n + 2)) := by ring
    _ ≤ (cellW b r + 1) * (2 * L) := Nat.mul_le_mul_left _ h6
    _ = 2 * (cellW b r + 1) * L := by ring

/-- **The locations of the filled program on the line.** -/
theorem wn_lineTime_le [Nonempty ι] (hσ : AWSched g σ) :
    (auProg g rd r).wn (lineTime g rd c idx σ r) + 2 ≤ lineN g σ b r :=
  (QSpec.wn_add_two_le_span (isSched_lineTime rd r hσ)).trans (add_span_lineTime_le rd r hσ)

/-- **The locations attributed to one location of the program** on the line. -/
theorem wlen_lineTime_le [Nonempty ι] (hσ : AWSched g σ) (j) :
    (auProg g rd r).wlen (lineTime g rd c idx σ r) j ≤ lineN g σ b r :=
  ((auProg g rd r).wlen_le_sum_span _ j).trans
    ((Nat.add_le_add_right (by omega) _).trans (add_span_lineTime_le rd r hσ))

/-- **The size of the level `0`**: `V = b ^ 3 (h + 1) ^ 2 W` for a word of size `W`. -/
def lineV (g : Fin k → ALetter ι R) (σ : Fin k → ℕ) (b h : ℕ) : ℕ :=
  b ^ 3 * (h + 1) ^ 2 * awsize g σ

/-- The constant of the size of the level `0`. -/
def lineB : ℕ := 538 * 10000 * 2400 ^ 3

omit [DecidableEq R] in
/-- **The size of the level `0` is linear in the size of the word**: at most
`B (15 ^ r) ^ 7 b ^ 3 (h + 1) ^ 2 W`. -/
theorem lineBase_le (g : Fin k → ALetter ι R) (σ : Fin k → ℕ) (hb : 0 < b) (h r : ℕ) :
    (4 * laneH b h r + 5 + QSpec.lineM (laneH b h r)) * lineN g σ b r ≤
      lineB * (15 ^ r) ^ 7 * lineV g σ b h := by
  have hw := cellW_add_one_le hb r
  set w := cellW b r + 1 with hw'
  have hK : laneH b h r + 1 ≤ w * (h + 1) := by
    rw [hw', add_mul]
    exact Nat.add_le_add_left (by omega) _
  have h1 : 4 * laneH b h r + 5 + QSpec.lineM (laneH b h r) ≤ 269 * (w * (h + 1)) ^ 2 := by
    have h2 : 4 * laneH b h r + 5 + QSpec.lineM (laneH b h r) ≤ 269 * (laneH b h r + 1) ^ 2 := by
      unfold QSpec.lineM rD
      nlinarith [Nat.zero_le (laneH b h r)]
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK 2))
  calc _ ≤ 269 * (w * (h + 1)) ^ 2 * lineN g σ b r := Nat.mul_le_mul_right _ h1
    _ = 538 * 10000 * w ^ 3 * (15 ^ r * (h + 1) ^ 2 * awsize g σ) := by
        unfold lineN linN
        rw [← hw']
        ring
    _ ≤ 538 * 10000 * (2400 * b * (15 ^ r) ^ 2) ^ 3 * (15 ^ r * (h + 1) ^ 2 * awsize g σ) := by
        gcongr
    _ = _ := by
        unfold lineB lineV
        ring

/-! ### The tower on the sites of a layout -/

section Layout

variable {S : Type} {R₁ K₁ G₁ : ℕ} (E : LevelLayout S R₁ K₁ G₁) (e : ℕ × Bool → S)

variable (g c idx h σ) in
/-- **The fault-tolerant circuit of a local adaptive word** on the sites of a layout, with `r`
rounds of distillation: the level `l` of the tower over the program on two lines, embedded by `e`.
-/
noncomputable def ftL (l : ℕ) :
    SiteSpec S (rtowerQ R₁ (LQ (AWQ g rd r) (laneH b h r + 1)) l) Out :=
  E.tower ((cellBase g rd c idx h σ r).mapSite e) l

/-- **The fault-tolerant circuit is a circuit in time steps** (Definition 10.1). -/
theorem isSched_ftL (hσ : AWSched g σ) (l : ℕ) :
    (ftL g rd c idx h σ r E e l).spec.IsSched (ftL g rd c idx h σ r E e l).time :=
  E.isSched_tower (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.isSched_lineBase (isSched_lineTime rd r hσ) _ _) l

/-- **No qubit of the fault-tolerant circuit is idle** (Definition 10.1, item 3). -/
theorem isFull_ftL (hσ : AWSched g σ) (l : ℕ) :
    (ftL g rd c idx h σ r E e l).spec.IsFull (ftL g rd c idx h σ r E e l).time :=
  E.isFull_tower (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.isSched_lineBase (isSched_lineTime rd r hσ) _ _)
    (QSpec.isFull_lineBase (isSched_lineTime rd r hσ) _ _) l

variable (g c idx h σ) in
/-- The fault-tolerant circuit resets every qubit before using it. -/
theorem resetFirst_ftL (l : ℕ) : (ftL g rd c idx h σ r E e l).spec.ResetFirst :=
  E.resetFirst_tower (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.resetFirst_lineBase (resetFirst_prog _ _ : (auProg g rd r).ResetFirst) _ _ _) l

variable {E e}

/-- **The fault-tolerant circuit of a local adaptive word is placed** (Section 15.2.2): every `CNOT`
acts on neighbouring sites, and a site holds one qubit in use at a time. -/
theorem placed_ftL {Adj : S → S → Prop} {a : ℕ} (hE : E.HostsLines Adj e a) (hσ : AWSched g σ)
    (hc : Function.Injective fun j => (c j, idx j)) (hloc : WordLocal c h (sh g) σ) (l : ℕ) :
    (ftL g rd c idx h σ r E e l).Placed Adj :=
  LevelLayout.placed_tower hE.fits (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.isSched_lineBase (isSched_lineTime rd r hσ) _ _)
    (SiteSpec.Placed.mapSite (onLine_auProg rd r hσ hc hloc).placed_lineBase hE.inj hE.adj) l

/-- **The size at `r` rounds and the level `l`.** -/
theorem ftL_size_le [Nonempty ι] (hσ : AWSched g σ) (hb : 0 < b) (l : ℕ) :
    (((ftL g rd c idx h σ r E e l).n + 2 : ℕ) : ℝ) ≤
      (rF R₁ K₁ G₁ : ℝ) ^ l * ((lineB : ℝ) * (15 ^ r) ^ 7 * (lineV g σ b h : ℕ)) := by
  have hS := isSched_lineTime (c := c) (idx := idx) rd r hσ
  have h1 := E.tower_card_le (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.isSched_lineBase hS _ _) (QSpec.isFull_lineBase hS _ _) l
  have h2 := QSpec.lineBase_card_le hS (lineCol g rd c idx σ r) (laneH b h r)
    (wn_lineTime_le rd r hσ) ((card_AWQ_le g rd r).trans
      ((Nat.le_add_right _ 2).trans ((Nat.le_add_right _ _).trans
        (add_span_lineTime_le (c := c) (idx := idx) rd r hσ))))
  exact_mod_cast (Nat.le_of_add_right_le h1).trans
    (Nat.mul_le_mul_left _ (h2.trans (lineBase_le g σ hb h r)))

variable [Fintype Out] [DecidableEq Out]

variable (g c idx h σ E e) in
/-- **The fault-tolerant circuit of a local adaptive word under noise**: block-local CP faults
seeing the selected gate at every location, wait locations and routed gates included, its qubits,
the environments and a reference starting in an arbitrary joint state. -/
noncomputable def ftNoisyL (l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((ftL g rd c idx h σ r E e l).n + 2)) Out :=
  (ftL g rd c idx h σ r E e l).spec.noisyJoint (resetFirst_ftL g rd c idx h σ r E e l)

variable [Fintype R]

/-- **The error at `r` rounds and the level `l`**: for `C p ≤ 1 / 2`, `C = rC K₁ G₁`, adversarial
noise of rate at most `p` gives the outcome law of the word within
`X ^ 2 (C p) ^ (2 ^ l) / C` and the error of the magic states, `X` the size of the level `0`. -/
theorem statDist_ftNoisyL_le [Nonempty ι] (hg : SlotsInj g) (hσ : AWSched g σ) (hb : 0 < b)
    (l : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : (rC K₁ G₁ : ℝ) * p ≤ 1 / 2) {I : Type} [Fintype I]
    (ν : AdvNoise (ftNoisyL g rd c idx h σ r E e l) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (awLaw g rd) ≤
      ((lineB : ℝ) * (15 ^ r) ^ 7 * (lineV g σ b h : ℕ)) ^ 2 *
          (1 / rC K₁ G₁ * (rC K₁ G₁ * p) ^ 2 ^ l) +
        (√(k * (105 ^ (2 ^ r - 1) * (rInj K₁ G₁ * p) ^ 2 ^ r)) +
          k * (105 ^ (2 ^ r - 1) * (rInj K₁ G₁ * p) ^ 2 ^ r) / 2) := by
  refine (QSpec.noisyJoint_realizedIn (resetFirst_ftL g rd c idx h σ r E e l)).statDist_le
    (fun ν' hν' => ?_) ν hν
  have hC := rC_pos K₁ G₁
  have hS := isSched_lineTime (c := c) (idx := idx) rd r hσ
  obtain ⟨ν₀, ho, hr⟩ := E.exists_advNoise_tower (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.isSched_lineBase hS _ _) (QSpec.isFull_lineBase hS _ _) hp0 hp l ν' hν'
  refine le_of_eq_of_le (congrArg (statDist · (awLaw g rd)) ho.symm) ?_
  refine statDist_prog_of_profileReduces (accirc g rd) (amag g rd) r (plain_awCirc g rd r)
    (adaptLaw_accirc g hg rd) (card_TIdx_le (sh g))
    (fun hx => QSpec.profileReduces_lineBase hS (lineCol g rd c idx σ r) (laneH b h r)
      (wlen_lineTime_le rd r hσ) I hx) ?_ (by positivity) (by positivity) ν₀ hr
  have hX := lineBase_le g σ hb h r
  have h1 : lineN g σ b r ≤ lineB * (15 ^ r) ^ 7 * lineV g σ b h :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans hX
  have h2 : QSpec.lineM (laneH b h r) * lineN g σ b r ≤ lineB * (15 ^ r) ^ 7 * lineV g σ b h :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hX
  have h3 : (progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2 ≤
      lineN g σ b r :=
    (Nat.le_add_right _ _).trans (add_span_lineTime_le (c := c) (idx := idx) rd r hσ)
  rw [sq]
  exact_mod_cast Nat.mul_le_mul (h3.trans h1) h2

end Layout

/-- **The threshold theorem with gates local on the sites of a layout and size `T polylog (T / ε)`**
(Section 15.2.2 with Theorem 10.4), for a layout `E` of sites with the neighbours `Adj` that
contains two lines, such as two lines (`hostsLines_laneLayout`) or the square lattice
(`hostsLines_gridLayout`). There is a constant `K` such that, for `C p ≤ 1 / 2`, `C = rC K₁ G₁`,
every adaptive word `g` in time steps `σ` whose qubits sit in cells of at most `b` qubits on a line,
whose `CNOT`s span at most `h` cells and, in one step, do not cross (`WordLocal`), and every
`ε > 0`, there are `r` and `l` such that the fault-tolerant circuit is a circuit in time steps
without idle qubits, every `CNOT` acts on neighbouring sites, a site holds one qubit in use at a
time, adversarial noise of rate at most `p` at every location, wait locations included, gives an
outcome law within `ε` of the word's, and the circuit has at most `K V log (2 + V / ε) ^ (a + 28)`
locations, `V = b ^ 3 (h + 1) ^ 2 W`, `W` the number of locations of the word. -/
theorem threshold_aword_layout {S : Type} {R₁ K₁ G₁ : ℕ} (E : LevelLayout S R₁ K₁ G₁)
    {Adj : S → S → Prop} {e : ℕ × Bool → S} {a : ℕ} (hE : E.HostsLines Adj e a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → (rC K₁ G₁ : ℝ) * p ≤ 1 / 2 →
      ∀ {ι R Out : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        [Fintype Out] [DecidableEq Out] {k : ℕ} (g : Fin k → ALetter ι R)
        (rd : (ι → F2) → (R → F2) → Out) (σ : Fin k → ℕ), SlotsInj g → AWSched g σ →
        ∀ {b h : ℕ} (c : ι → ℕ) (idx : ι → Fin b), (Function.Injective fun j => (c j, idx j)) →
        WordLocal c h (sh g) σ → ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
          (ftL g rd c idx h σ r E e l).spec.IsSched (ftL g rd c idx h σ r E e l).time ∧
          (ftL g rd c idx h σ r E e l).spec.IsFull (ftL g rd c idx h σ r E e l).time ∧
          (ftL g rd c idx h σ r E e l).Placed Adj ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyL g rd c idx h σ r E e l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (awLaw g rd) ≤ ε) ∧
          (((ftL g rd c idx h σ r E e l).n + 2 : ℕ) : ℝ) ≤
            polyBound K (a + 28) (b ^ 3 * (h + 1) ^ 2 * awsize g σ) ε := by
  have hJ : (0 : ℝ) < rInj K₁ G₁ := Nat.cast_pos.2 (Nat.succ_pos _)
  have hC1 : (1 : ℝ) ≤ rC K₁ G₁ := Nat.one_le_cast.2 (Nat.cast_pos.1 (rC_pos K₁ G₁))
  have hB : (1 : ℝ) ≤ lineB := Nat.one_le_cast.2 (by norm_num [lineB])
  obtain ⟨K, hK0, hK⟩ := exists_rl_powBound (e := 7) hJ hC1 hB (one_le_rF R₁ K₁ G₁)
    (rInj_le_rC K₁ G₁) hE.size_le
  refine ⟨K, hK0, ?_⟩
  intro p hp0 hp ι R Out _ _ _ _ _ _ _ k g rd σ hg hσ b h c idx hc hloc ε hε
  have hb : 0 < b := (Nat.zero_le _).trans_lt (idx (Classical.arbitrary ι)).isLt
  have hm := Fintype.card_pos (α := ι)
  have hW : k + 1 ≤ lineV g σ b h := by
    have h1 : k + 1 ≤ awsize g σ := by unfold awsize; omega
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨r, l, hb', hs⟩ := hK hp0 hp k (lineV g σ b h) hW hε
  refine ⟨r, l, isSched_ftL rd r E e hσ l, isFull_ftL rd r E e hσ l,
    placed_ftL rd r hE hσ hc hloc l, fun ν hν => ?_, (ftL_size_le rd r hσ hb l).trans hs⟩
  rcases lt_or_ge ε 1 with h1 | h1
  · exact (statDist_ftNoisyL_le rd r hg hσ hb l hp0 hp ν hν).trans (hb' h1)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_awLaw g rd hg)).trans h1

end CRec
