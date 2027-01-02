/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Schedule.Composite
import FTQCLean.FT.Tower.Scheduling.DelayedMagic

/-!
# Slow measurements in the scheduled tower with injected magic states

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.2
(pp. 289-291): a measurement outcome is available only some time after the measurement; the
computer keeps doing error correction meanwhile, and only the gates that depend on the outcome
wait. Here this is done for circuits listed along any schedule (`LateMagic.FeedForwardSchedule`),
gates and distillation factories in parallel included.

A schedule run `c` times slower (`LateMagic.FeedForwardSchedule.scale`) leaves `c - 1` idle steps
between two steps of the circuit. The levels of the scheduled tower `QHam.jlevelW` fill the idle
steps with waits, which are simulated with error correction at every level. A step of the circuit is
a window of `468 ^ n` steps of the level `n`; so the controller of the level `n` chooses the gates
of a step from outcomes that are more than `468 ^ n (c - 1)` steps old.

## Main definitions

* `LateMagic.FeedForwardSchedule.scale`: a schedule run `c` times slower.
* `QHam.physCirc M n`: the level `n` of the scheduled tower as a circuit with feed-forward
  (`MTower.FCircuit`) on physical outcomes, ranked by its time steps.

## Main statements

* `QHam.dec_congr_time`: the decoded outcome of a logical location depends only on the physical
  outcomes up to the end of its window.
* `QHam.fLatent_physCirc`: physical latency (`MTower.FLatent`) of the level `n`.
* `LateMagic.fLatent_physCirc_scale`, `LateMagic.fLatent_physCirc_two`: with a schedule run `c`
  times slower the level `n` has the latency `468 ^ n (c - 1) + 1`; at half speed every level `n`
  with `d ≤ 468 ^ n` tolerates outcomes that are `d` steps late.
-/

open Matrix Finset

/-! ### A schedule run more slowly -/

namespace LateMagic

open CSSTower HTower STower ATower MTower MInj QCoh QHam

variable {Out : Type} {A : FCircuit Out}

/-- **A schedule run `c` times slower**: the step `t` becomes the step `c t`, so that `c - 1` idle
steps separate two consecutive steps of the schedule. -/
def FeedForwardSchedule.scale (T : FeedForwardSchedule A) (c : ℕ) (hc : 0 < c) :
    FeedForwardSchedule A where
  t l := c * T.t l
  sched := T.sched.imp fun h hd => Nat.mul_lt_mul_of_pos_left (h hd) hc
  flags κ κ' s h := T.flags κ κ' s fun j hj => h j (Nat.mul_lt_mul_of_pos_left hj hc)

/-- **The circuit along a schedule run `c` times slower has latency `c`**: the gates of a step read
only outcomes of the steps at least `c` earlier. -/
theorem FeedForwardSchedule.scale_latent (T : FeedForwardSchedule A) (c : ℕ) (hc : 0 < c) :
    FLatent (retime A (T.scale c hc)) c := fun ρ ρ' s h =>
  T.flags ρ ρ' s fun j hj => h j (by
    change c * T.t j + c ≤ c * T.t s
    calc c * T.t j + c = c * (T.t j + 1) := by ring
      _ ≤ c * T.t s := Nat.mul_le_mul_left c hj)

end LateMagic

/-! ### Physical latency of the levels -/

namespace QHam

open CSSTower HTower STower ATower MTower MInj QCoh QIn DistillTower

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
  {𝓜 : Type} [SMagic 𝓜 A R]

/-- **A location is not performed before the window of its owner**: the step `j` of the circuit is
the window of the steps `468 ^ n j`, …, `468 ^ n (j + 1) - 1` of the level `n`. -/
theorem pow_mul_time_own_le (M : 𝓜) (n : ℕ) (x : (jlevelW M n).B.L) :
    468 ^ n * (SMagic.reg M).time ((jlevelW M n).own x) ≤ jtimeW M n x := by
  induction n with
  | zero =>
    obtain ⟨l, hl, hle, -⟩ := exists_own_fillW (lv := jlev0 M) (τ := jtime0 M) x
    change 468 ^ 0 * (SMagic.reg M).time (((jlev0 M).fillW (jtime0 M)).own x) ≤
      wtime (jlev0 M).B.prog (jtime0 M) x
    rw [hl, pow_zero, one_mul]
    exact hle
  | succ n ih =>
    obtain ⟨l, hl, hle, -⟩ := exists_own_fillW (lv := (jlevelW M n).next)
      (τ := (jlevelW M n).injTime (jtimeW M n)) x
    change 468 ^ (n + 1) * (SMagic.reg M).time (((jlevelW M n).next.fillW
      ((jlevelW M n).injTime (jtimeW M n))).own x) ≤
        wtime (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n)) x
    rw [hl]
    refine le_trans ?_ hle
    have e : ∀ T : ℕ, 468 ^ (n + 1) * T = 468 * (468 ^ n * T) := fun T => by ring
    rw [e]
    rcases l with ⟨r, k⟩ | s
    · have h := ih ((jlevelW M n).wl r)
      rw [injTime_inl]
      change 468 * (468 ^ n * (SMagic.reg M).time ((jlevelW M n).own ((jlevelW M n).wl r))) ≤ _
      omega
    · have h := ih (owner (jlevelW M n).fP s)
      obtain ⟨e1, h1, -⟩ := injTime_inr (lv := jlevelW M n) (τ := jtimeW M n) s
      rw [e1]
      change 468 * (468 ^ n * (SMagic.reg M).time
        ((jlevelW M n).own (owner (jlevelW M n).fP s))) ≤ _
      omega

/-- A location performed before the end of the window of the logical location `i` is owned by a
location of rank at most that of `i`. -/
theorem rk_own_le_of_lt (M : 𝓜) (n : ℕ) {x : (jlevelW M n).B.L} {i : A.C.L}
    (h : jtimeW M n x < 468 ^ n * ((SMagic.reg M).time i + 1)) :
    A.rk ((jlevelW M n).own x) ≤ A.rk i := by
  by_contra hlt
  have h1 := (SMagic.reg M).rank _ _ (not_le.mp hlt)
  exact absurd h (not_lt.mpr ((Nat.mul_le_mul_left _ h1).trans (pow_mul_time_own_le M n x)))

/-- **The decoder reads no outcome later than the window of the location it decodes**: the logical
outcome of `i` on the record `κ` depends on the logical outcomes of smaller rank and on the
physical outcomes of the steps before the end of the window of `i`. -/
theorem roK_congr_time (M : 𝓜) (n : ℕ) (κ κ' : A.C.L → Bool) (i : A.C.L)
    (hκ : ∀ j, A.rk j < A.rk i → κ j = κ' j) :
    ∀ ρ ρ' : (jlevelW M n).B.L → Bool,
      (∀ x, jtimeW M n x < 468 ^ n * ((SMagic.reg M).time i + 1) → ρ x = ρ' x) →
        (jlevelW M n).roK κ ρ i = (jlevelW M n).roK κ' ρ' i := by
  induction n with
  | zero =>
    intro ρ ρ' h
    refine h (Sum.inl i) ?_
    change (SMagic.reg M).time i < 468 ^ 0 * ((SMagic.reg M).time i + 1)
    omega
  | succ n ih =>
    intro ρ ρ' h
    have hs : (jlevelW M n).B.prog.Pairwise fun x y => jtimeW M n x.1 ≤ jtimeW M n y.1 := by
      cases n
      · exact sorted_wprog _ _
      · exact sorted_wprog _ _
    refine ih _ _ fun t ht => ?_
    refine decRecS_causal (fixT (jlevelW M n).B (jlevelW M n).regT).nodup (jtimeW M n)
      (pairwise_fixP _ _ hs) _ _ t (fun l hl => (SMagic.jgood_levelW M n).flags κ κ' l
        fun j hj => hκ j (hj.trans_le (rk_own_le_of_lt M n (hl.trans_lt ht)))) fun s hs' => ?_
    have hs₁ : jtimeW M n (owner (jlevelW M n).fP s) ≤ jtimeW M n t := hs'
    refine h (Sum.inl (Sum.inr s)) ?_
    change (jlevelW M n).injTime (jtimeW M n) (Sum.inr s) < _
    obtain ⟨e1, -, h2⟩ := injTime_inr (lv := jlevelW M n) (τ := jtimeW M n) s
    have e : 468 ^ (n + 1) * ((SMagic.reg M).time i + 1) =
        468 * (468 ^ n * ((SMagic.reg M).time i + 1)) := by ring
    rw [e1, e]
    omega

/-- **The decoded outcome of a logical location depends only on the physical outcomes up to the end
of its window**: at the level `n`, the outcome of `i` is known after the step
`468 ^ n (t i + 1) - 1`, the error-correction syndromes of the later steps not being needed. -/
theorem dec_congr_time (M : 𝓜) (n : ℕ) {ρ ρ' : (jlevelW M n).B.L → Bool} (i : A.C.L)
    (h : ∀ x, jtimeW M n x < 468 ^ n * ((SMagic.reg M).time i + 1) → ρ x = ρ' x) :
    (SMagic.lvn M n).dec ρ i = (SMagic.lvn M n).dec ρ' i := by
  have hg : IGood A (SMagic.lvn M n) := (SMagic.jgood_levelW M n).igood isDensity_sigmaT
  have key : ∀ m, ∀ j, A.rk j = m →
      (SMagic.reg M).time j ≤ (SMagic.reg M).time i →
        (SMagic.lvn M n).dec ρ j = (SMagic.lvn M n).dec ρ' j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj hji
      rw [← ILevel.roK_dec hg ρ, ← ILevel.roK_dec hg ρ']
      refine roK_congr_time M n _ _ j (fun j' hj' => ih _ (hj ▸ hj') j' rfl
        (((SMagic.reg M).rank _ _ hj').le.trans hji)) ρ ρ' fun x hx => h x (hx.trans_le ?_)
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hji)
  exact key _ i rfl le_rfl

/-- **The flags of a level keep the latency of the circuit in its own time**: if the gates of the
circuit read only outcomes at least `D` steps old, so do the flags of every level, in the steps of
the owners. -/
theorem flags_congr_time (M : 𝓜) {D : ℕ}
    (hL : ∀ κ κ' s, (∀ j, (SMagic.reg M).time j + D ≤ (SMagic.reg M).time s → κ j = κ' j) →
      A.had κ s = A.had κ' s ∧ A.ph κ s = A.ph κ' s) (n : ℕ) (κ κ' : A.C.L → Bool) :
    ∀ x : (jlevelW M n).B.L, (∀ j, (SMagic.reg M).time j + D ≤
        (SMagic.reg M).time ((jlevelW M n).own x) → κ j = κ' j) →
      (jlevelW M n).hadK κ x = (jlevelW M n).hadK κ' x ∧
        (jlevelW M n).phK κ x = (jlevelW M n).phK κ' x := by
  induction n with
  | zero =>
    rintro (l | c) h
    · exact hL κ κ' l h
    · exact ⟨rfl, rfl⟩
  | succ n ih =>
    rintro ((x | s) | c) h
    · exact ⟨rfl, rfl⟩
    · have h' := ih (owner (jlevelW M n).fP s) h
      exact ⟨ftHad_congr _ _ s h'.1, ftHad_congr _ _ s h'.2⟩
    · exact ⟨rfl, rfl⟩

/-- **The physical circuit of a level**: the level `n` of the scheduled tower as a Clifford circuit
with causal feed-forward on its physical outcomes. The controller decodes the logical record in
time order and applies the gates chosen on it; the rank of a location is its time step, and the
readout is that of the circuit on the decoded record. -/
noncomputable def physCirc (M : 𝓜) (n : ℕ) : FCircuit Out where
  C := { (jlevelW M n).B with readout := fun ρ => A.C.readout ((SMagic.lvn M n).dec ρ) }
  had ρ := (jlevelW M n).hadK ((SMagic.lvn M n).dec ρ)
  ph ρ := (jlevelW M n).phK ((SMagic.lvn M n).dec ρ)
  rk := jtimeW M n
  causal :=
    { sorted := by
        cases n
        · exact sorted_wprog _ _
        · exact sorted_wprog _ _
      flags := fun ρ ρ' x h => (SMagic.jgood_levelW M n).flags _ _ x fun i hi =>
        dec_congr_time M n i fun y hy => h y (hy.trans_le
          ((Nat.mul_le_mul_left _ ((SMagic.reg M).rank _ _ hi)).trans
            (pow_mul_time_own_le M n x))) }

/-- **Physical latency of the levels** (Gottesman, Section 15.3.2): if the gates of the circuit read
only outcomes at least `D ≥ 1` steps old, then the controller of the level `n` chooses the gate at a
physical location from the outcomes of the locations more than `468 ^ n (D - 1)` time steps earlier:
those of the magic-state injections, of the factories and of the error corrections of every
level. -/
theorem fLatent_physCirc (M : 𝓜) {D : ℕ} (hD : 0 < D)
    (hL : ∀ κ κ' s, (∀ j, (SMagic.reg M).time j + D ≤ (SMagic.reg M).time s → κ j = κ' j) →
      A.had κ s = A.had κ' s ∧ A.ph κ s = A.ph κ' s) (n : ℕ) :
    FLatent (physCirc M n) (468 ^ n * (D - 1) + 1) := by
  intro ρ ρ' x h
  refine flags_congr_time M hL n _ _ x fun j hj => dec_congr_time M n j fun y hy => h y ?_
  change jtimeW M n y + (468 ^ n * (D - 1) + 1) ≤ jtimeW M n x
  have h1 := (Nat.mul_le_mul_left (468 ^ n) hj).trans (pow_mul_time_own_le M n x)
  have e : 468 ^ n * ((SMagic.reg M).time j + D) =
      468 ^ n * ((SMagic.reg M).time j + 1) + 468 ^ n * (D - 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

/-- Latency is antitone in the delay. -/
theorem fLatent_mono {B : FCircuit Out} {D D' : ℕ} (h : FLatent B D) (hD : D' ≤ D) :
    FLatent B D' := fun ρ ρ' s hs => h ρ ρ' s fun j hj => hs j (by omega)

end QHam

namespace LateMagic

open CSSTower HTower STower ATower MTower MInj QCoh QHam DistillTower

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MInj.MagicIn A Rm) (F : Fac) (Ts : FeedForwardSchedule (DistillTower.compW A M F))

/-- **Physical latency along a slowed schedule** (Gottesman, Section 15.3.2): the composite of a
consumer and its factories along any schedule run `c` times slower has, at the level `n` of the
scheduled tower, the latency `468 ^ n (c - 1) + 1` in time steps. -/
theorem fLatent_physCirc_scale (c : ℕ) (hc : 0 < c) (n : ℕ) :
    FLatent (physCirc (compMagic A M F (Ts.scale c hc)) n) (468 ^ n * (c - 1) + 1) :=
  fLatent_physCirc (compMagic A M F (Ts.scale c hc)) hc (Ts.scale_latent c hc) n

/-- **Half speed tolerates every delay at a high enough level**: along any schedule run at half
speed, the controller of the level `n` never uses an outcome less than `d + 1` time steps after its
measurement, if `d ≤ 468 ^ n`. -/
theorem fLatent_physCirc_two {d n : ℕ} (hd : d ≤ 468 ^ n) :
    FLatent (physCirc (compMagic A M F (Ts.scale 2 two_pos)) n) (d + 1) :=
  fLatent_mono (fLatent_physCirc_scale A M F Ts 2 two_pos n) (by omega)

end LateMagic
