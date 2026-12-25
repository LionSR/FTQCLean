/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.FrameRefinement

/-!
# Synchronization of gates: wait padding and desynchronized schedules

Gottesman's Section 15.5.2 considers gates of different durations. The simplest remedy is to
take the time step to be the duration `T` of the longest gate: a shorter gate is done and then
its qubits wait for the rest of the time step. This makes the short gates noisier, by the
storage errors of the waits, but the threshold persists once phrased in terms of error rates per
time step. Jumping ahead to the next gate as soon as its qubits are free instead lets the qubits
drift out of sync, and a qubit can then wait arbitrarily long for the slow gates of its partner.
Fault-tolerant gadgets of variable length (Shor error correction with an adaptive number of
repetitions, sequential post-selected preparations) have the same problem, and the waits of
their quick instances must be accounted for.

This file formalizes these points in the frame model of
`FTQCLean.FT.Assumptions.FrameRefinement`.

**Wait padding is a location refinement.** A time-step location `N k` is implemented by a block
`B k` lasting `dur k ≤ T` time units (a single gate of duration `dur k`, or a gadget instance of
variable length), followed by `T - dur k` wait locations on each of its qubits
(`Sync.padded`). The wait locations, which only let errors accumulate, are attributed to `N k`:
the padded circuit is a location refinement of the time-step circuit (`Sync.refinement`), and a
location of the time-step circuit gets the rate `|B k| pG + |supp N k| (T - dur k) pS` when the
locations of `B k` have rates at most `pG` and the waits, per time unit, at most `pS`
(`Sync.exists_reduce_rate_le`). Hence if the time-step tower tolerates these per-step rates,
the padded circuits reach every accuracy (`Sync.accuracy_padded`); for single gates of
duration at least one time unit on at most two qubits the per-step rate is
`pG + 2 (T - 1) pS` (`Sync.accuracy_padded_gates`).

**Desynchronization.** In the as-soon-as-possible schedule a gate starts when the last of its
qubits is free (`Sync.asapStart`). In the book's example (a fast gate on `A` while a slow gate
acts on `B`, then a gate on `A` and `B`), `A` waits for the difference of the durations; after
`n` such rounds it waits `n` times that difference (`Sync.idle_drift`), which exceeds every bound
(`Sync.exists_idle_gt`): without synchronization, no per-location bound on the storage errors
holds.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.5.2 (synchronization of gates, variable-length gadgets); Section 15.5.1 for the
effective rates of wait locations.

## Main definitions

* `LocalFrame.Sync.waits`, `LocalFrame.Sync.padded`: wait locations and padded blocks.
* `LocalFrame.Sync.syncCircuit`: the synchronized circuit of padded blocks.
* `LocalFrame.Sync.TimedGate`, `LocalFrame.Sync.asapStart`, `LocalFrame.Sync.asapReady`,
  `LocalFrame.Sync.idle`: the as-soon-as-possible schedule.

## Main statements

* `LocalFrame.Sync.prop_padded`, `LocalFrame.Sync.absorbs_padded`: padding preserves blocks.
* `LocalFrame.Sync.refinement`, `LocalFrame.Sync.card_fiber_refinement`: wait padding as a
  location refinement.
* `LocalFrame.Sync.exists_reduce_rate_le`: the rate per time step.
* `LocalFrame.Sync.accuracy_padded`, `LocalFrame.Sync.accuracy_padded_gates`: the threshold in
  terms of rates per time step.
* `LocalFrame.Sync.idle_drift`, `LocalFrame.Sync.exists_idle_gt`: unsynchronized qubits drift
  apart without bound.
-/

open Finset

namespace LocalFrame

namespace Sync

variable {Q G : Type*} [AddCommGroup G] [DecidableEq Q]

/-! ### Wait locations -/

/-- `w` wait locations on each wire of `s`. -/
noncomputable def waits (s : Finset Q) (w : ℕ) : List (Op Q G) :=
  s.toList.flatMap fun q => List.replicate w (Op.wait q)

theorem length_waits (s : Finset Q) (w : ℕ) : (waits s w : List (Op Q G)).length = #s * w := by
  simp [waits, List.length_flatMap]

theorem mem_waits {s : Finset Q} {w : ℕ} {o : Op Q G} (h : o ∈ waits s w) :
    ∃ q ∈ s, o = Op.wait q := by
  rw [waits, List.mem_flatMap] at h
  obtain ⟨q, hq, ho⟩ := h
  exact ⟨q, mem_toList.mp hq, List.eq_of_mem_replicate ho⟩

/-- A list of wait locations does nothing to the frame. -/
theorem prop_eq_id_of_forall_wait {os : List (Op Q G)} (h : ∀ o ∈ os, ∃ q, o = Op.wait q) :
    Op.prop os = AddMonoidHom.id _ := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨q, rfl⟩ := h o List.mem_cons_self
    rw [Op.prop_cons, ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')]
    rfl

theorem prop_waits (s : Finset Q) (w : ℕ) :
    Op.prop (waits s w : List (Op Q G)) = AddMonoidHom.id _ :=
  prop_eq_id_of_forall_wait fun _ ho => (mem_waits ho).imp fun _ h => h.2

/-- Wait locations on the wires of `s` absorb their faults into `t` through any read-out that
maps frames supported in `s` to frames supported in `t`. -/
theorem absorbs_of_forall_wait {D : Type*} {V : (Q → G) →+ (D → G)} {s : Finset Q} {t : Set D}
    (hV : ∀ F, SuppIn F (s : Set Q) → SuppIn (V F) t) {os : List (Op Q G)}
    (h : ∀ o ∈ os, ∃ q ∈ s, o = Op.wait q) : Absorbs V t os := by
  induction os with
  | nil => trivial
  | cons o os ih =>
    refine ⟨fun e he => ?_, ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')⟩
    obtain ⟨q, hq, rfl⟩ := h o List.mem_cons_self
    rw [prop_eq_id_of_forall_wait fun o' ho' =>
      (h o' (List.mem_cons_of_mem _ ho')).imp fun _ h => h.2]
    refine hV e fun x hx => he x fun hx' => hx ?_
    simp only [Op.wait, coe_singleton, Set.mem_singleton_iff] at hx'
    exact hx' ▸ hq

/-! ### Padded blocks -/

/-- The block `B` padded with `w` waits on each wire of `s`. -/
noncomputable def padded (B : List (Op Q G)) (s : Finset Q) (w : ℕ) : List (Op Q G) :=
  B ++ waits s w

theorem length_padded (B : List (Op Q G)) (s : Finset Q) (w : ℕ) :
    (padded B s w).length = B.length + #s * w := by
  rw [padded, List.length_append, length_waits]

theorem prop_padded (B : List (Op Q G)) (s : Finset Q) (w : ℕ) :
    Op.prop (padded B s w) = Op.prop B := by
  rw [padded, Op.prop_append, prop_waits]
  rfl

/-- **Padding preserves absorption**: waits on the wires of a location are faults of that
location. -/
theorem absorbs_padded {D : Type*} {V : (Q → G) →+ (D → G)} {B : List (Op Q G)} {s : Finset Q}
    {t : Set D} (hB : Absorbs V t B) (hV : ∀ F, SuppIn F (s : Set Q) → SuppIn (V F) t) (w : ℕ) :
    Absorbs V t (padded B s w) := by
  rw [padded, absorbs_append, prop_waits, AddMonoidHom.comp_id]
  exact ⟨hB, absorbs_of_forall_wait hV fun o ho => mem_waits ho⟩

/-! ### The synchronized circuit -/

variable {Out : Type*} {m : ℕ}

/-- **The synchronized circuit**: the time-step location `N k` is implemented by the block
`B k` of duration `dur k`, followed by `T - dur k` waits on each of its qubits. -/
noncomputable def syncCircuit (N : Fin m → Op Q G) (B : Fin m → List (Op Q G)) (dur : Fin m → ℕ)
    (T : ℕ) (obs : (Q → G) → Out) :
    Circuit (Σ k : Fin m, Fin (padded (B k) (N k).supp (T - dur k)).length) Q G Out :=
  Circuit.ofBlocks (fun k => padded (B k) (N k).supp (T - dur k))
    (obs ∘ AddMonoidHom.id (Q → G))

variable [Fintype Out] [DecidableEq Out]

/-- **Wait padding is a location refinement** (Gottesman, Section 15.5.2): if every block `B k`
implements the location `N k` and absorbs its faults into it, the synchronized circuit refines
the circuit of time-step locations, with the block and the waits of `N k` attributed to `N k`. -/
noncomputable def refinement (N : Fin m → Op Q G) (B : Fin m → List (Op Q G))
    (dur : Fin m → ℕ) (T : ℕ) (obs : (Q → G) → Out) (hB : ∀ k, Op.prop (B k) = (N k).act)
    (hA : ∀ k, Absorbs (AddMonoidHom.id (Q → G)) ((N k).supp : Set Q) (B k)) :
    LocationRefinement (syncCircuit N B dur T obs).toNoisy (Circuit.ofFn N obs).toNoisy :=
  LocalFrame.refinement N (fun k => padded (B k) (N k).supp (T - dur k)) (AddMonoidHom.id _) obs
    (fun k => by rw [prop_padded, hB k]; rfl)
    fun k => absorbs_padded (hA k) (fun _ h => h) _

theorem card_fiber_refinement (N : Fin m → Op Q G) (B : Fin m → List (Op Q G))
    (dur : Fin m → ℕ) (T : ℕ) (obs : (Q → G) → Out) (hB : ∀ k, Op.prop (B k) = (N k).act)
    (hA : ∀ k, Absorbs (AddMonoidHom.id (Q → G)) ((N k).supp : Set Q) (B k)) (k : Fin m) :
    #((refinement N B dur T obs hB hA).fiber k) = (B k).length + #(N k).supp * (T - dur k) :=
  (LocalFrame.card_fiber_refinement _ _ _ obs _ _ k).trans (length_padded _ _ _)

omit [DecidableEq Q] in
/-- A single location is a block implementing itself. -/
theorem prop_singleton (o : Op Q G) : Op.prop [o] = o.act := rfl

omit [DecidableEq Q] in
theorem absorbs_singleton (o : Op Q G) :
    Absorbs (AddMonoidHom.id (Q → G)) (o.supp : Set Q) [o] :=
  ⟨fun _ he => he, trivial⟩

/-- **The rate per time step** (Gottesman, Section 15.5.2): if the locations of the blocks have
rates at most `pG` and the padding waits rates at most `pS`, the noise on the synchronized
circuit is simulated by noise on the time-step circuit where `N k` has rate at most
`|B k| pG + |supp N k| (T - dur k) pS`. -/
theorem exists_reduce_rate_le (N : Fin m → Op Q G) (B : Fin m → List (Op Q G))
    (dur : Fin m → ℕ) (T : ℕ) (obs : (Q → G) → Out) (hB : ∀ k, Op.prop (B k) = (N k).act)
    (hA : ∀ k, Absorbs (AddMonoidHom.id (Q → G)) ((N k).supp : Set Q) (B k)) {I : Type*}
    [Fintype I] (ν : AdvNoise (syncCircuit N B dur T obs).toNoisy I) {pG pS : ℝ}
    (hpG : ∀ x, x.2.val < (B x.1).length → ν.rate x ≤ pG)
    (hpS : ∀ x, (B x.1).length ≤ x.2.val → ν.rate x ≤ pS) :
    ∃ ν' : AdvNoise (Circuit.ofFn N obs).toNoisy I, ν'.out = ν.out ∧
      ∀ k, ν'.rate k ≤ (B k).length * pG + (#(N k).supp * (T - dur k) : ℕ) * pS := by
  classical
  obtain ⟨ν', hout, hrate⟩ := (refinement N B dur T obs hB hA).exists_reduce ν
  refine ⟨ν', hout, fun k => ?_⟩
  rw [hrate]
  have hfib : (refinement N B dur T obs hB hA).fiber k =
      univ.map (Function.Embedding.sigmaMk k) :=
    LocalFrame.fiber_refinement _ _ _ obs _ _ k
  rw [hfib, sum_map]
  set b := (B k).length
  set w := #(N k).supp * (T - dur k)
  let g : ℕ → ℝ := fun j => if j < b then pG else pS
  calc ∑ i, ν.rate ((Function.Embedding.sigmaMk k) i)
      ≤ ∑ i : Fin (padded (B k) (N k).supp (T - dur k)).length, g i := by
        refine sum_le_sum fun i _ => ?_
        simp only [g]
        split_ifs with h
        · exact hpG _ h
        · exact hpS _ (not_lt.mp h)
    _ = ∑ j ∈ range (b + w), g j := by
        rw [Fin.sum_univ_eq_sum_range g, length_padded]
    _ = b * pG + w * pS := by
        rw [sum_range_add]
        have h1 : ∑ j ∈ range b, g j = ∑ _j ∈ range b, pG :=
          sum_congr rfl fun j hj => by simp [g, mem_range.mp hj]
        have h2 : ∑ j ∈ range w, g (b + j) = ∑ _j ∈ range w, pS :=
          sum_congr rfl fun j _ => by simp [g]
        rw [h1, h2, sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul]

/-- **The threshold in terms of rates per time step** (Gottesman, Section 15.5.2). Let a tower of
time-step circuits `N l` tolerate the rate `q`, and let the synchronized circuits implement
their locations by blocks `B l k` padded with waits to the time step `T`. If
`|B l k| pG + |supp N l k| (T - dur l k) pS ≤ q` for all locations, then for every accuracy
`ε > 0`, all sufficiently high levels of the synchronized circuits, under noise with rates at
most `pG` at the locations of the blocks and at most `pS` at the padding waits, are within `ε`
of the ideal outcome. -/
theorem accuracy_padded {m : ℕ → ℕ} (N : ∀ l, Fin (m l) → Op Q G)
    (B : ∀ l, Fin (m l) → List (Op Q G)) (dur : ∀ l, Fin (m l) → ℕ) (T : ℕ)
    (obs : ℕ → (Q → G) → Out) (hB : ∀ l k, Op.prop (B l k) = (N l k).act)
    (hA : ∀ l k, Absorbs (AddMonoidHom.id (Q → G)) ((N l k).supp : Set Q) (B l k)) {I : Type*}
    [Fintype I] {pG pS q : ℝ}
    (hq : ∀ l k, (B l k).length * pG + (#(N l k).supp * (T - dur l k) : ℕ) * pS ≤ q)
    (htol : ToleratesRate I (fun l => (Circuit.ofFn (N l) (obs l)).toNoisy) q) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (syncCircuit (N l) (B l) (dur l) T (obs l)).toNoisy I,
        (∀ x, x.2.val < (B l x.1).length → ν.rate x ≤ pG) →
        (∀ x, (B l x.1).length ≤ x.2.val → ν.rate x ≤ pS) →
        totalVariationDistance ν.out (Circuit.ofFn (N 0) (obs 0)).toNoisy.ideal ≤ ε := by
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := htol ε hε
  refine ⟨l₀, fun l hl ν hpG hpS => ?_⟩
  obtain ⟨ν', hout, hrate⟩ :=
    exists_reduce_rate_le (N l) (B l) (dur l) T (obs l) (hB l) (hA l) ν hpG hpS
  rw [← hout]
  exact hl₀ l hl ν' fun k => (hrate k).trans (hq l k)

/-- **Synchronized gates** (Gottesman, Section 15.5.2, first paragraph): every gate, of duration
between one time unit and the time step `T`, on at most two qubits, is followed by waits for the
rest of the time step. If the tower of time-step circuits tolerates the rate
`pG + 2 (T - 1) pS`, the synchronized circuits reach every accuracy at gate rate `pG` and
storage rate `pS` per time unit. -/
theorem accuracy_padded_gates {m : ℕ → ℕ} (N : ∀ l, Fin (m l) → Op Q G)
    (dur : ∀ l, Fin (m l) → ℕ) (T : ℕ) (obs : ℕ → (Q → G) → Out)
    (hdur : ∀ l k, 1 ≤ dur l k) (hsupp : ∀ l k, #(N l k).supp ≤ 2) {I : Type*} [Fintype I]
    {pG pS : ℝ} (hpS : 0 ≤ pS)
    (htol : ToleratesRate I (fun l => (Circuit.ofFn (N l) (obs l)).toNoisy)
      (pG + (2 * (T - 1) : ℕ) * pS)) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (syncCircuit (N l) (fun k => [N l k]) (dur l) T (obs l)).toNoisy I,
        (∀ x, x.2.val < 1 → ν.rate x ≤ pG) → (∀ x, 1 ≤ x.2.val → ν.rate x ≤ pS) →
        totalVariationDistance ν.out (Circuit.ofFn (N 0) (obs 0)).toNoisy.ideal ≤ ε :=
  accuracy_padded N (fun l k => [N l k]) dur T obs (fun _ _ => prop_singleton _)
    (fun _ _ => absorbs_singleton _) (fun l k => by
      have h1 : #(N l k).supp * (T - dur l k) ≤ 2 * (T - 1) :=
        Nat.mul_le_mul (hsupp l k) (by have := hdur l k; omega)
      have h2 : ((#(N l k).supp * (T - dur l k) : ℕ) : ℝ) ≤ ((2 * (T - 1) : ℕ) : ℝ) := by
        exact_mod_cast h1
      simp only [List.length_singleton, Nat.cast_one, one_mul]
      gcongr) htol

/-! ### Desynchronized schedules -/

section Asap

variable {Q : Type*}

/-- A gate of a schedule: the qubits it acts on and its duration. -/
structure TimedGate (Q : Type*) where
  /-- The qubits of the gate. -/
  qs : Finset Q
  /-- The duration of the gate. -/
  dur : ℕ

/-- In the as-soon-as-possible schedule, when the qubit `q` is free from the time `ready q` on,
the gate `g` starts as soon as the last of its qubits is free. -/
def asapStart (ready : Q → ℕ) (g : TimedGate Q) : ℕ :=
  g.qs.sup ready

variable [DecidableEq Q]

/-- The times from which the qubits are free after the gate `g`. -/
def asapStep (ready : Q → ℕ) (g : TimedGate Q) : Q → ℕ :=
  fun q => if q ∈ g.qs then asapStart ready g + g.dur else ready q

/-- The times from which the qubits are free after the gates `gs`, done as soon as possible from
time `0`. -/
def asapReady (gs : List (TimedGate Q)) : Q → ℕ :=
  gs.foldl asapStep 0

/-- The time the qubit `q` of the gate `g` waits before `g` starts. -/
def idle (ready : Q → ℕ) (g : TimedGate Q) (q : Q) : ℕ :=
  asapStart ready g - ready q

/-- One round of the drift: a fast gate of duration `h` on `a` while a slow gate of duration `c`
acts on `b`. -/
def driftRound (a b : Q) (h c : ℕ) : List (TimedGate Q) :=
  [⟨{a}, h⟩, ⟨{b}, c⟩]

/-- `n` rounds of the drift. -/
def drift (a b : Q) (h c n : ℕ) : List (TimedGate Q) :=
  (List.replicate n (driftRound a b h c)).flatten

theorem asapReady_drift {a b : Q} (hab : a ≠ b) (h c n : ℕ) :
    asapReady (drift a b h c n) a = n * h ∧ asapReady (drift a b h c n) b = n * c := by
  induction n with
  | zero => simp [asapReady, drift]
  | succ n ih =>
    have e : drift a b h c (n + 1) = drift a b h c n ++ driftRound a b h c := by
      rw [drift, List.replicate_succ', List.flatten_append, List.flatten_singleton, ← drift]
    rw [e, asapReady, List.foldl_append, ← asapReady]
    simp only [driftRound, List.foldl_cons, List.foldl_nil, asapStep, asapStart, mem_singleton,
      sup_singleton, hab, Ne.symm hab, ite_true, ite_false, ih.1, ih.2]
    constructor <;> ring

/-- **Unsynchronized qubits drift apart** (Gottesman, Section 15.5.2): after `n` rounds in which
`a` does a gate of duration `h` while `b` does a gate of duration `c ≥ h`, a gate on `a` and `b`
done as soon as possible makes `a` wait `n (c - h)`: the book's example with an `H` on `A` and a
`CNOT` on `B` and `C`, followed by a `CNOT` on `A` and `B`, is the case `n = 1`. -/
theorem idle_drift {a b : Q} (hab : a ≠ b) {h c : ℕ} (hhc : h ≤ c) (n d : ℕ) :
    idle (asapReady (drift a b h c n)) ⟨{a, b}, d⟩ a = n * (c - h) := by
  obtain ⟨ha, hb⟩ := asapReady_drift hab h c n
  rw [idle, asapStart, sup_insert, sup_singleton, ha, hb,
    max_eq_right (Nat.mul_le_mul_left n hhc), Nat.mul_sub]

/-- **Without synchronization, waiting times are unbounded**: if the slow gates are strictly
slower, the waiting time of a qubit before a gate exceeds every bound, so the storage errors
accumulated by a location of the circuit cannot be bounded independently of the circuit; with
wait padding (`Sync.padded`) every location waits at most `T - dur` time units on each qubit. -/
theorem exists_idle_gt {a b : Q} (hab : a ≠ b) {h c : ℕ} (hhc : h < c) (W d : ℕ) :
    ∃ n, W < idle (asapReady (drift a b h c n)) ⟨{a, b}, d⟩ a := by
  refine ⟨W + 1, ?_⟩
  rw [idle_drift hab hhc.le]
  nlinarith [Nat.sub_pos_of_lt hhc]

end Asap

end Sync

end LocalFrame
