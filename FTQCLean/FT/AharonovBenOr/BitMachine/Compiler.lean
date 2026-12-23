/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Arithmetic
import FTQCLean.FT.AharonovBenOr.Gates.Names.Obstructions

/-!
# A Turing machine for gate synthesis

Each stage of the finite-precision synthesis program runs in polynomial time in the number of
requested bits, which gives the running-time form of Theorem 8; a stream of tapes need not be
computable without a hypothesis on the gate entries.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

/-!
## Polynomial bit bounds for the dynamic tables and final words
-/

section

theorem record_mono (h : n ≤ m) (h' : i ≤ j) : recordBound n i ≤ recordBound m j :=
  Nat.succ_le_succ (Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_left _ h') _))

variable {q : Data (Fin m) d}

def historyBound (q : Data (Fin m) d) (k : ℕ) :=
  recordBound k (recordBound q.count (recordBound (q.limit k) m))

theorem table_size (hb : 1 ≤ q.b) (x : Input (Fin m) d) (h : n ≤ k) :
    (table m (q.table x n)).length ≤ recordBound q.count (recordBound (q.limit k) m) :=
  (table_bound (Data.short_table hb x n)).trans
    (record_mono (q.table_count x n) (record_mono (q.limit_mono h) le_rfl))

theorem history_size (hb : 1 ≤ q.b) (x : Input (Fin m) d) (h : n ≤ k) :
    (history m (q.tables x n)).length ≤ historyBound q k := by
  refine (lists_bound (n := recordBound q.count (recordBound (q.limit k) m)) ?_).trans
    (record_mono (le_trans (q.tables_length x n).le h) le_rfl)
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
  have hi' : i < n := hi.trans_eq (q.tables_length x n)
  have he := q.lookup_tables x hi'
  rw [lookup, List.getElem?_eq_getElem hi, Option.getD_some] at he
  rw [he]
  exact table_size hb x (hi'.le.trans h)

theorem output_size (hb : 1 ≤ q.b) (x : Input (Fin m) d) (y : ℕ → Grid d) (h : n ≤ k) :
    (word m (q.compile x y n)).length ≤ recordBound (q.size k) m :=
  (word_bound _).trans
    (record_mono ((Data.short_output hb x y n).trans (q.size_mono h)) le_rfl)

theorem Bound.limit {a k : α → ℕ} (hk : Bound a k) (q : Data (Fin m) d) :
    Bound a fun x => q.limit (k x) :=
  (Bound.const _ q.baseline).mul (hk.succ.pow (3 * q.fan))

theorem Bound.history {a k : α → ℕ} (hk : Bound a k) (q : Data (Fin m) d) :
    Bound a fun x => historyBound q (k x) :=
  hk.record ((Bound.const _ q.count).record ((hk.limit q).record (Bound.const _ m)))

theorem Bound.output {a k : α → ℕ} (hk : Bound a k) (q : Data (Fin m) d) :
    Bound a fun x => recordBound (q.size (k x)) m :=
  (hk.succ.mul (hk.limit q)).record (Bound.const _ m)

end

/-!
## Bounding every bit of a valid synthesis packet
-/

section

theorem word_inj (m : ℕ) : Function.Injective (word m) :=
  lists_inj (fun _ _ h => Fin.ext (unary_inj h))

theorem tape_inj (m d : ℕ) : Function.Injective (tape m d) := by
  have hs : Function.Injective signed := both_inj binary_inj binary_inj
  have hg : Function.Injective (grid d) := array_inj _ (array_inj _ (both_inj hs hs))
  exact both_inj unary_inj (both_inj (lists_inj (array_inj _ hg)) (lists_inj hg))

theorem gridBound_mono (d : ℕ) (h : j ≤ k) : gridBound d j ≤ gridBound d k :=
  record_mono le_rfl (record_mono le_rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) _))

variable {q : Data (Fin m) d} {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
    {U : Matrix.specialUnitaryGroup (Fin d) ℂ} {p : Tape m d}

theorem gate_length (hp : Valid q g U p) :
    (gates m d p.2.1).length ≤
      recordBound (q.cutoff p.1 + 1) (recordBound m (gridBound d (q.cutoff p.1))) := by
  rw [← hp.gates]
  apply lists_bound
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  apply array_bound
  intro j
  have hk : i ≤ q.cutoff p.1 := by rw [hp.gates] at hi; omega
  have h := hp.gate_size i hk j
  rw [Tape.x, List.getElem?_eq_getElem hi, Option.getD_some] at h
  exact (grid_length h).trans (gridBound_mono d hk)

theorem target_length (hp : Valid q g U p) :
    (targets d p.2.2).length ≤
      recordBound (q.cutoff p.1 + 1) (gridBound d (q.cutoff p.1)) := by
  rw [← hp.target]
  apply lists_bound
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hk : i ≤ q.cutoff p.1 := by rw [hp.target] at hi; omega
  have h := hp.target_size i hk
  rw [Tape.y, List.getElem?_eq_getElem hi, Option.getD_some] at h
  exact (grid_length h).trans (gridBound_mono d hk)

end

/-!
## Finite Cartesian products of gate-address lists
-/

section

open Fast (fst snd)

theorem cross_fast {f : Word (Fin m) → Word (Fin m) → Word (Fin m)}
    (hf : Fast₂ (word m) (word m) (word m) f) :
    Fast₂ (table m) (table m) (table m) (cross f) := by
  apply Fast₂.mk
  have h : Fast₂ (both (table m) (table m)) (word m) (table m)
      (fun p u => p.2.map (f u)) := by
    apply Fast₂.mk
    apply Fast.map (snd.comp fst)
    apply Fast₂.mk
    exact hf.comp (snd.comp fst) snd
  exact Fast.flatMap fst h

theorem chain_fast : Fast₂ (table m) (table m) (table m) (@chain (Fin m)) :=
  cross_fast Fast₂.append

theorem powers_fast (n : ℕ) : Fast (table m) (table m) (fun t => powers t n) := by
  induction n with
  | zero => exact Fast.const _
  | succ _ ih => exact chain_fast.comp (Fast.identity _) ih

theorem invert_fast (rev : Fin m → Fin m) : Fast (word m) (word m) (invert rev) :=
  (Fast.reverse _).addresses

theorem loop_fast (rev : Fin m → Fin m) :
    Fast₂ (word m) (word m) (word m) (loopWord rev) := by
  apply Fast₂.mk
  exact Fast₂.append.comp (Fast₂.append.comp (Fast₂.append.comp fst snd)
    ((invert_fast rev).comp fst)) ((invert_fast rev).comp snd)

theorem loops_fast (rev : Fin m → Fin m) (u : ℕ) :
    Fast (table m) (table m) (loops rev u) :=
  (powers_fast u).comp ((cross_fast (loop_fast rev)).comp (Fast.identity _) (Fast.identity _))

theorem lookup_fast : Fast₂ (history m) unary (table m) (@lookup (Fin m)) :=
  Fast₂.getD.comp ((Fast₂.get _).comp fst snd) (Fast.const [])

theorem cascade_fast {s : α → List (Table (Fin m))} {j : α → ℕ}
    (hs : Fast a (history m) s) (hj : Fast a unary j) (n : ℕ) :
    Fast a (table m) fun x => cascade (lookup (s x)) (j x) n := by
  induction n with
  | zero => exact Fast.const _
  | succ n ih =>
    exact chain_fast.comp (lookup_fast.comp hs (Fast₂.add.comp hj (Fast.const n))) ih

theorem trials_fast (q : Data (Fin m) d) :
    Fast₂ unary (history m) (table m) q.trials :=
  (loops_fast q.rev (d - 1)).comp (cascade_fast snd
    (Fast.half.comp fst) (3 * q.b))

end

/-!
## Testing every candidate and selecting a passing word
-/

theorem pick_fast {l : α → Table (Fin m)} {f : α → Word (Fin m) → Bool}
    (hl : Fast a (table m) l) (hf : Fast₂ a (word m) flag f) :
    Fast a (word m) fun x => pick (f x) (l x) := by
  let step (x : α) (p : Word (Fin m) × Word (Fin m)) := if f x p.1 then p.1 else p.2
  have hh : Fast₂ a (both (word m) (word m)) (word m) step := by
    apply Fast₂.mk
    exact (hf.comp Fast.fst (Fast.fst.comp Fast.snd)).cond
      (Fast.fst.comp Fast.snd) (Fast.snd.comp Fast.snd)
  have he (x : α) (t : Table (Fin m)) : reduce step x [] t = pick (f x) t := by
    induction t with
    | nil => rfl
    | cons w t ih =>
      change (if f x w then w else reduce step x [] t) = _
      rw [ih, pick]
  have hs (x : α) (t : Table (Fin m)) (ht : (table m t).length ≤ (table m (l x)).length) :
      (word m (reduce step x [] t)).length ≤ (table m (l x)).length := by
    rw [he]
    rcases pick_mem (f x) t with h | h
    · exact (size_of_mem (word m) h).trans ht
    rw [h]
    exact lists_pos _ _
  exact (hl.foldr (Fast.const []) hh hl.size hs).of_eq fun x => he x _

theorem select_fast {x : α → Input (Fin m) d} (hx : Access a x)
    (b : ℕ) {k : α → ℕ} {Y : α → Grid d} {l : α → Table (Fin m)}
    (hk : Fast a unary k) (hY : Fast a (grid d) Y) (hl : Fast a (table m) l) :
    Fast a (word m) fun t => select (x t) b (k t) (Y t) (l t) := by
  unfold select
  refine pick_fast hl ?_
  apply Fast₂.mk
  exact (grid_close 7).comp
    (evaluate_fast (hx.pull Fast.fst) b (hk.comp Fast.fst) Fast.snd) (hY.comp Fast.fst)

section

open Fast (fst snd)

/-!
## Computing the next stored table by integer tests
-/

section

variable {x : α → Input (Fin m) d} (q : Data (Fin m) d)

theorem retain_fast (hx : Access a x) {n : α → ℕ} {l : α → Table (Fin m)}
    (hn : Fast a unary n) (hl : Fast a (table m) l) :
    Fast a (table m) fun t => q.retain (x t) (n t) (l t) := by
  unfold Data.retain
  have hk := Fast₂.add.comp hn (Fast.const (2 * q.b))
  refine Fast.map (Fast.const (b := lists (grid d)) q.keys) ?_
  apply Fast₂.mk
  exact select_fast (hx.pull fst) q.b (hk.comp fst)
    (grid_add.comp snd ((grid_diag d).comp (Fast.power.comp (hk.comp fst)))) (hl.comp fst)

theorem next_fast (hx : Access a x) {n : α → ℕ} {s : α → List (Table (Fin m))}
    (hn : Fast a unary n) (hs : Fast a (history m) s) :
    Fast a (table m) fun t => q.next (x t) (n t) (s t) := by
  apply ((Fast₂.lt.comp hn (Fast.const (12 * q.b))).cond (Fast.const q.base)
    (retain_fast q hx hn ((trials_fast q).comp hn hs))).of_eq
  intro t
  simp [Data.next]

end

/-!
## Polynomial-time proof for every stage of the synthesis program
-/

section

variable {x : α → Input (Fin m) d} {y : α → ℕ → Grid d}
    {k : α → ℕ} {q : Data (Fin m) d}

theorem tables_fast (hb : 1 ≤ q.b) (hx : Access a x) (hk : Fast a unary k) :
    Fast a (history m) fun t => q.tables (x t) (k t) := by
  let f (t : α) (p : ℕ × List (Table (Fin m))) :=
    p.2 ++ [q.next (x t) p.1 p.2]
  have hf : Fast₂ a (both unary (history m)) (history m) f := by
    apply Fast₂.mk
    exact Fast₂.append.comp (snd.comp snd) (Fast₂.cons.comp
      (next_fast q (hx.pull fst) (fst.comp snd) (snd.comp snd)) (Fast.const []))
  exact Fast.recurse (s := fun t i => q.tables (x t) i) hk (Fast.const []) hf
    (fun _ _ _ => rfl) (hk.unary_bound.history q) (fun _ _ hi => history_size hb _ hi)

theorem table_fast (hb : 1 ≤ q.b) (hx : Access a x) (hk : Fast a unary k) :
    Fast a (table m) fun t => q.table (x t) (k t) :=
  next_fast q hx hk (tables_fast hb hx hk)

theorem advance_fast (hb : 1 ≤ q.b) (hx : Access a x) (hy : Fast₂ a unary (grid d) y)
    {w : α → Word (Fin m)} (hk : Fast a unary k) (hw : Fast a (word m) w) :
    Fast a (word m) fun t => q.advance (x t) (y t) (k t) (w t) := by
  have hn := Fast₂.add.comp hk (Fast.const q.b)
  unfold Data.advance
  refine select_fast hx q.b hn (hy.comp (Fast.identity _) hn)
    ((table_fast hb hx hk).map ?_)
  exact Fast₂.append.comp snd (hw.comp fst)

theorem compile_fast (hb : 1 ≤ q.b) (hx : Access a x)
    (hy : Fast₂ a unary (grid d) y) (hk : Fast a unary k) :
    Fast a (word m) fun t => q.compile (x t) (y t) (k t) := by
  let f (t : α) (p : ℕ × Word (Fin m)) :=
    q.advance (x t) (y t) (p.1 + 1) p.2
  have hf : Fast₂ a (both unary (word m)) (word m) f := by
    apply Fast₂.mk
    apply advance_fast hb (hx.pull fst) _ (Fast.succ.comp (fst.comp snd)) (snd.comp snd)
    exact hy.comp (fst.comp fst) snd
  have hz := advance_fast hb hx hy (Fast.const 0) (Fast.const [])
  exact Fast.recurse (s := fun t i => q.compile (x t) (y t) i) hk hz hf
    (fun _ _ _ => rfl) (hk.unary_bound.output q) (fun _ _ hi => output_size hb _ _ hi)

end

end

/-!
## A polynomial-time Turing machine for the finite tape interface

The map is total on all typed tapes. Precision contracts enter
only the separate proof of the approximation guarantee.
-/

theorem machine_fast {q : Data (Fin m) d} (hb : 1 ≤ q.b) :
    Fast (tape m d) (word m) (machine q) :=
  compile_fast hb gate_access target_access Fast.fst

theorem clean_fast (on : Fin m → Bool) : Fast (word m) (word m) (clean on) := by
  unfold clean
  refine Fast.flatMap (Fast.identity _) ?_
  apply Fast₂.mk
  exact (Fast.fixed (fun i => if on i then [i] else []) _).comp Fast.snd

theorem emit_fast {q : Data (Fin m) d} (hb : 1 ≤ q.b) (on : Fin m → Bool) :
    Fast (tape m d) (word m) (emit q on) :=
  (clean_fast on).comp (machine_fast hb)

theorem compiler_polytime {q : Data (Fin m) d} (hb : 1 ≤ q.b) (on : Fin m → Bool) :
    Nonempty (TM2ComputableInPolyTime (tape m d) (word m) (emit q on)) :=
  (emit_fast hb on).machine

/-!
## A Turing step bound polynomial in the number of requested bits

The bound includes the encoded descriptions and the final halt.
No input-dependent data are installed in the finite control.
-/

section

def packetBound (q : Data (Fin m) d) (k : ℕ) : ℕ :=
  let j := q.cutoff k
  2 * k + 1 + (2 * recordBound (j + 1) (recordBound m (gridBound d j)) + 1 +
    recordBound (j + 1) (gridBound d j))

variable {q : Data (Fin m) d} {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
    {U : Matrix.specialUnitaryGroup (Fin d) ℂ} {p : Tape m d}

theorem packet_size (hp : Valid q g U p) : (tape m d p).length ≤ packetBound q p.1 := by
  simp only [tape, both, pair_length, unary_length]
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ (gate_length hp))) (target_length hp)) _

theorem cutoff_poly (q : Data (Fin m) d) : Bound id q.cutoff := by
  have h := Bound.same (id : ℕ → ℕ)
  exact (h.add (Bound.const _ (3 * q.b))).add ((Bound.const _ 2).mul (h.succ.mul (h.limit q)))

theorem packet_poly (q : Data (Fin m) d) : Bound id (packetBound q) := by
  have h := cutoff_poly q
  have hf := h.grid d
  have hg := h.succ.record ((Bound.const _ m).record hf)
  exact (Bound.affine _ 2 1).add (((Bound.const _ 2).mul hg).succ.add (h.succ.record hf))

theorem Fast.budget {f : α → β} (hf : Fast a b f) {r : α → ℕ}
    (h : Bound r (length a)) :
    ∃ (P : Block) (p : ℕ[X]), ∀ x, Nonempty (TM2OutputsInTime P.bundle
      (a x) (Option.some (b (f x))) (p.eval (r x))) := by
  obtain ⟨_, P, t, ht, hp⟩ := hf
  obtain ⟨q, hq⟩ := h.trans ht
  refine ⟨P, q + 1, fun x => ?_⟩
  rw [eval_add, eval_one]
  exact ((hp x []).mono (hq x)).finish

theorem run_budget (hb : 1 ≤ q.b) (on : Fin m → Bool) :
    ∃ (P : Block) (p : ℕ[X]), ∀ t : Tape m d, (tape m d t).length ≤ packetBound q t.1 →
      Nonempty (TM2OutputsInTime P.bundle (tape m d t)
        (some (word m (emit q on t))) (p.eval t.1)) := by
  obtain ⟨_, P, r, ⟨q₁, h₁⟩, he⟩ := emit_fast hb on
  obtain ⟨q₂, h₂⟩ := packet_poly q
  refine ⟨P, q₁.comp q₂ + 1, fun t ht => ?_⟩
  rw [eval_add, eval_one, eval_comp]
  exact ((he t []).mono ((h₁ t).trans (monotone_eval q₁ (ht.trans (h₂ _))))).finish

end

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

section

open scoped Kronecker
open Matrix Finset

/-!
## A finite-description form of Theorem 8, with a Turing running time

The accuracy metric quotients global phase as in Definition 19.
The universal set determines one fixed program. The input must
describe both its finite address book and the target to the
specified precision.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {m d k : ℕ}

local notation "Mat" => Matrix E E ℂ
local notation "Un" => Matrix.unitaryGroup E ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "FMat" => Matrix (Fin d) (Fin d) ℂ

open scoped Matrix.Norms.L2Operator
open SolovayKitaev PolynomialDensity

variable {S : Set (Matrix.unitaryGroup E ℂ)} {e : Fin d ≃ E}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup E ℂ} {on : Fin m → Bool}

open Turing BitTime

theorem theorem8_described [Nonempty E] (hs : Universal S) (e : Fin d ≃ E) :
    ∃ (m : ℕ) (q : Data (Fin m) d) (g : Fin m → SU)
      (A : Fin m → Un) (on : Fin m → Bool) (M : BitTime.Block) (p : Polynomial ℕ),
      Ready q g ∧ Addresses S e g A on ∧
      Function.Injective (tape m d) ∧ Function.Injective (word m) ∧
      Nonempty (TM2ComputableInPolyTime (tape m d) (word m) (emit q on)) ∧
      (∀ (V : Un) (k : ℕ), ∃ t : Tape m d, t.1 = k ∧ ValidFor q e g V t) ∧
      ∀ (V : Un) t, ValidFor q e g V t →
        Nonempty (TM2OutputsInTime M.bundle (tape m d t)
          (some (word m (emit q on t))) (p.eval t.1)) ∧
        (∀ u ∈ (emit q on t).map A, u ∈ S) ∧
        (emit q on t).length ≤ q.baseline * (t.1 + 1) ^ (3 * q.fan + 1) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((emit q on t).map A).prod.val - V.val‖ < radius t.1 := by
  obtain ⟨m, q, g, A, on, hq, ha⟩ := install hs e
  obtain ⟨M, p, hp⟩ := run_budget hq.offset.pos on
  refine ⟨m, q, g, A, on, M, p, hq, ha, tape_inj _ _, word_inj _,
    compiler_polytime hq.offset.pos on, valid_for _ _ _, fun V t ht =>
      ⟨?_, ha.mem _, (clean_length _ _).trans (hq.machine_length _), ha.correct hq ht⟩⟩
  obtain ⟨U, μ, _, _, ht⟩ := ht
  exact hp t (packet_size ht)

end

end FTQCLean.AharonovBenOr.FinitePrecision

/-!
## Classical time and physical resources for the same timed compiler

This applies to the builders used by the field library and by
universal target synthesis. It charges the Turing machine for
producing the finite list of hardware instructions.
-/

namespace FTQCLean.AharonovBenOr.LevelReduction.Program

noncomputable section

open PolynomialDensity FinitePrecision

variable {Q : Ports} {G : Alphabet Q} {X : Type} [Fintype X] [DecidableEq X]
  {L : Layout Q X} {S : Set (Matrix.unitaryGroup X ℂ)} {w k d : ℕ} {ε : ℝ}

local notation "Mat" => Matrix X X ℂ
local notation "Un" => Matrix.unitaryGroup X ℂ

open Turing FinitePrecision.BitTime

namespace Builder

variable (B : Builder G L S w)

theorem polytime :
    Nonempty (TM2ComputableInPolyTime (tape B.m B.d) (word B.m) (emit B.q B.on)) :=
  compiler_polytime B.ready.offset.pos _

theorem timed_polytime [Nonempty X] :
    ∃ (M : BitTime.Block) (p : Polynomial ℕ),
      ∀ (V : Un) (ε : ℝ), 0 < ε →
        (∃ t : Tape B.m B.d, t.1 = request ε ∧ ValidFor B.q B.e B.g V t) ∧
        ∀ t : Tape B.m B.d, t.1 = request ε → ValidFor B.q B.e B.g V t →
          Nonempty (TM2OutputsInTime M.bundle (tape B.m B.d t)
            (some (word B.m (emit B.q B.on t))) (p.eval (request ε))) ∧
          (B.assemble (emit B.q B.on t)).Within w (budget (w * B.charge) B.degree ε) ∧
          Diamond ((B.assemble (emit B.q B.on t)).channel.map -
            (KrausFamily.single V.val).map) ε := by
  obtain ⟨M, p, hp⟩ := run_budget B.ready.offset.pos B.on
  refine ⟨M, p, fun V ε hε => ⟨B.valid V ε, fun t ht hv => ⟨?_, B.correct hε ht hv⟩⟩⟩
  obtain ⟨U, μ, _, _, hh⟩ := hv
  rw [← ht]
  exact hp t (packet_size hh)

end Builder

end

end FTQCLean.AharonovBenOr.LevelReduction.Program

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator
open PolynomialDensity Filter Topology

variable {Γ : Type} {G : Γ → Matrix.unitaryGroup N ℂ}

open FinitePrecision

/-!
## Retokenizing the finite address book over a specified alphabet
-/

section

variable {m n d : ℕ} {H : Fin n → Matrix.unitaryGroup N ℂ} {e : Fin d ≃ N}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup N ℂ} {on : Fin m → Bool}

theorem tokens (ha : Addresses (Set.range H) e g A on) :
    ∃ f : List (Fin m) → List (Fin n), Primrec f ∧
      ∀ w, ((f w).map H).prod = (w.map A).prod := by
  have aux (i : Fin m) : ∃ t : List (Fin n), (t.map H).prod = A i := by
    cases hi : on i with
    | false => exact ⟨[], (ha.idle i hi).symm⟩
    | true =>
      obtain ⟨j, hj⟩ := ha.active i hi
      exact ⟨[j], by simp [hj]⟩
  choose f hf using aux
  refine ⟨fun w => w.flatMap f, ?_, ?_⟩
  · apply Primrec.list_flatMap Primrec.id
    apply Primrec₂.mk
    exact (Primrec.dom_finite f).comp Primrec.snd
  intro w
  change ((w.flatMap f).map H).prod = _
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, hf, ih, List.map_cons,
      List.prod_cons]

theorem radius_recip (k : ℕ) : radius k ≤ 1 / (k + 1 : ℝ) := by
  rw [radius, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (show k + 1 ≤ 2 ^ k from Nat.lt_two_pow_self)

theorem computable_of_description {V : Un} (hq : Ready q g)
    (ha : Addresses (Set.range H) e g A on) {u : ℕ → Tape m d} (hc : Computable u)
    (h : ∀ k, (u k).1 = k ∧ ValidFor q e g V (u k)) :
    ∃ w : ℕ → List (Fin n), Computable w ∧ Approximates H V w := by
  obtain ⟨f, hf, he⟩ := tokens ha
  refine ⟨fun k => f (emit q on (u k)), hf.to_comp.comp ((emit_primrec q on).to_comp.comp hc),
    fun k => ?_⟩
  obtain ⟨z, hz, ha⟩ := ha.correct hq (h k).2
  rw [(h k).1] at ha
  exact ⟨z, hz, by rw [he]; exact ha.trans_le (radius_recip _)⟩

end

/-!
## When a stream of acceptable tapes cannot be computed

Even after the finite address book and program are fixed, a
Definition 19 set need not allow its own input data to be
computed from the requested precision.
-/

theorem no_computable_tapes :
    ∃ (n : ℕ) (H : Fin n → Gates), (library H).Valid ∧
      ∀ (m d : ℕ) (e : Fin d ≃ States) (q : Data (Fin m) d)
        (g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ)
        (A : Fin m → Gates) (on : Fin m → Bool),
        Ready q g → Addresses (Set.range H) e g A on →
        ∀ u : ℕ → Tape m d, Computable u →
          ¬∀ k, (u k).1 = k ∧ ValidFor q e g fixedSwap (u k) := by
  obtain ⟨n, H, hv, hh⟩ := theorem8_obstruction
  refine ⟨n, H, hv, ?_⟩
  intro m d e q g A on hq ha u hc h
  obtain ⟨w, hw, he⟩ := computable_of_description hq ha hc h
  exact hh w hw he

end

end FTQCLean.AharonovBenOr.GateNames

end
