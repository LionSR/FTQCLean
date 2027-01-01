/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Bell.Output

/-!
# Protected-tick execution of the live controller

We certify the cursor and factory production on all branches. A
full data sweep runs at each elapsed protected tick during a T load.
Private factory records can be shared only across mutually exclusive
requests.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live

open Register.Factory.Relay (RowIndex)

/-!
## The live row cursor

A controller uses the full physical instrument at each reached row.
Only a T load may depend on the supplied patch. Padding changes
reservation sizes without appending a wait to a terminated branch.
-/

section Cursor

open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {n m k l : ℕ} {Y : Type} [DecidableEq Y]

structure Driver (n m : ℕ) where
  act : ℕ → Patch m → Act (n + 1) → Instrument (n + 1) m
  free : ∀ i p a, Device.Clifford a → act i p a = act i (resetZero m) a

namespace Driver

variable (D : Driver n m) (v : ℕ → Patch m)

noncomputable def fixed (P : Controller (n + 1) 1 Y k) (o : ℕ) (ψ : Vector n m) (y : Y) :=
  P.eval (fun i _ => D.act (o + i.val) (v (o + i.val))) ψ y

theorem step (c : Fin 1) (a : Act (n + 1)) (next : F2 → Controller (n + 1) 1 Y k)
    (o : ℕ) (ψ : Vector n m) (y : Y) :
    D.fixed v (.step c a next) o ψ y =
      (D.act o (v o) a).eval (fun b φ => D.fixed v (next b) (o + 1) φ y) ψ := by
  simp only [fixed, Controller.eval, Fin.val_zero, Nat.add_zero,
    Fin.val_succ, Nat.succ_add, Nat.add_succ]

theorem cast (P : Controller (n + 1) 1 Y k) (e : k = l) (o : ℕ) (ψ : Vector n m) (y : Y) :
    D.fixed v (e ▸ P : Controller (n + 1) 1 Y l) o ψ y = D.fixed v P o ψ y := by
  subst l
  rfl

theorem extend (P : Controller (n + 1) 1 Y k) (r o : ℕ) (ψ : Vector n m) (y : Y) :
    D.fixed v (P.extend r) o ψ y = D.fixed v P o ψ y := by
  induction P generalizing o ψ with
  | output z => rfl
  | step c a next ih => simp only [Controller.extend, step, ih]

theorem pad (P : Controller (n + 1) 1 Y k) (r o : ℕ) (ψ : Vector n m) (y : Y) :
    D.fixed v (P.pad r) o ψ y = D.fixed v P o ψ y := by
  rw [Controller.pad, cast, extend]

theorem fixed_reserve (P : Controller (n + 1) 1 Y k) (G : Gadget (n + 1) l) (r o : ℕ)
    (ψ : Vector n m) (y : Y) :
    D.fixed v ((reserve r G).follow selectSite P) o ψ y =
      D.fixed v (G.follow selectSite P) o ψ y := by
  induction G generalizing o ψ with
  | halt => rw [reserve, Gadget.follow, Gadget.follow, pad, pad]
  | step a next ih => simp only [reserve, Gadget.follow, step, ih]

end Driver

end Cursor

/-!
## Elapsed protected waiting with live outputs

Every protected tick is a whole sweep of the pair cover. Private
factory randomness can be summed before or after the sweep, since
the actual idle instruments do not depend on a delivered state.
-/

section Wait

open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {n m k l : ℕ} {Y : Type} [DecidableEq Y]

namespace Driver

variable (D : Driver n m) (hn : 0 < n)

noncomputable def wait : ℕ → ℕ → ℕ → (Vector n m → ℝ) → Vector n m → ℝ
  | _, _, 0, C, ψ => C ψ
  | o, j, w + 1, C, ψ =>
    (D.act o (resetZero m) (idle hn (atPair n j))).eval
      (fun _ => wait (o + 1) (j + 1) w C) ψ

theorem wait_add (o j a b : ℕ) (C : Vector n m → ℝ) (ψ : Vector n m) :
    D.wait hn o j (b + a) C ψ =
      D.wait hn o j a (D.wait hn (o + a) (j + a) b C) ψ := by
  induction a generalizing o j ψ with
  | zero => simp only [Nat.add_zero, wait]
  | succ a ih =>
    rw [Nat.add_succ, wait, wait]
    apply congrArg (fun F => (D.act o (resetZero m) (idle hn (atPair n j))).eval (fun _ => F) ψ)
    funext φ
    simpa only [Nat.succ_add, Nat.add_succ] using ih (o + 1) (j + 1) φ

theorem overlap {A : Type} (S : Draw A) (o j w : ℕ) (C : A → Vector n m → ℝ)
    (ψ : Vector n m) :
    S.expect (fun s => D.wait hn o j w (C s) ψ) =
      D.wait hn o j w (fun φ => S.expect (fun s => C s φ)) ψ := by
  induction w generalizing o j ψ with
  | zero => simp only [wait]
  | succ w ih =>
    simp only [wait]
    rw [Draw.expect_instrument]
    simp_rw [ih]

noncomputable def byTick : ℕ → ℕ → (Vector n m → ℝ) → Vector n m → ℝ
  | 0, _, C => C
  | w + 1, o, C => D.wait hn o 0 (width n) (byTick w (o + width n) C)

theorem periodic (j w o : ℕ) (C : Vector n m → ℝ) :
    D.wait hn o (j + width n) w C = D.wait hn o j w C := by
  induction w generalizing j o with
  | zero => funext ψ; rw [wait, wait]
  | succ w ih =>
    funext ψ
    have h : atPair n (j + width n) = atPair n j := by ext; simp [atPair]
    rw [wait, wait, h, add_right_comm j (width n) 1, ih]

theorem ticks (W o : ℕ) (C : Vector n m → ℝ) :
    D.wait hn o (width n) (W * width n) C = D.byTick hn W o C := by
  induction W generalizing o with
  | zero => funext ψ; rw [zero_mul, wait, byTick]
  | succ W ih =>
    have h := D.periodic hn 0 ((W + 1) * width n) o C
    rw [zero_add] at h
    rw [h, byTick, Nat.succ_mul]
    funext ψ
    rw [wait_add, zero_add, ih]

end Driver

end Wait

/-!
## The compiler inserts exactly the required live waits

This calculation takes place at a fixed seed and fixed private
factory values. It holds for arbitrary physical inputs, including
failed seeds and requests served by the default patch.
-/

section Elapsed

open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {n m k l : ℕ} {Y : Type} [DecidableEq Y]

namespace Driver

variable (D : Driver n m) (v : ℕ → Patch m) (hn : 0 < n) (W : ℕ)

theorem fixed_rounds (P : Controller (n + 1) 1 Y k) (o j w : ℕ)
    (f : Fin w → Fin (width n)) (hf : ∀ i, f i = atPair n (j + i.val))
    (ψ : Vector n m) (y : Y) :
    D.fixed v ((rounds hn w f).follow selectSite P) o ψ y =
      D.wait hn o j w (fun φ => D.fixed v P (o + w) φ y) ψ := by
  induction w generalizing o j ψ with
  | zero => rw [rounds, Gadget.follow, pad, Nat.add_zero, wait]
  | succ w ih =>
    have h0 : f 0 = atPair n j := hf 0
    have hs (i : Fin w) : f i.succ = atPair n (j + 1 + i.val) := by
      rw [hf, Fin.val_succ, Nat.succ_add, Nat.add_succ]
    rw [rounds, Gadget.follow, step, wait, h0, D.free o (v o) _ (by trivial)]
    simp_rw [ih (o + 1) (j + 1) _ hs, Nat.succ_add, Nat.add_succ]

theorem fixed_short (P : Controller (n + 1) 1 Y k) (o : ℕ) (ψ : Vector n m) (y : Y) :
    D.fixed v ((reserve (W * width n) (rounds hn (width n) id)).follow selectSite P) o ψ y =
      D.wait hn o 0 (width n) (fun φ => D.fixed v P (o + width n) φ y) ψ := by
  rw [fixed_reserve]
  refine fixed_rounds D v hn P o 0 _ _ ?_ ψ y
  intro i
  ext
  simp [atPair, Nat.mod_eq_of_lt i.isLt]

theorem short (o : ℕ) (c : Fin 1) (a : Act (n + 1)) (free : Device.Clifford a)
    (next : F2 → Controller (n + 1) 1 Y k) (ψ : Vector n m) (y : Y) :
    D.fixed v (Latency.insert hn W (.step c a next)) o ψ y =
      D.wait hn o 0 (width n) (fun φ =>
        (D.act (o + width n) (resetZero m) a).eval
          (fun b χ => D.fixed v (Latency.insert hn W (next b)) (o + width n + 1) χ y) φ) ψ := by
  have h : before hn W a = reserve (W * width n) (rounds hn (width n) id) := by
    cases a with
    | gate | merge => rfl
    | read _ dst =>
      cases dst with
      | t => exact (free rfl).elim
      | _ => rfl
  rw [Latency.insert, cast, h]
  refine (fixed_short D v hn W (.step c a fun b => Latency.insert hn W (next b)) o ψ y).trans ?_
  simp only [step, D.free _ _ _ free]

theorem long (P : Controller (n + 1) 1 Y k) (o : ℕ) (ψ : Vector n m) (y : Y) :
    D.fixed v ((rounds hn (pairs n W) (pair n W)).follow selectSite P) o ψ y =
      D.wait hn o 0 (width n) (D.wait hn (o + width n) (width n) (W * width n)
        (fun φ => D.fixed v P (o + width n + W * width n) φ y)) ψ := by
  have hf (i : Fin (pairs n W)) : pair n W i = atPair n (0 + i.val) := by rw [zero_add]; rfl
  rw [fixed_rounds D v hn _ o 0 _ _ hf, pairs, wait_add, zero_add]
  rw [add_comm (W * width n) (width n), ← add_assoc]

theorem fixed_step (o : ℕ) (c : Fin 1) (a : Act (n + 1))
    (next : F2 → Controller (n + 1) 1 Y k) (ψ : Vector n m) (y : Y) :
    D.fixed v (Latency.insert hn W (.step c a next)) o ψ y =
      D.fixed v ((before hn W a).follow selectSite
        (.step c a fun b => Latency.insert hn W (next b))) o ψ y := by
  simp only [Latency.insert, cast]

theorem extended (o : ℕ) (c : Fin 1) (a : Act (n + 1))
    (h : before hn W a = rounds hn (pairs n W) (pair n W))
    (next : F2 → Controller (n + 1) 1 Y k) (ψ : Vector n m) (y : Y) :
    D.fixed v (Latency.insert hn W (.step c a next)) o ψ y =
      D.wait hn o 0 (width n) (D.wait hn (o + width n) (width n) (W * width n)
        (fun φ => (D.act (o + width n + W * width n) (v (o + width n + W * width n))
          a).eval (fun b χ => D.fixed v (Latency.insert hn W (next b))
            (o + width n + W * width n + 1) χ y) φ)) ψ := by
  simp only [fixed_step, h, long, step]

end Driver

end Elapsed

/-!
## Execution certificates with live register instruments

Every reached T load has a production certificate for the requested
factory. Its output is passed directly to the destructive replacement.
The waiting register uses the physical terminal at every protected tick.
The cursor bound and both successors are required even at zero weight.
-/

section Execution

open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {n K k W t o : ℕ} {Y : Type} [DecidableEq Y]

abbrev Supply (K k : ℕ) := Fin (8 * k) → Draw (Patch (K + 1))

inductive Executes (hn : 0 < n) (K W k : ℕ) (D : Driver n (K + 1)) (S : Supply K k) :
    {t : ℕ} → Controller (n + 1) 1 Y t → ℕ → (Vector n (K + 1) → Y → ℝ) → Prop
  | out {t o : ℕ} (z : Y) (fit : o ≤ steps n W k) :
      Executes hn K W k D S (t := t) (.output z) o (fun ψ y => if y = z then mass ψ else 0)
  | ordinary {t o : ℕ} (c : Fin 1) (a : Act (n + 1)) (free : Device.Clifford a)
      {next : F2 → Controller (n + 1) 1 Y t} {U : F2 → Vector n (K + 1) → Y → ℝ}
      (fit : o + width n < steps n W k)
      (tail : ∀ b, Executes hn K W k D S (next b) (o + width n + 1) (U b)) :
      Executes hn K W k D S (.step c a next) o (fun ψ y =>
        D.wait hn o 0 (width n) (fun φ =>
          (D.act (o + width n) (resetZero (K + 1)) a).eval (fun b χ => U b χ y) φ) ψ)
  | load {t o : ℕ} (c : Fin 1) (i : Fin (n + 1))
      {next : F2 → Controller (n + 1) 1 Y t} {U : F2 → Vector n (K + 1) → Y → ℝ}
      (fit : o + width n + W * width n < steps n W k)
      (ready : Timing.Production K W (S (group (n := n) (W := W) (k := k)
        ⟨o + width n + W * width n, fit⟩)))
      (tail : ∀ b, Executes hn K W k D S (next b) (o + width n + W * width n + 1) (U b)) :
      Executes hn K W k D S (.step c (.read i .t) next) o (fun ψ y =>
        let j : Fin (steps n W k) := ⟨o + width n + W * width n, fit⟩
        D.wait hn o 0 (width n) (fun φ =>
          (S (group j)).expect fun p =>
            D.byTick hn W (o + width n)
              (fun χ => (D.act j.val p (.read i .t)).eval (fun b ξ => U b ξ y) χ) φ) ψ)

theorem Executes.congr {hn : 0 < n} {D : Driver n (K + 1)} {S : Supply K k}
    {P : Controller (n + 1) 1 Y t} {U V : Vector n (K + 1) → Y → ℝ}
    (h : Executes hn K W k D S P o U) (e : U = V) : Executes hn K W k D S P o V := e ▸ h

end Execution

/-!
## Reusing the original factory schedule

The old schedule gives cursor bounds on every branch and the
production certificates for the actual factory draws. The quantum
register evaluation is redone using the live row instruments. The
freshness proof prevents reuse of a private T result along a path.
-/

section Refresh

open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {n K k W t o : ℕ} {Y : Type} [DecidableEq Y]

abbrev Reader (K k : ℕ) := (Fin (8 * k) → Patch (K + 1)) → ℕ → Patch (K + 1)

variable (D : Driver n (K + 1)) (S : Supply K k)

noncomputable def replay (hn : 0 < n) (W : ℕ) (read : Reader K k)
    (P : Controller (n + 1) 1 Y t) (o : ℕ) (ψ : Vector n (K + 1)) (y : Y) :=
  (Draw.all S).expect fun x => D.fixed (read x) (Latency.insert hn W P) o ψ y

theorem replay_exec {hn : 0 < n} {B : Rows (K + 1)} {P : Controller (n + 1) 1 Y t}
    {U : Vector n (K + 1) → Y → ℝ}
    (old : Concurrent.Executes hn K W (steps n W k) B P o U)
    (same : ∀ j : Fin (steps n W k), (B j.val).supply = S (group j)) :
    ∃ V : Vector n (K + 1) → Y → ℝ, Executes hn K W k D S P o V ∧
      ∀ read : Reader K k, Future n W k o read →
        ∀ ψ y, replay D S hn W read P o ψ y = V ψ y := by
  induction old with
  | out z fit =>
    refine ⟨_, Executes.out z fit, ?_⟩
    intro read fresh ψ y
    simp only [replay, Driver.fixed, Latency.insert, Controller.eval, Draw.expect_const]
  | @ordinary d o c a free next U fit tail ih =>
    choose V hv hh using ih
    refine ⟨_, Executes.ordinary c a free fit hv, ?_⟩
    intro read fresh ψ y
    simp only [replay, Driver.short _ _ _ _ _ _ _ free]
    rw [Driver.overlap]
    apply congrArg (fun C => D.wait hn o 0 (width n) C ψ)
    funext φ
    rw [Draw.expect_instrument]
    congr 1
    funext b χ
    exact hh b read (fun x i hi => fresh x i (by omega)) χ y
  | @load d o c i next U fit ready tail ih =>
    let j : Fin (steps n W k) := ⟨o + width n + W * width n, fit⟩
    have pos : o + block n W = j.val + 1 := by unfold block pairs; dsimp [j]; omega
    rw [show (B (o + width n + W * width n)).supply = _ from same j] at ready
    choose V hv hh using ih
    refine ⟨_, Executes.load c i fit ready hv, ?_⟩
    intro read fresh ψ y
    simp only [replay, Driver.extended D _ hn W o c (.read i .t) rfl]
    rw [Driver.overlap]
    apply congrArg (fun C => D.wait hn o 0 (width n) C ψ)
    funext φ
    rw [Draw.refresh S (group j)]
    apply congrArg (Draw.expect (S (group j)))
    funext p
    have here (x : Fin (8 * k) → Patch (K + 1)) :
        read (Function.update x (group j) p) (o + width n + W * width n) = p :=
      (fresh _ j pos.le).trans (Function.update_self _ _ _)
    simp only [here, ← Driver.ticks]
    rw [Driver.overlap]
    apply congrArg (fun C => D.wait hn (o + width n) (width n) (W * width n) C φ)
    funext χ
    rw [Draw.expect_instrument]
    congr 1
    funext b ξ
    exact hh b _ (fresh.after_load p j pos) ξ y

end Refresh

/-!
## The concrete factory and live register driver

Within the reservation, each row acts on the live patches using the
raw syndrome pulses, the Bell terminal and any supplied T state. The
out-of-bounds clause only totalizes the natural-number cursor. The
execution certificate bounds all reached cursors strictly.
-/

section Driver

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

variable [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

noncomputable def driver (ω : Ω) : Driver n (K + 1) where
  act i p a := if hi : i < steps n (Timing.ticks K r) k then
    Bell.actual (row path L ω ⟨i, hi⟩) (ends path L ω ⟨i, hi⟩) p a else a.ideal (K + 1)
  free := by
    intro i p a h
    split
    · cases a with
      | gate | merge => rfl
      | read _ dst =>
        cases dst with
        | t => exact (h rfl).elim
        | _ => rfl
    · rfl

noncomputable def plants (ω : Ω) : Supply K k :=
  fun j => (factory (effective path L) (values path L) j).tree.sample ω

theorem rows_eq (ω : Ω) (R : Roots K k) :
    (fun (i : RowIndex K r n k) (_ : Fin 1) =>
      (driver path L ω).act (0 + i.val)
        (lookup n (Timing.ticks K r) (fill R) (0 + i.val))) = program path L ω R := by
  funext i j
  rw [Nat.zero_add, lookup_at (W := Timing.ticks K r) (fill R) i]
  funext a
  exact dite_eq_left i.isLt

variable {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)

theorem replay_eq (ω : Ω) :
    replay (driver path L ω) (plants path L ω) hn (Timing.ticks K r)
        (lookup n (Timing.ticks K r)) (P.compile selectSite) 0 =
      evaluate path L hn P ω := by
  funext ψ y
  have eq : Syndrome.roots (source path L ω) = reports (effective path L) (values path L) ω :=
    Syndrome.roots_eq (originalPath path) L.original.expand ω
  rw [evaluate, eq]
  unfold replay plants
  rw [← forget (effective path L) (values path L) ω]
  change (reports _ _ ω).expect (fun R => (driver path L ω).fixed
    (lookup n (Timing.ticks K r) (fill R)) (compile hn (Timing.ticks K r) P) 0 ψ y) = _
  apply congrArg (Register.Factory.Draw.expect _)
  funext R
  unfold Driver.fixed
  rw [rows_eq]

end Driver

/-!
## Each elapsed protected tick runs the live data register

The schedule holds on every seed, including multiple rejections and
incorrect data decodes. Grouping mutually exclusive loads only shares
a private random tape between alternatives that cannot both run.
-/

section Schedule

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

variable [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

variable {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)

theorem scheduled (ω : Ω) :
    Executes hn K (Timing.ticks K r) k (driver path L ω) (plants path L ω)
      (P.compile selectSite) 0 (evaluate path L hn P ω) := by
  let W := Timing.ticks K r
  have same (i : RowIndex K r n k) :
      (rows (effective path L) (values path L) ω i.val).supply = plants path L ω (group i) :=
    congrArg Row.supply (rows_at (effective path L) (values path L) ω i)
  obtain ⟨V, cert, run⟩ := replay_exec (driver path L ω) (plants path L ω)
    (Concurrent.scheduled (effective path L) (values path L) hn P ω) same
  have fresh : Future n W k 0 (m := K + 1) (lookup n W) := fun R i _ => lookup_at R i
  refine cert.congr ?_
  rw [← replay_eq]
  exact (funext fun ψ => funext fun y => run _ fresh ψ y).symm

end Schedule

end LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live
