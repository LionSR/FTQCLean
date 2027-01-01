/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cat.Schedule
import FTQCLean.Machine.Transport.Rail.Compiler
import FTQCLean.Machine.Transport.Rail.Program

/-!
# A fully scheduled protected CSS round

One concrete schedule supplies both a checked atom-array execution
and the control sequence required by the coherent memory theorem.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome

namespace AtomArray.Transport.Rail

noncomputable section

open Cat (GateLayer Source)
open Cat.Contacts (Register Tips Closed)
open Cat.Cells (gates)
open Cat.Perturbations (Raw)

variable {J K Q V : Type} {s nx nz u : ℕ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)}
  {τ : Perm (Fin s)} {cx : Ports D.Aᵀ (Fin nx)} {cz : Ports D.Bᵀ (Fin nz)}
  {params : Params} {F : ℕ → ℕ} {Z : Finset Point}

set_option synthInstance.maxSize 2048

/-- A choice of secondary atoms and of all the banks addressing them.
The reuse class determines which partner can be used at any stage. -/
structure Scheme (Q U : Type) (s : ℕ) [Fintype Q] [Fintype U]
    [DecidableEq Q] [DecidableEq U] where
  stock : Supply Q U s
  Field : Type
  shield : Fin (s + 3) → Shield (Q ⊕ Cat.W U s) stock.Atom Field
  word : ∀ t, (shield t).word = stock.fresh
  owner : ∀ t, ∀ a ∈ (shield t).tracks, ∀ i, stock.key (a i) = allocate t i
  m : ℕ
  width : ∀ t, (shield t).tracks.length = m

abbrev Scheme.dual (Q U : Type) (s : ℕ) [Fintype Q] [Fintype U]
    [DecidableEq Q] [DecidableEq U] : Scheme Q U s where
  stock := Supply.dual _ _ _
  Field := Rail.Field (Q ⊕ Cat.W U s) (Stock Q U s)
  shield t := Field.shield (allocate t)
  word _ := rfl
  owner t a ha i := by
    obtain rfl : a = allocate t := List.mem_singleton.mp ha
    rfl
  m := 1
  width _ := rfl

variable (H : Scheme Q (Tips J K V) s)

local notation "U" => Tips J K V
local notation "A" => Register J K Q V s
local notation "B" => H.stock.Atom
local notation "R" => (Register J K Q V s ⊕ H.stock.Atom)
local notation "tLast" => Fin.last (s + 2)

/-- One compiler per stage and a final readout visit.
All routes use the same home positions and the same physical array. -/
structure Compiled (D : Quantum.Design C J K V (s + 1)) (τ : Perm (Fin s))
    (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))
    (params : Params) (u : ℕ) (F : ℕ → ℕ) (Z : Finset Point)
    (r : R → R → Prop) (p : R → Point) where
  staggered : ∀ i, τ i ≠ i
  build : ∀ t : Fin (s + 3), Compiler params u F Z r p (H.shield t)
  readout : Excursion params u F Z r p
    (readoutLayer ((auxiliary Q (Cat.W U s)).map (Sum.inl : A → R)))

namespace Compiled

variable {H} {r : Register J K Q V s ⊕ H.stock.Atom → Register J K Q V s ⊕ H.stock.Atom → Prop}
  {p : Register J K Q V s ⊕ H.stock.Atom → Point} (L : Compiled H D τ cx cz params u F Z r p)

def source := Source.phase D τ cx cz L.staggered

def body (t : Fin (s + 3)) := (L.build t).controls (L.source t)

/-- Separate slots for detector faults before and after projection. -/
def out : Code A B :=
  Code.outbound (H.shield tLast) (L.build tLast).aligned L.readout.long (L.readout.short + 1)

def back : Code A B :=
  Code.inbound (H.shield tLast) (L.build tLast).aligned L.readout.long (L.readout.short + 1)

/-- The leading slot is available for state preparation or other
boundary errors on every active and dormant atom. -/
def stage (t : Fin (s + 3)) : Code A B := Code.wait 1 ++ L.body t ++ ending s L.out t

theorem valid (t : Fin (s + 3)) : (L.stage t).Valid := by
  refine Code.Valid.append (Code.Valid.append ?_ ((L.build t).valid _)) ?_
  · simp [Code.Valid, Code.wait]
  · cases t using Fin.lastCases with
    | last => rw [ending, Fin.snoc_last]; exact Code.valid_outbound _ _ _ _
    | cast => simp [ending, Code.Valid]

theorem stable (t : Fin (s + 3)) {S : Finset A} {Y : Finset B}
    (hc : Closed S (gates D τ cx cz t))
    (he : ∀ i b, H.stock.key b = allocate t i → (b ∈ Y ↔ i ∈ S)) :
    Code.Stable (S.disjSum Y) (L.stage t) := by
  rw [← Source.phase_gates D τ cx cz L.staggered] at hc
  refine Code.Stable.append (Code.Stable.append ?_ ((L.build t).stable _ hc
      (fun a ha i => he i _ (H.owner t a ha i)))) ?_
  · simp [Code.Stable, Code.wait]
  · cases t using Fin.lastCases with
    | last =>
      rw [ending, Fin.snoc_last]
      exact Code.stable_outbound _ _ _ _ (fun a ha i => he i _ (H.owner _ a ha i))
    | cast => simp [ending, Code.Stable]

theorem carries_body (t : Fin (s + 3)) (f : ℕ → H.Field) :
    Carries (zeroOp (gates D τ cx cz t))
      (Code.run (H.shield t) f (Code.wait 1 ++ L.body t)) H.stock.fresh := by
  rw [← H.word t]
  rw [Carries, Code.run_append, total_append, Code.total_wait, Matrix.mul_one,
    ← Source.phase_gates D τ cx cz L.staggered]
  exact (L.build t).carries (L.source t) _

theorem carries (t : Fin (s + 3)) (f g : ℕ → H.Field) :
    Carries (zeroOp (gates D τ cx cz t))
      (Code.run (H.shield t) f (L.stage t) ++ ending s (Code.run (H.shield tLast) g L.back) t)
      H.stock.fresh := by
  cases t using Fin.lastCases with
  | cast t =>
    rw [stage, ending, ending, Fin.snoc_castSucc, Fin.snoc_castSucc, List.append_nil,
      List.append_nil]
    exact L.carries_body _ _
  | last =>
    rw [stage, ending, ending, Fin.snoc_last, Fin.snoc_last, Code.run_append, List.append_assoc]
    rw [← Matrix.one_mul (zeroOp _)]
    refine (L.carries_body _ _).append ?_
    rw [← H.word tLast]
    exact Code.carries_detector _ _ _ _ _ _

def program (f : Fin (s + 3) → ℕ → H.Field) (g : ℕ → H.Field) :
    Program D τ cx cz H.stock where
  stage t := Code.run (H.shield t) (f t) (L.stage t)
  back := Code.run (H.shield tLast) g L.back
  unitary t := Code.clean _ _ (L.valid t)
  returned := Code.clean _ _ (Code.valid_inbound _ _ _ _)
  ideal t := L.carries t _ _
  stable t _ _ hc he := Code.preserves _ _
    (L.stable t hc he)
  localBack _ _ he := Code.preserves _ _
    (Code.stable_inbound _ _ _ _ (fun a ha i => he i _ (H.owner _ a ha i)))
  commutes := Code.commutes_detector _ _ _ _ _

def piece (t : Fin (s + 3)) := (L.build t).execute (L.source t)

def ops : List (Op R) :=
  (List.ofFn fun t => (L.piece t).ops).flatten ++ (L.build tLast).pair.ops ++
    L.readout.implement.ops ++ (L.build tLast).pair.ops

def time :=
  (∑ t, (L.piece t).trace.totalDur) + 2 * (L.build tLast).pair.trace.totalDur + L.readout.time

def emits : FlatCircuit R :=
  Cat.layers (fun t => (L.stage t).emits) ++
    readoutLayer ((auxiliary Q (Cat.W U s)).map (Sum.inl : A → R)) ++ L.back.emits

theorem stage_emits :
    Cat.layers (fun t => (L.stage t).emits) =
      Cat.layers (fun t => (L.body t).emits) ++
        (Code.bank (H.shield tLast).tracks (L.build tLast).aligned).emits := by
  rw [Cat.layers, Cat.layers, List.ofFn_succ', List.ofFn_succ' (fun t => (L.body t).emits)]
  simp only [List.concat_eq_append, List.flatten_append, List.flatten_singleton, stage,
    Code.emits_append, Code.emits_wait, List.nil_append, ending, Fin.snoc_castSucc, Fin.snoc_last,
    out, Code.emits_outbound, List.append_assoc]
  simp only [Code.emits, List.flatMap_nil, List.append_nil]

theorem steps :
    L.ops.length = (∑ t, (L.piece t).ops.length) +
      2 * (L.build tLast).pair.ops.length + L.readout.steps := by
  simp only [ops, List.length_append, Cat.Schedule.count_steps, Excursion.length]
  omega

/-- The machine accepts the schedule with these exact operations
and elapsed time, including the post-measurement motion. -/
theorem checked :
    ∃ x : Implementation params u F Z p p L.emits, x.ops = L.ops ∧ x.trace.totalDur = L.time := by
  have hp := (L.build tLast).pair.start
  obtain ⟨x,hx,ht⟩ := Cat.Schedule.concatenate hp (fun t => (L.body t).emits) L.piece
  rw [emits, stage_emits, back, Code.emits_inbound]
  refine ⟨(((x.append (L.build tLast).pair).append L.readout.implement).append
    (L.build tLast).pair),?_,?_⟩
  · simp only [Implementation.append, hx, ops]
  · simp only [Implementation.append, ht, time, Excursion.duration]
    omega

theorem implements : Implements params u F Z p p L.emits L.ops.length L.time := by
  obtain ⟨x,hx,ht⟩ := L.checked
  exact x.implements (congrArg List.length hx).le ht.le

variable {clock : ℕ → ℕ} {t d : ℕ}

structure SizedFor (clock : ℕ → ℕ) (t d : ℕ) : Prop where
  layers : ∀ i, Sized (L.build i) clock t d
  steps : L.readout.steps = 3
  time : L.readout.time = 2 * clock (t + 1) + params.tMeasure
  localTicks : L.readout.short = 0

end Compiled

theorem compile {clock : ℕ → ℕ} {t d : ℕ}
    (D : Quantum.Design C J K V (s + 1)) (τ : Perm (Fin s))
    (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))
    (hτ : ∀ i, τ i ≠ i) (h : ArraySpec params t u F clock)
    (P : Rows A B t d) (hd : d ≤ t + 1)
    (hs : ∀ i, ∀ a ∈ (H.shield i).tracks, ∀ j, P.house (a j) = j) :
    ∃ L : Compiled H D τ cx cz params u F (footprint t) P.bundle.peers (centre P.layout),
      L.SizedFor clock t d := by
  choose c hc using fun i => P.compiler (H.shield i) (hs i) h.toGridSpec
    (square_subset_footprint t) hd
  obtain ⟨v,hv,ht,ha⟩ := h.translate_readout P.layout P.bundle.peers
    ((auxiliary_nodup (Q := Q) («B» := Cat.W U s)).map Sum.inl_injective)
  exact ⟨⟨hτ,c,v⟩,hc,hv,ht,ha⟩

end

end AtomArray.Transport.Rail
