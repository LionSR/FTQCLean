/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachine

/-!
# Synthesis on an arbitrary target architecture

Instructions of a target register, timed words, work registers, and replacement of a source gate by
a fixed number of target ticks.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {I J O X Y Z : Type}

open PolynomialDensity

namespace Target

/-!
## The target hardware of Section 9

The only unitary operations are letters of the given set and a paid
one-site wait. Preparing a blank and discarding a site are separate
locations, as required on page 1273.
-/

structure SetUp (Q : Ports) where
  blank : Q
  arity : Ports
  letters : Set (Matrix.unitaryGroup (Wire arity Q) ℂ)

structure SetUp.Valid (T : SetUp Q) : Prop where
  alphabet_size : Nontrivial Q
  fan_in : Nontrivial T.arity
  universal : Universal T.letters

inductive Instruction (T : SetUp Q)
  | apply (u : T.letters)
  | wait
  | fresh
  | discard

namespace Instruction

variable {T : SetUp Q}

def input : Instruction T → Ports
  | .apply _ => T.arity
  | .wait => one
  | .fresh => start
  | .discard => one

def output : Instruction T → Ports
  | .apply _ => T.arity
  | .wait => one
  | .fresh => one
  | .discard => start

def operation : (g : Instruction T) → Device Q g.input g.output
  | .apply u => KrausFamily.single u.val.val
  | .wait => KrausFamily.single (1 : Act Q one one)
  | .fresh => KrausFamily.single (loadWord (A := one) (Q := Q) (fun _ => T.blank))
  | .discard => traceWord Q one

theorem tp : ∀ g : Instruction T, g.operation.IsTP
  | .apply u => by
    change (KrausFamily.single u.val.val).IsTP
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    exact ClosedSubgroupTangent.conjTranspose_mul_self' u.val.property
  | .wait => by
    change (KrausFamily.single (1 : Act Q one one)).IsTP
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    simp
  | .fresh => loadWord_tp (A := one) (Q := Q) (fun _ => T.blank)
  | .discard => traceWord_tp Q one

end Instruction

def alphabet (T : SetUp Q) : Alphabet Q :=
  ⟨Instruction T, Instruction.input, Instruction.output, Instruction.operation, Instruction.tp⟩

section

variable (T : SetUp Q)

local notation "T₁" => alphabet T
local notation "Cell" => Layout.atom Q
local notation "Vacuum" => Layout.nil Q
local notation "Active" => Script.bus Q T.arity

/-!
## Actual instructions on the target architecture
-/

def unitary (u : T.letters) : Program T₁ Active Active :=
  Program.vertex (G := T₁) (Instruction.apply u) (Equiv.refl _) (Equiv.refl _)

def waiting : Program T₁ Cell Cell :=
  Program.vertex (G := T₁) Instruction.wait (Layout.atom Q).unpack (Layout.atom Q).unpack

def blank : Program T₁ Vacuum Cell :=
  Program.vertex (G := T₁) Instruction.fresh (Layout.nil Q).unpack (Layout.atom Q).unpack

def drop : Program T₁ Cell Vacuum :=
  Program.vertex (G := T₁) Instruction.discard (Layout.atom Q).unpack (Layout.nil Q).unpack

theorem unitary_matrix (u : T.letters) : (unitary T u).Exact u.val.val :=
  Program.vertex_exact (G := T₁) (Instruction.apply u) _ _ _ rfl

theorem idle_matrix : (waiting T).Exact 1 := by
  intro M h
  rw [Program.vertex_exact (G := T₁) Instruction.wait
    (Layout.atom Q).unpack (Layout.atom Q).unpack (1 : Act Q one one) rfl M h]
  exact Matrix.submatrix_one_equiv _

theorem blank_matrix :
    (blank T).Exact (Matrix.of fun (i : Q) (_ : Unit) => if i = T.blank then 1 else 0) := by
  intro M h
  have he := Program.vertex_exact (G := T₁) Instruction.fresh
    (Layout.nil Q).unpack (Layout.atom Q).unpack
    (loadWord (A := one) (Q := Q) (fun _ => T.blank)) rfl
  rw [he _ h]
  ext x y
  change (if (fun _ : Unit => x) = (fun _ => T.blank) then (1 : ℂ) else 0) = _
  simp [funext_iff]

theorem drop_matrix {M : Matrix Unit Q ℂ} (h : (drop T).act 0 M) :
    ∃ y, M = Matrix.of (fun _ j => if y = j then 1 else 0) := by
  obtain ⟨i, rfl⟩ := Program.vertex_act (G := T₁) Instruction.discard
    (Layout.atom Q).unpack (Layout.nil Q).unpack h
  let y : Unit → Q := i
  refine ⟨y (), ?_⟩
  ext x j
  change (if y = (fun _ => j) then (1 : ℂ) else 0) = _
  have he : y = (fun _ => j) ↔ y () = j :=
    ⟨fun hv => congrFun hv (), fun hv => funext fun _ => hv⟩
  simp only [he, Matrix.of_apply]

/-!
## One physical tick on every wire of the target bus
-/

section

def flatten (L : Layout Q X) : Wiring L ((Layout.atom Q).many L.ports) where
  ports := ⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩
  basis := L.unpack.symm
  law _ _ := rfl

def nilView (Q : Ports) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring (Layout.nil Q) ((Layout.nil Q).many I) := Wiring.noWires _ _

def origin (L : Layout Q X) : X := L.unpack fun _ => T.blank

variable (L : Layout Q X) [Nonempty L.ports]

def broadcast {M : Layout Q Y} {N : Layout Q Z} (u : Program T₁ M N) :
    Program.Batch (fun _ : L.ports => u) u.time :=
  Program.Batch.assemble _ (fun _ => rfl)

def hold : Program T₁ L L :=
  (broadcast T L (waiting T)).program.route (flatten L) (flatten L)

def load : Program T₁ Vacuum L :=
  (broadcast T L (blank T)).program.route (nilView Q L.ports) (flatten L)

def unload : Program T₁ L Vacuum :=
  (broadcast T L (drop T)).program.route (flatten L) (nilView Q L.ports)

theorem hold_time : (hold T L).time = 1 := (broadcast T L (waiting T)).time

theorem load_time : (load T L).time = 1 := (broadcast T L (blank T)).time

theorem unload_time : (unload T L).time = 1 := (broadcast T L (drop T)).time

theorem hold_exact [DecidableEq X] : (hold T L).Exact 1 := by
  intro M h
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  rw [(broadcast T L (waiting T)).exact_all (fun _ => idle_matrix T) _ ha,
    Matrix.piKron_one, Matrix.submatrix_one_equiv]

end

/-!
## Compiling an extended letter to a real target tick

The letter acts on its selected ports. Every unused wire receives
one wait. The bound is independent of the letter and placement.
-/

section

variable (L : Layout Q X) (C : Ports) [Nonempty C]

local instance bus_live : Nonempty (Script.bus Q C).ports.Carrier :=
  inferInstanceAs (Nonempty C)

def dispatch (e : L.ports ≃ T.arity ⊕ C) :
    Wiring L ((Script.bus Q T.arity).pair (Script.bus Q C)) where
  ports := e.symm
  basis := L.unpack.symm.trans (cut Q e)
  law _ j := by cases j <;> rfl

def send (e : L.ports ≃ T.arity ⊕ C) (u : T.letters) : Program T₁ L L :=
  ((unitary T u).par (hold T (Script.bus Q C))
    (hold_time T (Script.bus Q C)).symm).route (dispatch T L C e) (dispatch T L C e)

def bill : ℕ :=
  let P := hold T (Script.bus Q C)
  let a := Fintype.card T.arity
  (max a a + P.space) + max 1 P.time + (1 + P.size)

theorem send_charge (e : L.ports ≃ T.arity ⊕ C) (u : T.letters) :
    (send T L C e u).charge = bill T C := by
  have hh : (send T L C e u).size = 1 + (hold T (Script.bus Q C)).size := by
    change ([()] ++ (hold T (Script.bus Q C)).net.events).length = 1 + _
    rw [List.length_append]
    rfl
  rw [Program.charge, hh]
  rfl

variable [Fintype X] [DecidableEq X]

def letters (T : SetUp Q) (L : Layout Q X) (C : Ports) :
    Set (Matrix.unitaryGroup X ℂ) :=
  relabel L.unpack.symm '' placements L.ports C T.letters

theorem send_matrix (e : L.ports ≃ T.arity ⊕ C) (u : T.letters) :
    (send T L C e u).Exact (relabel L.unpack.symm (located (cut Q e) u.val)).val := by
  rw [relabel_apply]
  exact ((unitary_matrix T u).par (hold_exact T (Script.bus Q C))
    (hold_time T (Script.bus Q C)).symm).route (dispatch T L C e) (dispatch T L C e)

omit [Nonempty C] in
theorem letters_universal (h : T.Valid) (e : L.ports ≃ T.arity ⊕ C) :
    Universal (letters T L C) := by
  let := h.fan_in
  exact (h.universal.extension e).relabeling _

end

/-!
## A clock bound for every word, including infinite target alphabets

Each letter occupies one layer regardless of which element of the
universal set was requested. The initial identity layer is also paid.
-/

section

variable (L : Layout Q X) (C : Ports) [Nonempty C] [Nonempty L.ports]
    [Fintype X] [DecidableEq X]

local notation "UX" => Matrix.unitaryGroup X ℂ

def layerCost : ℕ := (hold T L).charge + bill T C + 1

omit [Fintype X] [DecidableEq X] in
theorem layerCost_pos : 0 < layerCost T L C := Nat.succ_pos _

theorem letter (g : UX) (hg : g ∈ letters T L C) :
    ∃ P : Program T₁ L L, P.Line g.val ∧ P.time = 1 ∧
      P.Within (layerCost T L C) (layerCost T L C) := by
  obtain ⟨_, ⟨e, v, hv, rfl⟩, rfl⟩ := hg
  let u : T.letters := ⟨v, hv⟩
  let P := send T L C e u
  have hc : P.charge ≤ layerCost T L C := by
    rw [show P = send T L C e u from rfl, send_charge, layerCost]
    omega
  have ht : P.time = 1 := by
    let : Nonempty (Script.bus Q C).ports.Carrier := inferInstanceAs (Nonempty C)
    exact Program.par_time (unitary T u) (hold T (Script.bus Q C)) (hold_time T _).symm
  exact ⟨P, (send_matrix T L C e u).line, ht, P.own_charge.mono hc hc⟩

theorem word (l : List UX) (h : ∀ u ∈ l, u ∈ letters T L C) :
    ∃ P : Program T₁ L L, P.Line l.prod.val ∧ P.time = l.length + 1 ∧
      P.Within (layerCost T L C) (layerCost T L C * (l.length + 1)) := by
  induction l with
  | nil =>
    have hc : (hold T L).charge ≤ layerCost T L C := by unfold layerCost; omega
    rw [List.prod_nil, List.length_nil, zero_add, mul_one]
    exact ⟨hold T L, (hold_exact T L).line, hold_time T L, (hold T L).own_charge.mono hc hc⟩
  | cons g l ih =>
    obtain ⟨P, hp, ht, hb⟩ := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    obtain ⟨R, hr, hs, hc⟩ := letter T L C g (h _ List.mem_cons_self)
    rw [List.prod_cons, Submonoid.coe_mul, List.length_cons, Nat.mul_succ]
    exact ⟨P.seq R, hp.seq hr, by rw [Program.seq_time, ht, hs], hb.seq hc⟩

end

/-!
## Physical initialization and tracing on the target register
-/

section

open PolynomialMachine (freshState report delta_product)

variable (L : Layout Q X) [Nonempty L.ports] [DecidableEq X]

theorem load_exact : (load T L).Exact (freshState (origin T L)) := by
  intro M h
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  rw [(broadcast T L (blank T)).exact_all (fun _ => blank_matrix T) _ ha]
  ext x y
  change (∏ i, if (flatten L).basis x i = T.blank then (1 : ℂ) else 0) = _
  have he : (flatten L).basis x = (fun _ => T.blank) ↔ x = origin T L :=
    L.unpack.symm_apply_eq
  rw [delta_product ((flatten L).basis x) (fun _ => T.blank)]
  simp only [he, freshState, Matrix.of_apply]

theorem unload_row {M : Matrix Unit X ℂ} (h : (unload T L).act 0 M) :
    ∃ x, M = report x := by
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  obtain ⟨B, hb, rfl⟩ := (broadcast T L (drop T)).quiet ha
  choose y hy using fun i => drop_matrix T (hb i)
  refine ⟨L.unpack y, ?_⟩
  ext x j
  rw [Matrix.submatrix_apply, Matrix.piKron_apply]
  simp only [hy, Matrix.of_apply, delta_product, report]
  change (if y = (flatten L).basis j then (1 : ℂ) else 0) =
    if L.unpack y = j then 1 else 0
  have he : y = (flatten L).basis j ↔ L.unpack y = j := L.unpack.eq_symm_apply
  simp only [he]

end

section

open PolynomialMachine (freshState report columnsOf selectRow)

variable (L : Layout Q X) (M : Layout Q Y) [Nonempty M.ports]

/-!
## Paid workspace operations before and after synthesis
-/

section

variable [Nonempty L.ports]

def allocate : Program T₁ L (L.pair M) :=
  ((hold T L).par (load T M) ((hold_time T L).trans (load_time T M).symm)).route
    (Wiring.addRight L) (Wiring.refl _)

def release : Program T₁ (L.pair M) L :=
  ((hold T L).par (unload T M) ((hold_time T L).trans (unload_time T M).symm)).route
    (Wiring.refl _) (Wiring.addRight L)

variable [DecidableEq X] [DecidableEq Y]

theorem allocate_matrix :
    (allocate T L M).Exact (columnsOf fun x => (x, origin T M)) := by
  intro W ht
  obtain ⟨A, ha, rfl⟩ := Program.route_act ht
  rw [(hold_exact T L).par (load_exact T M) _ _ ha]
  ext z x
  change ((1 : Matrix X X ℂ) z.1 x) * freshState (origin T M) z.2 () = _
  simp [Matrix.one_apply, freshState, columnsOf, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

theorem release_matrix {W : Matrix X (X × Y) ℂ} (h : (release T L M).act 0 W) :
    ∃ y, W = selectRow X y := by
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  obtain ⟨B, C, hb, hc, rfl⟩ := Program.par_clean ha
  obtain ⟨y, rfl⟩ := unload_row T M hc
  rw [hold_exact _ _ _ hb]
  refine ⟨y, ?_⟩
  ext x z
  change ((1 : Matrix X X ℂ) x z.1) * report y () z.2 = _
  simp [Matrix.one_apply, report, selectRow, ite_and]
  split_ifs <;> rfl

end

/-!
## Allocating and discarding on an empty or populated data bus
-/

section

theorem unique_empty [IsEmpty L.ports] (x : X) : origin T L = x := by
  apply L.unpack.symm.injective
  exact funext fun i => isEmptyElim i

def vacant [IsEmpty L.ports] : Wiring L Vacuum where
  ports := ⟨fun x => Empty.elim x, fun i => isEmptyElim i, fun x => Empty.elim x,
    fun i => isEmptyElim i⟩
  basis := ⟨fun _ => (), fun _ => origin T L, unique_empty T L, fun _ => rfl⟩
  law _ i := Empty.elim i

def skipVacant [IsEmpty L.ports] : Wiring (L.pair M) M :=
  ((vacant T L).pair (Wiring.refl M)).trans (Wiring.addLeft M).symm

def reserve : Program T₁ L (L.pair M) := by
  classical
  exact if h : Nonempty L.ports then
    letI : Nonempty L.ports := h
    allocate T L M
  else
    letI : IsEmpty L.ports := not_nonempty_iff.mp h
    (load T M).route (vacant T L) (skipVacant T L M)

def returnWork : Program T₁ (L.pair M) L := by
  classical
  exact if h : Nonempty L.ports then
    letI : Nonempty L.ports := h
    release T L M
  else
    letI : IsEmpty L.ports := not_nonempty_iff.mp h
    (unload T M).route (skipVacant T L M) (vacant T L)

variable [DecidableEq X] [DecidableEq Y]

theorem reserve_exact :
    (reserve T L M).Exact (columnsOf fun x => (x, origin T M)) := by
  rw [reserve]
  split
  · rename_i h
    let : Nonempty L.ports := h
    exact allocate_matrix T L M
  rename_i h
  let : IsEmpty L.ports := not_nonempty_iff.mp h
  intro A ha
  rw [(load_exact T M).route _ _ _ ha]
  ext ⟨x, y⟩ z
  change (if y = origin T M then (1 : ℂ) else 0) = _
  have hx := (unique_empty T L x).symm.trans (unique_empty T L z)
  simp [columnsOf, hx]

theorem return_row {A : Matrix X (X × Y) ℂ} (ha : (returnWork T L M).act 0 A) :
    ∃ y, A = selectRow X y := by
  rw [returnWork] at ha
  split at ha
  · rename_i h
    let : Nonempty L.ports := h
    exact release_matrix T L M ha
  rename_i h
  let : IsEmpty L.ports := not_nonempty_iff.mp h
  obtain ⟨U, ht, rfl⟩ := Program.route_act ha
  obtain ⟨y, rfl⟩ := unload_row T M ht
  refine ⟨y, ?_⟩
  ext x ⟨z, u⟩
  change (if y = u then (1 : ℂ) else 0) = _
  have hx := (unique_empty T L x).symm.trans (unique_empty T L z)
  simp [selectRow, hx]

theorem return_channel [Fintype X] [Fintype Y] :
    (returnWork T L M).channel.map = (KrausFamily.traceRight X Y).map :=
  PolynomialMachine.trace_family (origin T L) _ (returnWork T L M).channel_tp fun i =>
    return_row T L M ((returnWork T L M).channel_act i)

end

end

end

end Target

end

section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

section

variable {T X Y Z : Ports}

namespace Alphabet

/-!
## A universal subalphabet inside a larger gate family

The membership witness gives one actual gate with the same channel
up to a port numbering. This also handles physical global phases.
No approximation procedure is assumed for the larger family.
-/

def Has (H : Alphabet Q) (M : Device Q A B) :=
  ∃ g : H.Symbol, ∃ (i : A ≃ H.input g) (o : B ≃ H.output g),
    ((H.gate g).reindex (move Q i) (move Q o)).map = M.map

def Contains (H G : Alphabet Q) := ∀ g : G.Symbol, H.Has (G.gate g)

theorem contains_self (G : Alphabet Q) : G.Contains G := by
  intro g
  refine ⟨g, Equiv.refl _, Equiv.refl _, ?_⟩
  rw [← forward_route]
  rfl

theorem Contains.script (h : H.Contains G) (u : Script G A B) (ht : u.Timed) :
    ∃ v : Script H A B, v.Timed ∧ v.events = u.events ∧ v.ticks = u.ticks ∧
      v.space = u.space ∧ v.ideal.map = u.ideal.map := by
  induction u with
  | gate j g =>
    obtain ⟨a, i, o, he⟩ := h g
    refine ⟨(Net.gate (G := H) j a).wires i o, True.intro, rfl, rfl, ?_, he⟩
    rw [Net.space, Net.space, Net.space, Fintype.card_congr i, Fintype.card_congr o]
  | thenDo u v hu hv =>
    obtain ⟨a, ha, ea, ta, sa, ma⟩ := hu ht.1
    obtain ⟨b, hb, eb, tb, sb, mb⟩ := hv ht.2
    refine ⟨a.thenDo b, ⟨ha, hb⟩, ?_, ?_, ?_, ?_⟩
    · rw [Net.events, Net.events, ea, eb]
    · rw [Net.ticks, Net.ticks, ta, tb]
    · rw [Net.space, Net.space, sa, sb]
    rw [Script.ideal_then, Script.ideal_then, ma, mb]
  | both u v hu hv =>
    obtain ⟨a, ha, ea, ta, sa, ma⟩ := hu ht.1
    obtain ⟨b, hb, eb, tb, sb, mb⟩ := hv ht.2.1
    refine ⟨a.both b, ⟨ha, hb, ta.trans (ht.2.2.trans tb.symm)⟩, ?_, ?_, ?_, ?_⟩
    · rw [Net.events, Net.events, ea, eb]
    · rw [Net.ticks, Net.ticks, ta, tb]
    · rw [Net.space, Net.space, sa, sb]
    change (tensorDevice a.ideal b.ideal).map = (tensorDevice u.ideal v.ideal).map
    rw [← forward_product, ← forward_product, ma, mb]
  | wires u i o hu =>
    obtain ⟨a, ha, ea, ta, sa, ma⟩ := hu ht
    refine ⟨a.wires i o, ha, ea, ta, sa, ?_⟩
    change (a.ideal.reindex (move Q i) (move Q o)).map =
      (u.ideal.reindex (move Q i) (move Q o)).map
    rw [← forward_route, ← forward_route, ma]

theorem Contains.charge (h : H.Contains G) {u : Script G A B} (hu : u.Charge w t) :
    ∃ v : Script H A B, v.Charge w t ∧ v.ticks = u.ticks ∧ v.ideal.map = u.ideal.map := by
  obtain ⟨v, hv, he, ht, hs, hm⟩ := h.script u hu.timed
  exact ⟨v, ⟨hv, hs.trans_le hu.space, ht.trans_le hu.time, he ▸ hu.size⟩, ht, hm⟩

theorem Contains.pulse (h : H.Contains G) (hp : Script.Pulse G A w) : Script.Pulse H A w := by
  obtain ⟨u, hu, ht, he⟩ := hp
  obtain ⟨v, hv, h1, h2⟩ := h.charge hu
  exact ⟨v, hv, h1.trans ht, h2.trans he⟩

theorem Contains.complete (h : H.Contains G) (hg : Script.Complete G) : Script.Complete H := by
  intro A B
  obtain ⟨w, d, hG⟩ := hg A B
  refine ⟨w, d, hG.work, ?_, fun hp => (hG.rest hp).imp h.pulse h.pulse⟩
  intro M hm ε he hl
  obtain ⟨u, hu, ht⟩ := hG.gates M hm ε he hl
  obtain ⟨v, hv, _, eq⟩ := h.charge hu
  exact ⟨v, hv, by rw [eq]; exact ht⟩

/-!
## Replacing an instruction by a fixed number of clock ticks

Every replacement has the same width as the instruction, including
when a wire is created or dropped. At a parallel node the equality
of durations is preserved by a common time multiplier.
-/

def Realizes (H : Alphabet Q) (M : Device Q A B) (m k : ℕ) :=
  ∃ v : Script H A B, v.Timed ∧ v.ticks = m ∧ v.events.length ≤ k ∧
    v.space = arity A B ∧ v.ideal.map = M.map

def Replaces (H G : Alphabet Q) (m k : ℕ) :=
  ∀ g : G.Symbol, H.Realizes (G.gate g) m k

theorem Replaces.script (h : H.Replaces G m k) (u : Script G A B) (ht : u.Timed) :
    ∃ v : Script H A B, v.Timed ∧ v.ticks = m * u.ticks ∧
      v.events.length ≤ k * u.events.length ∧ v.space = u.space ∧
      v.ideal.map = u.ideal.map := by
  induction u with
  | gate j g =>
    obtain ⟨v, hv, hit, he, hs, ha⟩ := h g
    refine ⟨v, hv, ?_, ?_, hs, ha⟩
    · rw [Net.ticks, mul_one, hit]
    simpa only [Net.events, List.length_singleton, mul_one] using he
  | thenDo u v hu hv =>
    obtain ⟨a, ha, ta, ea, sa, ma⟩ := hu ht.1
    obtain ⟨b, hb, tb, eb, sb, mb⟩ := hv ht.2
    refine ⟨a.thenDo b, ⟨ha, hb⟩, ?_, ?_, ?_, ?_⟩
    · rw [Net.ticks, Net.ticks, ta, tb, Nat.mul_add]
    · rw [Net.events, Net.events, List.length_append, List.length_append, Nat.mul_add]
      exact Nat.add_le_add ea eb
    · rw [Net.space, Net.space, sa, sb]
    rw [Script.ideal_then, Script.ideal_then, ma, mb]
  | both u v hu hv =>
    obtain ⟨a, ha, ta, ea, sa, ma⟩ := hu ht.1
    obtain ⟨b, hb, tb, eb, sb, mb⟩ := hv ht.2.1
    have ht' : a.ticks = b.ticks := by rw [ta, tb, ht.2.2]
    refine ⟨a.both b, ⟨ha, hb, ht'⟩, ?_, ?_, ?_, ?_⟩
    · rw [Net.ticks, Net.ticks, ht', ht.2.2, max_self, max_self, tb]
    · rw [Net.events, Net.events, List.length_append, List.length_append, Nat.mul_add]
      exact Nat.add_le_add ea eb
    · rw [Net.space, Net.space, sa, sb]
    change (tensorDevice a.ideal b.ideal).map = (tensorDevice u.ideal v.ideal).map
    rw [← forward_product, ← forward_product, ma, mb]
  | wires u i o hu =>
    obtain ⟨a, ha, ta, ea, sa, ma⟩ := hu ht
    refine ⟨a.wires i o, ha, ta, ea, sa, ?_⟩
    change (a.ideal.reindex (move Q i) (move Q o)).map =
      (u.ideal.reindex (move Q i) (move Q o)).map
    rw [← forward_route, ← forward_route, ma]

/-!
## Transferring the physical synthesis bound

The size and duration multipliers enter the polynomial coefficient
once. Replacement precedes calibration and the choice of the
error threshold.
-/

section

open Program Script

theorem Replaces.offers (h : H.Replaces G m k) (ht : m ≤ k) (hk : 0 < k)
    {T : Device Q A B} (ho : Offers G T w d) : Offers H T (k * w) d := by
  intro ε hp hb
  obtain ⟨u, hu, hh⟩ := ho ε hp hb
  obtain ⟨v, hv, tv, ev, sv, mv⟩ := h.script u hu.timed
  refine ⟨v, ⟨hv, sv.trans_le (hu.space.trans (Nat.le_mul_of_pos_left _ hk)), ?_, ?_⟩, ?_⟩
  · rw [budget, Nat.mul_assoc, tv]
    exact Nat.mul_le_mul ht hu.time
  · rw [budget, Nat.mul_assoc]
    exact ev.trans (Nat.mul_le_mul_left _ hu.size)
  rw [mv]
  exact hh

def Pulses (H : Alphabet Q) := ∀ A : Ports, Nonempty A → ∃ w, Pulse H A w

theorem Pulses.at_one (hp : H.Pulses) (A B : Ports) :
    ∃ w, 0 < arity A B → Pulse H A w ∨ Pulse H B w := by
  by_cases ha : 0 < arity A B
  · rcases lt_max_iff.mp ha with h | h
    · obtain ⟨z, hz⟩ := hp A (Fintype.card_pos_iff.mp h)
      exact ⟨z, fun _ => .inl hz⟩
    obtain ⟨z, hz⟩ := hp B (Fintype.card_pos_iff.mp h)
    exact ⟨z, fun _ => .inr hz⟩
  exact ⟨0, fun he => (ha he).elim⟩

theorem Replaces.complete (h : H.Replaces G m k) (ht : m ≤ k) (hk : 0 < k) (hp : H.Pulses)
    (hg : Complete G) : Complete H := by
  intro A B
  obtain ⟨w, d, hG⟩ := hg A B
  obtain ⟨z, hz⟩ := hp.at_one A B
  refine ⟨k * w + z + 1, d, by omega, ?_, fun ha =>
    (hz ha).imp (fun u => u.mono (by omega)) (fun u => u.mono (by omega))⟩
  intro T hT
  exact (h.offers ht hk (hG.gates T hT)).mono (by omega) le_rfl

end

end Alphabet

end

/-!
## Counting input width for a circuit over a unitary alphabet

A location in the source holds either a letter of the given set or
an explicit one-wire wait. All such locations preserve live width.
Mixed circuits with extra blank wires use the workspace version.
-/

namespace Target

variable {W : SetUp Q}

def sourceLetter (W : SetUp Q) : Option W.letters → Instruction W
  | none => .wait
  | some u => .apply u

def source (W : SetUp Q) : Alphabet Q where
  Symbol := Option W.letters
  input g := (sourceLetter W g).input
  output g := (sourceLetter W g).output
  gate g := (sourceLetter W g).operation
  complete g := (sourceLetter W g).tp

theorem source_bounded (h : W.Valid) : (source W).Bounded (Fintype.card W.arity) := by
  let : Nontrivial W.arity := h.fan_in
  have hp : 0 < Fintype.card W.arity := Fintype.card_pos
  intro g
  rcases g with _ | u
  · change 0 < arity one one ∧ arity one one ≤ _
    rw [show arity one one = 1 by decide]
    exact ⟨Nat.one_pos, hp⟩
  change 0 < arity W.arity W.arity ∧ arity W.arity W.arity ≤ _
  rw [arity, max_self]
  exact ⟨hp, le_rfl⟩

theorem source_fixed (W : SetUp Q) (g : (source W).Symbol) :
    (source W).output g = (source W).input g := by
  cases g <;> rfl

theorem source_width (u : Net (source W) J A B) :
    u.space = Fintype.card A ∧ Fintype.card B = Fintype.card A := by
  induction u with
  | gate _ g =>
    rw [Net.space, source_fixed W g, max_self]
    exact ⟨rfl, rfl⟩
  | thenDo u v hu hv =>
    rw [Net.space, hu.1, hv.1, hv.2, hu.2, max_self]
    exact ⟨rfl, rfl⟩
  | @both A B C D u v hu hv =>
    have he (A B : Ports) : Fintype.card (side A B) = Fintype.card A + Fintype.card B :=
      Fintype.card_sum
    rw [Net.space, hu.1, hv.1, he, he, hu.2, hv.2]
    exact ⟨rfl, rfl⟩
  | wires u i o hu =>
    rw [Net.space, Fintype.card_congr i, Fintype.card_congr o]
    exact hu

theorem source_ports (h : W.Valid) (u : Net (source W) J A B) :
    Nonempty A ∧ Nonempty B := by
  have hp : 0 < u.space := by
    induction u with
    | gate _ g => exact (source_bounded h g).1
    | thenDo u v hu _ => exact hu.trans_le (le_max_left _ v.space)
    | both u v hu _ => exact Nat.add_pos_left hu v.space
    | wires u i o hu => exact hu
  obtain ⟨he, hf⟩ := source_width u
  rw [he] at hp
  exact ⟨Fintype.card_pos_iff.mp hp, Fintype.card_pos_iff.mp (hf.symm ▸ hp)⟩

end Target

end

end

end FTQCLean.AharonovBenOr.LevelReduction
