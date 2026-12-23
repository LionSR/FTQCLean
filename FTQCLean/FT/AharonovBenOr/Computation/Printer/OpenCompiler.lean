/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.OpenHardware
import FTQCLean.FT.AharonovBenOr.Printer.Request.MeasuredCircuit

/-!
# Printing open channels

Printing of an open circuit in polynomial time, layouts that satisfy the printed table, and the form
of Theorem 14 for open channels.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

section

open PhysicalClock Entrance CircuitCode

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {K' : Alphabet R} {u : Net K' J A B} {Z : Alphabet T}

/-!
## Charge register widths and recursive errors at the machine-selected precision
-/

theorem printed_radius {v : ℕ} (x : Precision k ε)
    (q : ℕ) (j : ℕ)
    (hr : r = PhysicalClock.depth 1 v (precision (reserve q k j))) :
    2 * amount m 1 r v + reserve q k j ≤ ε := by
  rw [hr]
  linarith [amount_at_depth m 1 v (reserve_pos q k j), x.local q j, x.positive]

theorem printed_width [Nonempty S] [Fintype I] {y : Net G I (grid A Y) (grid B Y)}
    {a : Adapter R (words Y Q)} {q : ℕ}
    (h : Translation (a.expand u) y w d (min (reserve q k u.events.length) 1))
    (x : Precision k ε)
    (hr : r = PhysicalClock.depth 1 y.events.length (precision (reserve q k u.events.length)))
    (X U : Ports) :
    (Fintype.card (grid (region S r (grid U Y)) X) : ℝ) ≤
      Fintype.card U * (raiseCharge q (enlargeBill (charge w d (Fintype.card S) 1)
        (Fintype.card Y * Fintype.card X))).cost u.events.length ε := by
  let e := reserve q k u.events.length
  have he : 0 < e := reserve_pos _ _ _
  have hw (V : Ports) : (Fintype.card (region S r V) : ℝ) ≤
      Fintype.card V * (charge w d (Fintype.card S) 1).cost (a.expand u).events.length e := by
    rw [hr, region_count]
    exact (resource_at_depth _ Nat.one_pos _ _ _ Fintype.card_pos).trans
      (translated_charge h he Fintype.card_pos (flat_bound _ _ _ _ _))
  exact (register_bill (u := u) (a := a) X hw he U).trans
    (mul_le_mul_of_nonneg_left (charge_bound q _ u.events_pos x.positive x.efficient)
      (by positivity))

/-!
## A printed channel includes a complete schedule for its actual implementation
-/

structure OpenOutput (M : Printer K' Z) (C : Budget) (E : Polylog)
    (c : Coding Q S) (a : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (u : Net K' J A B) (k r : ℕ) {I : Ports} (z : Rows Z I
      (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)) (μ ε : ℝ) : Prop where
  file : M.Fabricates u k z (hardwareOrder Y S X r A) (hardwareOrder Y S X r B)
  resource : C.Holds u z.net u.space ε
  registers : ∀ U : Ports, (Fintype.card (grid (region S r (grid U Y)) X) : ℝ) ≤
    Fintype.card U * E.cost u.events.length ε
  accurate : Implemented (encodedPort c a g r A) (decodedPort c a g r B) z u μ ε

theorem OpenOutput.recover {M : Printer K' Z} {C : Budget} {E : Polylog}
    {a : Adapter R (words Y Q)} {g : Adapter Q (words X T)}
    {I : Ports} {z : Rows Z I
      (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)} {μ : ℝ}
    (h : OpenOutput M C E c a g u k r z μ ε)
    {l : List (Token Z.Symbol)} (hl : M.Halts (query u k) l) :
    count l = z.net.events.length ∧
    ∃ b : Net Z I (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X),
      Spells b (hardwareOrder Y S X r A) (hardwareOrder Y S X r B) l ∧
      b.Timed ∧ b.events.Nodup ∧ CircuitCode.graph b = CircuitCode.graph z.net :=
  h.file.output h.accurate.timed h.accurate.once hl

def printedBill (q w d p a m e f t l : ℕ) (Y : Ports) : Budget :=
  adjusted q (sourceBill (expandBill (charges w d p a m 1 1 1) (e * f) t l) Y)

def printedRegister (q w d n j i : ℕ) :=
  raiseCharge q (enlargeBill (charge w d n 1) (j * i))

section

open FinitePrecision.BitTime Turing

/-!
## Relate a logical translation and its printed spelling to the same physical rows
-/

theorem link_open [Nonempty S] (h : P.LocalRule c.cut 1)
    (hp : P.Aligned D) (hs : P.Schedule a p) (hw : 1 ≤ a) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (complete : ∀ (I : Type) (X Y : Ports) (z : Net G I X Y), Completed D z)
    (f : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (W : JointBackend (g.gates G) Z (accuracyIndex m 1))
    {q : ℕ} [Fintype L] {y : Net G L (grid A Y) (grid B Y)}
    (hu : Translation (f.expand u) y w d (min (reserve q k u.events.length) 1))
    (hd : r = PhysicalClock.depth 1 y.events.length (precision (reserve q k u.events.length)))
    (M : Printer K' Z) (l : List (Token (g.gates G).Symbol))
    (hz : M.Halts (query u k) (expandFile W.compiler l))
    (hv : Spells (g.expand (P.compile r y))
      (hardwareOrder Y S X r A) (hardwareOrder Y S X r B) l)
    (hx : Precision k ε) :
    let C := printedBill q w d p a m (Fintype.card X) W.width W.ticks W.slots Y
    let E := printedRegister q w d (Fintype.card S) (Fintype.card Y) (Fintype.card X)
    ∃ (I : Ports) (z : Rows Z I
        (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)),
      OpenOutput M C E c f g u k r z W.threshold ε := by
  classical
  intro C E
  let e := reserve q k u.events.length
  have he : 0 < e := reserve_pos _ _ _
  have ho : P.Overhead a p 1 (precision e) r y := by
    rw [hd]
    exact hs.overhead hw hb hm Nat.one_pos _ y hu.numbered hu.timed
  obtain ⟨I, z, ⟨j, hj⟩, hsp, htt, hl, hh⟩ :=
    deploy_open h hp (complete _ _ _ y) ho.timed ho.once g W
  have hb' := source_bill hu he hw hb hm ho
  have hc := original_bill (a := f) (u := u) (target_bill hb' he hsp htt hl) he
  refine ⟨I, z, ⟨_, hz, _, ?_, hj⟩, bill hc hx.positive hx.efficient,
    printed_width hu hx hd X, ?_⟩
  · exact (expand_file W.compiler hv).index j
  refine (hh.move hu.close ?_).adapt (injectDigits_tp f A) (readDigits_tp f B)
    (digit_source f u) hx.positive.le
  rw [← hu.numbered.count, reserve_one]
  exact printed_radius hx q _ hd

/-!
## A single time bound for printing and a charged physical open channel
-/

theorem printed_open [Nonempty S] (h : P.LocalRule c.cut 1)
    (hp : P.Aligned D) (hs : P.Schedule a p) (hw : 1 ≤ a) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (complete : ∀ (I : Type) (X Y : Ports) (z : Net G I X Y), Completed D z)
    (f : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (W : JointBackend (g.gates G) Z (accuracyIndex m 1))
    (N : Bank (f.gates K') G w d) (M : Printer K' Z)
    (hz : ∀ q', M.Halts q' (openFile f g N P W.compiler (installation (work w d) d) q'))
    (ht : u.Timed) (hx : Precision k ε) :
    let q := installation (work w d) d
    let r := rounds q k u.events.length
    let C := printedBill q (work w d) d p a m (Fintype.card X) W.width W.ticks W.slots Y
    let E := printedRegister q (work w d) d (Fintype.card S) (Fintype.card Y) (Fintype.card X)
    ∃ (I : Ports) (z : Rows Z I
        (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)),
      OpenOutput M C E c f g u k r z W.threshold ε := by
  classical
  intro q r C E
  let e := reserve q k u.events.length
  have he : 0 < e := reserve_pos _ _ _
  let y := translated f N q u k
  have hu : Translation (f.expand u) y (work w d) d (min e 1) := by
    rw [show min e 1 = e from reserve_one _ _ _]
    exact front_estimate f N q u ht k
  have hd : r = PhysicalClock.depth 1 y.events.length (precision e) := by
    rw [precision, show min e 1 = e from reserve_one _ _ _]
    exact internal_depth f N u ht k
  exact link_open h hp hs hw hb hm complete f g W hu hd M _
    (hz (query u k)) (open_body f g N P q u k) hx

end

end

section

open CircuitCode

variable {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {W : Alphabet T} {μ ε : ℝ} {i : C ≃ X} {o : F ≃ Y}

/-!
## Reindex a quantum channel to the physical pins of an installation
-/

def inputPins (E : KrausFamily (Wire A Q) (Wire C T)) (i : C ≃ X) :=
  E.reindex (Equiv.refl _) (move T i).symm

def outputPins (D : KrausFamily (Wire F T) (Wire B Q)) (o : F ≃ Y) :=
  D.reindex (move T o).symm (Equiv.refl _)

theorem reindex_forward {U V R S : Type} [Fintype U] [Fintype R]
    (K : KrausFamily U V) (x : R ≃ U) (y : S ≃ V) (M : Matrix U U ℂ) :
    (K.reindex x y).map (M.submatrix x x) = (K.map M).submatrix y y := by
  rw [KrausFamily.map_apply, KrausFamily.map_apply, Matrix.submatrix_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [KrausFamily.reindex_op, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem pin_input (i : C ≃ X) (M : Act Q A A) :
    ((inputPins E i).map M).submatrix (move T i) (move T i) = E.map M := by
  have he : (inputPins E i).map M = (E.map M).submatrix (move T i).symm (move T i).symm :=
    reindex_forward E (Equiv.refl _) (move T i).symm M
  rw [he]
  ext x y
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem pin_output (o : F ≃ Y) (M : Act T Y Y) :
    D.map (M.submatrix (move T o) (move T o)) = (outputPins D o).map M := by
  have he := reindex_forward D (move T o).symm (Equiv.refl _)
    (M.submatrix (move T o) (move T o))
  have hh : (M.submatrix (move T o) (move T o)).submatrix (move T o).symm (move T o).symm =
      M := by
    ext x y
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rw [hh] at he
  exact he.symm

theorem same_bridge {K : Device T C F} {N : Device T X Y}
    (h : SameChannel K N i o) :
    bridgeMap E D K.map = bridgeMap (inputPins E i) (outputPins D o) N.map := by
  refine LinearMap.ext fun M => ?_
  change D.map (K.map (E.map M)) = (outputPins D o).map (N.map ((inputPins E i).map M))
  rw [← pin_input (E := E) i M, h, pin_output]

/-!
## The stochastic map and local perturbations transport to every realization
-/

section

variable {f : I → ℕ} {g : J → ℕ} {u : Rows W I C F} {v : Rows W J X Y}

theorem pin_coherent (h : Exchange u v i o f g n)
    (d : Hardware W J) (hd : d.Close μ) :
    ∃ c : Hardware W I, c.Close μ ∧
      bridgeMap E D (u.net.run (fun _ => true) c).map =
        bridgeMap (inputPins E i) (outputPins D o) (v.net.run (fun _ => true) d).map := by
  obtain ⟨r, hr⟩ := event_inverse h.right
  refine ⟨(d.via r).via f, (hd.via r).via f, same_bridge ?_⟩
  have he : v.net.run (fun _ => true) ((d.via r).via g) = v.net.run (fun _ => true) d := by
    refine v.net.run_congr fun j hj k => ?_
    change d.replace (r (g j)) k = d.replace j k
    rw [hr j hj]
  rw [← he]
  exact h.sync.local_channels true (d.via r)

variable [DecidableEq I] [DecidableEq J]

theorem pin_mixture (h : Exchange u v i o f g n)
    {Ω : Type} [Fintype Ω] (P : FaultRecordLaw v.net.Live Ω)
    (hr : ∀ j, P.rates j ≤ μ) (d : ∀ F, Ω → v.Fault F) :
    ∃ (R : FaultRecordLaw u.net.Live Ω) (c : ∀ F, Ω → u.Fault F),
      (∀ j, R.rates j ≤ μ) ∧ averageBoundary E D u R c =
        averageBoundary (inputPins E i) (outputPins D o) v P d := by
  obtain ⟨e, hk⟩ := h.locations
  obtain ⟨r, hb⟩ := event_inverse h.right
  have copy (F : Finset u.net.Live) (a : Ω) :
      ∃ c : u.Fault F, SameChannel (u.operate (u.flags F) c)
        (v.operate (v.flags (e.finsetCongr F)) (d (e.finsetCongr F) a)) i o := by
    let b := v.flags (e.finsetCongr F)
    exact h.sync.operate (b ∘ r) (u.flags F) b (same_flags e hk hb F)
      (fun j hj => congrArg b (hb j hj)) _
  choose c hc using copy
  refine ⟨pullLaw e P, c, fun j => hr (e j), ?_⟩
  unfold averageBoundary combine
  apply Fintype.sum_equiv (Equiv.prodCongr e.finsetCongr (Equiv.refl Ω))
  rintro ⟨S, a⟩
  exact congrArg ((P.joint (e.finsetCongr S) a : ℂ) • ·) (same_bridge (hc S a))

theorem Implemented.rewire (h : Exchange u v i o f g n)
    {b : Net G L A B} (hz : Implemented E D u b μ ε) :
    Implemented (inputPins E i) (outputPins D o) v b μ ε := by
  refine ⟨hz.encoder.reindex _ _, hz.decoder.reindex _ _, h.sync.resources.1,
    List.Nodup.of_map g (h.right.nodup_iff.mpr List.nodup_range), ?_, ?_⟩
  · intro Ω _ p hp d
    obtain ⟨R, c, hr, he⟩ := pin_mixture (E := E) (D := D) h p hp d
    rw [← he]
    exact hz.joint Ω R hr c
  intro d hd
  obtain ⟨c, hc, he⟩ := pin_coherent (E := E) (D := D) h d hd
  rw [← he]
  exact hz.coherent c hc

end

end

section

open PhysicalClock Entrance CircuitCode

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {K' : Alphabet R} {u : Net K' J A B} {Z : Alphabet T}

open Turing

variable {M : Printer K' Z} {C : Budget} {E : Polylog}
    {f : Adapter R (words Y Q)} {g : Adapter Q (words X T)} {μ : ℝ}

/-!
## Every physical layout satisfying a printed table inherits the channel estimate
-/

structure OpenTable (C : Budget) (E : Polylog)
    (c : Coding Q S) (f : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (u : Net K' J A B) (r : ℕ)
    (p : CircuitCode.Wiring Z) (μ ε : ℝ) : Prop where
  inputs : p.inputs = Fintype.card (grid (region S r (grid A Y)) X)
  outputs : p.outputs = Fintype.card (grid (region S r (grid B Y)) X)
  registers : ∀ U : Ports, (Fintype.card (grid (region S r (grid U Y)) X) : ℝ) ≤
    Fintype.card U * E.cost u.events.length ε
  realized : ∃ (I : Ports) (z : Rows Z I
      (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)),
    FitsTable p.table z (hardwareOrder Y S X r A) (hardwareOrder Y S X r B)
  every : ∀ (I : Type) [DecidableEq I] (U V : Ports) (v : Rows Z I U V)
      (a : U → ℕ) (b : V → ℕ), FitsTable p.table v a b →
    v.net.events.length = p.size ∧ v.net.ticks = p.ticks ∧ C.Holds u v.net u.space ε ∧
    ∃ (i : grid (region S r (grid A Y)) X ≃ U) (o : grid (region S r (grid B Y)) X ≃ V),
      (∀ j, hardwareOrder Y S X r A j = a (i j)) ∧ (∀ j, hardwareOrder Y S X r B j = b (o j)) ∧
      Implemented (inputPins (encodedPort c f g r A) i) (outputPins (decodedPort c f g r B) o)
        v u μ ε

theorem OpenOutput.table [Nonempty T] {I : Ports} {z : Rows Z I
      (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)}
    (h : OpenOutput M C E c f g u k r z μ ε) {p : CircuitCode.Wiring Z}
    (hp : Indexed z.net (hardwareOrder Y S X r A) (hardwareOrder Y S X r B) p) :
    OpenTable C E c f g u r p μ ε := by
  have ha := hardware_order Y S X r A
  have hb := hardware_order Y S X r B
  refine ⟨hp.inputs, hp.outputs, h.registers, ⟨I, z, hp.layout ha hb⟩, ?_⟩
  intro L _ U V v a b hl
  obtain ⟨i, o, j, l, hi, ho, he⟩ := hp.exchange ha hb hl
  exact ⟨he.size.2, he.clock.symm.trans hp.ticks.symm, (he.billing h.resource).2.2,
    i, o, hi, ho, h.accurate.rewire he⟩

/-!
## The actual unique file, its parse and the resource bounds of the printed table
-/

section

structure OpenIssued (M : Printer K' Z) (C : Budget) (E : Polylog)
    (c : Coding Q S) (f : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (u : Net K' J A B) (k r : ℕ) (l : List (Token Z.Symbol))
    (p : CircuitCode.Wiring Z) (μ ε : ℝ) :
    Prop where
  printed : M.Halts (query u k) l
  parsed : l.foldl CircuitCode.Wiring.next [] = [p]
  volume : count l = p.size
  runs : OpenTable C E c f g u r p μ ε

theorem OpenOutput.issue [Nonempty T] {I : Ports} {z : Rows Z I
      (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)}
    (h : OpenOutput M C E c f g u k r z μ ε) :
    ∃ l p, OpenIssued M C E c f g u k r l p μ ε := by
  obtain ⟨l, hl, hs⟩ := h.file
  obtain ⟨p, hp, hz⟩ := hs.parse h.accurate.once
  obtain ⟨j, hj, _⟩ := hz.realize
  have he := hj.length_eq
  rw [List.length_map, List.length_range] at he
  exact ⟨l, p, hl, hp [], hs.occurrences.trans he, h.table hz⟩

variable {l : List (Token Z.Symbol)} {p : CircuitCode.Wiring Z}

theorem OpenIssued.unique (h : OpenIssued M C E c f g u k r l p μ ε)
    {l' : List (Token Z.Symbol)} {p' : CircuitCode.Wiring Z} (hl : M.Halts (query u k) l')
    (hp : l'.foldl CircuitCode.Wiring.next [] = [p']) : l' = l ∧ p' = p := by
  have he := hl.canonical h.printed
  rw [he, h.parsed] at hp
  exact ⟨he, (List.cons.inj hp).1.symm⟩

theorem OpenIssued.bounds (h : OpenIssued M C E c f g u k r l p μ ε) :
    (count l : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε := by
  obtain ⟨J, z, hz⟩ := h.runs.realized
  obtain ⟨hv, ht, hc, _⟩ := h.runs.every J _ _ z _ _ hz
  rw [h.volume, ← hv, ← ht]
  exact ⟨hc.size, hc.time⟩

end

end

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets
open LevelReduction.ComputationCode

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime

/-!
## An actual polynomial-time printer for open channels on universal noisy hardware
-/

section

local instance printerSites : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode

theorem theorem14_open_polytime {T : Ports} (V : Alphabet T) (hw : V.UniversalFamily) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (μ : ℝ), 0 < μ ∧
      ∀ (X : Ports) [Nonempty X], ∃ (a : Adapter X (words X Q₁)),
      ∀ (K : Alphabet X) [Finite K.Symbol], PolySource K →
      ∃ (M : Printer K V) (C : Entrance.Budget) (E : Entrance.Polylog) (c : ℕ),
      ∀ (J : Type) (A B : Ports) (u : Net K J A B), u.Timed →
      ∀ (k : ℕ) (ε : ℝ), Precision k ε →
        let r := rounds c k u.events.length
        ∃ (I : Ports) (z : Rows V I
          (grid (LevelReduction.region Sites r (grid A X)) Q₁)
          (grid (LevelReduction.region Sites r (grid B X)) Q₁)),
          Seam.OpenOutput M C E comparison a g u k r z μ ε := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hw.dimension
  obtain ⟨Y⟩ := JointBackend.exists_of_complete (@Nontrivial.to_nonempty T hw.dimension)
    hw.complete (g.bounded (polynomial_bounded 17)) (Seam.accuracyIndex Count 1)
  refine ⟨g, Y.threshold, Y.positive, ?_⟩
  intro X _
  obtain ⟨a⟩ := indicator_adapter X (fieldPorts 17) hd
  refine ⟨a, ?_⟩
  intro K _ hK
  let : Finite (a.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨w, d, _, ⟨N⟩⟩ := installed_poly_bank (hK.gates a)
  let c := installation (work w d) d
  obtain ⟨M, hm⟩ := open_machine a g N sourceBook Y.compiler c
  let C := Seam.printedBill c (work w d) d synchronized.capacity frame.machineTime Count
    (Fintype.card Q₁) Y.width Y.ticks Y.slots X
  let E := Seam.printedRegister c (work w d) d (Fintype.card Sites) (Fintype.card X)
    (Fintype.card Q₁)
  refine ⟨M, C, E, c, ?_⟩
  intro J A B u ht k ε he
  exact Seam.printed_open (frame.full_rule positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single)
    (frame.full_schedule positive radius Thirteen.single)
    frame.machineTime_pos synchronized.capacity_pos
    (frame.boundary_pos positive radius Thirteen.single)
    (fun _ _ _ z => polynomial_complete z) a g Y N M hm ht he

end

section

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)

open Turing CircuitCode

/-!
## Theorem 14 for the physical layouts described by the open-channel printer
-/

/-- The gate printer depends on the finite source alphabet and its
polynomial-time entry names. The target hardware and threshold are
chosen before that source. Quantum interfaces are ideal and explicit.
Every physical realization of the printed table is covered. -/
theorem theorem14_open_file {T : Ports} (V : Alphabet T) (hw : V.UniversalFamily) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (μ : ℝ), 0 < μ ∧
      ∀ (X : Ports) [Nonempty X], ∃ (a : Adapter X (words X Q₁)),
      ∀ (K : Alphabet X) [Finite K.Symbol], PolySource K →
      ∃ (M : Printer K V) (C : Entrance.Budget) (E : Entrance.Polylog) (c : ℕ),
      ∀ (J : Type) (A B : Ports) (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
        let k := Program.request ε
        let r := rounds c k u.events.length
        (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
        ∃ l p, Seam.OpenIssued M C E comparison a g u k r l p μ ε := by
  let _ : Nonempty T := @Nontrivial.to_nonempty T hw.dimension
  obtain ⟨g, μ, hμ, hs⟩ := theorem14_open_polytime V hw
  refine ⟨g, μ, hμ, ?_⟩
  intro X _
  obtain ⟨a, ha⟩ := hs X
  refine ⟨a, ?_⟩
  intro K _ hK
  obtain ⟨M, C, E, c, hm⟩ := ha K hK
  refine ⟨M, C, E, c, ?_⟩
  intro J A B u ht ε he
  have hp := Precision.request he
  obtain ⟨_, _, h⟩ := hm J A B u ht _ _ hp
  exact ⟨hp.log u.events_pos, h.issue⟩

/-!
## Universal unitary sources with the input-width resource bound of Section 9
-/

/-- In a width-preserving source circuit the space parameter is the
input width. Apply this bound to every layout, including the case
where the hardware and the source have distinct dimensions. -/
theorem theorem14_open_universal {T : Ports} (W : Target.SetUp T) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (μ : ℝ), 0 < μ ∧
      ∀ (X : Ports) [Nonempty X], ∃ (a : Adapter X (words X Q₁)),
      ∀ K : Target.SetUp X, K.Valid → K.letters.Finite → FinitePrecision.PolySet K.letters →
      ∃ (M : Printer (Target.source K) (Target.alphabet W)) (C : Entrance.Budget)
        (E : Entrance.Polylog) (c : ℕ),
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
        let k := Program.request ε
        let r := rounds c k u.events.length
        let n := Fintype.card A
        (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
        ∃ l p, Seam.OpenIssued M C E comparison a g u k r l p μ ε ∧
          (p.inputs : ℝ) ≤ n * E.cost u.events.length ε ∧
          (p.outputs : ℝ) ≤ n * E.cost u.events.length ε ∧
          ∀ (I : Type) [DecidableEq I] (U V : Ports) (v : Rows (Target.alphabet W) I U V)
            (x : U → ℕ) (y : V → ℕ), FitsTable p.table v x y → C.Holds u v.net n ε := by
  obtain ⟨g, μ, hμ, hs⟩ := theorem14_open_file _ (Alphabet.universal_target hw)
  refine ⟨g, μ, hμ, ?_⟩
  intro X _
  obtain ⟨a, ha⟩ := hs X
  refine ⟨a, fun K hk hf hp => ?_⟩
  let := source_finite hf
  obtain ⟨M, C, E, c, ht⟩ := ha _ (source_poly hk hp)
  refine ⟨M, C, E, c, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hf, l, p, hl⟩ := ht J A B u hu ε he
  obtain ⟨hs, hb⟩ := Target.source_width u
  refine ⟨hf, l, p, hl, ?_, ?_, ?_⟩
  · rw [hl.runs.inputs]
    exact hl.runs.registers A
  · rw [hl.runs.outputs]
    simpa only [hb] using hl.runs.registers B
  intro I _ U V v x y hv
  rw [← hs]
  exact (hl.runs.every I U V v x y hv).2.2.1

end

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Effective source descriptions for a computation code and its occupied waits
-/

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open FinitePrecision

theorem finite_clock [Finite G.Symbol] : Finite G.clocked.Symbol :=
  inferInstanceAs (Finite (Option G.Symbol))

theorem PolySource.clocked (h : PolySource G) : PolySource G.clocked := by
  intro g
  rcases g with _ | g
  · exact ⟨show 0 < arity one one by decide, fun _ => (Algebraic.one _).polynomial⟩
  exact h g

theorem finite_letters [Finite G.Symbol] (w : ℕ) : Finite (G.letters w).Symbol := by
  let f : (G.letters w).Symbol → G.Symbol := fun g => g.val
  exact Finite.of_injective f fun _ _ he => Subtype.ext he

theorem writable_letters (w : ℕ)
    (h : ∀ g : (G.letters w).Symbol, Program.PolyKraus (G.gate g.val)) :
    PolySource (G.letters w).clocked := by
  apply PolySource.clocked
  exact fun g => ⟨(G.letters_bounded w (some g)).1, h g⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

/-!
## Polynomial compilation on the alphabet of a computation code
-/

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime
attribute [local instance] rawSites
attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode PhysicalClock FinitePrecision.BitTime

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}

open CircuitCode.Concise
open ComputationCode

/-- All the source operations, including ancillary operations, are
taken from the supplied hardware. The gate alphabet may include
arbitrary square unital maps. The code need only witness Definition
20 and the two elementary changes of width follow from its range. -/
theorem theorem12_13_programs {S : Ports} {q ℓ : ℕ} (G : Alphabet T)
    (V : Target.SetUp T) (hb : Basic V G) (c : Definition20 G V S q ℓ) :
    ∃ μ : ℝ, 0 < μ ∧
      (∀ (_ : Finite G.Symbol), PolySource G → CompilesMeasured G.clocked G.clocked μ) ∧
      ∀ w : ℕ, Finite (G.letters w).Symbol →
      (∀ g : (G.letters w).Symbol, Program.PolyKraus (G.gate g.val)) →
      CompilesMeasured (G.letters w).clocked G.clocked μ := by
  obtain ⟨μ, hμ, hs⟩ := measured_of_complete _
    c.universal.alphabet_size (c.hardware hb).complete
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro _ h
    let := finite_clock (G := G)
    exact hs _ h.clocked
  intro w _ hw
  let := finite_clock (G := G.letters w)
  exact hs _ (writable_letters w hw)

/-- Sections 7 and 8 with a single set of programs for fixed
finite square letters, and input width in the physical charges. -/
theorem theorem12_13_executable {S : Ports} {q ℓ : ℕ} (G : Alphabet T)
    (V : Target.SetUp T) (hb : Basic V G) (c : Definition20 G V S q ℓ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ w : ℕ, Finite (G.letters w).Symbol →
    (∀ g : (G.letters w).Symbol, Program.PolyKraus (G.gate g.val)) →
    ∃ (M : Printer (G.letters w).clocked G.clocked) (L R : Processor)
      (C : Entrance.Budget) (b : Polynomial ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (G.letters w).clocked J A B), u.Timed →
    ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, Delivery M L R C u (Fintype.card A) k (b.eval (u.events.length + k)) l p μ ε := by
  obtain ⟨μ, hμ, _, hs⟩ := theorem12_13_programs G V hb c
  refine ⟨μ, hμ, fun w hf hp => ?_⟩
  obtain ⟨M, L, R, C, b, ht⟩ := hs w hf hp
  refine ⟨M, L, R, C, b, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hA, hB⟩ := Alphabet.letters_ports u
  have hp := Precision.request he
  have hv := ht J A B u hu _ ε hp
  rw [(Alphabet.letters_width u).1] at hv
  exact ⟨hp.log u.events_pos, hv⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
