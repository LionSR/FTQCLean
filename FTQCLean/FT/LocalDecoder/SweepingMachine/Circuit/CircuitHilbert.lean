/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.Detectors
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.CircuitMemory

/-!
# The frame circuit is the physical syndrome extraction

`CircuitFrame.lean` follows Pauli frames through a circuit with the gate order north, west, east,
south. `Codes/Quantum/Toric/Circuit/Extraction.lean` and the files after it define the syndrome
extraction of the toric code on Hilbert space: products of the Kraus operators of the preparations,
of four layers of CNOT gates and of the readout, with a Pauli operator inserted after every faulty
location. This file proves that they are the same circuit, up to a rotation of the torus by a
quarter turn, which takes the order east, north, south, west of the physical circuit to the order of
the frame circuit.

* `starAt`, `faceAt`, `edgeAt`: the rotation, on vertices, plaquettes and qubits;
  `partner_star`, `partner_face`: it takes the gates of each layer to the gates of that layer.
* `errorsOf`: the errors of the frame circuit for a history of physical faults.
* `frame_link`: the frame of the physical circuit after a round is the frame of `after`.
* `start_eq_evolved`, `record_eq_outcome`: **the `Z` errors on the data and the outcomes of the
  stars agree in all rounds** with those of the frame circuit.
* `compat_errorsOf`: a physical fault gives errors only at its location `locOf` of the frame
  circuit.

The errors followed here are the `Z` errors, which are read by the stars. `HilbertMemory.lean`
treats the `X` errors by the duality of the circuit.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Wire Bits partner act Sector Direction Insertions Slot install records
  evolved frameAfter schedule)

variable {L T : ℕ} [NeZero L]

/-! ### The rotation of the torus -/

/-- The integers modulo `L` as the labels of the physical circuit. -/
def cyc (L : ℕ) [NeZero L] : ZMod L ≃ Fin L := (ZMod.finEquiv L).symm.toEquiv

theorem cyc_add_one (a : ZMod L) : cyc L (a + 1) = finRotate L (cyc L a) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  exact (finRotate_apply _).symm

theorem cyc_sub_one (a : ZMod L) : cyc L (a - 1) = (finRotate L).symm (cyc L a) := by
  rw [Equiv.eq_symm_apply, ← cyc_add_one, sub_add_cancel]

/-- The vertex of the physical circuit. -/
def starAt : Site 2 L ≃ Toric.Site L where
  toFun x := (cyc L (x 1), cyc L (-x 0))
  invFun v := ![-(cyc L).symm v.2, (cyc L).symm v.1]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv v := by simp

/-- The plaquette of the physical circuit. -/
def faceAt : Site 2 L ≃ Toric.Site L where
  toFun y := (cyc L (y 1 + 1), cyc L (-y 0 - 1))
  invFun v := ![-(cyc L).symm v.2 - 1, (cyc L).symm v.1 - 1]
  left_inv y := by funext i; fin_cases i <;> simp
  right_inv v := by simp

/-- The data qubit of the physical circuit. -/
def edgeAt : Qubit L ≃ Toric.Edge L where
  toFun q := if q.2 = 0 then .inr (cyc L (q.1 1), cyc L (-q.1 0 - 1)) else
    .inl (cyc L (q.1 1 + 1), cyc L (-q.1 0))
  invFun := Sum.elim (fun v => (![-(cyc L).symm v.2, (cyc L).symm v.1 - 1], 1))
    fun v => (![-(cyc L).symm v.2 - 1, (cyc L).symm v.1], 0)
  left_inv := by
    rintro ⟨x, i⟩
    fin_cases i <;> refine Prod.ext (funext fun j => ?_) rfl <;> fin_cases j <;> simp
  right_inv := by rintro (v | v) <;> simp

/-- The direction of the physical gates in the layer `k`. -/
def dir (k : Fin 4) : Direction :=
  match k with
  | 0 => .east
  | 1 => .north
  | 2 => .south
  | 3 => .west

/-- **The gates of the stars agree.** -/
theorem partner_star (k : Fin 4) (x : Site 2 L) :
    partner (dir k) (.inl (starAt x)) = edgeAt (starEdge k x) := by
  fin_cases k
  · change Sum.inl (finRotate L (cyc L (x 1)), cyc L (-x 0)) = Sum.inl _
    rw [← cyc_add_one]; rfl
  · change Sum.inr _ = Sum.inr (cyc L ((x - e₀ L) 1), cyc L (-(x - e₀ L) 0 - 1))
    simp [starAt]
  · change Sum.inr (cyc L (x 1), (finRotate L).symm (cyc L (-x 0))) = Sum.inr _
    rw [← cyc_sub_one]; rfl
  · change Sum.inl _ = Sum.inl (cyc L ((x - e₁ L) 1 + 1), cyc L (-(x - e₁ L) 0))
    simp [starAt]

/-- **The gates of the plaquettes agree.** -/
theorem partner_face (k : Fin 4) (y : Site 2 L) :
    partner (dir k) (.inr (faceAt y)) = edgeAt (faceEdge k y) := by
  fin_cases k
  · change Sum.inr _ = Sum.inr (cyc L ((y + e₁ L) 1), cyc L (-(y + e₁ L) 0 - 1))
    simp [faceAt]
  · change Sum.inl (cyc L (y 1 + 1), finRotate L (cyc L (-y 0 - 1))) = Sum.inl _
    rw [← cyc_add_one, sub_add_cancel]; rfl
  · change Sum.inl _ = Sum.inl (cyc L ((y + e₀ L) 1 + 1), cyc L (-(y + e₀ L) 0))
    simp [faceAt, sub_eq_add_neg, add_comm]
  · change Sum.inr ((finRotate L).symm (cyc L (y 1 + 1)), cyc L (-y 0 - 1)) = Sum.inr _
    rw [← cyc_sub_one, add_sub_cancel_right]; rfl

/-- **The syndrome of the stars is the boundary.** -/
theorem relBd_edgeAt (u : Toric.Edge L → F2) (x : Site 2 L) :
    relBd ends noOpen (fun q => u (edgeAt q)) x = Toric.boundary u (starAt x) := by
  rw [relBd_star, Fin.sum_univ_four]
  simp only [← partner_star]
  change u (partner .east _) + u (partner .north _) + u (partner .south _) +
    u (partner .west _) = u (partner .west (.inl (starAt x))) +
      u (partner .east (.inl (starAt x))) + (u (partner .north (.inl (starAt x))) +
        u (partner .south (.inl (starAt x))))
  ring

/-! ### One layer of gates -/

theorem act_star (k : Fin 4) (u : Bits L) (x : Site 2 L) :
    act .z (dir k) u (.inl (.inl (starAt x))) =
      u (.inl (.inl (starAt x))) + u (.inr (edgeAt (starEdge k x))) := by
  rw [← partner_star]; rfl

theorem act_face (k : Fin 4) (u : Bits L) (y : Site 2 L) :
    act .z (dir k) u (.inl (.inr (faceAt y))) = u (.inl (.inr (faceAt y))) := rfl

theorem act_edge (k : Fin 4) (u : Bits L) (q : Qubit L) :
    act .z (dir k) u (.inr (edgeAt q)) = u (.inr (edgeAt q)) +
      ∑ y, if faceEdge k y = q then u (.inl (.inr (faceAt y))) else 0 := by
  obtain ⟨a, ha⟩ := (layer_bijective k).2 q
  rcases a with x | y
  · obtain rfl : starEdge k x = q := ha
    rw [sum_eq_zero fun y _ => ite_eq_right fun h => ?_, add_zero]
    · have h1 : (partner (dir k)).symm (edgeAt (starEdge k x)) = .inl (starAt x) := by
        rw [← partner_star, Equiv.symm_apply_apply]
      simp [act, h1, Sector.spreads]
    · exact Sum.inr_ne_inl ((layer_bijective k).1 (a₁ := .inr y) (a₂ := .inl x) h)
  · obtain rfl : faceEdge k y = q := ha
    rw [sum_eq_single_of_mem y (mem_univ _) fun y' _ hy' => ite_eq_right fun h => hy' ?_]
    · have h1 : (partner (dir k)).symm (edgeAt (faceEdge k y)) = .inr (faceAt y) := by
        rw [← partner_face, Equiv.symm_apply_apply]
      simp [act, h1, Sector.spreads]
    · exact Sum.inr_injective ((layer_bijective k).1 (a₁ := .inr y') (a₂ := .inr y) h)

/-! ### The errors of a history of physical faults -/

/-- The insertions of the round `s`. -/
def ins (hs : List (List (Toric.Extraction.Fault L))) (s : ℕ) : Insertions L :=
  install (hs.getD s [])

/-- **The errors of the frame circuit for a physical history.** The physical errors after the layer
`k - 1` are the errors before the layer `k`. -/
def errorsOf (hs : List (List (Toric.Extraction.Fault L))) : Errors L where
  data s k q := match k with
    | 0 => (ins hs s).prepared.z (.inr (edgeAt q))
    | 1 => ((ins hs s).afterCnot .east).z (.inr (edgeAt q))
    | 2 => ((ins hs s).afterCnot .north).z (.inr (edgeAt q))
    | 3 => ((ins hs s).afterCnot .south).z (.inr (edgeAt q))
    | 4 => ((ins hs s).afterCnot .west).z (.inr (edgeAt q)) + (ins hs s).outputIdle.z (edgeAt q)
    | _ => 0
  face s k y := match k with
    | 0 => (ins hs s).prepared.z (.inl (.inr (faceAt y)))
    | 1 => ((ins hs s).afterCnot .east).z (.inl (.inr (faceAt y)))
    | 2 => ((ins hs s).afterCnot .north).z (.inl (.inr (faceAt y)))
    | 3 => ((ins hs s).afterCnot .south).z (.inl (.inr (faceAt y)))
    | _ => 0
  star s x := (ins hs s).readError (.inl (starAt x)) +
    ((ins hs s).prepared.z (.inl (.inl (starAt x))) +
      ((ins hs s).afterCnot .east).z (.inl (.inl (starAt x))) +
      ((ins hs s).afterCnot .north).z (.inl (.inl (starAt x))) +
      ((ins hs s).afterCnot .south).z (.inl (.inl (starAt x))) +
      ((ins hs s).afterCnot .west).z (.inl (.inl (starAt x))))

/-- The incoming errors on the data as a pattern on all wires. -/
def dataBits (d : Toric.Edge L → F2) : Bits L := Sum.elim 0 d

/-- One layer, from a frame `f` with errors `E` before the layer to a pattern `u`. -/
theorem layer_link (E : Errors L) (s : ℕ) (k : Fin 4) (f : Frame L) (u : Bits L)
    (hd : ∀ q, f.d q + E.data s k q = u (.inr (edgeAt q)))
    (hw : ∀ y, f.w y + E.face s k y = u (.inl (.inr (faceAt y)))) :
    (∀ q, (layer E s k f).d q = act .z (dir k) u (.inr (edgeAt q))) ∧
    (∀ y, (layer E s k f).w y = act .z (dir k) u (.inl (.inr (faceAt y)))) ∧
    ∀ x, (layer E s k f).r x + u (.inl (.inl (starAt x))) =
      f.r x + act .z (dir k) u (.inl (.inl (starAt x))) := by
  refine ⟨fun q => ?_, fun y => ?_, fun x => ?_⟩
  · rw [act_edge, ← hd]
    simp only [← hw]
    rfl
  · rw [act_face, ← hw]; rfl
  · rw [act_star, ← hd]
    change f.r x + (f.d (starEdge k x) + E.data s k (starEdge k x)) + _ = _
    ring

/-- The physical frame at the end of a round, with errors `d` on the data at its beginning. -/
def finalBits (h : Insertions L) (d : Toric.Edge L → F2) : Bits L :=
  act .z .west (act .z .south (act .z .north (act .z .east (dataBits d + h.prepared.z) +
    (h.afterCnot .east).z) + (h.afterCnot .north).z) + (h.afterCnot .south).z) +
      (h.afterCnot .west).z

/-- **The frame of the physical round is the frame of the frame circuit.** -/
theorem frame_link (hs : List (List (Toric.Extraction.Fault L))) (s : ℕ)
    (d : Toric.Edge L → F2) :
    (∀ q, (after (errorsOf hs) s (fun q => d (edgeAt q)) 4).d q + (errorsOf hs).data s 4 q =
      finalBits (ins hs s) d (.inr (edgeAt q)) + (ins hs s).outputIdle.z (edgeAt q)) ∧
    ∀ x, (after (errorsOf hs) s (fun q => d (edgeAt q)) 4).r x + (errorsOf hs).star s x =
      finalBits (ins hs s) d (.inl (.inl (starAt x))) +
        (ins hs s).readError (.inl (starAt x)) := by
  set h := ins hs s with hh
  set E := errorsOf hs with hE
  set f0 : Frame L := after E s (fun q => d (edgeAt q)) 0 with hf0
  obtain ⟨a1, b1, c1⟩ := layer_link E s 0 f0 (dataBits d + h.prepared.z) (fun q => rfl)
    fun y => rfl
  set u1 := act .z (dir 0) (dataBits d + h.prepared.z)
  obtain ⟨a2, b2, c2⟩ := layer_link E s 1 (layer E s 0 f0) (u1 + (h.afterCnot .east).z)
    (fun q => by rw [a1]; rfl) fun y => by rw [b1]; rfl
  set u2 := act .z (dir 1) (u1 + (h.afterCnot .east).z)
  obtain ⟨a3, b3, c3⟩ := layer_link E s 2 (layer E s 1 (layer E s 0 f0))
    (u2 + (h.afterCnot .north).z) (fun q => by rw [a2]; rfl) fun y => by rw [b2]; rfl
  set u3 := act .z (dir 2) (u2 + (h.afterCnot .north).z)
  obtain ⟨a4, b4, c4⟩ := layer_link E s 3 (layer E s 2 (layer E s 1 (layer E s 0 f0)))
    (u3 + (h.afterCnot .south).z) (fun q => by rw [a3]; rfl) fun y => by rw [b3]; rfl
  set u4 := act .z (dir 3) (u3 + (h.afterCnot .south).z)
  have hfin : finalBits h d = u4 + (h.afterCnot .west).z := rfl
  have haft : after E s (fun q => d (edgeAt q)) 4 =
      layer E s 3 (layer E s 2 (layer E s 1 (layer E s 0 f0))) := rfl
  rw [hfin, haft]
  refine ⟨fun q => ?_, fun x => ?_⟩
  · rw [a4]
    change _ + ((h.afterCnot .west).z _ + h.outputIdle.z _) = _
    rw [Pi.add_apply]; ring
  · have g1 := c1 x
    have g2 := c2 x
    have g3 := c3 x
    have g4 := c4 x
    have g0 : f0.r x = 0 := rfl
    have g5 : dataBits d (.inl (.inl (starAt x))) = 0 := rfl
    rw [Pi.add_apply] at g1 g2 g3 g4 ⊢
    change _ + (_ + (_ + _ + _ + _ + _)) = _
    rw [g0, g5] at g1
    linear_combination g1 + g2 + g3 + g4

/-! ### All rounds -/

/-- A round without faults, on incoming errors `d` on the data. -/
def quietBits (d : Toric.Edge L → F2) : Bits L :=
  act .z .west (act .z .south (act .z .north (act .z .east (dataBits d))))

omit [NeZero L] in
/-- The incoming errors and the inserted errors add up. -/
theorem finalBits_eq (h : Insertions L) (d : Toric.Edge L → F2) :
    finalBits h d = quietBits d + h.finalFrame.z := by
  have h1 : h.finalFrame.z = (h.afterCnot .west).z + act .z .west ((h.afterCnot .south).z +
      act .z .south ((h.afterCnot .north).z + act .z .north ((h.afterCnot .east).z +
        act .z .east h.prepared.z))) := rfl
  rw [h1, finalBits, quietBits]
  simp only [Toric.Extraction.act_add]
  abel

/-- Without faults the data keep their errors and the stars read the syndrome. -/
theorem quietBits_apply (d : Toric.Edge L → F2) :
    (∀ q, quietBits d (.inr (edgeAt q)) = d (edgeAt q)) ∧
    ∀ x, quietBits d (.inl (.inl (starAt x))) = Toric.boundary d (starAt x) := by
  have hf : ∀ y, dataBits d (.inl (.inr (faceAt y))) = 0 := fun _ => rfl
  have hs : ∀ x, dataBits d (.inl (.inl (starAt x))) = 0 := fun _ => rfl
  have hq : ∀ q, dataBits d (.inr (edgeAt q)) = d (edgeAt q) := fun _ => rfl
  change (∀ q, act .z (dir 3) (act .z (dir 2) (act .z (dir 1) (act .z (dir 0) _))) _ = _) ∧
    ∀ x, act .z (dir 3) (act .z (dir 2) (act .z (dir 1) (act .z (dir 0) _))) _ = _
  constructor
  · intro q
    simp only [act_edge, act_face, hf, hq, ite_self, sum_const_zero, add_zero]
  · intro x
    simp only [act_star, act_edge, act_face, hf, hq, hs, ite_self, sum_const_zero, add_zero]
    rw [← relBd_edgeAt, relBd_star, Fin.sum_univ_four, zero_add]

omit [NeZero L] in
theorem evolved_take_succ (hs : List (List (Toric.Extraction.Fault L))) (P : Pauli (Toric.Edge L))
    {s : ℕ} (hl : s < hs.length) : evolved (hs.take (s + 1)) P =
      (ins hs s).output * evolved (hs.take s) P := by
  have h1 : hs.getD s [] = hs[s] := by simp [List.getD, hl]
  rw [List.take_succ_eq_append_getElem hl, evolved, evolved, List.foldl_append, ins, h1]
  rfl

/-- **The errors on the data agree** at the beginning of every round. -/
theorem start_eq_evolved (hs : List (List (Toric.Extraction.Fault L))) (s : ℕ)
    (hl : s ≤ hs.length) :
    start (errorsOf hs) s = fun q => (evolved (hs.take s) 1).z (edgeAt q) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    funext q
    have h1 := (frame_link hs s (evolved (hs.take s) 1).z).1 q
    rw [← ih (by omega)] at h1
    change (after _ s _ 4).d q + _ = _
    rw [h1, evolved_take_succ hs 1 hl, finalBits_eq, Pi.add_apply, (quietBits_apply _).1]
    change _ = ((ins hs s).outputIdle.z (edgeAt q) + (ins hs s).finalFrame.z (.inr (edgeAt q))) +
      _
    ring

omit [NeZero L] in
/-- The raw records of a history. -/
theorem records_getD (hL : 2 ≤ L) (hs : List (List (Toric.Extraction.Fault L)))
    (P : Pauli (Toric.Edge L)) (t : ℕ) (ht : t ≤ hs.length) :
    (records hL hs P).getD t 0 =
      Pauli.syndrome (Toric.checks hL) (evolved (hs.take t) P) +
        if t < hs.length then (ins hs t).flip else 0 := by
  induction hs generalizing P t with
  | nil =>
    obtain rfl : t = 0 := Nat.le_zero.1 ht
    simp [records, evolved]
  | cons fs hs ih =>
    cases t with
    | zero => simp [records, evolved, ins]
    | succ t =>
      have h1 := ih ((install fs).output * P) t (by simpa using ht)
      simp only [records, List.getD_cons_succ, h1, List.length_cons, Nat.add_lt_add_iff_right]
      rfl

/-- **The outcomes agree.** -/
theorem record_eq_outcome (hL : 2 ≤ L) (hs : List (List (Toric.Extraction.Fault L))) (t : ℕ)
    (ht : t ≤ hs.length) (x : Site 2 L) :
    (records hL hs 1).getD t 0 (.inl (starAt x)) =
      circuitOutcome (errorsOf hs) hs.length t x := by
  rw [records_getD hL hs 1 t ht, Pi.add_apply, Toric.syndrome_checks]
  change Toric.boundary _ (starAt x) + _ = _
  unfold circuitOutcome
  by_cases h : t < hs.length
  · rw [ite_eq_left h, ite_eq_left h, start_eq_evolved hs t ht, (frame_link hs t _).2,
      finalBits_eq, Pi.add_apply, (quietBits_apply _).2]
    change _ + ((ins hs t).readError _ + (ins hs t).finalFrame.z _) = _
    ring
  · obtain rfl : t = hs.length := by omega
    rw [ite_eq_right h, ite_eq_right h, start_eq_evolved hs _ le_rfl, relBd_edgeAt]
    exact add_zero _

/-! ### The locations -/

omit [NeZero L] in
/-- An error of a list of faults comes from one of them. -/
theorem exists_of_install {α : Type*} (g : Insertions L → α → F2) (a : α)
    (h0 : g (Toric.Extraction.quiet L) a = 0)
    (hadd : ∀ h k : Insertions L, g (h.combine k) a = g h a + g k a)
    {fs : List (Toric.Extraction.Fault L)} (h : g (install fs) a ≠ 0) :
    ∃ f ∈ fs, g f.insert a ≠ 0 := by
  induction fs with
  | nil => exact absurd h0 h
  | cons f fs ih =>
    by_cases hf : g f.insert a = 0
    · have h1 : g (install (f :: fs)) a = g f.insert a + g (install fs) a := hadd _ _
      rw [h1, hf, zero_add] at h
      obtain ⟨f', hf', h2⟩ := ih h
      exact ⟨f', List.mem_cons_of_mem _ hf', h2⟩
    · exact ⟨f, List.mem_cons_self, hf⟩

section Causes

variable {f : Toric.Extraction.Fault L}

omit [NeZero L]

theorem slot_of_prepared {w : Wire L} (h : f.insert.prepared.z w ≠ 0) : f.slot = .prep w := by
  cases f with
  | prep w' Q =>
    by_contra hne
    refine h ?_
    change (Pi.single w' (Q.z ()) : Wire L → F2) w = 0
    exact Pi.single_eq_of_ne (fun e => hne (by rw [e]; rfl)) _
  | _ => exact absurd rfl h

theorem slot_of_afterCnot {d : Direction} {w : Wire L} (h : (f.insert.afterCnot d).z w ≠ 0) :
    ∃ a, f.slot = .cnot d a ∧ (w = .inl a ∨ w = .inr (partner d a)) := by
  cases f with
  | cnot j a Q =>
    have hoff := Toric.Extraction.Fault.afterCnot_off (.cnot j a Q) .z d (w := w)
    by_cases hj : d = j
    · subst hj
      refine ⟨a, rfl, ?_⟩
      by_contra hne
      push Not at hne
      refine h (hoff hne.1 fun hm => ?_)
      rcases w with b | e
      · exact absurd hm Sum.inr_ne_inl
      · exact hne.2 (by
          have h1 : (partner d).symm e = a := Sum.inl_injective hm
          rw [← h1, Equiv.apply_symm_apply])
    · refine absurd ?_ h
      simp [Toric.Extraction.Fault.insert, hj]
  | _ => exact absurd rfl h

theorem slot_of_readError {a : Anc L} (h : f.insert.readError a ≠ 0) : f.slot = .read a := by
  cases f with
  | read b c =>
    by_contra hne
    refine h ?_
    change (Pi.single b c : Anc L → F2) a = 0
    exact Pi.single_eq_of_ne (fun e => hne (by rw [e]; rfl)) _
  | _ => exact absurd rfl h

theorem slot_of_outputIdle {e : Toric.Edge L} (h : f.insert.outputIdle.z e ≠ 0) :
    f.slot = .readIdle e ∨ f.slot = .finalIdle e := by
  cases f with
  | readIdle e' Q =>
    left
    by_contra hne
    refine h ?_
    change (Pi.single e' (Q.z ()) : Toric.Edge L → F2) e = 0
    exact Pi.single_eq_of_ne (fun h' => hne (by rw [h']; rfl)) _
  | finalIdle e' Q =>
    right
    by_contra hne
    refine h ?_
    change (Pi.single e' (Q.z ()) : Toric.Edge L → F2) e = 0
    exact Pi.single_eq_of_ne (fun h' => hne (by rw [h']; rfl)) _
  | _ => exact absurd rfl h

end Causes

/-- The layer of a direction. -/
def layerOf : Direction → Fin 4
  | .east => 0
  | .north => 1
  | .south => 2
  | .west => 3

/-- **The location of the frame circuit** for a physical location. The two physical steps in which
the data wait at the end of a round are one location of the frame circuit. -/
def locOf (l : Fin T × Slot L) : Loc L T :=
  match l.2 with
  | .prep (.inl (.inl v)) => (l.1, starAt.symm v, .starPrep)
  | .prep (.inl (.inr u)) => (l.1, faceAt.symm u, .facePrep)
  | .prep (.inr e) => (l.1, (edgeAt.symm e).1, .idle (edgeAt.symm e).2 false)
  | .cnot d (.inl v) => (l.1, starAt.symm v, .starGate (layerOf d))
  | .cnot d (.inr u) => (l.1, faceAt.symm u, .faceGate (layerOf d))
  | .read (.inl v) => (l.1, starAt.symm v, .starMeas)
  | .read (.inr u) => (l.1, faceAt.symm u, .faceMeas)
  | .readIdle e => (l.1, (edgeAt.symm e).1, .idle (edgeAt.symm e).2 true)
  | .finalIdle e => (l.1, (edgeAt.symm e).1, .idle (edgeAt.symm e).2 true)

/-- The faults of the history `hs` of `T` rounds are at the locations `Φ`. -/
structure At (Φ : Finset (Fin T × Slot L)) (hs : List (List (Toric.Extraction.Fault L))) :
    Prop where
  length_eq : hs.length = T
  mem : ∀ (s : Fin T), ∀ f ∈ hs.getD s [], (s, f.slot) ∈ Φ

omit [NeZero L] in
/-- An error in a round comes from a fault at a location of `Φ`. -/
theorem At.exists_fault {Φ : Finset (Fin T × Slot L)}
    {hs : List (List (Toric.Extraction.Fault L))} (h : At Φ hs) (s : Fin T) {α : Type*}
    (g : Insertions L → α → F2) (a : α) (h0 : g (Toric.Extraction.quiet L) a = 0)
    (hadd : ∀ h k : Insertions L, g (h.combine k) a = g h a + g k a)
    (h1 : g (ins hs s) a ≠ 0) :
    ∃ f : Toric.Extraction.Fault L, (s, f.slot) ∈ Φ ∧ g f.insert a ≠ 0 := by
  obtain ⟨f, hf, h2⟩ := exists_of_install g a h0 hadd h1
  exact ⟨f, h.mem s f hf, h2⟩

theorem dir_layerOf (d : Direction) : dir (layerOf d) = d := by cases d <;> rfl

theorem mayData_cnot (s : Fin T) {d : Direction} {a : Anc L} {q : Qubit L}
    (h : (.inr (edgeAt q) : Wire L) = .inl a ∨ (.inr (edgeAt q) : Wire L) = .inr (partner d a)) :
    MayData (locOf (s, .cnot d a)) s (layerOf d + 1) q := by
  have h1 : edgeAt q = partner (dir (layerOf d)) a := by
    rw [dir_layerOf]
    exact Sum.inr_injective (h.resolve_left Sum.inr_ne_inl)
  rcases a with v | u
  · obtain ⟨x, rfl⟩ := starAt.surjective v
    rw [partner_star] at h1
    refine ⟨rfl, rfl, ?_⟩
    change q = starEdge _ (starAt.symm (starAt x))
    rw [Equiv.symm_apply_apply, edgeAt.injective h1]
  · obtain ⟨y, rfl⟩ := faceAt.surjective u
    rw [partner_face] at h1
    refine ⟨rfl, rfl, ?_⟩
    change q = faceEdge _ (faceAt.symm (faceAt y))
    rw [Equiv.symm_apply_apply, edgeAt.injective h1]

theorem mayFace_cnot (s : Fin T) {d : Direction} {a : Anc L} {y : Site 2 L}
    (h : (.inl (.inr (faceAt y)) : Wire L) = .inl a ∨
      (.inl (.inr (faceAt y)) : Wire L) = .inr (partner d a)) :
    MayFace (locOf (s, .cnot d a)) s (layerOf d + 1) y := by
  obtain rfl := Sum.inl_injective (h.resolve_right Sum.inl_ne_inr)
  exact ⟨rfl, (faceAt.symm_apply_apply y).symm, rfl⟩

theorem mayStar_cnot (s : Fin T) {d : Direction} {a : Anc L} {x : Site 2 L}
    (h : (.inl (.inl (starAt x)) : Wire L) = .inl a ∨
      (.inl (.inl (starAt x)) : Wire L) = .inr (partner d a)) :
    MayStar (locOf (s, .cnot d a)) s x := by
  obtain rfl := Sum.inl_injective (h.resolve_right Sum.inl_ne_inr)
  exact ⟨rfl, (starAt.symm_apply_apply x).symm, trivial⟩

/-- **A physical fault gives errors only at its location.** -/
theorem compat_errorsOf [DecidableEq (Loc L T)] {Φ : Finset (Fin T × Slot L)}
    {hs : List (List (Toric.Extraction.Fault L))} (h : At Φ hs) :
    Compat (Φ.image locOf) (errorsOf hs) := by
  have h01 : (1 : F2) ≠ 0 := by decide
  -- the errors before the gates, after the gates of a layer, while the data wait, and at readout
  have hp : ∀ (s : Fin T) (w : Wire L), (ins hs s).prepared.z w ≠ 0 →
      locOf (s, .prep w) ∈ Φ.image locOf := by
    intro s w hw
    obtain ⟨f, hf, h1⟩ := h.exists_fault s (fun i w => i.prepared.z w) w rfl (fun _ _ => rfl) hw
    exact mem_image_of_mem _ (slot_of_prepared h1 ▸ hf)
  have hc : ∀ (s : Fin T) (d : Direction) (w : Wire L), ((ins hs s).afterCnot d).z w ≠ 0 →
      ∃ a, locOf (s, .cnot d a) ∈ Φ.image locOf ∧ (w = .inl a ∨ w = .inr (partner d a)) := by
    intro s d w hw
    obtain ⟨f, hf, h1⟩ := h.exists_fault s (fun i w => (i.afterCnot d).z w) w rfl
      (fun _ _ => rfl) hw
    obtain ⟨a, h2, h3⟩ := slot_of_afterCnot h1
    exact ⟨a, mem_image_of_mem _ (h2 ▸ hf), h3⟩
  have hd : ∀ (s : Fin T) (d : Direction) (q : Qubit L),
      ((ins hs s).afterCnot d).z (.inr (edgeAt q)) ≠ 0 →
      ∃ l ∈ Φ.image locOf, MayData l s (layerOf d + 1) q := by
    intro s d q hw
    obtain ⟨a, h1, h2⟩ := hc s d _ hw
    exact ⟨_, h1, mayData_cnot s h2⟩
  have hf : ∀ (s : Fin T) (d : Direction) (y : Site 2 L),
      ((ins hs s).afterCnot d).z (.inl (.inr (faceAt y))) ≠ 0 →
      ∃ l ∈ Φ.image locOf, MayFace l s (layerOf d + 1) y := by
    intro s d y hw
    obtain ⟨a, h1, h2⟩ := hc s d _ hw
    exact ⟨_, h1, mayFace_cnot s h2⟩
  refine ⟨fun s hs' k hk q h1 => ?_, fun s hs' k hk y h1 => ?_, fun s hs' x h1 => ?_⟩
  · match k, hk with
    | 0, _ =>
      exact ⟨_, hp ⟨s, hs'⟩ _ (ne_of_eq_of_ne h1 h01), rfl, rfl, by simp [locOf]⟩
    | 1, _ => exact hd ⟨s, hs'⟩ .east q (ne_of_eq_of_ne h1 h01)
    | 2, _ => exact hd ⟨s, hs'⟩ .north q (ne_of_eq_of_ne h1 h01)
    | 3, _ => exact hd ⟨s, hs'⟩ .south q (ne_of_eq_of_ne h1 h01)
    | 4, _ =>
      by_cases h2 : ((ins hs s).afterCnot .west).z (.inr (edgeAt q)) = 0
      · have h3 : (ins hs s).outputIdle.z (edgeAt q) ≠ 0 := by
          change ((ins hs s).afterCnot .west).z _ + _ = 1 at h1
          rw [h2, zero_add] at h1
          exact ne_of_eq_of_ne h1 h01
        obtain ⟨f, hf', h4⟩ := h.exists_fault ⟨s, hs'⟩ (fun i e => i.outputIdle.z e) (edgeAt q)
          rfl (fun _ _ => rfl) h3
        refine ⟨_, mem_image_of_mem locOf hf', ?_⟩
        rcases slot_of_outputIdle h4 with h5 | h5 <;> rw [h5] <;>
          exact ⟨rfl, rfl, by simp [locOf]⟩
      · exact hd ⟨s, hs'⟩ .west q h2
  · match k, hk with
    | 0, _ =>
      exact ⟨_, hp ⟨s, hs'⟩ _ (ne_of_eq_of_ne h1 h01), rfl, by simp [locOf], rfl⟩
    | 1, _ => exact hf ⟨s, hs'⟩ .east y (ne_of_eq_of_ne h1 h01)
    | 2, _ => exact hf ⟨s, hs'⟩ .north y (ne_of_eq_of_ne h1 h01)
    | 3, _ => exact hf ⟨s, hs'⟩ .south y (ne_of_eq_of_ne h1 h01)
  · by_contra hno
    push Not at hno
    have g0 : (ins hs s).readError (.inl (starAt x)) = 0 := by
      by_contra h2
      obtain ⟨f, hf', h4⟩ := h.exists_fault ⟨s, hs'⟩ (fun i a => i.readError a) _ rfl
        (fun _ _ => rfl) h2
      refine hno _ (mem_image_of_mem locOf hf') ?_
      rw [slot_of_readError h4]
      exact ⟨rfl, (starAt.symm_apply_apply x).symm, trivial⟩
    have g1 : (ins hs s).prepared.z (.inl (.inl (starAt x))) = 0 := by
      by_contra h2
      exact hno _ (hp ⟨s, hs'⟩ _ h2) ⟨rfl, (starAt.symm_apply_apply x).symm, trivial⟩
    have g2 : ∀ d, ((ins hs s).afterCnot d).z (.inl (.inl (starAt x))) = 0 := by
      intro d
      by_contra h2
      obtain ⟨a, h3, h4⟩ := hc ⟨s, hs'⟩ d _ h2
      exact hno _ h3 (mayStar_cnot ⟨s, hs'⟩ h4)
    change (ins hs s).readError _ + (_ + _ + _ + _ + _) = 1 at h1
    rw [g0, g1, g2, g2, g2, g2] at h1
    exact h01 (by rw [← h1]; ring)

end LocalDecoder.Sweep.Circuit
