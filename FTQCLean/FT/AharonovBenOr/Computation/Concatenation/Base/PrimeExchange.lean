/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.PrimeLetters
import FTQCLean.FT.AharonovBenOr.Computation.Press.Synthesis
import FTQCLean.FT.AharonovBenOr.Network.Implementation.ExactBook

/-!
# The gates of the polynomial library and the universal letters express each other

Every gate of the polynomial library is exactly a circuit of three ticks over the letters of
`primeSetUp`, and every instruction of the target hardware, the wait included, is exactly a circuit
of three ticks over the gates of the library. Both statements are equalities of channels.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B : Ports} {G H : Alphabet Q}

/-- A circuit whose clean operators are multiples of an isometry has the channel of the isometry. -/
theorem Program.Line.ideal [Nonempty Q] {P : Program G (Script.bus Q A) (Script.bus Q B)}
    {V : Act Q B A} (h : P.Line V) (hv : Vᴴ * V = 1) :
    P.net.ideal.map = (KrausFamily.single V).map := by
  have : Nonempty (Wire A Q) := ⟨fun _ => Classical.arbitrary Q⟩
  exact h.channel hv

theorem Script.wait_after (v : Script G A B) {w : Script G B B} (h : w.ideal.map = LinearMap.id) :
    ((v.thenDo w).thenDo w).ideal.map = v.ideal.map := by
  rw [Script.ideal_then, Script.ideal_then, h]
  rfl

theorem Script.wait_before (v : Script G A B) {w : Script G A A} (h : w.ideal.map = LinearMap.id) :
    ((w.thenDo w).thenDo v).ideal.map = v.ideal.map := by
  rw [Script.ideal_then, Script.ideal_then, h]
  rfl

/-- `H` expresses `G` in `t` ticks: each gate of `G` is exactly a timed circuit over `H`. -/
def Alphabet.Expresses (H G : Alphabet Q) (t : ℕ) : Prop :=
  ∀ g : G.Symbol, ∃ v : Script H (G.input g) (G.output g),
    v.Timed ∧ v.ticks = t ∧ v.ideal.map = (G.gate g).map

/-- A larger alphabet expresses at least the same gates. -/
theorem Alphabet.Expresses.mono {H H' G : Alphabet Q} {t : ℕ} (h : H.Expresses G t)
    (hc : H'.Contains H) : H'.Expresses G t := by
  intro g
  obtain ⟨v, hv, ht, hi⟩ := h g
  obtain ⟨v', hv', _, ht', _, hi'⟩ := hc.script v hv
  exact ⟨v', hv', ht'.trans ht, hi'.trans hi⟩

theorem Alphabet.Expresses.clocked {t : ℕ} (h : H.Expresses G t) :
    H.clocked.Expresses G t := by
  intro g
  obtain ⟨v, hv, ht, hi⟩ := h g
  have hc := ComputationCode.Press.onClock_clock v
  exact ⟨ComputationCode.Press.onClock v, hc.timed hv, hc.ticks.trans ht,
    by rw [ComputationCode.Press.onClock_ideal, hi]⟩

namespace ComputationCode.PolynomialBase

open Target TwoBlockSumBoundary.PolynomialFrame PrimeGates ReversibleArithmetic
open PolynomialDensity (permutation located factor cut)
open PolynomialMachine (registers cell threeCells Occupied)

variable {p : ℕ} [Fact p.Prime]

local notation "G₁" => polynomialAlphabet p
local notation "W" => primeSetUp p

/-! ### Gates of the library as circuits over the letters -/

instance : Nonempty (fieldPorts p) := ⟨(0 : ZMod p)⟩

instance : Nonempty (W).arity := ⟨(0 : Fin 5)⟩

theorem core_over_letters (c : Core p) :
    ∃ v : Script (alphabet W) c.ports c.ports,
      v.Timed ∧ v.ticks = 3 ∧ v.ideal.map = (KrausFamily.single c.unit.val).map := by
  have : Nonempty (Script.bus (fieldPorts p) (width c.wide)).ports :=
    inferInstanceAs (Nonempty (width c.wide))
  have : Nonempty (Script.bus (fieldPorts p) (Core.spare c.wide)).ports :=
    inferInstanceAs (Nonempty (Core.spare c.wide))
  let u : (W).letters := ⟨c.pad, .inr ⟨c, rfl⟩⟩
  let P := Target.borrow W u
    (Wiring.divide (Q := fieldPorts p) (Core.place c.wide))
  have hP : P.Line c.unit.val := Target.borrow_line W u _ c.pad_matrix
  exact ⟨P.net, P.timed, Target.borrow_time W _ _,
    hP.ideal (Matrix.mem_unitaryGroup_iff'.mp c.unit.property)⟩

/-- A fixed place for the three sites of the product gate. -/
def tripleSlot : Slot := Fintype.equivOfCardEq (by decide)

theorem product_over_letters :
    ∃ v : Script (alphabet W) three three, v.Timed ∧ v.ticks = 3 ∧
      v.ideal.map = (KrausFamily.single (forwardMatrix (productShift p))).map := by
  let u : (W).letters := ⟨located (PrimeGates.active (ZMod p) tripleSlot) (primitive .toffoli),
    .inl (.inl ⟨(tripleSlot, .toffoli), rfl⟩)⟩
  let w : Wiring (Script.bus (fieldPorts p) five)
      ((Script.bus (fieldPorts p) three).pair (registers p (Fin 2))) :=
    (addresses p tripleSlot).trans
      (((cycle p).trans (Wiring.expose (threeCells p))).pair (Wiring.refl _))
  have : Nonempty (Script.bus (fieldPorts p) three).ports := ⟨Sum.inr ()⟩
  have : Nonempty (registers p (Fin 2)).ports := ⟨(0 : Fin 2)⟩
  have hu : u.val.val = ((forwardMatrix (productShift p) : Act (fieldPorts p) three three) ⊗ₖ
      (1 : Matrix (Fin 2 → ZMod p) (Fin 2 → ZMod p) ℂ)).submatrix w.basis w.basis := by
    have h₁ : (primitive (p := p) .toffoli).val =
        (forwardMatrix (product p)).submatrix (cycle p).basis (cycle p).basis :=
      (CSSGates.transport_perm (cycle p).basis (product p)).symm
    have h₂ : forwardMatrix (product p) =
        (forwardMatrix (productShift p) : Act (fieldPorts p) three three).submatrix
          (threeCells p).unpack.symm (threeCells p).unpack.symm :=
      (Program.exposed_perm (threeCells p).unpack _).symm
    change ((primitive (p := p) .toffoli).val ⊗ₖ _).submatrix _ _ = _
    rw [h₁, h₂]
    rfl
  let P := Target.borrow W u w
  exact ⟨P.net, P.timed, Target.borrow_time W _ _,
    (Target.borrow_line W u w hu).ideal (forward_gram _)⟩

/-- One wait. -/
def pause (p : ℕ) [Fact p.Prime] : Script (alphabet (primeSetUp p)) one one :=
  Net.gate (G := alphabet (primeSetUp p)) () .wait

theorem pause_map : (pause p).ideal.map = LinearMap.id := CSSGates.idle_as _ _

/-- Every gate of the polynomial library is a circuit of three ticks over the letters. -/
theorem letters_express : (alphabet W).Expresses G₁ 3 := by
  rintro (g | a | _ | _ | _)
  · exact core_over_letters (.inl g)
  · exact core_over_letters (.inr a)
  · exact product_over_letters
  · let v : Script (alphabet W) start one := Net.gate (G := alphabet W) () .fresh
    refine ⟨(v.thenDo (pause p)).thenDo (pause p), ⟨⟨trivial, trivial⟩, trivial⟩, rfl,
      Script.wait_after v pause_map⟩
  let v : Script (alphabet W) one start := Net.gate (G := alphabet W) () .discard
  refine ⟨((pause p).thenDo (pause p)).thenDo v, ⟨⟨trivial, trivial⟩, trivial⟩, rfl,
    Script.wait_before v pause_map⟩

/-! ### Letters as circuits over the gates of the library -/

theorem core_exact (c : Core p) : ∃ P : Program G₁ (Script.bus (fieldPorts p) c.ports)
    (Script.bus (fieldPorts p) c.ports), P.time = 1 ∧ P.Exact c.unit.val := by
  rcases c with g | a
  · exact ⟨Program.vertex (G := G₁) (.inl g) (Equiv.refl _) (Equiv.refl _), rfl,
      Program.vertex_exact (G := G₁) (.inl g) _ _ _ rfl⟩
  exact ⟨Program.vertex (G := G₁) (.inr (.fourier a)) (Equiv.refl _) (Equiv.refl _), rfl,
    Program.vertex_exact (G := G₁) (.inr (.fourier a)) _ _ _ rfl⟩

theorem pad_over_gates (c : Core p) :
    ∃ v : Script G₁ five five,
      v.Timed ∧ v.ticks = 3 ∧ v.ideal.map = (KrausFamily.single c.pad.val).map := by
  obtain ⟨P, ht, hP⟩ := core_exact c
  have : Occupied (Script.bus (fieldPorts p) (Core.spare c.wide)) :=
    ⟨inferInstanceAs (Nonempty (Core.spare c.wide))⟩
  have : Occupied (Script.bus (fieldPorts p) five) := ⟨⟨(0 : Fin 5)⟩⟩
  let w := Wiring.divide (Q := fieldPorts p) (Core.place c.wide)
  let rest := PolynomialMachine.hold (Script.bus (fieldPorts p) (Core.spare c.wide))
  let all := PolynomialMachine.hold (Script.bus (fieldPorts p) five)
  have hr : P.time = rest.time := ht.trans (PolynomialMachine.hold_time _).symm
  let R := (((P.par rest hr).route w w).seq all).seq all
  have hR := (((hP.par (PolynomialMachine.hold_exact _) hr).route w w).seq
    (PolynomialMachine.hold_exact (Script.bus (fieldPorts p) five))).seq
      (PolynomialMachine.hold_exact (Script.bus (fieldPorts p) five))
  rw [Matrix.one_mul, Matrix.one_mul] at hR
  refine ⟨R.net, R.timed, ?_, ?_⟩
  · change R.time = 3
    have ha : all.time = 1 := PolynomialMachine.hold_time _
    change ((P.par rest hr).time + all.time) + all.time = 3
    rw [Program.par_time, ht, ha]
  have hl : R.Line c.pad.val := by
    rw [Core.pad_matrix]
    exact hR.line
  exact hl.ideal (Matrix.mem_unitaryGroup_iff'.mp c.pad.property)

theorem contains_printed : (G₁).Contains (printed p) :=
  fun g => Alphabet.contains_self G₁ g.val

/-- One idle gate. -/
def still (p : ℕ) [Fact p.Prime] : Script (polynomialAlphabet p) one one :=
  Net.gate (G := polynomialAlphabet p) () (.inl ⟨false, .idle⟩)

theorem still_map : (still p).ideal.map = LinearMap.id := CSSGates.idle_as _ _

/-- Every instruction of the clocked target hardware is a circuit of three ticks over the gates of
the polynomial library. -/
theorem gates_express : (G₁).Expresses (alphabet W).clocked 3 := by
  have hw : ∃ v : Script G₁ one one, v.Timed ∧ v.ticks = 3 ∧
      v.ideal.map = (Alphabet.idle (fieldPorts p)).map := by
    refine ⟨((still p).thenDo (still p)).thenDo (still p),
      ⟨⟨trivial, trivial⟩, trivial⟩, rfl, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, still_map]
    exact (CSSGates.idle_as _ one).symm
  rintro (_ | ⟨u, hu | ⟨c, rfl⟩⟩ | _ | _ | _)
  · exact hw
  · obtain ⟨v, hv, ht, _, _, hi⟩ := realize u hu
    obtain ⟨v', hv', _, ht', _, hi'⟩ := contains_printed.script v hv
    exact ⟨v', hv', ht'.trans ht, hi'.trans hi⟩
  · exact pad_over_gates c
  · exact hw
  · let v : Script G₁ start one := Net.gate (G := G₁) () (.inr .blank)
    refine ⟨(v.thenDo (still p)).thenDo (still p), ⟨⟨trivial, trivial⟩, trivial⟩, rfl,
      Script.wait_after v still_map⟩
  let v : Script G₁ one start := Net.gate (G := G₁) () (.inr .discard)
  refine ⟨((still p).thenDo (still p)).thenDo v, ⟨⟨trivial, trivial⟩, trivial⟩, rfl,
    Script.wait_before v still_map⟩

/-! ### Implementations -/

instance : Finite (G₁).Symbol := by
  let f : Core p ⊕ Fin 3 → (G₁).Symbol
    | .inl c => c.symbol
    | .inr 0 => .inr .toffoli
    | .inr 1 => .inr .blank
    | .inr 2 => .inr .discard
  refine Finite.of_surjective f ?_
  rintro (g | a | _ | _ | _)
  · exact ⟨.inl (.inl g), rfl⟩
  · exact ⟨.inl (.inr a), rfl⟩
  · exact ⟨.inr 0, rfl⟩
  · exact ⟨.inr 1, rfl⟩
  exact ⟨.inr 2, rfl⟩

instance : Finite (alphabet W).clocked.Symbol := by
  have : Finite (W).letters := letters_finite
  let f : Option ((W).letters ⊕ Fin 3) → (alphabet W).clocked.Symbol
    | none => none
    | some (.inl u) => some (.apply u)
    | some (.inr 0) => some .wait
    | some (.inr 1) => some .fresh
    | some (.inr 2) => some .discard
  refine Finite.of_surjective f ?_
  rintro (_ | u | _ | _ | _)
  · exact ⟨none, rfl⟩
  · exact ⟨some (.inl u), rfl⟩
  · exact ⟨some (.inr 0), rfl⟩
  · exact ⟨some (.inr 1), rfl⟩
  exact ⟨some (.inr 2), rfl⟩

/-- The library gates, implemented over the clocked target hardware. -/
theorem exists_physical : ∃ (s w : ℕ) (L : Implementation G₁ (alphabet W).clocked s),
    L.Exact ∧ L.Fits 3 w := by
  refine Implementation.exists_exact 3 (fun g => ?_) letters_express.clocked
  have h₁ : 0 < Fintype.card one := Nat.one_pos
  rcases g with ⟨_ | _, _⟩ | _ | _ | _ | _
  · exact lt_max_of_lt_left h₁
  · exact lt_max_of_lt_left (show 0 < Fintype.card two by decide)
  · exact lt_max_of_lt_left h₁
  · exact lt_max_of_lt_left (show 0 < Fintype.card three by decide)
  · exact lt_max_of_lt_right h₁
  exact lt_max_of_lt_left h₁

/-- The instructions of the clocked target hardware, implemented over the library gates. -/
theorem exists_logical : ∃ (s w : ℕ) (M : Implementation (alphabet W).clocked G₁ s),
    M.Exact ∧ M.Fits 3 w := by
  refine Implementation.exists_exact 3 (fun g => ?_) gates_express
  have h₁ : 0 < Fintype.card one := Nat.one_pos
  rcases g with _ | _ | _ | _ | _
  · exact lt_max_of_lt_left h₁
  · exact lt_max_of_lt_left (show 0 < Fintype.card five by decide)
  · exact lt_max_of_lt_left h₁
  · exact lt_max_of_lt_right h₁
  exact lt_max_of_lt_left h₁

end ComputationCode.PolynomialBase

end

end FTQCLean.AharonovBenOr.LevelReduction
