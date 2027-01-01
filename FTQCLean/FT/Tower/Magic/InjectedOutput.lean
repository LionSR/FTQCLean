/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.Output.FeedForwardOutput
import FTQCLean.FT.Tower.Clifford.Output.Input

/-!
# The output state of the Steane tower with injected magic states and feed-forward

`STower.OutCircuit.Flags.tower_out` describes the output state of the Steane tower over a circuit
with feed-forward that starts in prepared states. Here some qubits of the circuit carry an input
`σ`, for example raw magic states. At every level each qubit of the input goes through the injection
encoder of the Steane code (`MInj.encProg`), which the higher levels compile again. So `σ` enters
the whole tower on one physical qubit for each of its qubits.

## Main definitions

* `InjCircuit`: a circuit with an input, with outputs, and with gates that depend on earlier logical
  outcomes; `InjCircuit.next` is the next level and `InjCircuit.tower` all levels.
* `InjCircuit.ofMagic`: a circuit with feed-forward and magic qubits (`MInj.MagicIn`), with outputs.
* `InjCircuit.bad`: the locations that fail for a set of faults, and `InjCircuit.fail` the same for
  all levels. `InjCircuit.near`: the locations next to an output, and `InjCircuit.hit`: some level
  has a fault next to the output.
* `InjCircuit.physVal`: the corrected output on a record, with the controller that decodes the
  logical record in the order of time.

## Main statements

* `InjCircuit.tower_out`: for every pattern of Pauli faults, the corrected output of the tower is a
  mixture over the logical records `κ` of outputs of the circuit on the input `σ`, with faults at
  the locations of `fail` and a Pauli error on the outputs. The weights sum to one. The error may
  depend on `κ`, but the outputs that can have an error do not. The faults are causal: a fault
  depends only on the outcomes in `κ` that are known before its location. This is what a
  distillation of `σ` needs (see `FTQCLean.FT.Tower.Magic.DistillTower`).
* `InjCircuit.tower_out_exact`: without failing locations and without faults next to the outputs,
  the output is that of the circuit without faults.

An injection encoder is not fault tolerant: a single fault in it makes the first location on its
qubit fail. So `fail` cannot be made small at these locations, whatever the number of levels.
Distillation has to follow.

## Restrictions

Clifford gates with feed-forward, and Pauli faults that are fixed in advance: they do not depend on
the outcomes. The waits of the physical qubits between their locations are not listed, so they have
no faults. The law of `fail` and `hit` for random faults is not proved here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2, 13.4 and 14.4 (Lemma 14.5, Procedure 14.1, Theorem 14.6);
*Fault-Tolerant Quantum Computation with Constant Overhead*, `arXiv:1310.2984v3`, Section 5. The
sources do not write out this statement for the output state.
-/

open Finset Matrix

open scoped ComplexOrder

namespace STower

open CSSTower HTower ATower MTower MInj OutCircuit OutCircuit.Flags

/-! ### Steps of one level -/

section Aux

variable {Out I R : Type}

/-- **Turning the waits outside the input into preparations does not change the output**, tested by
an operator on prepared qubits. -/
theorem Circuit.outValI_fixT (C : Circuit Out) {T : Finset C.Q} {S : Set C.Q} (hST : S ⊆ ↑T)
    (hC : PrepFirstH C.gates S C.prog) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault)
    {w : PV C.Q} (hw : ∀ q ∉ prepSet C.prog, w.2.1 q = false ∧ w.2.2 q = false) :
    (fixT C T).outValI ρ F w = C.outValI ρ F w := by
  refine eq_of_sum_chiR_eq fun a => ?_
  refine ((fixT C T).fourier_outValI ρ F w a).trans
    (Eq.trans ?_ (C.fourier_outValI ρ F w a).symm)
  exact congrArg (fun W => trace (ρ * pmatO W)) (sback_fixP_apply C.basis C.had C.ph C.dg a F w
    C.prog S T hST hC fun q _ h => hw q h).1

/-- The regions of the outputs when the waits outside the input are turned into preparations. -/
def OutRegions.fixT {C : Circuit Out} {o : I → C.Q} (R : OutRegions C o) (T : Finset C.Q)
    (hT : ∀ i, o i ∉ T) : OutRegions (MInj.fixT C T) o where
  reg := R.reg
  closed i := (R.closed i).fixP T
  disjoint := R.disjoint
  only i j y hy hr ho := by
    obtain ⟨x, hx, h1, h2⟩ := exists_mem_of_mem_fixP hy
    exact R.only i j x hx (h1 ▸ hr) (h2 ▸ ho)
  last := R.last
  last_mem := R.last_mem
  last_spec i := by
    obtain ⟨A, B, h1, h2, h3⟩ := R.last_spec i
    obtain ⟨A', B', e1, e2, e3⟩ := fixP_split (l := R.last i) h2 T A (Or.inr h3)
    exact ⟨A', B', e1.trans (congrArg _ h1), e2, e3.resolve_left (hT i)⟩
  plain := R.plain

/-- The regions of the outputs, after a program in front of the circuit. -/
def OutRegions.preCat {C : Circuit Out} {o : I → C.Q} (R : OutRegions C o) (E : Pre C.Q) :
    OutRegions (MInj.preCat C E) o where
  reg i := Sum.inr '' R.reg i
  closed i := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (List.pairwise_of_forall fun _ _ h => ?_),
      List.pairwise_map.2 ((R.closed i).imp fun h h1 h2 => ?_), fun x hx y _ h => ?_⟩
    · obtain ⟨_, -, h⟩ := h
      exact absurd h Sum.inr_ne_inl
    · obtain ⟨_, h1, h3⟩ := h1
      exact ⟨_, h (Sum.inr_injective h3 ▸ h1) h2, rfl⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, -, h⟩ := h
      exact absurd h Sum.inr_ne_inl
  disjoint i j h := (Set.disjoint_image_iff Sum.inr_injective).2 (R.disjoint i j h)
  only i j y hy hr ho := by
    obtain ⟨l, h1, h2⟩ := hr
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact absurd h2 Sum.inr_ne_inl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact R.only i j x hx (Sum.inr_injective h2 ▸ h1) ho
  last i := Sum.inr (R.last i)
  last_mem i := ⟨_, R.last_mem i, rfl⟩
  last_spec i := by
    obtain ⟨A, B, h1, h2, l, h3⟩ := R.last_spec i
    refine ⟨E.prog.map (fun x => (Sum.inl x.1, x.2)) ++ A.map (fun x => (Sum.inr x.1, x.2)),
      B.map (fun x => (Sum.inr x.1, x.2)), ?_, fun y hy => ?_,
      Sum.inr l, List.mem_append_right _ (List.mem_map.2 ⟨_, h3, rfl⟩)⟩
    · change _ = _ ++ C.prog.map (fun x => (Sum.inr x.1, x.2))
      rw [← h1]
      simp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact h2 x hx
  plain := R.plain

variable [Fintype R] [DecidableEq R]

/-- **`FT(C)` with injected inputs and decoded outputs acts on prepared qubits and on its
input.** -/
theorem prepFirstH_ift [Fintype I] [DecidableEq I] {C : Circuit Out} {o : I → C.Q}
    (Rg : OutRegions C o) (ι : R → C.Q) (hS : PrepFirstS (Set.range ι) C.prog) :
    PrepFirstH (ift C ι o).gates (Set.range (injQ C ι)) (ift C ι o).prog := by
  refine PrepFirstH.append (prepFirstH_map Sum.inl _ (PrepFirstH.of_prepFirst
    (prepFirst_epre _ fun r => ⟨r, rfl⟩) fun x _ q _ hh => ?_)) (prepFirstH_map Sum.inr _ ?_)
  · rcases hh with hh | hh
  · exact prepFirstH_dft Rg ((prepFirstH_sft_inj C ι hS).mono
      (Set.union_subset_union_right _ (prepSet_map _)))

/-- In the extended rectangle of a location without input, the errors of the encoders do not
appear. -/
theorem mem_of_mem_phiS {C : Circuit Out} {wl : R → C.L} {l : C.L} (hl : ∀ r, wl r ≠ l)
    {Φ : Finset ((R × Fin 18) ⊕ (sft C).L)} {s : (sft C).L}
    (hs : s ∈ (wir C.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) l fun _ => false)
    (h : s ∈ phiS C wl Φ) : Sum.inr s ∈ Φ := by
  rcases mem_phiS h with h | ⟨r, -, i, rfl⟩
  · exact h
  · have h1 := (wir C.nodup).mem_exRec.1 hs
    exact absurd (((wir C.nodup).inExRec_gad (Le := Bool × HLoc) (Lg := fun _ => HLoc) l _ (wl r)
      _).1 h1) (hl r)

end Aux

/-! ### Circuits with an input, outputs and feed-forward -/

/-- **A circuit with an input and outputs, whose gates depend on earlier logical outcomes.** The
input is on the qubits `ι r`, the outputs are the qubits `o i`. The logical record `κ` has one bit
for each `j : J`, known at the time `rJ j`. The gates chosen on `κ` are `had κ` and `ph κ`; the
flags of `C` itself are used only in `regs`. -/
structure InjCircuit (R I : Type) {J : Type} (rJ : J → ℕ) where
  /-- The circuit. -/
  C : Circuit Unit
  /-- The outputs. -/
  o : I → C.Q
  oinj : Function.Injective o
  /-- The regions of the outputs. -/
  regs : OutRegions C o
  /-- The qubits of the input. -/
  ι : R → C.Q
  inj : Function.Injective ι
  sep : ∀ i r, o i ≠ ι r
  /-- The first location on every qubit of the input. -/
  wl : R → C.L
  first : ∀ r, FirstOn (ι r) (wl r) C.prog
  /-- The Hadamard gates chosen on a logical record. -/
  had : (J → Bool) → C.L → Bool
  /-- The phase gates chosen on a logical record. -/
  ph : (J → Bool) → C.L → Bool
  /-- The logical record decoded from a record, with the gates chosen on the first argument. -/
  ro : (J → Bool) → (C.L → Bool) → J → Bool
  /-- The correction of the outputs. -/
  cor : (J → Bool) → (C.L → Bool) → (I → Bool) × (I → Bool)
  /-- The time of a location. -/
  rk : C.L → ℕ
  /-- The time at the end. -/
  top : ℕ
  le_top : ∀ l, rk l ≤ top
  /-- The locations act on the input or on prepared qubits, for every logical record. -/
  pf : ∀ κ, PrepFirstH (fun l => had κ l || ph κ l) (Set.range ι) C.prog
  /-- The first location on a qubit of the input is a plain wait. -/
  wlf : ∀ κ r, had κ (wl r) = false ∧ ph κ (wl r) = false
  minr : ∀ r l, rk (wl r) ≤ rk l
  /-- The last wait of an output is not a gate. -/
  plain : ∀ κ i, had κ (regs.last i) = false ∧ ph κ (regs.last i) = false
  sorted : C.prog.Pairwise fun x y => rk x.1 ≤ rk y.1
  flags : ∀ κ κ' s, (∀ j, rJ j < rk s → κ j = κ' j) → had κ s = had κ' s ∧ ph κ s = ph κ' s
  causal : CausalDec rJ rk ro

namespace InjCircuit

variable {R I J : Type} [Fintype R] {rJ : J → ℕ}

/-- The qubits of the input, as a finite set. -/
def regT (X : InjCircuit R I rJ) : Finset X.C.Q := univ.image X.ι

theorem range_subset (X : InjCircuit R I rJ) : Set.range X.ι ⊆ ↑X.regT := by
  rintro _ ⟨r, rfl⟩
  exact mem_coe.2 (mem_image_of_mem _ (mem_univ r))

theorem coe_regT (X : InjCircuit R I rJ) : (↑X.regT : Set X.C.Q) = Set.range X.ι := by
  ext q
  simp [regT]

theorem notMem_regT (X : InjCircuit R I rJ) (i : I) : X.o i ∉ X.regT := fun h => by
  obtain ⟨r, -, h⟩ := mem_image.1 h
  exact X.sep i r h.symm

/-- The circuit with the gates chosen on the logical record `κ`. -/
abbrev slice (X : InjCircuit R I rJ) (κ : J → Bool) : Circuit Unit :=
  reflag X.C (X.had κ) (X.ph κ) fun _ => ()

/-- The circuit with its waits on unprepared qubits, outside the input, turned into preparations. -/
abbrev fix (X : InjCircuit R I rJ) : Circuit Unit := fixT X.C X.regT

/-- `fix`, with the gates chosen on the logical record `κ`. -/
abbrev fixS (X : InjCircuit R I rJ) (κ : J → Bool) : Circuit Unit := fixT (X.slice κ) X.regT

theorem prepFirstS_fix (X : InjCircuit R I rJ) (κ : J → Bool) :
    PrepFirstS (Set.range X.ι) (X.fixS κ).prog := by
  have h := prepFirstS_fixP X.range_subset (X.pf κ).prepFirst
  rwa [X.coe_regT] at h

variable [DecidableEq R] [Fintype I] [DecidableEq I]

/-- The logical record of the circuit decoded from a record of the next level. -/
noncomputable def decN (X : InjCircuit R I rJ) (κ : J → Bool)
    (r : (ift X.fix X.ι X.o).L → Bool) : X.C.L → Bool :=
  decS (X.fixS κ) (r ∘ Sum.inr ∘ Sum.inl)

/-- The correction of the outputs computed at the next level. -/
noncomputable def corN (X : InjCircuit R I rJ) (κ : J → Bool)
    (r : (ift X.fix X.ι X.o).L → Bool) : (I → Bool) × (I → Bool) :=
  ((outCor (X.fixS κ) (r ∘ Sum.inr ∘ Sum.inl)).1 ∘ X.o,
    (outCor (X.fixS κ) (r ∘ Sum.inr ∘ Sum.inl)).2 ∘ X.o)

/-- **The next level**: the injection encoders on the blocks of the input, the Steane simulation
with the gates chosen on the logical record, and the decoders of the outputs. The input of the next
level is on the inputs of the encoders. -/
noncomputable def next (X : InjCircuit R I rJ) : InjCircuit R I rJ where
  C := ift X.fix X.ι X.o
  o := outN X.fix X.o
  oinj _ _ h := X.oinj (Sum.inl_injective (congrArg Prod.fst h))
  regs := ((X.regs.fixT X.regT X.notMem_regT).dft X.oinj).preCat (injPre X.fix X.ι)
  ι := injQ X.fix X.ι
  inj := injQ_injective X.inj
  sep i r h := X.sep i r (Sum.inl_injective (congrArg Prod.fst h))
  wl r := Sum.inl (r, 0)
  first r := ((firstOn_epre (dB_injective (C := X.fix) X.inj) r).map
    (Sum.inl (β := (dft X.fix X.o).L))).append _
  had κ := (ift (X.fixS κ) X.ι X.o).had
  ph κ := (ift (X.fixS κ) X.ι X.o).ph
  ro κ r := X.ro κ (X.decN κ r)
  cor κ r := X.corN κ r + X.cor κ (X.decN κ r)
  rk := Sum.elim (fun x => X.rk (X.wl x.1))
    (Sum.elim (fun s => X.rk (owner X.fix.prog s)) fun _ => X.top)
  top := X.top
  le_top s := by
    rcases s with x | s | s
    · exact X.le_top _
    · exact X.le_top _
    · exact le_rfl
  pf κ := prepFirstH_ift (C := X.fixS κ) (o := X.o)
    (OutRegions.fixT (C := X.slice κ)
      { reg := X.regs.reg
        closed := X.regs.closed
        disjoint := X.regs.disjoint
        only := X.regs.only
        last := X.regs.last
        last_mem := X.regs.last_mem
        last_spec := X.regs.last_spec
        plain := X.plain κ } X.regT X.notMem_regT) X.ι (X.prepFirstS_fix κ)
  wlf _ _ := ⟨rfl, rfl⟩
  minr r s := by
    rcases s with x | s | s
    · exact X.minr _ _
    · exact X.minr _ _
    · exact X.le_top _
  plain _ _ := ⟨rfl, rfl⟩
  sorted := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (List.pairwise_of_forall
      fun _ _ => X.minr _ _), List.pairwise_map.2 (List.pairwise_append.2
        ⟨List.pairwise_map.2 (pairwise_ftProg X.rk (pairwise_fixP X.rk X.regT X.sorted)),
          List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => le_rfl), fun x hx y hy => ?_⟩),
      fun x hx y hy => ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
      exact X.le_top _
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨⟨y | y, _⟩, -, rfl⟩ := List.mem_map.1 hy
      · exact X.minr _ _
      · exact X.le_top _
  flags κ κ' s h := by
    rcases s with s | s | s
    · exact ⟨rfl, rfl⟩
    · have h1 := X.flags κ κ' (owner X.fix.prog s) h
      exact ⟨ftHad_congr _ _ s h1.1, ftHad_congr _ _ s h1.2⟩
    · exact ⟨rfl, rfl⟩
  causal κ κ' r r' j hκ hr := by
    refine X.causal κ κ' _ _ j hκ fun t ht => ?_
    refine decRecS_causal X.fix.nodup X.rk (pairwise_fixP X.rk X.regT X.sorted) _ _ t
      (fun l hl => X.flags κ κ' l fun i hi => hκ i ?_) fun s hs => hr (.inr (.inl s)) ?_
    · exact lt_of_lt_of_le hi (hl.trans ht)
    · exact le_trans hs ht

theorem slice_next (X : InjCircuit R I rJ) (κ : J → Bool) :
    X.next.slice κ = ift (X.fixS κ) X.ι X.o := rfl

/-- **All levels of the tower.** -/
noncomputable def tower (X : InjCircuit R I rJ) : ℕ → InjCircuit R I rJ
  | 0 => X
  | k + 1 => (X.tower k).next

/-- **The size of the tower with injected magic states**: every level multiplies it by at most
`462`. The input counts as `|R|` locations. -/
theorem card_tower_le (X : InjCircuit R I rJ) : ∀ k, Fintype.card (X.tower k).C.L + Fintype.card R ≤
    462 ^ k * (Fintype.card X.C.L + Fintype.card R)
  | 0 => (one_mul _).ge
  | k + 1 => by
    have ih := card_tower_le X k
    have h1 : Fintype.card (X.tower (k + 1)).C.L = Fintype.card R * 18 +
        (Fintype.card (sft (X.tower k).fix).L + Fintype.card I * 12) := by
      change Fintype.card ((R × Fin 18) ⊕ ((sft (X.tower k).fix).L ⊕ (I × Fin 12))) = _
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h2 : Fintype.card I ≤ Fintype.card (X.tower k).C.L :=
      Fintype.card_le_of_injective (X.tower k).regs.last fun i j h => by
        by_contra hij
        exact Set.disjoint_left.1 ((X.tower k).regs.disjoint i j hij) ((X.tower k).regs.last_mem i)
          (h ▸ (X.tower k).regs.last_mem j)
    have h3 : Fintype.card (sft (X.tower k).fix).L ≤ 450 * Fintype.card (X.tower k).C.L :=
      card_sft_le (X.tower k).fix
    calc _ ≤ 462 * (Fintype.card (X.tower k).C.L + Fintype.card R) := by omega
      _ ≤ 462 * (462 ^ k * (Fintype.card X.C.L + Fintype.card R)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] in
/-- **A circuit with feed-forward and magic qubits, with outputs.** The logical record is the record
of the circuit itself. -/
def ofMagic {A : FCircuit Unit} (M : MagicIn A R) (o : I → A.C.Q) (oinj : Function.Injective o)
    (regs : OutRegions A.C o) (sep : ∀ i r, o i ≠ M.ι r)
    (plain : ∀ κ i, A.had κ (regs.last i) = false ∧ A.ph κ (regs.last i) = false)
    (cor : (A.C.L → Bool) → (I → Bool) × (I → Bool)) : InjCircuit R I A.rk where
  C := A.C
  o := o
  oinj := oinj
  regs := regs
  ι := M.ι
  inj := M.inj
  sep := sep
  wl := M.wl
  first := M.first
  had := A.had
  ph := A.ph
  ro _ r := r
  cor _ r := cor r
  rk := A.rk
  top := univ.sup A.rk
  le_top l := le_sup (mem_univ l)
  pf := M.pf
  wlf := M.wlf
  minr := M.minr
  plain := plain
  sorted := A.causal.sorted
  flags := A.causal.flags
  causal _ _ _ _ j _ h := h j le_rfl

/-! ### Failing locations -/

/-- The faults in the encoders and in the simulation, without the decoders of the outputs. -/
noncomputable def low (X : InjCircuit R I rJ) (Φ : Finset X.next.C.L) :
    Finset ((R × Fin 18) ⊕ (sft X.fix).L) :=
  Φ.preimage (Sum.map id Sum.inl) (Function.Injective.sumMap (fun _ _ h => h)
    Sum.inl_injective).injOn

theorem mem_low {X : InjCircuit R I rJ} {Φ : Finset X.next.C.L}
    {s : (R × Fin 18) ⊕ (sft X.fix).L} :
    s ∈ X.low Φ ↔ (Sum.map id Sum.inl s : (R × Fin 18) ⊕ (dft X.fix X.o).L) ∈ Φ := mem_preimage

/-- **The locations that fail for the faults `Φ` of the next level**: those with a bad extended
rectangle, where a fault of an encoder counts as faults of the first location on its qubit. -/
noncomputable def bad (X : InjCircuit R I rJ) (Φ : Finset X.next.C.L) : Finset X.C.L :=
  badX X.fix.nodup (phiS X.fix X.wl (X.low Φ))

/-- The locations next to the output `i`: the extended rectangle of its last wait, and its
decoder. -/
noncomputable def near (X : InjCircuit R I rJ) (i : I) : Finset X.next.C.L :=
  ((wir X.fix.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) (X.regs.last i)
      fun _ => false).image (fun s => (Sum.inr (Sum.inl s) : (R × Fin 18) ⊕ (dft X.fix X.o).L)) ∪
    univ.image fun n : Fin 12 => (Sum.inr (Sum.inr (i, n)) : (R × Fin 18) ⊕ (dft X.fix X.o).L)

/-- **The locations of the circuit that fail for the faults `Φ` of the level `k`.** -/
noncomputable def fail (X : InjCircuit R I rJ) : ∀ k, Finset (X.tower k).C.L → Finset X.C.L
  | 0, Φ => Φ
  | k + 1, Φ => X.fail k ((X.tower k).bad Φ)

/-- **Some level has a fault next to the output `i`.** -/
def hit (X : InjCircuit R I rJ) (i : I) : ∀ k, Finset (X.tower k).C.L → Prop
  | 0, _ => False
  | k + 1, Φ => ¬ Disjoint ((X.tower k).near i) Φ ∨ X.hit i k ((X.tower k).bad Φ)

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] in
/-- The last wait on an output is not the first location on a qubit of the input. -/
theorem wl_ne_last (X : InjCircuit R I rJ) (i : I) (r : R) : X.wl r ≠ X.regs.last i := fun h => by
  obtain ⟨A, B, h1, -⟩ := X.first r
  obtain ⟨A', B', h2, -⟩ := X.regs.last_spec i
  have m1 : (X.wl r, Op.wait (X.ι r)) ∈ X.C.prog := by rw [h1]; simp
  have m2 : (X.regs.last i, Op.wait (X.o i)) ∈ X.C.prog := by rw [← h2]; simp
  have h3 := List.inj_on_of_nodup_map X.C.nodup m1 m2 h
  exact X.sep i r (by injection (Prod.ext_iff.1 h3).2 with h4; exact h4.symm)

/-- An output without faults next to it is clean. -/
theorem cleanOut (X : InjCircuit R I rJ) (κ : J → Bool) {Φ : Finset X.next.C.L}
    {F : X.next.C.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) {i : I} (hi : Disjoint (X.near i) Φ) :
    CleanOut (X.fixS κ) X.o (phiS (X.fixS κ) X.wl (X.low Φ))
      (injF3 (X.fixS κ) X.ι X.o X.wl F) i := by
  have h1 : ∀ s ∈ (wir X.fix.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc)
      (X.regs.last i) (fun _ => false), s ∉ phiS X.fix X.wl (X.low Φ) := fun s hs h => by
    have h2 := mem_of_mem_phiS (C := X.fix) (X.wl_ne_last i) hs h
    exact disjoint_left.1 hi (mem_union_left _ (mem_image_of_mem _ hs)) (mem_low.1 h2)
  have h2 : ∀ s ∈ (wir X.fix.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc)
      (X.regs.last i) (fun _ => false), injF3 (X.fixS κ) X.ι X.o X.wl F (Sum.inl s) = 0 :=
    fun s hs => injF2_eq_zero (C := X.fixS κ) X.inj (Φ := X.low Φ) (fun t ht => by
      rcases t with t | t
      · exact hF (Sum.inl t) fun h => ht (mem_low.2 h)
      · exact hF (Sum.inr (Sum.inl t)) fun h => ht (mem_low.2 h)) s (h1 s hs)
  obtain ⟨A, B, e1, e2, -⟩ := (X.regs.fixT X.regT X.notMem_regT).last_spec i
  refine ⟨A, B, X.regs.last i, e1, e2, (X.plain κ i).1, (X.plain κ i).2, fun hb => ?_,
    fun g => h2 _ ?_, fun k hk _ a => h2 _ ?_, fun n => hF _ fun h => ?_⟩
  · obtain ⟨g, h3, -⟩ := (wir X.fix.nodup).exists_disjoint_witness_full (t := 1)
      (phiS X.fix X.wl (X.low Φ))
    obtain ⟨h4, h5⟩ := h3 (X.regs.last i) hb
    obtain ⟨h6, h7⟩ := mem_powersetCard.1 h4
    obtain ⟨s, hs⟩ := card_pos.1 (by rw [h7]; exact two_pos)
    exact h1 s (h6 hs) (h5 hs)
  · refine ((wir X.fix.nodup).mem_exRec (Lg := fun _ => HLoc)).2 ?_
    exact ((wir X.fix.nodup).inExRec_gad (Lg := fun _ => HLoc) _ _ _ g).2 rfl
  · refine ((wir X.fix.nodup).mem_exRec (Lg := fun _ => HLoc)).2 ?_
    exact ((wir X.fix.nodup).inExRec_ec _ _ k a).2 (Or.inl hk)
  · exact disjoint_left.1 hi (mem_union_right _ (mem_image_of_mem _ (mem_univ n))) h

/-! ### The output on one logical record -/

variable {σ : Matrix (R → F2) (R → F2) ℂ}

/-- **Faults that depend causally on the logical record**: the fault at a location depends only on
the outcomes that are known before it. -/
def CausalF (X : InjCircuit R I rJ) (F : (J → Bool) → X.C.L → Fault) : Prop :=
  ∀ κ κ' l, (∀ j, rJ j < X.rk l → κ j = κ' j) → F κ l = F κ' l

/-- **The faults of the circuit that simulate the faults `F κ` of the next level**, on the logical
record `κ` (`CFrame.injG`). -/
noncomputable def simF (X : InjCircuit R I rJ) (Φ : Finset X.next.C.L)
    (F : (J → Bool) → X.next.C.L → Fault) (κ : J → Bool) : X.C.L → Fault :=
  CFrame.injG (X.fixS κ) X.ι X.wl (X.low Φ)
    (Sum.elim (F κ ∘ Sum.inl) fun s => F κ (Sum.inr (Sum.inl s)))

theorem simF_eq_zero (X : InjCircuit R I rJ) {Φ : Finset X.next.C.L}
    (F : (J → Bool) → X.next.C.L → Fault) (κ : J → Bool) {l : X.C.L} (hl : l ∉ X.bad Φ) :
    X.simF Φ F κ l = 0 := ite_eq_right hl

/-- **The simulated faults are causal** if the faults of the next level are. -/
theorem CausalF.simF {X : InjCircuit R I rJ} {F : (J → Bool) → X.next.C.L → Fault}
    (hF : X.next.CausalF F) (Φ : Finset X.next.C.L) : X.CausalF (X.simF Φ F) := by
  intro κ κ' l h
  unfold InjCircuit.simF CFrame.injG
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  refine CFrame.simG_local X.rk (pairwise_fixP X.rk X.regT X.sorted) l
    (fun l' hl' => X.flags κ κ' l' fun i hi => h i (lt_of_lt_of_le hi hl')) fun s hs => ?_
  have h1 : F κ (Sum.inr (Sum.inl s)) = F κ' (Sum.inr (Sum.inl s)) :=
    hF κ κ' (Sum.inr (Sum.inl s)) fun i hi => h i (lt_of_lt_of_le hi hs)
  have h2 : F κ ∘ Sum.inl = F κ' ∘ Sum.inl := funext fun x =>
    hF κ κ' (Sum.inl x) fun i hi => h i (lt_of_lt_of_le hi (X.minr x.1 l))
  have h3 : injFr X.fix X.ι (Sum.elim (F κ ∘ Sum.inl) fun s => F κ (Sum.inr (Sum.inl s))) =
      injFr X.fix X.ι (Sum.elim (F κ' ∘ Sum.inl) fun s => F κ' (Sum.inr (Sum.inl s))) :=
    congrArg (fun f => frun (injPre X.fix X.ι).basis (fun _ => false) (fun _ => false) f
      (injPre X.fix X.ι).prog 0) h2
  unfold injF2
  refine congrArg₂ (· + ·) h1 (congrArg (fun Fr : PSt _ _ × PSt _ _ => (∑ k : R × Fin 7,
    Pi.single (gs X.fix.prog (X.wl k.1) (Sum.inr (false, k.2)))
      (mkF (Fr.1.v (dB X.fix (X.ι k.1), k.2)) (Fr.2.v (dB X.fix (X.ι k.1), k.2))) :
        (sft X.fix).L → Fault) s) h3)

/-- **One level on the logical record `κ`.** The sets `bad` and `near` do not depend on `κ`. -/
theorem slice_step (X : InjCircuit R I rJ) (hσ : IsDensity σ) (κ : J → Bool)
    {Φ : Finset X.next.C.L} {F : (J → Bool) → X.next.C.L → Fault}
    (hF : ∀ s, s ∉ Φ → F κ s = 0) :
    ∃ e : (I → Bool) × (I → Bool),
      (∀ i, Disjoint (X.near i) Φ → e.1 i = false ∧ e.2 i = false) ∧
      ∀ (a a' : I → Bool) (s : X.C.L → Bool),
        ∑ r : X.next.C.L → Bool, (if X.decN κ r = s then F2.sign ℂ (F2.ofBool (sgnI (X.corN κ r) a
          a')) else 0) *
          (X.next.slice κ).outValI (embed X.next.ι σ) (F κ) (opI X.next.o a a') r =
        F2.sign ℂ (F2.ofBool (sgnI e a a')) *
          (X.slice κ).outValI (embed X.ι σ) (X.simF Φ F κ) (opI X.o a a') s := by
  have hprep : ∀ i, X.o i ∈ prepSet X.C.prog := fun i => by
    obtain ⟨A, B, h1, -, h3⟩ := X.regs.last_spec i
    exact h1 ▸ prepSet_append_left h3
  obtain ⟨e, h2, h3⟩ := level_out_inj (C := X.fixS κ) X.inj (X.prepFirstS_fix κ)
    (wl := X.wl) (fun r => firstOn_fixP (mem_image_of_mem _ (mem_univ r)) (X.first r))
    (fun r => (X.wlf κ r).1) (fun r => (X.wlf κ r).2) hσ X.oinj (fun i => by
      obtain ⟨A, B, e1, -, -⟩ := (X.regs.fixT X.regT X.notMem_regT).last_spec i
      exact ⟨_, e1 ▸ List.mem_append_right _ List.mem_cons_self, List.mem_singleton_self _⟩)
    (Φ := X.low Φ) (F := F κ) fun t ht => by
      rcases t with t | t
      · exact hF (Sum.inl t) fun h => ht (mem_low.2 h)
      · exact hF (Sum.inr (Sum.inl t)) fun h => ht (mem_low.2 h)
  refine ⟨(e.1 ∘ X.o, e.2 ∘ X.o), fun i hi => h2 i (X.cleanOut κ hF hi), fun a a' s => ?_⟩
  have h4 := h3 (Function.extend X.o a fun _ => false) (Function.extend X.o a' fun _ => false)
    (fun q hq => ⟨Function.extend_apply' _ _ _ (by simpa using hq),
      Function.extend_apply' _ _ _ (by simpa using hq)⟩) s
  have h5 : ∀ e : (X.C.Q → Bool) × (X.C.Q → Bool), Circuit.errSign e (opI X.o a a') =
      sgnI (e.1 ∘ X.o, e.2 ∘ X.o) a a' := fun e =>
    congrArg₂ (· + ·) (dot_extend X.oinj _ _) (dot_extend X.oinj _ _)
  have h6 : (X.fixS κ).outValI (embed X.ι σ) (X.simF Φ F κ) (opI X.o a a') =
      (X.slice κ).outValI (embed X.ι σ) (X.simF Φ F κ) (opI X.o a a') :=
    (X.slice κ).outValI_fixT X.range_subset (X.pf κ) _ (X.simF Φ F κ) fun q hq => by
      have : ¬ ∃ i, X.o i = q := fun ⟨i, hi⟩ => hq (hi ▸ hprep i)
      exact ⟨Function.extend_apply' a (fun _ => false) q this,
        Function.extend_apply' a' (fun _ => false) q this⟩
  rw [outOp_extend (C := X.fixS κ) X.oinj] at h4
  refine Eq.trans (sum_congr rfl fun r _ => ?_) (h4.trans
    (congrArg₂ (· * ·) (congrArg (fun x => (F2.sign ℂ (F2.ofBool x) : ℂ)) (h5 e)) (congrFun h6 s)))
  exact congrArg (· * _) (congrArg (fun x => if X.decN κ r =
    s then (F2.sign ℂ (F2.ofBool x) : ℂ) else 0)
    (h5 (outCor (X.fixS κ) (r ∘ Sum.inr ∘ Sum.inl))).symm)

/-- **The outputs of the tower on every logical record `κ`.** If the faults of the tower depend
causally on `κ`, so do the faults `G` of the circuit. -/
theorem slice_out [Fintype J] (X : InjCircuit R I rJ) (hσ : IsDensity σ) (k : ℕ) :
    ∀ {Φ : Finset (X.tower k).C.L} {F : (J → Bool) → (X.tower k).C.L → Fault},
    (∀ κ s, s ∉ Φ → F κ s = 0) → (X.tower k).CausalF F →
    ∃ (G : (J → Bool) → X.C.L → Fault) (e : (J → Bool) → (I → Bool) × (I → Bool)),
      (∀ κ l, l ∉ X.fail k Φ → G κ l = 0) ∧ X.CausalF G ∧
      (∀ κ i, ¬ X.hit i k Φ → (e κ).1 i = false ∧ (e κ).2 i = false) ∧
      ∀ (κ : J → Bool) (a a' : I → Bool),
        ∑ r, (if (X.tower k).ro κ r = κ then F2.sign ℂ (F2.ofBool (sgnI ((X.tower k).cor κ r) a a'))
          else 0) *
          ((X.tower k).slice κ).outValI (embed (X.tower k).ι σ) (F κ) (opI (X.tower k).o a a') r =
        F2.sign ℂ (F2.ofBool (sgnI (e κ) a a')) *
          ∑ s, (if X.ro κ s = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ s) a a')) else 0) *
            (X.slice κ).outValI (embed X.ι σ) (G κ) (opI X.o a a') s := by
  induction k with
  | zero =>
    intro Φ F hF hc
    refine ⟨F, 0, hF, hc, fun _ _ _ => ⟨rfl, rfl⟩, fun κ a a' => ?_⟩
    rw [Pi.zero_apply, sgnI_zero_left]
    exact (one_mul _).symm
  | succ k ih =>
    intro Φ F hF hc
    choose e₁ h2 h3 using fun κ => (X.tower k).slice_step hσ κ (Φ := Φ) (F := F) (hF κ)
    obtain ⟨G, e, h4, h0, h5, h6⟩ := ih (Φ := (X.tower k).bad Φ) (F := (X.tower k).simF Φ F)
      (fun κ _ hl => (X.tower k).simF_eq_zero F κ hl) (hc.simF Φ)
    refine ⟨G, e₁ + e, h4, h0, fun κ i hi => ?_, fun κ a a' => ?_⟩
    · obtain ⟨x1, x2⟩ := h2 κ i (not_not.1 fun h => hi (Or.inl h))
      obtain ⟨y1, y2⟩ := h5 κ i fun h => hi (Or.inr h)
      exact ⟨(congrArg₂ (· + ·) x1 y1).trans rfl, (congrArg₂ (· + ·) x2 y2).trans rfl⟩
    · let g : ((X.tower k).C.L → Bool) → ℂ := fun r₁ =>
        if (X.tower k).ro κ r₁ = κ then F2.sign ℂ (F2.ofBool (sgnI ((X.tower k).cor κ r₁) a a'))
          else 0
      have h7 := sum_records ((X.tower k).decN κ)
        (fun r => sgnI ((X.tower k).corN κ r) a a') (h3 κ a a') g
      rw [Pi.add_apply, sgnI_add, bf_add, F2.sign_add, mul_assoc, ← h6 κ a a']
      refine Eq.trans (sum_congr rfl fun r _ => ?_) h7
      rw [← mul_assoc]
      refine congrArg (· * _) ?_
      change (if (X.tower k).ro κ ((X.tower k).decN κ r) = κ then
        F2.sign ℂ (F2.ofBool (sgnI ((X.tower k).corN κ r + (X.tower k).cor κ ((X.tower k).decN κ r))
          a a'))
          else 0) = g _ * _
      simp only [g]
      split_ifs
      · rw [sgnI_add, bf_add, F2.sign_add, mul_comm]
      · rw [zero_mul]

/-! ### The output with the controller -/

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] in
/-- Without a Pauli operator on the outputs, the output on a record is its probability. -/
theorem re_outValI_zero (X : InjCircuit R I rJ) (κ : J → Bool)
    (ρ : Matrix (X.C.Q → F2) (X.C.Q → F2) ℂ) (F : X.C.L → Fault) (r : X.C.L → Bool) :
    ((X.slice κ).outValI ρ F (opI X.o 0 0) r).re = recDistI (X.slice κ) ρ F r :=
  (congrArg (fun v => ((X.slice κ).outValI ρ F v r).re) (opI_zero X.oinj)).trans
    ((X.slice κ).re_outValI_one ρ F r)

section Controller

variable [Finite J] (X : InjCircuit R I rJ)

/-- The logical record that the controller decodes, in the order of time. -/
noncomputable def dec (r : X.C.L → Bool) : J → Bool := X.causal.dec r

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] in
/-- The gates that the controller applies depend only on earlier outcomes. -/
theorem causal_dec : Causal X.C (fun r => X.had (X.dec r)) (fun r => X.ph (X.dec r)) X.rk where
  sorted := X.sorted
  flags _ _ s h := X.flags _ _ s fun j hj =>
    X.causal.dec_congr j fun t ht => h t (lt_of_le_of_lt ht hj)

variable (σ) in
/-- **The output of the circuit with the controller** on the record `r`, for the input `σ` and the
faults `F`, corrected as the record says, and tested by the Pauli operator with the words `a`,
`a'`. -/
noncomputable def physVal (F : X.C.L → Fault) (a a' : I → Bool) (r : X.C.L → Bool) : ℂ :=
  F2.sign ℂ (F2.ofBool (sgnI (X.cor (X.dec r) r) a a')) *
    (X.slice (X.dec r)).outValI (embed X.ι σ) F (opI X.o a a') r

omit [DecidableEq I] in
/-- **The outcomes of the circuit with the controller have total probability one.** -/
theorem re_sum_physVal (hσ : IsDensity σ) (F : X.C.L → Fault) :
    (∑ r, X.physVal σ F 0 0 r).re = 1 := by
  have h := sum_adaptive_recDistI X.C _ _ (embed X.ι σ) F X.rk X.causal_dec fun _ => ()
  rw [(isDensity_embed X.inj hσ).trace_eq, Complex.one_re] at h
  rw [Complex.re_sum, ← h]
  refine sum_congr rfl fun r _ => ?_
  rw [physVal, sgnI_zero_right]
  exact (congrArg Complex.re (one_mul _)).trans (X.re_outValI_zero _ _ F r)

omit [DecidableEq I] in
/-- The sum over the records, sorted by the logical record that the controller decodes. -/
theorem sum_physVal_eq [Fintype J] [DecidableEq J] (F : X.C.L → Fault) (a a' : I → Bool) :
    ∑ r, X.physVal σ F a a' r = ∑ κ, ∑ r,
      (if X.ro κ r = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ r) a a')) else 0) *
        (X.slice κ).outValI (embed X.ι σ) F (opI X.o a a') r := by
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [X.causal.eq_iff, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end Controller

/-- **The output state of the tower with injected inputs and feed-forward.** For every fault path
`F` in `Φ` on the level `k` of the tower, there are for every logical record `κ` faults `G κ` of the
circuit and a Pauli error `e κ` of the outputs such that the output of the tower, corrected as its
record says, is the mixture over `κ` of the outputs of the circuit on the input `σ` and the record
`κ`, with the faults `G κ` and the error `e κ`. The weights of `κ` sum to one. The faults `G κ` are
at the locations of `fail`, and the error of the output `i` is zero unless `hit i`: the places that
can have a fault or an error do not depend on `κ`. The fault at a location depends only on the
outcomes in `κ` that are known before it. In particular the faults on the input do not depend on
`κ` if no outcome is known before them. This is needed for a distillation. -/
theorem tower_out [Fintype J] [DecidableEq J] (X : InjCircuit R I rJ) (hσ : IsDensity σ) (k : ℕ)
    {Φ : Finset (X.tower k).C.L} {F : (X.tower k).C.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : (J → Bool) → X.C.L → Fault) (e : (J → Bool) → (I → Bool) × (I → Bool)),
      (∀ κ l, l ∉ X.fail k Φ → G κ l = 0) ∧ X.CausalF G ∧
      (∀ κ i, ¬ X.hit i k Φ → (e κ).1 i = false ∧ (e κ).2 i = false) ∧
      (∑ κ, ∑ s, (if X.ro κ s = κ then recDistI (X.slice κ) (embed X.ι σ) (G κ) s else 0) = 1) ∧
      ∀ a a' : I → Bool, ∑ r, (X.tower k).physVal σ F a a' r =
        ∑ κ, F2.sign ℂ (F2.ofBool (sgnI (e κ) a a')) *
          ∑ s, (if X.ro κ s = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ s) a a')) else 0) *
            (X.slice κ).outValI (embed X.ι σ) (G κ) (opI X.o a a') s := by
  obtain ⟨G, e, h1, h0, h2, h3⟩ := X.slice_out hσ k (F := fun _ => F) (fun _ => hF)
    fun _ _ _ _ => rfl
  have h4 : ∀ a a' : I → Bool, ∑ r, (X.tower k).physVal σ F a a' r = _ := fun a a' =>
    ((X.tower k).sum_physVal_eq F a a').trans (sum_congr rfl fun κ _ => h3 κ a a')
  refine ⟨G, e, h1, h0, h2, ?_, h4⟩
  rw [← (X.tower k).re_sum_physVal hσ F, h4 0 0, Complex.re_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [sgnI_zero_right]
  refine Eq.trans ?_ (congrArg Complex.re (one_mul _)).symm
  rw [Complex.re_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sgnI_zero_right]
  split_ifs
  · exact ((congrArg Complex.re (one_mul _)).trans (X.re_outValI_zero κ _ (G κ) s)).symm
  · rw [zero_mul, Complex.zero_re]

/-- **The output is exact unless a location fails or a fault is next to an output.** -/
theorem tower_out_exact [Finite J] (X : InjCircuit R I rJ) (hσ : IsDensity σ) (k : ℕ)
    {Φ : Finset (X.tower k).C.L} {F : (X.tower k).C.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0)
    (hc : X.fail k Φ = ∅) (hw : ∀ i, ¬ X.hit i k Φ) (a a' : I → Bool) :
    ∑ r, (X.tower k).physVal σ F a a' r = ∑ s, X.physVal σ 0 a a' s := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨G, e, h1, -, h2, -, h3⟩ := X.tower_out hσ k hF
  rw [h3, X.sum_physVal_eq 0 a a']
  refine sum_congr rfl fun κ _ => ?_
  have h4 : e κ = 0 := Prod.ext (funext fun i => (h2 κ i (hw i)).1)
    (funext fun i => (h2 κ i (hw i)).2)
  have h5 : G κ = 0 := funext fun l => h1 κ l (hc ▸ notMem_empty l)
  rw [h4, h5, sgnI_zero_left]
  exact one_mul _

end InjCircuit

end STower
