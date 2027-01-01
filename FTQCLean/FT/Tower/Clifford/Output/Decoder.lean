/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.Output.Frame

/-!
# Decoding the output of the Steane simulation

A factory of ancillas runs on a code and must deliver bare qubits. This file adds to the
simulation `FT(C)` of a Clifford circuit `C` the decoding circuit of the Steane code on the block of
every output of `C`, and proves the simulation theorem for the quantum state of the outputs.

The decoding circuit of a block is eleven `CNOT`s and a wait. It measures nothing: the error
correction of `FT(C)` has already measured the syndromes, and the correction is computed from them.
The logical qubit ends on the qubit `2` of the block; the other six qubits are discarded, since only
operators on the outputs are tested.

## Main statements

* `STower.postCat`, `STower.outVal_postCat`: a circuit followed by a measurement-free program, and
  its output.
* `STower.dec_back`: the decoding circuit decodes, checked in the Heisenberg picture.
* `STower.dft`: `FT(C)` followed by the decoders of the outputs.
* `STower.push_outVal`: the ideal output of `FT(C)`, on the records that decode to `s`, is the ideal
  output of `C` on the record `s`.
* `STower.level_out` (**one level of the simulation with decoded outputs**): for all Pauli faults
  fixed in advance there are faults `G` of `C`, zero at the good locations, such that the outputs,
  corrected from the record, are those of `C` with the faults `G`, up to a Pauli error that is zero
  on every clean output (`STower.CleanOut`).

## Restrictions

Clifford circuits, the Steane code, Pauli faults fixed in advance. One level only: the recursion
over the levels, and the law of the errors under local stochastic noise, are in
`FTQCLean.FT.Tower.Clifford.Output.Tower`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 5 (the ancillas are prepared on a concatenated code and decoded level
by level); D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Lemma 14.5 and Procedure 14.1. The sources do not write out this statement.
-/
open Finset Matrix
namespace STower
open CSSTower HTower MInj

section PostCat
variable {Out : Type}

/-- **A circuit followed by a measurement-free program** `E` on its qubits. -/
abbrev postCat (S : STower.Circuit Out) (E : Pre S.Q) : STower.Circuit Out where
  Q := S.Q
  L := S.L ⊕ E.Lp
  prog := S.prog.map (fun x => (Sum.inl x.1, x.2)) ++ E.prog.map (fun x => (Sum.inr x.1, x.2))
  nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_map, show (Prod.fst ∘ fun x : S.L × Op S.Q => ((Sum.inl x.1 : S.L ⊕ E.Lp),
        x.2)) = Sum.inl ∘ Prod.fst from rfl, ← List.map_map]
      exact S.nodup.map Sum.inl_injective
    · rw [List.map_map, show (Prod.fst ∘ fun x : E.Lp × Op S.Q => ((Sum.inr x.1 : S.L ⊕ E.Lp),
        x.2)) = Sum.inr ∘ Prod.fst from rfl, ← List.map_map]
      exact E.nodup.map Sum.inr_injective
    intro a ha b hb
    simp only [List.map_map, List.mem_map, Function.comp_apply] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, rfl⟩ := hb
    simp
  complete := by
    intro l
    rcases l with l | l
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (S.complete l)
      exact List.mem_map.mpr ⟨(Sum.inl x.1, x.2), List.mem_append_left _
        (List.mem_map_of_mem hx), rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (E.complete l)
      exact List.mem_map.mpr ⟨(Sum.inr x.1, x.2), List.mem_append_right _
        (List.mem_map_of_mem hx), rfl⟩
  basis := Sum.elim S.basis E.basis
  readout := fun r => S.readout (r ∘ Sum.inl)
  had := Sum.elim S.had fun _ => false
  ph := Sum.elim S.ph fun _ => false
  dg := Sum.elim S.dg fun _ => false

/-- **The output after a measurement-free program**: on the records of the circuit, the output
before the program, tested by the operator pulled back, with the sign of the faults of the
program. -/
theorem outVal_postCat (S : STower.Circuit Out) (E : Pre S.Q) (F : (postCat S E).L → Fault)
    {w w' : PV S.Q} (hw : E.back 0 (some w) = some w') :
    (postCat S E).outVal F w = fun r => if r ∘ Sum.inr = 0 then
      F2.sign ℂ (F2.ofBool (spair (frun E.basis (fun _ => false) (fun _ => false) (F ∘ Sum.inr)
        E.prog 0) w)) *
        S.outVal (F ∘ Sum.inl) w' (r ∘ Sum.inl) else 0 := by
  refine eq_of_sum_chiR_eq fun a => ?_
  rw [(postCat S E).fourier_outVal]
  have h1 : sback (postCat S E).basis (postCat S E).had (postCat S E).ph (postCat S E).dg a F
      (postCat S E).prog (some w) = sback S.basis S.had S.ph S.dg (a ∘ Sum.inl) (F ∘ Sum.inl)
        S.prog (E.back (F ∘ Sum.inr) (some w)) := by
    rw [show (postCat S E).prog = S.prog.map (fun x => ((Sum.inl x.1 : S.L ⊕ E.Lp), x.2)) ++
      E.prog.map (fun x => ((Sum.inr x.1 : S.L ⊕ E.Lp), x.2)) from rfl, sback_append,
      sback_map_fst, sback_map_fst]
    exact congrArg _ (sback_char E.noMeas _ _ _ _ _ _ _ _)
  rw [h1, E.back_frame, hw]
  rw [sback_addPh, pmatO_addPh, phaseChar_sgn4, Matrix.smul_apply, smul_eq_mul,
    ← S.fourier_outVal, mul_sum]
  rw [← (Equiv.sumArrowEquivProdArrow S.L E.Lp Bool).symm.sum_comp, Fintype.sum_prod_type_right]
  rw [sum_eq_single (0 : E.Lp → Bool)]
  · refine sum_congr rfl fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow S.L E.Lp Bool).symm (r, 0)) ∘ Sum.inr = 0 := by
      funext l; rfl
    have e2 : ((Equiv.sumArrowEquivProdArrow S.L E.Lp Bool).symm (r, 0)) ∘ Sum.inl = r := by
      funext l; rfl
    have e3 : chiR a ((Equiv.sumArrowEquivProdArrow S.L E.Lp Bool).symm (r, 0)) =
        chiR (a ∘ Sum.inl) r := by
      unfold chiR
      rw [Fintype.prod_sum_type]
      simp
    simp only [e1, e2, e3, ↓reduceIte]
    ring
  · intro b _ hb
    refine sum_eq_zero fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow S.L E.Lp Bool).symm (r, b)) ∘ Sum.inr = b := by
      funext l; rfl
    simp [e1, hb]
  · simp

end PostCat

/-! ### The decoder of one block -/

section Decoder

/-- **The decoding circuit of the Steane code** on a block of seven qubits: eleven `CNOT`s, and a
wait on the qubit `2`, which carries the logical qubit. -/
def decProg : List (Fin 12 × Op (Fin 7)) :=
  [(0, .cnot 0 2 (by decide)), (1, .cnot 0 4 (by decide)), (2, .cnot 0 6 (by decide)),
   (3, .cnot 1 2 (by decide)), (4, .cnot 1 5 (by decide)), (5, .cnot 1 6 (by decide)),
   (6, .cnot 3 4 (by decide)), (7, .cnot 3 5 (by decide)), (8, .cnot 3 6 (by decide)),
   (9, .cnot 2 4 (by decide)), (10, .cnot 2 5 (by decide)), (11, .wait 2)]

theorem decProg_noMeas : NoMeas decProg := by
  unfold NoMeas
  decide

theorem decProg_nodup : (decProg.map Prod.fst).Nodup := by decide

theorem decProg_complete : ∀ k : Fin 12, k ∈ decProg.map Prod.fst := by decide

/-- The `X` word of the logical operator read on the qubit `2` after the decoder. -/
def decU : W7 := ![false, false, true, false, true, true, false]

/-- The `Z` word of the logical operator read on the qubit `2` after the decoder. -/
def decV : W7 := ![true, true, true, false, false, false, false]

/-- The indicator of the qubit `2`. -/
def at2 : W7 := ![false, false, true, false, false, false, false]

/-- **The decoder decodes**: pulled back through the decoder, the Pauli operator `X^a Z^b` of the
qubit `2` is the logical operator `X^a Z^b` of the block. -/
theorem dec_back : ∀ a b : Bool,
    sback (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) 0 0 decProg
      (some (0, fun i => a && at2 i, fun i => b && at2 i)) =
        some (0, fun i => a && decU i, fun i => b && decV i) := by
  decide +kernel

/-- `decU` and its multiples are codewords, of parity `a`. -/
theorem decU_syn : ∀ a : Bool, syn (fun i => a && decU i) = 0 ∧ par (fun i => a && decU i) = a := by
  decide

/-- `decV` and its multiples are codewords, of parity `a`. -/
theorem decV_syn : ∀ a : Bool, syn (fun i => a && decV i) = 0 ∧ par (fun i => a && decV i) = a := by
  decide

end Decoder

section Post

variable {R B : Type}

/-- The decoder of the block `ι r`, with the labels `(r, k)`. -/
def dblock (ι : R → B) (r : R) : List ((R × Fin 12) × Op (B × Fin 7)) :=
  (decProg.map fun x => (x.1, mapOp7 (ι r) x.2)).map fun x => ((r, x.1), x.2)

theorem map_fst_dblock (ι : R → B) (r : R) :
    (dblock ι r).map Prod.fst = (decProg.map Prod.fst).map fun k => (r, k) := by
  simp [dblock, List.map_map, Function.comp_def]

theorem mem_dblock {ι : R → B} {r : R} {y : (R × Fin 12) × Op (B × Fin 7)}
    (hy : y ∈ dblock ι r) : ∃ x ∈ decProg, y = ((r, x.1), mapOp7 (ι r) x.2) := by
  simp only [dblock, List.map_map, List.mem_map, Function.comp_apply] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hx, rfl⟩

/-- **The decoder of the blocks `ι r`**, one after another. -/
noncomputable def decPost [Fintype R] [DecidableEq R] (ι : R → B) : Pre (B × Fin 7) where
  Lp := R × Fin 12
  prog := (Finset.univ : Finset R).toList.flatMap (dblock ι)
  nodup := by
    rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨fun r _ => ?_, ?_⟩
    · rw [map_fst_dblock]
      exact decProg_nodup.map fun a b h => by simpa using h
    · refine (Finset.nodup_toList _).pairwise_of_forall_ne fun r _ r' _ hne => ?_
      refine List.disjoint_left.mpr fun x hx hx' => ?_
      dsimp only at hx hx'
      rw [map_fst_dblock] at hx hx'
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k', -, he⟩ := List.mem_map.mp hx'
      exact hne (congrArg Prod.fst he).symm
  complete := fun x => by
    rw [List.map_flatMap, List.mem_flatMap]
    exact ⟨x.1, Finset.mem_toList.mpr (Finset.mem_univ _), by
      rw [map_fst_dblock]; exact List.mem_map.mpr ⟨x.2, decProg_complete x.2, rfl⟩⟩
  basis _ := false
  noMeas := by
    intro y hy
    obtain ⟨r, -, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_dblock hy
    rw [isMeas_mapOp7]
    exact decProg_noMeas x hx

/-- The word `W` on every block `b` with `A b`. -/
def lay (W : W7) (A : B → Bool) : B × Fin 7 → Bool :=
  fun z => A z.1 && W z.2

theorem back_dblock [Fintype B] [DecidableEq B] (ι : R → B) (r : R) (U V : B × Fin 7 → Bool)
    (a b : Bool) (hU : ∀ i, U (ι r, i) = (a && at2 i)) (hV : ∀ i, V (ι r, i) = (b && at2 i)) :
    sback (fun _ : R × Fin 12 => false) (fun _ => false) (fun _ => false)
        (fun _ => false) 0 0 (dblock ι r) (some (0, U, V)) =
      some (0, patch (ι r) U fun i => a && decU i, patch (ι r) V fun i => b && decV i) := by
  have h1 : sback (fun _ : R × Fin 12 => false) (fun _ => false) (fun _ => false)
      (fun _ => false) 0 0 (dblock ι r) (some (0, U, V)) =
      sback (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) 0 0
        (decProg.map fun x => (x.1, mapOp7 (ι r) x.2)) (some (0, U, V)) :=
    sback_map_fst _ _ _ _ _ _ _ _ _
  rw [h1, sback_mapOp7, funext hU, funext hV, dec_back]
  rfl

/-- **The decoder of the output blocks, in the Heisenberg picture**: the operator on the qubits `2`
of the blocks becomes the logical operator of the blocks. -/
theorem decPost_back [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B] {ι : R → B}
    (hι : Function.Injective ι) {A A' : B → Bool} (hA : ∀ b, (∀ r, ι r ≠ b) → A b = false)
    (hA' : ∀ b, (∀ r, ι r ≠ b) → A' b = false) :
    (decPost ι).back 0 (some (0, lay at2 A, lay at2 A')) = some (0, lay decU A, lay decV A') := by
  have key : ∀ l : List R, l.Nodup → l.foldr (fun r W => sback (fun _ : R × Fin 12 => false)
      (fun _ => false) (fun _ => false) (fun _ => false) 0 0 (dblock ι r) W)
        (some (0, lay at2 A, lay at2 A')) =
      some (0, fun z => A z.1 && (if z.1 ∈ l.map ι then decU z.2 else at2 z.2),
        fun z => A' z.1 && (if z.1 ∈ l.map ι then decV z.2 else at2 z.2)) := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.foldr_nil, List.map_nil, List.not_mem_nil, ↓reduceIte]
      rfl
    | cons r l ih =>
      have hr : ι r ∉ l.map ι := fun h => by
        obtain ⟨r', hr', he⟩ := List.mem_map.mp h
        exact (List.nodup_cons.mp hl).1 (hι he ▸ hr')
      rw [List.foldr_cons, ih (List.nodup_cons.mp hl).2,
        back_dblock ι r _ _ (A (ι r)) (A' (ι r)) (fun i => by simp only [hr, ↓reduceIte])
          (fun i => by simp only [hr, ↓reduceIte])]
      congr 3 <;> funext z <;> unfold patch <;> by_cases h : z.1 = ι r <;> simp [h]
  unfold Pre.back
  refine (sback_flatMap _ _ _ _ _ _ _ (dblock ι) _).trans
    ((key _ (Finset.nodup_toList _)).trans ?_)
  congr 3 <;> funext z <;> by_cases h : ∃ r, ι r = z.1
  · simp [lay, h]
  · simp [lay, hA z.1 (fun r hr => h ⟨r, hr⟩)]
  · simp [lay, h]
  · simp [lay, hA' z.1 (fun r hr => h ⟨r, hr⟩)]

/-- **The Pauli frame of the decoder is confined to the blocks with a fault.** -/
theorem decPost_frame [Fintype R] [DecidableEq R] [DecidableEq B] {ι : R → B}
    (hι : Function.Injective ι) (Fp : R × Fin 12 → Fault)
    (z : B × Fin 7) (hz : ∀ r, z.1 = ι r → ∀ k, Fp (r, k) = 0) :
    (frun (decPost ι).basis (fun _ => false) (fun _ => false) Fp (decPost ι).prog 0).1.v z =
        false ∧
      (frun (decPost ι).basis (fun _ => false) (fun _ => false) Fp (decPost ι).prog 0).2.v z =
        false := by
  refine frun_zero (decPost ι).noMeas {z | ∀ r, z.1 = ι r → ∀ k, Fp (r, k) = 0} _ Fp ?_ 0
    (fun _ _ => ⟨rfl, rfl⟩) z hz
  intro y hy
  obtain ⟨r, -, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨x, -, rfl⟩ := mem_dblock hy
  by_cases hr : ∀ k, Fp (r, k) = 0
  · refine Or.inr ⟨fun z' hz' r' hr' => ?_, hr x.1⟩
    rw [supp_mapOp7 _ _ hz'] at hr'
    rw [hι hr'] at hr
    exact hr
  · exact Or.inl fun z' hz' hm => hr (hm r (supp_mapOp7 _ _ hz'))

end Post

section Support

variable {Out : Type} (C : STower.Circuit Out)

/-- **A record of probability zero has no output.** -/
theorem _root_.STower.Circuit.outVal_eq_zero (F : C.L → Fault) (w : PV C.Q) {r : C.L → Bool}
    (h : C.recDist F r = 0) : C.outVal F w r = 0 := by
  refine sum_eq_zero fun m _ => ?_
  split_ifs with hm
  · have h1 := (sum_eq_zero_iff_of_nonneg fun m _ => by
      split_ifs <;> simp [C.branchProb_nonneg]).1 h m (mem_univ m)
    rw [ite_eq_left hm] at h1
    have h2 : ∀ u, C.krausOf F m u 0 = 0 := fun u => Complex.normSq_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun u _ => Complex.normSq_nonneg _).1 h1 u (mem_univ u))
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun u _ => by rw [h2 u, mul_zero]
  · rfl

/-- **Trivial faults do not change the output.** -/
theorem _root_.STower.Circuit.outVal_gauge (w : PV C.Q) (F : C.L → Fault) (x : C.L → Bool)
    (op : C.L → Op C.Q) (hop : ∀ y ∈ C.prog, op y.1 = y.2) :
    C.outVal (fun l => F l + gaugeF (C.basis l) (op l) (x l)) w = C.outVal F w := by
  refine eq_of_sum_chiR_eq fun a => ?_
  rw [C.fourier_outVal, C.fourier_outVal]
  exact congrArg (fun W => pmatO W 0 0) (sback_congr C.basis C.had C.ph C.dg a (fun y hy w => by
    rw [hop y hy]
    exact sstep_gauge _ _ _ _ _ _ _ _ _) _)

end Support

/-- The words `A` on the first summand of the blocks, and zero elsewhere. -/
def dbl {Q B' : Type} (A : Q → Bool) : Q ⊕ B' → Bool := Sum.elim A fun _ => false

theorem dot_lay {Q B' : Type} [Fintype Q] [Fintype B'] (x : (Q ⊕ B') × Fin 7 → Bool) (W : W7)
    (A : Q → Bool) :
    x ⬝ᵥ lay W (dbl A) = (fun q => (fun i => x (Sum.inl q, i)) ⬝ᵥ W) ⬝ᵥ A := by
  simp only [dotProduct]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have h : ∀ b : B', ∑ i, x (Sum.inr b, i) * lay W (dbl A) (Sum.inr b, i) = 0 := fun b =>
    sum_eq_zero fun i _ => by simp [lay, dbl]; rfl
  rw [sum_congr rfl fun b _ => h b, sum_const_zero, add_zero]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [lay, dbl, Sum.elim_inl]
  cases x (Sum.inl q, i) <;> cases A q <;> cases W i <;> rfl

theorem sum_sum_records {L K : Type} [Fintype L] [Fintype K] [DecidableEq L] [DecidableEq K]
    (g h : (L → Bool) → ℂ) : (∑ r : L ⊕ K → Bool, g (r ∘ Sum.inl) *
      (if r ∘ Sum.inr = 0 then h (r ∘ Sum.inl) else 0)) = ∑ r, g r * h r := by
  rw [← (Equiv.sumArrowEquivProdArrow L K Bool).symm.sum_comp, Fintype.sum_prod_type_right,
    sum_eq_single (0 : K → Bool)]
  · refine sum_congr rfl fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow L K Bool).symm (r, 0)) ∘ Sum.inr = 0 := by
      funext l; rfl
    have e2 : ((Equiv.sumArrowEquivProdArrow L K Bool).symm (r, 0)) ∘ Sum.inl = r := by
      funext l; rfl
    simp only [e1, e2, ↓reduceIte]
  · intro b _ hb
    refine sum_eq_zero fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow L K Bool).symm (r, b)) ∘ Sum.inr = b := by
      funext l; rfl
    simp [e1, hb]
  · simp

/-- **Sums over the records of a circuit followed by a measurement-free program.** -/
theorem sum_outVal_postCat {Out : Type} (S : STower.Circuit Out) (E : Pre S.Q)
    (F : (postCat S E).L → Fault) {w w' : PV S.Q} (hw : E.back 0 (some w) = some w')
    (g : (S.L → Bool) → ℂ) :
    ∑ r, g (r ∘ Sum.inl) * (postCat S E).outVal F w r = ∑ ρ, g ρ *
      (F2.sign ℂ (F2.ofBool (spair (frun E.basis (fun _ => false) (fun _ => false) (F ∘ Sum.inr)
        E.prog 0) w)) *
        S.outVal (F ∘ Sum.inl) w' ρ) := by
  rw [outVal_postCat S E F hw]
  exact sum_sum_records g fun ρ =>
    F2.sign ℂ (F2.ofBool (spair (frun E.basis (fun _ => false) (fun _ => false) (F ∘ Sum.inr) E.prog
      0) w)) *
      S.outVal (F ∘ Sum.inl) w' ρ

section Level

variable {Out I : Type} (C : STower.Circuit Out)

/-- The block of `FT(C)` of the output `o i` of `C`. -/
abbrev outB (o : I → C.Q) (i : I) : BN C.Q C.L (Lnk C.prog) := Sum.inl (o i)

theorem outB_injective {o : I → C.Q} (ho : Function.Injective o) : Function.Injective (outB C o) :=
  fun _ _ h => ho (Sum.inl_injective h)

/-- **`FT(C)` with decoded outputs**: `FT(C)`, and then the decoding circuit of the Steane code on
the block of every output `o i` of `C`. The logical qubit of the block ends on its qubit `2`. -/
noncomputable def dft [Fintype I] [DecidableEq I] (o : I → C.Q) : STower.Circuit Out :=
  postCat (sft C) (decPost (outB C o))

/-- **The operator on the decoded outputs** with the `X` word `A` and the `Z` word `A'`. -/
def outOp (A A' : C.Q → Bool) : PV (sft C).Q := (0, lay at2 (dbl A), lay at2 (dbl A'))

/-- **The correction of the outputs** that the decoder computes from the record of `FT(C)`. -/
def outCor (r : (sft C).L → Bool) : (C.Q → Bool) × (C.Q → Bool) :=
  (fun q => (outEst C r).1 q ⬝ᵥ decV, fun q => (outEst C r).2 q ⬝ᵥ decU)

theorem lift4_lay (A A' : C.Q → Bool) :
    Lift4 (P := C.prog) ((0, A, A') : PV C.Q) (0, lay decU (dbl A), lay decV (dbl A')) := by
  refine ⟨rfl, rfl, fun q => ?_, fun b i => ⟨by simp [lay, dbl], by simp [lay, dbl]⟩⟩
  have h1 := decU_syn (A q)
  have h2 := decV_syn (A' q)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- The record of `C` decoded from a record of `FT(C)`. -/
def decS (r : (sft C).L → Bool) : C.L → Bool :=
  decRecS C.prog C.had C.ph C.basis false r

/-- **The ideal output of `FT(C)` on the records that decode to `s`** is the ideal output of `C` on
the record `s`. -/
theorem push_outVal (hC : PrepFirstS ∅ C.prog) {A A' : C.Q → Bool}
    (hz : ∀ q, (∀ y ∈ C.prog, q ∉ y.2.supp) → A q = false ∧ A' q = false) :
    (fun s => ∑ ρ : (sft C).L → Bool, if decS C ρ = s then
      (sft C).outVal 0 (0, lay decU (dbl A), lay decV (dbl A')) ρ else 0) =
        C.outVal 0 (0, A, A') := by
  refine eq_of_sum_chiR_eq fun a => ?_
  have h := sum_chiR_outVal_sft C hC _ (adm_cOf a).1 (lift4_lay C A A') fun q hq =>
    ⟨hz q hq, by funext i; simp [pU, lay, dbl, (hz q hq).1]; rfl,
      by funext i; simp [pV, lay, dbl, (hz q hq).2]; rfl⟩
  rw [(adm_cOf a).2, C.fourier_outVal, sback_mask C.basis C.had C.ph C.dg 0
    (and_isMeasAt C.nodup a), ← C.fourier_outVal] at h
  rw [← h]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sum_eq_single (decS C ρ) (fun s _ hs => by rw [ite_eq_right (Ne.symm hs), mul_zero])
    (by simp), ite_eq_left rfl]
  by_cases h0 : (sft C).recDist 0 ρ = 0
  · have h1 := (sft C).outVal_eq_zero 0
      (0, lay decU (dbl A), lay decV (dbl A')) h0
    exact (mul_eq_zero_of_right _ h1).trans (mul_eq_zero_of_right _ h1).symm
  · have h1 : chiR a (decS C ρ) = chiR (cOf C.prog a) ρ :=
      (congrArg (chiR a) (decRecS_good C.nodup _ _ _ (good_of_supportS C hC ρ h0))).trans
        (chiR_tm a ρ)
    rw [h1]
    rfl

/-- The decoder is additive along the ideal records. -/
theorem decS_add (hC : PrepFirstS ∅ C.prog) (φ : (sft C).L → Bool) {ρ : (sft C).L → Bool}
    (h0 : (sft C).recDist 0 ρ ≠ 0) : decS C (ρ + φ) = decS C φ + decS C ρ :=
  (congrArg (decS C) (add_comm ρ φ)).trans
    (decRecS_add C.had C.ph C.basis φ ρ (good_of_supportS C hC ρ h0))

/-- **The decoder is additive along valid records, for the estimates of the outputs**: a valid
record does not change the estimate. -/
theorem outEst_add (hC : PrepFirstS ∅ C.prog) (φ : (sft C).L → Bool) {ρ : (sft C).L → Bool}
    (h0 : (sft C).recDist 0 ρ ≠ 0) : outEst C (ρ + φ) = outEst C φ := by
  have hρ := good_of_supportS C hC ρ h0
  refine (congrArg (outEst C) (add_comm ρ φ)).trans ?_
  have h1 : TrRel (⟨0, 0⟩ : TrSt C.Q C.L) ⟨0, 0⟩ ⟨0, 0⟩ := ⟨rfl, rfl, by funext l; rfl⟩
  obtain ⟨k1, k2⟩ := trackS_rel (φ := φ) C.had C.ph C.basis hρ C.prog (A := (⟨0, 0⟩, ⟨0, 0⟩))
    (B := (⟨0, 0⟩, ⟨0, 0⟩)) (C := (⟨0, 0⟩, ⟨0, 0⟩)) h1 h1
  exact Prod.ext k1.1 k2.1

/-- The output `o i` is **clean** for the faults `F` of `FT(C)` with decoded outputs, confined to
`Φ` on `FT(C)`: the last location of `C` on `o i` is a plain wait, this wait is good, and there is
no fault in its gadget, in its leading EC gadget and in the decoder of the block. -/
def CleanOut [Fintype I] [DecidableEq I] (o : I → C.Q) (Φ : Finset (sft C).L)
    (F : (dft C o).L → Fault) (i : I) : Prop :=
  ∃ A B l, A ++ (l, .wait (o i)) :: B = C.prog ∧ (∀ y ∈ B, o i ∉ y.2.supp) ∧ C.had l = false ∧
    C.ph l = false ∧ l ∉ badX C.nodup Φ ∧ (∀ g, F (Sum.inl (gs C.prog l g)) = 0) ∧
    (∀ k : Lnk C.prog, k.cons = l → k.val.2 = o i → ∀ a, F (Sum.inl (DagExRec.Site.ec k a)) = 0) ∧
    ∀ k, F (Sum.inr (i, k)) = 0

/-- **One level of the simulation with decoded outputs.** For the faults `F` of `FT(C)` with
decoded outputs there are faults `G` of `C`, zero at the good locations, and a Pauli error `e` of
the outputs, zero on the clean outputs, such that the corrected output of `FT(C)` on the
records that decode to `s` is the output of `C` with the faults `G` on the record `s`, with the
error `e`. The states are compared by all Pauli operators on the outputs. -/
theorem level_out [Fintype I] [DecidableEq I] (hC : PrepFirstS ∅ C.prog) {o : I → C.Q}
    (ho : Function.Injective o) (hO : ∀ i, ∃ y ∈ C.prog, o i ∈ y.2.supp)
    {Φ : Finset (sft C).L} {F : (dft C o).L → Fault}
    (hF : ∀ s, s ∉ Φ → F (Sum.inl s) = 0) :
    ∃ (G : C.L → Fault) (e : (C.Q → Bool) × (C.Q → Bool)),
      (∀ l, l ∉ badX C.nodup Φ → G l = 0) ∧
      (∀ i, CleanOut C o Φ F i → e.1 (o i) = false ∧ e.2 (o i) = false) ∧
      ∀ A A' : C.Q → Bool, (∀ q, (∀ i, o i ≠ q) → A q = false ∧ A' q = false) → ∀ s,
        ∑ r : (dft C o).L → Bool, (if decS C (r ∘ Sum.inl) = s then
          F2.sign ℂ (F2.ofBool (Circuit.errSign (outCor C (r ∘ Sum.inl)) ((0, A,
            A') : PV C.Q))) else 0) *
            (dft C o).outVal F (outOp C A A') r =
          F2.sign ℂ (F2.ofBool (Circuit.errSign e ((0, A, A') : PV C.Q))) * C.outVal G (0, A,
            A') s := by
  obtain ⟨G, hG, hfr, hcl⟩ := frame_simS_out C (F := F ∘ Sum.inl) hF
  replace hfr : C.frec G = decS C ((sft C).frec (F ∘ Sum.inl)) := hfr
  set φ := (sft C).frec (F ∘ Sum.inl) with hφ
  set D := frun (decPost (outB C o)).basis (fun _ => false) (fun _ => false) (F ∘ Sum.inr)
    (decPost (outB C o)).prog 0 with hD
  set E := (sft C).endFrame (F ∘ Sum.inl)
  have hcf := fun w => confine_eq_of_gauge
    (f := fun G => C.outVal G w) C.nodup C.complete (C.outVal_gauge w)
    (badX C.nodup Φ) G hG
  refine ⟨fun l => if l ∈ badX C.nodup Φ then G l else 0,
    (fun q => (outCor C φ).1 q + D.1.v (Sum.inl q, 2) +
      (fun i => E.1 (Sum.inl q, i)) ⬝ᵥ decV + (C.endFrame G).1 q,
    fun q => (outCor C φ).2 q + D.2.v (Sum.inl q, 2) +
      (fun i => E.2 (Sum.inl q, i)) ⬝ᵥ decU + (C.endFrame G).2 q),
    fun l hl => ite_eq_right hl, ?_, ?_⟩
  · rintro i ⟨A, B, l, h1, h2, h3, h4, h5, h6, h7, h8⟩
    obtain ⟨⟨x1, x2⟩, z1, z2⟩ := hcl A B l (o i) h1 h2 h3 h4 h5 h6 h7
    obtain ⟨d1, d2⟩ := decPost_frame (outB_injective C ho) (F ∘ Sum.inr) (Sum.inl (o i), 2)
      fun r hr k => by
        have hq : i = r := ho (Sum.inl_injective hr)
        subst hq
        exact h8 k
    have kX : ∀ v : W7, syn v = 0 → v ⬝ᵥ decV = par v := by decide +kernel
    have kZ : ∀ v : W7, syn v = 0 → v ⬝ᵥ decU = par v := by decide +kernel
    have e1 := kX _ x1
    have e2 := kZ _ z1
    rw [x2, add_dotProduct] at e1
    rw [z2, add_dotProduct] at e2
    have fin : ∀ a b c d : Bool, b = false → c + a = d → a + b + c + d = false := by decide
    exact ⟨fin _ _ _ _ d1 e1, fin _ _ _ _ d2 e2⟩
  · intro A A' hA s
    rw [hcf]
    set x₀ : PV (sft C).Q := (0, lay decU (dbl A), lay decV (dbl A')) with hx₀
    have hback : (decPost (outB C o)).back 0 (some (outOp C A A')) = some x₀ := by
      refine decPost_back (outB_injective C ho) (fun b hb => ?_) fun b hb => ?_
      · rcases b with q | b
        · exact (hA q fun i h => hb i (congrArg Sum.inl h)).1
        · rfl
      · rcases b with q | b
        · exact (hA q fun i h => hb i (congrArg Sum.inl h)).2
        · rfl
    have hz : ∀ q, (∀ y ∈ C.prog, q ∉ y.2.supp) → A q = false ∧ A' q = false := fun q hq =>
      hA q fun i h => let ⟨y, hy, hs⟩ := hO i; hq y hy (h ▸ hs)
    set u : ℂ := F2.sign ℂ (F2.ofBool (Circuit.errSign (outCor C φ) ((0, A, A') : PV C.Q)))
    set v : ℂ := F2.sign ℂ (F2.ofBool (spair D (outOp C A A')))
    set w : ℂ := F2.sign ℂ (F2.ofBool (Circuit.errSign E x₀))
    refine (sum_outVal_postCat (sft C) (decPost (outB C o)) F hback fun ρ =>
      if decS C ρ = s then
        F2.sign ℂ (F2.ofBool (Circuit.errSign (outCor C ρ) ((0, A, A') : PV C.Q))) else 0).trans ?_
    rw [(sft C).outVal_shift]
    refine (Equiv.sum_comp (Equiv.addRight φ) _).symm.trans ?_
    have hbb : ∀ {T : Type} (x y : T → Bool), x + y + y = x := fun x y => by
      funext l
      have : ∀ a b : Bool, a + b + b = a := by decide
      exact this _ _
    have h2 : ∀ ρ : (sft C).L → Bool,
        (if decS C (Equiv.addRight φ ρ) = s then
          (F2.sign ℂ (F2.ofBool (Circuit.errSign (outCor C (Equiv.addRight φ ρ)) ((0, A,
            A') : PV C.Q))) : ℂ)
            else 0) * (v * (w * (sft C).outVal 0 x₀ (Equiv.addRight φ ρ + φ))) =
        u * v * w * (if decS C ρ = s + C.frec G then (sft C).outVal 0 x₀ ρ else 0) := by
      intro ρ
      have e0 : Equiv.addRight φ ρ = ρ + φ := rfl
      rw [e0, hbb]
      by_cases h0 : (sft C).recDist 0 ρ = 0
      · rw [(sft C).outVal_eq_zero 0 x₀ h0]
        simp
      · have e1 : decS C (ρ + φ) = C.frec G + decS C ρ := by rw [decS_add C hC φ h0, hfr]
        have e2 : outCor C (ρ + φ) = outCor C φ := by
          unfold outCor
          rw [outEst_add C hC φ h0]
        have e3 : C.frec G + decS C ρ = s ↔ decS C ρ = s + C.frec G := by
          constructor
          · rintro rfl
            rw [add_comm (C.frec G), hbb]
          · intro h
            rw [h, add_comm, hbb]
        rw [e1, e2]
        simp only [e3]
        split_ifs <;> ring
    refine (sum_congr rfl fun ρ _ => h2 ρ).trans ?_
    rw [← mul_sum]
    have h3 := congrFun (push_outVal C hC hz) (s + C.frec G)
    beta_reduce at h3
    rw [hx₀, h3, C.outVal_shift G]
    have k2 : ∀ x : W7, x ⬝ᵥ at2 = x 2 := by decide +kernel
    have h4 : Circuit.errSign (fun q => (outCor C φ).1 q + D.1.v (Sum.inl q, 2) +
          (fun i => E.1 (Sum.inl q, i)) ⬝ᵥ decV + (C.endFrame G).1 q,
        fun q => (outCor C φ).2 q + D.2.v (Sum.inl q, 2) +
          (fun i => E.2 (Sum.inl q, i)) ⬝ᵥ decU + (C.endFrame G).2 q) ((0, A, A') : PV C.Q) =
        Circuit.errSign (outCor C φ) ((0, A, A') : PV C.Q) + spair D (outOp C A A') +
          Circuit.errSign E x₀ + Circuit.errSign (C.endFrame G) ((0, A, A') : PV C.Q) := by
      have s1 : spair D (outOp C A A') = (fun q => D.1.v (Sum.inl q, 2)) ⬝ᵥ A' +
          (fun q => D.2.v (Sum.inl q, 2)) ⬝ᵥ A :=
        congrArg₂ (· + ·) ((dot_lay _ _ _).trans (by simp only [k2]))
          ((dot_lay _ _ _).trans (by simp only [k2]))
      have s2 : Circuit.errSign E x₀ = (fun q => (fun i => E.1 (Sum.inl q, i)) ⬝ᵥ decV) ⬝ᵥ A' +
          (fun q => (fun i => E.2 (Sum.inl q, i)) ⬝ᵥ decU) ⬝ᵥ A :=
        congrArg₂ (· + ·) (dot_lay _ _ _) (dot_lay _ _ _)
      have s3 : ∀ f g h k B : C.Q → Bool, (fun q => f q + g q + h q + k q) ⬝ᵥ B =
          f ⬝ᵥ B + g ⬝ᵥ B + h ⬝ᵥ B + k ⬝ᵥ B := fun f g h k B => by
        rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct]
        rfl
      rw [s1, s2]
      simp only [Circuit.errSign, s3]
      abel
    rw [h4]
    simp only [bf_add, F2.sign_add]
    linear_combination (-(u * v * w * C.outVal 0 (0, A, A') (s + C.frec G))) *
      F2.sign_mul_self (R := ℂ) (F2.ofBool (Circuit.errSign (C.endFrame G) ((0, A,
        A') : PV C.Q)))

end Level

end STower
