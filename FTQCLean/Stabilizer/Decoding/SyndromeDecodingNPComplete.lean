/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.List.NodupEquivFin
import FTQCLean.ForMathlib.Computability.CookLevin
import FTQCLean.Stabilizer.Decoding.SyndromeDecodingInstance

/-!
# Syndrome decoding is NP-complete

The decision problem "does some error of weight at most `w` have the syndrome `s`" is NP-complete,
for linear codes over `F2` and for stabilizer codes. Satisfiability with at most three literals in a
clause is NP-complete by the Cook–Levin theorem, and the parity check matrix of
`SyndromeDecoding.checkMatrix` for a list of such clauses is computed in polynomial time, row by
row.

It follows that a decoder that works in polynomial time and finds, for every syndrome, an error of
least weight would decide every problem in NP in polynomial time.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 2.6 (the syndrome decoding problem is NP-hard for most broad classes of codes, also for
classical error-correcting codes); E. R. Berlekamp, R. J. McEliece, H. C. A. van Tilborg, *On the
inherent intractability of certain coding problems*, IEEE Trans. Inf. Theory 24 (1978).

## Main definitions

* `SyndromeDecoding.ofClauses`: the instance of a list of clauses.

## Main statements

* `SyndromeDecoding.isNPComplete_lightError`: **syndrome decoding of linear codes is NP-complete**.
* `SyndromeDecoding.isNPComplete_lightPauli`: **syndrome decoding of stabilizer codes is
  NP-complete**.
* `SyndromeDecoding.inP_of_decoder`, `SyndromeDecoding.inP_of_pauli_decoder`: with a decoder that
  works in polynomial time, every problem in NP is decided in polynomial time.
-/

open FTQCLean.BitTime FTQCLean.Complexity Turing

namespace SyndromeDecoding

/-! ### The instance of a list of clauses -/

section

variable (F : List (Fin 3 → Literal))

/-- A number larger than the number of every variable of the clauses. -/
def size : ℕ := (cnf3Code F).length

variable {F} in
theorem lt_size {C : Fin 3 → Literal} (hC : C ∈ F) (k : Fin 3) : (C k).1 < size F := by
  rw [size, cnf3Code_eq]
  exact lt_length_cnfCode (List.mem_map_of_mem hC) ((List.mem_ofFn).2 ⟨k, rfl⟩)

/-- The literals of the clauses, with bounded variables. -/
def lit (i : Fin F.length) (k : Fin 3) : Fin (size F) × Bool :=
  (⟨(F[i] k).1, lt_size (List.getElem_mem _) k⟩, (F[i] k).2)

/-- The nonempty sets of places of a clause. -/
noncomputable def places : List {A : Finset (Fin 3) // A.Nonempty} := Finset.univ.toList

/-- The positions of the instance of `m` clauses over `n` variables, in a fixed order. -/
noncomputable def columns (n m : ℕ) : List (Qubit (Fin n) fun _ : Fin m => Fin 3) :=
  ((List.finRange n).flatMap fun v => [.inl (v, true), .inl (v, false)]) ++
    (List.finRange m).flatMap fun i => places.map fun A => .inr ⟨i, A⟩

/-- The checks of the instance of `m` clauses over `n` variables, in a fixed order. -/
def checks (n m : ℕ) : List (Check (Fin n) fun _ : Fin m => Fin 3) :=
  (List.finRange n).map .inl ++ ((List.finRange m).map (fun i => .inr (.inl i)) ++
    (List.finRange m).flatMap fun i => (List.finRange 3).map fun k => .inr (.inr ⟨i, k⟩))

theorem mem_columns {n m : ℕ} (q : Qubit (Fin n) fun _ : Fin m => Fin 3) : q ∈ columns n m := by
  rcases q with ⟨v, _ | _⟩ | ⟨i, A⟩ <;> simp [columns, places]

theorem nodup_columns (n m : ℕ) : (columns n m).Nodup := by
  refine List.Nodup.append (List.nodup_flatMap.2 ⟨fun v _ => by simp, ?_⟩)
    (List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩) fun q h1 h2 => ?_
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun v _ w _ hvw q h1 h2 => hvw ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> simpa using h2
  · exact Finset.univ.nodup_toList.map fun A B h => by simpa using h
  · refine (List.nodup_finRange m).pairwise_of_forall_ne fun i _ j _ hij q h1 h2 => hij ?_
    obtain ⟨A, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨B, -, h⟩ := List.mem_map.1 h2
    exact (congrArg Sigma.fst (Sum.inr_injective h)).symm
  · obtain ⟨v, -, h1⟩ := List.mem_flatMap.1 h1
    obtain ⟨i, -, h2⟩ := List.mem_flatMap.1 h2
    obtain ⟨A, -, rfl⟩ := List.mem_map.1 h2
    simp at h1

theorem mem_checks {n m : ℕ} (c : Check (Fin n) fun _ : Fin m => Fin 3) : c ∈ checks n m := by
  rcases c with v | i | ⟨i, k⟩ <;> simp [checks]

/-- **The instance of a list of clauses** for the decoding problem of linear codes. -/
noncomputable def ofClauses : Instance :=
  ⟨(checks (size F) F.length).length, (columns (size F) F.length).length,
    (checkMatrix (lit F)).submatrix (checks (size F) F.length).get
      (columns (size F) F.length).get,
    target ∘ (checks (size F) F.length).get, size F + F.length⟩

theorem lightError_ofClauses : LightError (ofClauses F) ↔ Sat3 F := by
  let e := (nodup_columns (size F) F.length).getEquivOfForallMemList _ mem_columns
  have h := hasLightError_submatrix (checkMatrix (lit F)) target (size F + F.length)
    (f := (checks (size F) F.length).get) (fun c => List.mem_iff_get.1 (mem_checks c)) e
  have h' := hasLightError_iff (lit := lit F)
  rw [Fintype.card_fin, Fintype.card_fin] at h'
  refine (h.trans h').trans (Iff.trans ?_ sat3_iff.symm)
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun x => if hx : x < size F then a ⟨x, hx⟩ else false, fun C hC => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hC
    obtain ⟨k, hk⟩ := ha ⟨i, hi⟩
    exact ⟨k, (dite_eq_left (lt_size hC k)).trans hk⟩
  · rintro ⟨v, hv⟩
    exact ⟨fun x => v x, fun i => hv _ (List.getElem_mem i.isLt)⟩

/-! ### The rows of the matrix -/

/-- The literal number `k` of the clause number `i`. -/
def look (i : ℕ) (k : Fin 3) : Literal := F[i]?.getD (fun _ => (0, false)) k

/-- The row of the check of the variable `v`. -/
noncomputable def variableRow (v : ℕ) : List F2 :=
  ((List.range (size F)).flatMap fun x => [F2.ofBool (decide (x = v)),
    F2.ofBool (decide (x = v))]) ++
    (List.range F.length).flatMap fun _ => places.map fun _ => 0

/-- The row of the check of the clause `i`. -/
noncomputable def clauseRow (i : ℕ) : List F2 :=
  ((List.range (size F)).flatMap fun _ => [0, 0]) ++
    (List.range F.length).flatMap fun j => places.map fun _ => F2.ofBool (decide (j = i))

/-- The row of the check of the place `k` of the clause `i`. -/
noncomputable def placeRow (i : ℕ) (k : Fin 3) : List F2 :=
  ((List.range (size F)).flatMap fun x =>
      [F2.ofBool (decide (x = (look F i k).1) && (look F i k).2),
        F2.ofBool (decide (x = (look F i k).1) && !(look F i k).2)]) ++
    (List.range F.length).flatMap fun j => places.map fun A =>
      F2.ofBool (decide (j = i) && decide (k ∈ A.val))

/-- The rows of the matrix with their syndromes. -/
noncomputable def rowList : List (List F2 × F2) :=
  (List.range (size F)).map (fun v => (variableRow F v, 1)) ++
    ((List.range F.length).map (fun i => (clauseRow F i, 1)) ++
      (List.range F.length).flatMap fun i => (List.finRange 3).map fun k =>
        (placeRow F i k, 0))

theorem flatMap_finRange {γ : Type} (n : ℕ) (f : ℕ → List γ) :
    ((List.finRange n).flatMap fun i => f i.val) = (List.range n).flatMap f := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem map_finRange {γ : Type} (n : ℕ) (f : ℕ → γ) :
    ((List.finRange n).map fun i => f i.val) = (List.range n).map f := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem ofFn_get {α β : Type} (l : List α) (f : α → β) :
    List.ofFn (fun i => f (l.get i)) = l.map f :=
  List.map_ofFn.symm.trans (congrArg _ (List.ofFn_get l))

theorem look_eq (i : Fin F.length) (k : Fin 3) : look F i k = F[i] k := by
  simp [look]

theorem map_columns_variable (v : Fin (size F)) :
    (columns (size F) F.length).map (checkMatrix (lit F) (.inl v)) = variableRow F v := by
  rw [columns, variableRow, List.map_append, List.map_flatMap, List.map_flatMap,
    ← flatMap_finRange, ← flatMap_finRange]
  simp [checkMatrix, F2.ofBool, Fin.ext_iff, Function.comp_def]

theorem map_columns_clause (i : Fin F.length) :
    (columns (size F) F.length).map (checkMatrix (lit F) (.inr (.inl i))) = clauseRow F i := by
  rw [columns, clauseRow, List.map_append, List.map_flatMap, List.map_flatMap,
    ← flatMap_finRange, ← flatMap_finRange]
  simp [checkMatrix, F2.ofBool, Fin.ext_iff, Function.comp_def]

theorem map_columns_place (i : Fin F.length) (k : Fin 3) :
    (columns (size F) F.length).map (checkMatrix (lit F) (.inr (.inr ⟨i, k⟩))) =
      placeRow F i k := by
  rw [columns, placeRow, List.map_append, List.map_flatMap, List.map_flatMap,
    ← flatMap_finRange, ← flatMap_finRange, look_eq]
  refine congrArg₂ (· ++ ·) (by simp [checkMatrix, F2.ofBool, Fin.ext_iff, lit])
    (List.flatMap_congr fun j _ => ?_)
  rw [List.map_map]
  refine List.map_congr_left fun A _ => ?_
  by_cases hj : j = i
  · subst hj
    simp [checkMatrix, F2.ofBool]
  · simp [checkMatrix, F2.ofBool, hj, Fin.val_ne_of_ne hj]

theorem data_ofClauses : (ofClauses F).data =
    (size F * 2 + F.length * places.length, rowList F, size F + F.length) := by
  have h1 : (columns (size F) F.length).length = size F * 2 + F.length * places.length := by
    simp [columns, List.length_flatMap]
  have h2 : (List.ofFn fun i => (List.ofFn ((ofClauses F).2.2.1 i), (ofClauses F).2.2.2.1 i)) =
      rowList F := by
    have h3 (c) : List.ofFn (fun j => checkMatrix (lit F) c
        ((columns (size F) F.length).get j)) =
          (columns (size F) F.length).map (checkMatrix (lit F) c) := ofFn_get _ _
    refine (ofFn_get (checks (size F) F.length) fun c => (List.ofFn fun j =>
      checkMatrix (lit F) c ((columns (size F) F.length).get j), target c)).trans ?_
    simp only [h3]
    rw [checks, rowList, List.map_append, List.map_append, List.map_flatMap, List.map_map,
      List.map_map, ← map_finRange, ← map_finRange, ← flatMap_finRange]
    simp [Function.comp_def, map_columns_variable, map_columns_clause, map_columns_place, target]
  exact Prod.ext h1 (Prod.ext h2 rfl)

end

/-! ### The instance is computed in polynomial time -/

section

variable {α : Type} {a : α → Bits}

theorem fast_fixed_map {ι γ : Type} {c : γ → Bits} (l : List ι) {f : ι → α → γ}
    (hf : ∀ i, Fast a c (f i)) : Fast a (lists c) fun x => l.map fun i => f i x :=
  (Fast.fixed_flatMap l fun i => Fast.singleton (hf i)).of_eq fun _ => List.map_eq_flatMap.symm

theorem fast_look {F : α → List (Fin 3 → Literal)} {i : α → ℕ} (hF : Fast a cnf3Code F)
    (hi : Fast a unary i) (k : Fin 3) : Fast a literalCode fun x => look (F x) (i x) k :=
  (Fast₂.apply 3 literalCode).comp (Fast₂.getD.comp ((Fast₂.get _).comp hF hi)
    (Fast.const fun _ => (0, false))) (Fast.const k)

/-- A row is computed from its two entries for each variable and its entries for each clause. -/
theorem fast_row {F : α → List (Fin 3 → Literal)} (hF : Fast a cnf3Code F) {p q : α → ℕ → F2}
    {r : {A : Finset (Fin 3) // A.Nonempty} → α → ℕ → F2} (hp : Fast₂ a unary bit p)
    (hq : Fast₂ a unary bit q) (hr : ∀ A, Fast₂ a unary bit (r A)) :
    Fast a (lists bit) fun x =>
      ((List.range (size (F x))).flatMap fun v => [p x v, q x v]) ++
        (List.range (F x).length).flatMap fun j => places.map fun A => r A x j :=
  Fast₂.append.comp
    (Fast.flatMap (Fast.range ((Fast.input_length _).comp hF))
      (Fast₂.mk (Fast₂.cons.comp hp (Fast.singleton hq))))
    (Fast.flatMap (Fast.range ((Fast.list_length _).comp hF))
      (Fast₂.mk (fast_fixed_map _ fun A => hr A)))

/-- The test whether the running index is a computed number. -/
theorem fast_index_eq {i : α → ℕ} (hi : Fast a unary i) :
    Fast₂ a unary flag fun x j => decide (j = i x) :=
  Fast₂.mk (Fast₂.eq.comp Fast.snd (hi.comp Fast.fst))

theorem fast_variableRow {F : α → List (Fin 3 → Literal)} {v : α → ℕ} (hF : Fast a cnf3Code F)
    (hv : Fast a unary v) : Fast a (lists bit) fun x => variableRow (F x) (v x) :=
  fast_row hF (Fast₂.mk (fast_ofBool (fast_index_eq hv)))
    (Fast₂.mk (fast_ofBool (fast_index_eq hv))) fun _ => Fast₂.mk (Fast.const 0)

theorem fast_clauseRow {F : α → List (Fin 3 → Literal)} {i : α → ℕ} (hF : Fast a cnf3Code F)
    (hi : Fast a unary i) : Fast a (lists bit) fun x => clauseRow (F x) (i x) :=
  fast_row hF (Fast₂.mk (Fast.const 0)) (Fast₂.mk (Fast.const 0))
    fun _ => Fast₂.mk (fast_ofBool (fast_index_eq hi))

theorem fast_placeRow {F : α → List (Fin 3 → Literal)} {i : α → ℕ} (hF : Fast a cnf3Code F)
    (hi : Fast a unary i) (k : Fin 3) :
    Fast a (lists bit) fun x => placeRow (F x) (i x) k := by
  have hl := fast_look hF hi k
  have hx := fast_index_eq (Fast.fst.comp hl)
  have hs : Fast (both a unary) flag fun p => (look (F p.1) (i p.1) k).2 :=
    Fast.snd.comp (hl.comp Fast.fst)
  exact fast_row hF (Fast₂.mk (fast_ofBool (Fast.and hx hs)))
    (Fast₂.mk (fast_ofBool (Fast.and hx hs.not)))
    fun A => Fast₂.mk (fast_ofBool (Fast.and (fast_index_eq hi) (Fast.const (decide (k ∈ A.val)))))

theorem fast_ofClauses : Fast cnf3Code instanceCode ofClauses := by
  have hF : Fast cnf3Code cnf3Code id := Fast.identity _
  have hn : Fast cnf3Code unary size := Fast.input_length _
  have hm : Fast cnf3Code unary List.length := Fast.list_length _
  have h1 : Fast₂ cnf3Code unary (both (lists bit) bit) fun F v => (variableRow F v, (1 : F2)) :=
    Fast₂.mk ((fast_variableRow Fast.fst Fast.snd).pair (Fast.const 1))
  have h2 : Fast₂ cnf3Code unary (both (lists bit) bit) fun F i => (clauseRow F i, (1 : F2)) :=
    Fast₂.mk ((fast_clauseRow Fast.fst Fast.snd).pair (Fast.const 1))
  have h3 : Fast₂ cnf3Code unary (lists (both (lists bit) bit)) fun F i =>
      (List.finRange 3).map fun k => (placeRow F i k, (0 : F2)) :=
    Fast₂.mk (fast_fixed_map _ fun k =>
      (fast_placeRow Fast.fst Fast.snd k).pair (Fast.const 0))
  have hr : Fast cnf3Code (lists (both (lists bit) bit)) rowList :=
    Fast₂.append.comp (Fast.map (Fast.range hn) h1)
      (Fast₂.append.comp (Fast.map (Fast.range hm) h2) (Fast.flatMap (Fast.range hm) h3))
  have hd : Fast cnf3Code dataCode fun F =>
      (size F * 2 + F.length * places.length, rowList F, size F + F.length) :=
    (Fast₂.add.comp (Fast₂.mul.comp hn (Fast.const 2))
      (Fast₂.mul.comp hm (Fast.const places.length))).pair (hr.pair (Fast₂.add.comp hn hm))
  exact hd.change_output fun F => congrArg dataCode (data_ofClauses F).symm

end

/-! ### Completeness -/

/-- **Satisfiability reduces to syndrome decoding of linear codes in polynomial time.** -/
theorem sat3_reduces_lightError : Reduces cnf3Code Sat3 instanceCode LightError :=
  ⟨ofClauses, fast_ofClauses.machine, fun F => (lightError_ofClauses F).symm⟩

/-- **Syndrome decoding of linear codes is NP-complete** (Berlekamp, McEliece and van Tilborg;
Gottesman, Section 2.6): for a parity check matrix, a syndrome and a weight `w`, whether some error
of weight at most `w` has the syndrome. -/
theorem isNPComplete_lightError : IsNPComplete instanceCode LightError :=
  ⟨inNP_lightError, isNPHard_sat3.of_reduces sat3_reduces_lightError⟩

/-- **Syndrome decoding of stabilizer codes is NP-complete** (Gottesman, Section 2.6): for a list of
generators of a stabilizer, a syndrome and a weight `w`, whether some Pauli error of weight at most
`w` has the syndrome. -/
theorem isNPComplete_lightPauli : IsNPComplete pauliInstanceCode LightPauli :=
  ⟨inNP_lightPauli, isNPComplete_lightError.isNPHard.of_reduces lightError_reduces_lightPauli⟩

/-! ### Decoders -/

section

variable {α : Type} {a : α → List Bool} {A : α → Prop}

/-- **A decoder for stabilizer codes that works in polynomial time decides every problem in NP in
polynomial time.** The decoder `D` is given the generators, a syndrome and a weight `w`, and finds
an error with the syndrome and of weight at most `w` whenever there is one; a decoder that always
finds an error of least weight with the given syndrome has this property. The error is written as a
list of bits, two for each qubit. -/
theorem inP_of_pauli_decoder {D : PauliInstance → List Bool}
    (hD : Nonempty (TM2ComputableInPolyTime pauliInstanceCode raw D))
    (h : ∀ x, LightPauli x → Pauli.syndrome x.2.2.1.val (error x.2.1 (D x)) = x.2.2.2.1 ∧
      (error x.2.1 (D x)).weight ≤ x.2.2.2.2) (hA : InNP a A) : InP a A := by
  refine isNPComplete_lightPauli.isNPHard.inP_of_inNP ⟨fun x => check (D x) x.data, ?_,
    fun x => ?_⟩ hA
  · have hx : Fast pauliInstanceCode pauliDataCode PauliInstance.data :=
      (Fast.identity _).change_output fun _ => rfl
    exact (fast_check.comp (hx.pair (fast_iff.2 hD))).machine
  · rw [check_iff]
    exact ⟨h x, fun hP => ⟨error x.2.1 (D x), hP⟩⟩

/-- The vector over `F2` written as a list of bits. -/
def vector (n : ℕ) (w : List Bool) : Fin n → F2 := fun j => F2.ofBool (value w j)

/-- The bits of a vector as the exponents of `X` of an operator with no `Z`. -/
def interleave (w : List Bool) : List Bool := w.flatMap fun v => [v, false]

theorem value_interleave (w : List Bool) (j : ℕ) :
    value (interleave w) (2 * j) = value w j ∧ value (interleave w) (2 * j + 1) = false := by
  induction w generalizing j with
  | nil => exact ⟨rfl, rfl⟩
  | cons v w ih =>
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j => exact ih j

theorem error_interleave (n : ℕ) (w : List Bool) :
    error n (interleave w) = GenPauli.ofX (vector n w) := by
  refine GenPauli.ext (funext fun j => ?_) (funext fun j => ?_) rfl
  · exact congrArg F2.ofBool (value_interleave w j).1
  · exact congrArg F2.ofBool (value_interleave w j).2

/-- **A decoder for linear codes that works in polynomial time decides every problem in NP in
polynomial time.** The decoder `D` is given the parity check matrix, a syndrome and a weight `w`,
and finds an error with the syndrome and of weight at most `w` whenever there is one; a decoder that
always finds an error of least weight with the given syndrome has this property. -/
theorem inP_of_decoder {D : Instance → List Bool}
    (hD : Nonempty (TM2ComputableInPolyTime instanceCode raw D))
    (h : ∀ x, LightError x → x.2.2.1.mulVec (vector x.2.1 (D x)) = x.2.2.2.1 ∧
      hammingNorm (vector x.2.1 (D x)) ≤ x.2.2.2.2) (hA : InNP a A) : InP a A := by
  refine isNPComplete_lightError.isNPHard.inP_of_inNP
    ⟨fun x => check (interleave (D x)) (toPauli x).data, ?_, fun x => ?_⟩ hA
  · have hx : Fast instanceCode pauliDataCode fun x => (toPauli x).data :=
      fast_toPauli.change_output fun _ => rfl
    have hi : Fast raw raw interleave :=
      Fast.writeBits.comp (Fast.flatMap Fast.readBits
        (Fast₂.mk (Fast₂.cons.comp Fast.snd (Fast.const [false]))))
    exact (fast_check.comp (hx.pair (hi.comp (fast_iff.2 hD)))).machine
  · rw [check_iff, error_interleave, GenPauli.weight_ofX]
    refine ⟨fun hx => ⟨?_, (h x hx).2⟩, fun hP => ⟨vector x.2.1 (D x), ?_, hP.2⟩⟩
    · exact (syndrome_generators _ _).trans (h x hx).1
    · exact (syndrome_generators _ _).symm.trans hP.1

end

end SyndromeDecoding
