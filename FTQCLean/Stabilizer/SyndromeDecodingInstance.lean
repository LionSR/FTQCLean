/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Computability.Satisfiability
import FTQCLean.Stabilizer.SyndromeDecodingHardness

/-!
# Syndrome decoding as a decision problem in NP

An instance of the decoding problem of a classical linear code is a parity check matrix over `F2`
with its size, a syndrome and a weight `w`; the question is whether an error of weight at most `w`
has the syndrome. An instance of the decoding problem of a stabilizer code is a list of Pauli
operators that generate a stabilizer, a syndrome and a weight. Matrices are written entry by entry
and the weight is written in unary.

Both problems are in NP: the certificate is the error. For a stabilizer code its syndrome and its
weight are computed from the list of the generators, and the classical problem is the special case
of generators that are products of `Z` operators.

## Main definitions

* `SyndromeDecoding.Instance`, `SyndromeDecoding.LightError`, `SyndromeDecoding.instanceCode`: the
  decoding problem of linear codes, with the encoding of its instances.
* `SyndromeDecoding.PauliInstance`, `SyndromeDecoding.LightPauli`,
  `SyndromeDecoding.pauliInstanceCode`: the decoding problem of stabilizer codes.

## Main statements

* `SyndromeDecoding.instanceCode_injective`, `SyndromeDecoding.pauliInstanceCode_injective`: an
  instance is determined by its encoding.
* `SyndromeDecoding.lightError_reduces_lightPauli`: decoding of linear codes is a special case of
  decoding of stabilizer codes.
* `SyndromeDecoding.inNP_lightPauli`, `SyndromeDecoding.inNP_lightError`: both problems are in NP.
-/

open FTQCLean.BitTime FTQCLean.Complexity

namespace SyndromeDecoding

/-! ### The instances and their encodings -/

/-- The encoding of an element of `F2` by one bit. -/
def bit (x : F2) : Bits := flag (decide (x = 1))

/-- An instance of the decoding problem of a linear code: the numbers of checks and of positions,
the parity check matrix, a syndrome and a weight. -/
abbrev Instance : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) F2 × (Fin m → F2) × ℕ

/-- **The decoding problem of linear codes**: some error of at most the given weight has the given
syndrome. -/
def LightError (x : Instance) : Prop := HasLightError x.2.2.1 x.2.2.2.1 x.2.2.2.2

/-- The entries of an instance: the number of positions, the rows with their syndromes, and the
weight. -/
def Instance.data (x : Instance) : ℕ × List (List F2 × F2) × ℕ :=
  (x.2.1, List.ofFn fun i => (List.ofFn (x.2.2.1 i), x.2.2.2.1 i), x.2.2.2.2)

/-- The encoding of the entries of an instance. -/
def dataCode : ℕ × List (List F2 × F2) × ℕ → Bits :=
  both unary (both (lists (both (lists bit) bit)) unary)

/-- The encoding of an instance of the decoding problem of linear codes. -/
def instanceCode (x : Instance) : Bits := dataCode x.data

/-- An instance of the decoding problem of a stabilizer code: the numbers of generators and of
qubits, Pauli operators that generate a stabilizer, a syndrome and a weight. -/
abbrev PauliInstance : Type :=
  Σ m n : ℕ, {M : Fin m → Pauli (Fin n) // ∃ S : StabCode (Fin n), S.IsGeneratedBy M} ×
    (Fin m → F2) × ℕ

/-- **The decoding problem of stabilizer codes**: some Pauli error of at most the given weight has
the given syndrome. -/
def LightPauli (x : PauliInstance) : Prop :=
  ∃ P : Pauli (Fin x.2.1), Pauli.syndrome x.2.2.1.val P = x.2.2.2.1 ∧ P.weight ≤ x.2.2.2.2

/-- The entries of a generator: the exponents of `X`, the exponents of `Z`, and the phase. -/
abbrev Row : Type := (List F2 × List F2) × ZMod 4

/-- The entries of a Pauli operator. -/
def row {n : ℕ} (P : Pauli (Fin n)) : Row := ((List.ofFn P.x, List.ofFn P.z), P.phase)

/-- The entries of an instance: the number of qubits, the generators with their syndromes, and the
weight. -/
def PauliInstance.data (x : PauliInstance) : ℕ × List (Row × F2) × ℕ :=
  (x.2.1, List.ofFn fun i => (row (x.2.2.1.val i), x.2.2.2.1 i), x.2.2.2.2)

/-- The encoding of a phase. -/
def phaseCode (x : ZMod 4) : Bits := unary x.val

/-- The encoding of a generator. -/
def rowCode : Row → Bits := both (both (lists bit) (lists bit)) phaseCode

/-- The encoding of the entries of an instance of the decoding problem of stabilizer codes. -/
def pauliDataCode : ℕ × List (Row × F2) × ℕ → Bits :=
  both unary (both (lists (both rowCode bit)) unary)

/-- The encoding of an instance of the decoding problem of stabilizer codes. -/
def pauliInstanceCode (x : PauliInstance) : Bits := pauliDataCode x.data

theorem bit_injective : Function.Injective bit := by
  intro x y h
  have h' : decide (x = 1) = decide (y = 1) := by simpa [bit, flag] using h
  revert h'
  revert x y
  decide

/-- An instance is determined by its encoding. -/
theorem instanceCode_injective : Function.Injective instanceCode := by
  intro x y h
  have h' : x.data = y.data :=
    both_inj unary_inj (both_inj (lists_inj (both_inj (lists_inj bit_injective) bit_injective))
      unary_inj) h
  obtain ⟨m, n, H, s, w⟩ := x
  obtain ⟨m', n', H', s', w'⟩ := y
  simp only [Instance.data, Prod.mk.injEq] at h'
  obtain ⟨rfl, h1, rfl⟩ := h'
  obtain rfl : m = m' := by simpa using congrArg List.length h1
  have h2 := List.ofFn_injective h1
  have hH : H = H' := funext fun i => List.ofFn_injective (congrArg Prod.fst (congrFun h2 i))
  have hs : s = s' := funext fun i => congrArg Prod.snd (congrFun h2 i)
  rw [hH, hs]

theorem phaseCode_injective : Function.Injective phaseCode :=
  unary_inj.comp (ZMod.val_injective 4)

/-- An instance is determined by its encoding. -/
theorem pauliInstanceCode_injective : Function.Injective pauliInstanceCode := by
  intro x y h
  have h' : x.data = y.data :=
    both_inj unary_inj (both_inj (lists_inj (both_inj (both_inj (both_inj (lists_inj bit_injective)
      (lists_inj bit_injective)) phaseCode_injective) bit_injective)) unary_inj) h
  obtain ⟨m, n, ⟨M, hM⟩, s, w⟩ := x
  obtain ⟨m', n', ⟨M', hM'⟩, s', w'⟩ := y
  simp only [PauliInstance.data, Prod.mk.injEq] at h'
  obtain ⟨rfl, h1, rfl⟩ := h'
  obtain rfl : m = m' := by simpa using congrArg List.length h1
  have h2 := List.ofFn_injective h1
  have hs : s = s' := funext fun i => congrArg Prod.snd (congrFun h2 i)
  have hH : M = M' := funext fun i => by
    have h3 := congrArg Prod.fst (congrFun h2 i)
    simp only [row, Prod.mk.injEq] at h3
    exact GenPauli.ext (List.ofFn_injective h3.1.1) (List.ofFn_injective h3.1.2) h3.2
  subst hH hs
  rfl

/-! ### Computations with elements of `F2` -/

section

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}

/-- The element of `F2` of a truth value. -/
def ofBool (v : Bool) : F2 := if v then 1 else 0

theorem ofBool_decide (x : F2) : ofBool (decide (x = 1)) = x := by
  revert x
  decide

theorem fast_ofBool {p : α → Bool} (hp : Fast a flag p) : Fast a bit fun x => ofBool (p x) :=
  (Fast.bool ofBool bit).comp hp

/-- Every operation on `F2` is a table. -/
theorem fast_op (f : F2 → F2 → γ) (c : γ → Bits) : Fast₂ bit bit c f :=
  Fast₂.mk (((Fast₂.bool (fun u v => f (ofBool u) (ofBool v)) c).change_input
    (g := fun p : F2 × F2 => (decide (p.1 = 1), decide (p.2 = 1))) fun _ => rfl).of_eq fun p => by
      simp only [ofBool_decide])

/-- A sum over a computed list. -/
theorem fast_sum {l : α → List β} {g : α → β → F2} (hl : Fast a (lists b) l)
    (hg : Fast₂ a b bit g) : Fast a bit fun x => ((l x).map (g x)).sum := by
  have hf : Fast₂ a (both b bit) bit fun x p => g x p.1 + p.2 :=
    Fast₂.mk ((fast_op (· + ·) bit).comp (hg.comp Fast.fst (Fast.fst.comp Fast.snd))
      (Fast.snd.comp Fast.snd))
  refine (Fast.foldr hl (Fast.const 0) hf (Bound.const _ 1) fun _ _ _ => le_rfl).of_eq
    fun x => ?_
  induction l x with
  | nil => rfl
  | cons y t ih => exact (congrArg (g x y + ·) ih).trans List.sum_cons.symm

theorem fast_value {w : α → Bits} {j : α → ℕ} (hw : Fast a raw w) (hj : Fast a unary j) :
    Fast a flag fun x => value (w x) (j x) :=
  Fast₂.getD.comp ((Fast₂.get flag).comp (Fast.readBits.comp hw) hj) (Fast.const false)

/-- The number of the elements of a computed list that pass a test. -/
theorem fast_countP {l : α → List β} {p : α → β → Bool} (hl : Fast a (lists b) l)
    (hp : Fast₂ a b flag p) : Fast a unary fun x => (l x).countP (p x) := by
  have h : Fast₂ a b (lists flag) fun x y => if p x y then [true] else [] :=
    Fast₂.mk (Fast.cond hp (Fast.const [true]) (Fast.const []))
  refine ((Fast.list_length flag).comp (hl.flatMap h)).of_eq fun x => ?_
  induction l x with
  | nil => rfl
  | cons y t ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.countP_cons, Nat.add_comm]
    split_ifs <;> rfl

theorem sum_map_range_eq (n : ℕ) (f : ℕ → F2) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  rw [← Finset.sum_range]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
      List.map_singleton, List.sum_singleton]

theorem countP_range_eq (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = (Finset.univ.filter fun j : Fin n => p j = true).card := by
  rw [Finset.card_filter, ← Finset.sum_range (fun j => if p j = true then 1 else 0)]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ,
      List.countP_singleton]

end

/-! ### The check of an error -/

/-- The Pauli operator written as a list of bits: the exponents of `X` and of `Z` in turn. -/
def error (n : ℕ) (w : Bits) : Pauli (Fin n) :=
  ⟨fun j => ofBool (value w (2 * j)), fun j => ofBool (value w (2 * j + 1)), 0⟩

/-- The contribution of the qubit `j` to the syndrome of the operator written as `w`. -/
def term (w : Bits) (r : Row) (j : ℕ) : F2 :=
  r.1.2[j]?.getD 0 * ofBool (value w (2 * j)) - r.1.1[j]?.getD 0 * ofBool (value w (2 * j + 1))

/-- The check that the operator written as `w` has the syndrome and at most the weight of an
instance. -/
def check (w : Bits) (d : ℕ × List (Row × F2) × ℕ) : Bool :=
  (d.2.1.all fun r => decide (((List.range d.1).map (term w r.1)).sum = r.2)) &&
    decide ((List.range d.1).countP (fun j => value w (2 * j) || value w (2 * j + 1)) ≤ d.2.2)

theorem check_iff (w : Bits) (x : PauliInstance) :
    check w x.data = true ↔ Pauli.syndrome x.2.2.1.val (error x.2.1 w) = x.2.2.2.1 ∧
      (error x.2.1 w).weight ≤ x.2.2.2.2 := by
  obtain ⟨m, n, ⟨M, hM⟩, s, W⟩ := x
  have h1 (i : Fin m) : ((List.range n).map (term w (row (M i)))).sum =
      Pauli.syndrome M (error n w) i := by
    rw [sum_map_range_eq, Pauli.syndrome_apply, GenPauli.toSymp, GenPauli.toSymp, Symp.form_mk,
      dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [term, row, error]
  have h2 : (List.range n).countP (fun j => value w (2 * j) || value w (2 * j + 1)) =
      (error n w).weight := by
    rw [countP_range_eq]
    have hb (v : Bool) : ofBool v ≠ 0 ↔ v = true := by cases v <;> simp [ofBool]
    refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
    rw [Bool.or_eq_true, ← hb, ← hb]
    rfl
  simp only [check, PauliInstance.data, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.forall_mem_ofFn_iff, h1, h2, funext_iff]

/-- The check is computed in polynomial time. -/
theorem fast_check : Fast (both pauliDataCode raw) flag fun y => check y.2 y.1 := by
  have hd : Fast (both pauliDataCode raw) pauliDataCode Prod.fst := Fast.fst
  have hn : Fast (both pauliDataCode raw) unary fun y => y.1.1 := Fast.fst.comp hd
  have hr : Fast (both pauliDataCode raw) (lists unary) fun y => List.range y.1.1 := Fast.range hn
  have hv {α : Type} {a : α → Bits} {w : α → Bits} {j : α → ℕ} (hw : Fast a raw w)
      (hj : Fast a unary j) : Fast a flag (fun x => value (w x) (2 * j x)) ∧
        Fast a flag fun x => value (w x) (2 * j x + 1) :=
    ⟨fast_value hw (Fast₂.mul.comp (Fast.const 2) hj),
      fast_value hw (Fast.succ.comp (Fast₂.mul.comp (Fast.const 2) hj))⟩
  have ht : Fast (both (both (both pauliDataCode raw) (both rowCode bit)) unary) bit
      fun z => term z.1.1.2 z.1.2.1 z.2 := by
    have hq : Fast (both (both (both pauliDataCode raw) (both rowCode bit)) unary)
        (both (lists bit) (lists bit)) fun z => z.1.2.1.1 :=
      Fast.fst.comp (Fast.fst.comp (Fast.snd.comp Fast.fst))
    have hb := hv (a := both (both (both pauliDataCode raw) (both rowCode bit)) unary)
      (Fast.snd.comp (Fast.fst.comp Fast.fst)) Fast.snd
    have he {f : _ → List F2}
        (hf : Fast (both (both (both pauliDataCode raw) (both rowCode bit)) unary) (lists bit) f) :
        Fast _ bit fun z => (f z)[z.2]?.getD 0 :=
      Fast₂.getD.comp ((Fast₂.get bit).comp hf Fast.snd) (Fast.const 0)
    exact (fast_op (· - ·) bit).comp
      ((fast_op (· * ·) bit).comp (he (Fast.snd.comp hq)) (fast_ofBool hb.1))
      ((fast_op (· * ·) bit).comp (he (Fast.fst.comp hq)) (fast_ofBool hb.2))
  have h1 : Fast₂ (both pauliDataCode raw) (both rowCode bit) flag fun y r =>
      decide (((List.range y.1.1).map (term y.2 r.1)).sum = r.2) :=
    Fast₂.mk ((fast_op (fun u v => decide (u = v)) flag).comp
      (fast_sum (hr.comp Fast.fst) (Fast₂.mk ht)) (Fast.snd.comp Fast.snd))
  have h2 : Fast₂ (both pauliDataCode raw) unary flag fun y j =>
      value y.2 (2 * j) || value y.2 (2 * j + 1) := by
    have hb := hv (a := both (both pauliDataCode raw) unary) (Fast.snd.comp Fast.fst) Fast.snd
    exact Fast₂.mk ((Fast₂.bool (· || ·) flag).comp hb.1 hb.2)
  exact (Fast.list_all (Fast.fst.comp (Fast.snd.comp hd)) h1).and
    (Fast₂.le.comp (fast_countP hr h2) (Fast.snd.comp (Fast.snd.comp hd)))

/-- Every Pauli operator is written, up to its phase, by a list of two bits for each qubit. -/
theorem exists_error {n : ℕ} (P : Pauli (Fin n)) :
    ∃ w : Bits, w.length = 2 * n ∧ (error n w).toSymp = P.toSymp := by
  let f (k : ℕ) : Bool := if h : k / 2 < n then
    if k % 2 = 0 then decide (P.x ⟨k / 2, h⟩ = 1) else decide (P.z ⟨k / 2, h⟩ = 1) else false
  have hf (k : ℕ) (hk : k < 2 * n) : value ((List.range (2 * n)).map f) k = f k := by
    rw [value, List.getElem?_map, List.getElem?_range hk]
    rfl
  refine ⟨(List.range (2 * n)).map f, by simp, ?_⟩
  have hx : (error n ((List.range (2 * n)).map f)).x = P.x := by
    funext j
    have hj : 2 * j.val / 2 = j.val := by omega
    simp only [error]
    rw [hf _ (by omega)]
    simp [f, hj, ofBool_decide]
  have hz : (error n ((List.range (2 * n)).map f)).z = P.z := by
    funext j
    have hj : (2 * j.val + 1) / 2 = j.val := by omega
    simp only [error]
    rw [hf _ (by omega)]
    simp [f, hj, ofBool_decide, Nat.add_mod]
  rw [GenPauli.toSymp, GenPauli.toSymp, hx, hz]

/-- **Syndrome decoding of stabilizer codes is in NP.** -/
theorem inNP_lightPauli : InNP pauliInstanceCode LightPauli := by
  have he (y : PauliInstance × Bits) :
      both pauliInstanceCode raw y = both pauliDataCode raw (y.1.data, y.2) := by
    rw [both, both, pauliInstanceCode]
  have hR : Fast (both pauliInstanceCode raw) flag fun y => check y.2 y.1.data :=
    Fast.change_input fast_check he
  refine ⟨Polynomial.X, _, hR.machine, fun x => ?_⟩
  simp only [check_iff, Polynomial.eval_X, LightPauli]
  constructor
  · rintro ⟨P, hP, hw⟩
    obtain ⟨w, hl, he⟩ := exists_error P
    refine ⟨w, ?_, (Pauli.syndrome_congr _ he).trans hP, ?_⟩
    · rw [hl, pauliInstanceCode, pauliDataCode, both, pair_length, unary_length]
      simp only [PauliInstance.data]
      omega
    · rwa [GenPauli.weight, he]
  · rintro ⟨w, -, h⟩
    exact ⟨error x.2.1 w, h⟩

/-! ### Linear codes as stabilizer codes -/

/-- The instance for stabilizer codes of an instance for linear codes: the generators are products
of `Z` operators. -/
def toPauli (x : Instance) : PauliInstance :=
  ⟨x.1, x.2.1, ⟨generators x.2.2.1, exists_stabCode x.2.2.1⟩, x.2.2.2.1, x.2.2.2.2⟩

theorem lightPauli_toPauli (x : Instance) : LightPauli (toPauli x) ↔ LightError x :=
  exists_pauli_iff

theorem fast_toPauli : Fast instanceCode pauliInstanceCode toPauli := by
  have h0 : Fast₂ dataCode (both (lists bit) bit) (both rowCode bit)
      fun _ r => (((r.1.map fun _ => (0 : F2), r.1), (0 : ZMod 4)), r.2) := by
    have hr : Fast (both dataCode (both (lists bit) bit)) (lists bit) fun p => p.2.1 :=
      Fast.fst.comp Fast.snd
    exact Fast₂.mk ((((hr.map (Fast₂.mk (Fast.const (0 : F2)))).pair hr).pair (Fast.const 0)).pair
      (Fast.snd.comp Fast.snd))
  have h : Fast dataCode pauliDataCode fun d =>
      (d.1, d.2.1.map fun r => (((r.1.map fun _ => (0 : F2), r.1), (0 : ZMod 4)), r.2), d.2.2) :=
    Fast.fst.pair ((Fast.map (Fast.fst.comp Fast.snd) h0).pair (Fast.snd.comp Fast.snd))
  refine (h.change_input (c := instanceCode) (g := Instance.data) fun _ => rfl).change_output
    fun x => congrArg pauliDataCode ?_
  simp only [Instance.data, PauliInstance.data, toPauli, List.map_ofFn, Function.comp_def]
  rfl

/-- **Decoding of linear codes is a special case of decoding of stabilizer codes.** -/
theorem lightError_reduces_lightPauli :
    Reduces instanceCode LightError pauliInstanceCode LightPauli :=
  ⟨toPauli, fast_toPauli.machine, fun x => (lightPauli_toPauli x).symm⟩

/-- **Syndrome decoding of linear codes is in NP.** -/
theorem inNP_lightError : InNP instanceCode LightError :=
  inNP_lightPauli.of_reduces lightError_reduces_lightPauli

end SyndromeDecoding
