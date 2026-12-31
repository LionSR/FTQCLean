/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP5.FactoryY
/-!
# One round of distillation of `|A⟩` as a CSS circuit with feed-forward

Gottesman, Section 13.4. The round of `|A⟩ = T|+⟩`, fifteen to one, in the universal class of
the `[[25, 1, 5]]` line tower (`BS5Tower.UCirc`): an output qubit in `|+⟩` and fifteen code
qubits are prepared in `∑_b |b⟩ |b 1 + v⟩`, `v` in the `[15, 4, 8]` simplex code; every code
qubit receives `T†` from one input `|A⟩` (injection) and one input `|Y⟩`, whose measurement is
in the `Z` basis (the correction `S`, since `S T = Z T†`) when the injection applied `T` and in
the `X` basis (no correction) when it applied `T†`: **the feed-forward** (`aBas`); the code
qubits are measured in the `X` basis. The output is `Z^f |A⟩`, the frame bit `f` a function of
the record and of the frame bits of the inputs (`aFrame`).

## Main statements

* `ablock_spec` (**one round, every branch**): every branch leaves a product state; if the
  inputs of all code qubits but one are the magic states with the frame bits told, the output
  is a multiple of `Z^f |A⟩`.
* `card_gen_coset_a`: the weights of the simplex code and of its coset by the all-ones word,
  modulo `8`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4 (the 15-qubit code for `|A⟩`), Section 13.2 (injection and its correction).
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec)
open BS5Compile (magY pmY dlt)
open MagicRealize (magA)

namespace BS5Fac

/-- The words of the `[15, 4, 8]` simplex code have weight `0` modulo `8`, those of its coset by
the all-ones word weight `7` modulo `8`: the transversal `T†` acts on the code as `T`. -/
theorem card_gen_coset_a (b : Bool) (t : Fin 4 → Bool) :
    #{i : Fin 15 | cw b t i = true} % 8 = if b then 7 else 0 := by
  revert b t
  decide

/-! ### Fifteen to one, `|A⟩` -/

/-- The qubits of an `|A⟩` round: the output (`none`), fifteen code qubits, fifteen inputs
`|A⟩`, fifteen inputs `|Y⟩`. -/
abbrev AQ : Type := Option (Fin 15 ⊕ Fin 15 ⊕ Fin 15)

/-- The code qubit `i`. -/
abbrev AQ.c (i : Fin 15) : AQ := some (.inl i)

/-- The input `|A⟩` of the code qubit `i`. -/
abbrev AQ.a (i : Fin 15) : AQ := some (.inr (.inl i))

/-- The input `|Y⟩` of the code qubit `i`. -/
abbrev AQ.y (i : Fin 15) : AQ := some (.inr (.inr i))

/-- **The locations of an `|A⟩` round.** -/
inductive ALoc where
  /-- The preparation of the output in `|+⟩`. -/
  | pO
  /-- The preparation of the code qubit `i` (`|+⟩` on the pivots). -/
  | pC (i : Fin 15)
  /-- The encoder: the generator `j` at the code qubit `i`. -/
  | en (j : Fin 4) (i : Fin 15)
  /-- The `CNOT` from the output to the code qubit `i`. -/
  | eO (i : Fin 15)
  /-- The `CNOT` from the code qubit `i` to its input `|A⟩`. -/
  | gA (i : Fin 15)
  /-- The `CNOT` from the code qubit `i` to its input `|Y⟩`. -/
  | gY (i : Fin 15)
  /-- The `Z` measurement of the input `|A⟩` of `i`. -/
  | mA (i : Fin 15)
  /-- The measurement of the input `|Y⟩` of `i`, in the basis chosen on `mA i`. -/
  | mY (i : Fin 15)
  /-- The `X` measurement of the code qubit `i`. -/
  | mC (i : Fin 15)
  deriving DecidableEq, Fintype

/-- The code qubits are distinct. -/
theorem AQ.c_injective : Function.Injective AQ.c := fun _ _ h =>
  Sum.inl_injective (Option.some_injective _ h)

/-- **The program of an `|A⟩` round.** -/
def aProg : List (ALoc × Op AQ) :=
  [(.pO, .prep none)] ++
  (List.finRange 15).map (fun i => (ALoc.pC i, Op.prep (AQ.c i))) ++
  (List.finRange 4 ×ˢ List.finRange 15).map
    (fun p => (ALoc.en p.1 p.2, encOp AQ.c AQ.c_injective pvA p.1 p.2)) ++
  (List.finRange 15).map (fun i => (ALoc.eO i, Op.cnot none (AQ.c i) (by simp))) ++
  (List.finRange 15).map (fun i => (ALoc.gA i, Op.cnot (AQ.c i) (AQ.a i) (by simp))) ++
  (List.finRange 15).map (fun i => (ALoc.gY i, Op.cnot (AQ.c i) (AQ.y i) (by simp))) ++
  (List.finRange 15).map (fun i => (ALoc.mA i, Op.meas (AQ.a i))) ++
  (List.finRange 15).map (fun i => (ALoc.mY i, Op.meas (AQ.y i))) ++
  (List.finRange 15).map (fun i => (ALoc.mC i, Op.meas (AQ.c i)))

/-- **The bases of an `|A⟩` round on the record `r`**: the input `|Y⟩` of `i` is measured in
the `X` basis (no correction) exactly when the injection of `i` gave the outcome `1` (it
applied `T†`), in the `Z` basis (the correction `S`, since `S T = Z T†`) otherwise. -/
def aBas (r : ALoc → Bool) : ALoc → Bool
  | .pO => true
  | .pC i => decide (∃ j, pvA j = i)
  | .mY i => r (.mA i)
  | .mC _ => true
  | _ => false

/-- The stage of a location of an `|A⟩` round: the measurements of the inputs `|Y⟩` and of the
code qubits come after the injections. -/
def aStage : ALoc → ℕ
  | .mY _ => 1
  | .mC _ => 1
  | _ => 0

/-- **The frame bit of the output of an `|A⟩` round**, from the frame bits `fa`, `fy` of its
inputs and its record `r`: the parity of the corrected `X` outcomes, flipped when their
syndrome is not zero. The `X` outcome of `i` is corrected by the outcome of its input `|Y⟩`,
by the frame bit of its input `|A⟩` and, when the correction `S` was applied, by one plus the
frame bit of its input `|Y⟩`. -/
def aFrame (fa fy : Fin 15 → Bool) (r : ALoc → Bool) : Bool :=
  let μ : Fin 15 → Bool := fun i =>
    xor (xor (xor (r (.mC i)) (r (.mY i))) (fa i)) (!r (.mA i) && !fy i)
  xor (par μ) (syn 4 μ)

/-- The input of an `|A⟩` round: the vectors `wa`, `wy` on the inputs, `|0⟩` elsewhere. -/
noncomputable def aIn (wa wy : Fin 15 → F2 → ℂ) (σ : AQ → F2) : ℂ :=
  (∏ i, wa i (σ (AQ.a i))) * (∏ i, wy i (σ (AQ.y i))) *
    if σ none = 0 ∧ ∀ i, σ (AQ.c i) = 0 then 1 else 0

/-- The state after an `|A⟩` round with the record `r`: `ν` on the output, `|±⟩` on the code
qubits, `|0/1⟩` on the inputs `|A⟩`, and `|0/1⟩` or `|±⟩` on the inputs `|Y⟩`. -/
noncomputable def aOut (ν : F2 → ℂ) (r : ALoc → Bool) (σ : AQ → F2) : ℂ :=
  ν (σ none) * (∏ i, pmY (F2.ofBool (r (.mC i))) (σ (AQ.c i))) *
    (∏ i, dlt (F2.ofBool (r (.mA i))) (σ (AQ.a i))) *
    ∏ i, (if r (.mA i) then pmY (F2.ofBool (r (.mY i))) (σ (AQ.y i))
      else dlt (F2.ofBool (r (.mY i))) (σ (AQ.y i)))

/-! ### The computation of a round

On every branch whose `CNOT` and wait locations have the outcome `0`, the round is computed on
product vectors (`ARound.ablock_mulVec`): the encoder leaves a sum over the coset words of the
simplex code, the gadget of each code qubit acts on it by a diagonal operator, and the `X`
measurements of the code qubits leave the overlap `ARound.nuA` on the output. On its magic
states the diagonal operator of a gadget is the phase `T†` twisted by the corrected outcome of
its code qubit (`ARound.coef_good`); the sum over the code of these phases is `Z^f |A⟩` when the
syndrome vanishes and `0` otherwise (`ARound.sum_prod_eA`). -/

open BS5Compile (is2 om tD sD teD hatW)

namespace ARound

section Program

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- The Kraus operator of a location without fault is its ideal Kraus operator. -/
theorem kraus_zero (β : Bool) (op : Op Q) (c : Bool) :
    CSSTower.kraus β op 0 c = CSSTower.baseKraus β op c := by
  rw [CSSTower.kraus, STower.faultX_zero, STower.faultZ_zero, CSSTower.toF_zero,
    MagicRealize.pmat_zero_zero', Matrix.one_mul]

/-- The Kraus operator of a concatenation of programs: the second after the first. -/
theorem kprod_append (β : L → Bool) (F : L → Fault) (P P' : List (L × Op Q)) (m : L → Bool) :
    kprod β F (P ++ P') m = kprod β F P' m * kprod β F P m := by
  unfold kprod
  rw [List.foldl_append, DistillCircuit.foldl_kmul]

/-- The Kraus operator of a program with a first location `x`, on a vector. -/
theorem kprod_cons_mulVec (β : L → Bool) (F : L → Fault) (x : L × Op Q) (P : List (L × Op Q))
    (m : L → Bool) (v : (Q → F2) → ℂ) :
    kprod β F (x :: P) m *ᵥ v =
      kprod β F P m *ᵥ (CSSTower.kraus (β x.1) x.2 (F x.1) (m x.1) *ᵥ v) := by
  rw [show x :: P = [x] ++ P from rfl, kprod_append, ← Matrix.mulVec_mulVec]
  simp [kprod]

/-- A program with a location whose Kraus operator vanishes on the branch has the Kraus operator
`0`. -/
theorem kprod_eq_zero_of_mem (β : L → Bool) (F : L → Fault) {P : List (L × Op Q)}
    {x : L × Op Q} (hx : x ∈ P) (m : L → Bool)
    (h0 : CSSTower.kraus (β x.1) x.2 (F x.1) (m x.1) = 0) : kprod β F P m = 0 := by
  obtain ⟨P1, P2, rfl⟩ := List.append_of_mem hx
  rw [kprod_append, show x :: P2 = [x] ++ P2 from rfl, kprod_append]
  simp [kprod, h0]

omit [Fintype Q] [DecidableEq Q] in
/-- A location without fault does not flip its outcome. -/
theorem flipOf_zero (b : Bool) : CSSTower.flipOf b (0 : Fault) = false := by
  cases b <;> rfl

omit [Fintype Q] [DecidableEq Q] in
/-- Without faults, a program with no measurement labelled `l` leaves the record at `l`. -/
theorem foldl_qupd_of_forall_notMem [DecidableEq L] (β : L → Bool) (m : L → Bool)
    {P : List (L × Op Q)} {l : L} (h : ∀ q, (l, Op.meas q) ∉ P) (r₀ : L → Bool) :
    P.foldl (fun r x => CSSTower.qupd x.1 x.2
        (m x.1 + CSSTower.flipOf (β x.1) ((0 : L → Fault) x.1)) r) r₀ l = r₀ l := by
  induction P generalizing r₀ with
  | nil => rfl
  | cons x P ih =>
    rw [List.foldl_cons, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    obtain ⟨l', op⟩ := x
    cases op with
    | meas q =>
      have hl : l ≠ l' := fun e => h q (by rw [e]; exact List.mem_cons_self)
      exact Function.update_of_ne hl _ _
    | _ => rfl

omit [Fintype Q] [DecidableEq Q] in
/-- Without faults, the record of a measurement is its outcome. -/
theorem foldl_qupd_of_mem [DecidableEq L] (β : L → Bool) (m : L → Bool)
    {P : List (L × Op Q)} {l : L} {q : Q} (h : (l, Op.meas q) ∈ P) (r₀ : L → Bool) :
    P.foldl (fun r x => CSSTower.qupd x.1 x.2
        (m x.1 + CSSTower.flipOf (β x.1) ((0 : L → Fault) x.1)) r) r₀ l = m l := by
  induction P generalizing r₀ q with
  | nil => simp at h
  | cons x P ih =>
    rw [List.foldl_cons]
    by_cases h' : ∃ q', (l, Op.meas q') ∈ P
    · obtain ⟨q', hq'⟩ := h'
      exact ih hq' _
    · push Not at h'
      rw [foldl_qupd_of_forall_notMem β m h']
      rcases List.mem_cons.mp h with e | e
      · subst e
        simp [CSSTower.qupd, flipOf_zero]
      · exact absurd e (h' q)

omit [Fintype Q] [DecidableEq Q] in
/-- Without faults, the record of a measurement is its outcome. -/
theorem qrec_zero_of_mem [DecidableEq L] (β : L → Bool) {P : List (L × Op Q)} {l : L} {q : Q}
    (h : (l, Op.meas q) ∈ P) (m : L → Bool) : qrec β 0 P m l = m l :=
  foldl_qupd_of_mem β m h 0

/-- **A layer of single-qubit locations on distinct qubits, without faults**: if the location
`i` acts on the qubit `g i` by the kernel `k i`, the layer acts by the product kernel. -/
theorem kprod_layer {n : ℕ} (β : L → Bool) (m : L → Bool) (lab : Fin n → L) (op : Fin n → Op Q)
    (g : Fin n → Q) (hg : Function.Injective g) (k : Fin n → F2 → F2 → ℂ)
    (hk : ∀ i, DistillCircuit.ActsBy (CSSTower.kraus (β (lab i)) (op i) 0 (m (lab i))) (g i) (k i))
    (v : (Q → F2) → ℂ) (s : Q → F2) :
    (kprod β 0 ((List.finRange n).map fun i => (lab i, op i)) m *ᵥ v) s =
      ∑ t : Fin n → F2, (∏ i, k i (s (g i)) (t i)) * v (Function.extend g t s) := by
  induction n generalizing v s with
  | zero =>
    rw [List.finRange_zero, List.map_nil, show kprod β 0 ([] : List (L × Op Q)) m = 1 from rfl,
      Matrix.one_mulVec, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    congr 1
    funext q
    exact (Function.extend_apply' _ _ _ (by rintro ⟨i, _⟩; exact i.elim0)).symm
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, kprod_cons_mulVec]
    have e : ((fun i => (lab i, op i)) ∘ Fin.succ) =
        fun i : Fin n => ((lab ∘ Fin.succ) i, (op ∘ Fin.succ) i) := rfl
    rw [e]
    have hgs : Function.Injective (g ∘ Fin.succ) := hg.comp (Fin.succ_injective n)
    rw [ih (lab ∘ Fin.succ) (op ∘ Fin.succ) (g ∘ Fin.succ) hgs (k ∘ Fin.succ)
      (fun i => hk i.succ)]
    have hk0 := hk 0
    unfold DistillCircuit.ActsBy at hk0
    simp_rw [Pi.zero_apply, hk0]
    have h0 : ∀ t : Fin n → F2, Function.extend (g ∘ Fin.succ) t s (g 0) = s (g 0) := by
      intro t
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i (hg hi)
    simp_rw [h0, DistillCircuit.extend_cons hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← (Fin.consEquiv fun _ => F2).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Function.comp_apply]
    ring

/-- **A list of `CNOT`s and waits whose controls are not targets, without faults** acts on
basis states by adding the control bits to the targets. -/
theorem kprod_cnots (β : L → Bool) (m : L → Bool) (P : List (L × Op Q))
    (hloc : ∀ x ∈ P, β x.1 = false ∧ m x.1 = false ∧
      ((∃ a c h, x.2 = .cnot a c h) ∨ ∃ q, x.2 = .wait q))
    (hP : DistillCircuit.CtrlOK P) (v : (Q → F2) → ℂ) (s : Q → F2) :
    (kprod β 0 P m *ᵥ v) s = v (s + DistillCircuit.cshiftL P s) := by
  induction P generalizing v s with
  | nil => simp [kprod, DistillCircuit.cshiftL]
  | cons x P ih =>
    rw [kprod_cons_mulVec, ih (fun y hy => hloc y (List.mem_cons_of_mem _ hy))
      (fun y hy z hz => hP y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))]
    obtain ⟨hb, hm, hop⟩ := hloc x List.mem_cons_self
    have hx : DistillCircuit.cshift x.2 (s + DistillCircuit.cshiftL P s) =
        DistillCircuit.cshift x.2 s :=
      DistillCircuit.cshift_add_cshiftL (P := [x]) (fun x' hx' y hy => by
        rw [List.mem_singleton.mp hx']
        exact hP x List.mem_cons_self y (List.mem_cons_of_mem _ hy)) x
        List.mem_cons_self s s
    rcases hop with ⟨a, c, hac, he⟩ | ⟨q, he⟩
    · rw [Pi.zero_apply, hb, hm, he, kraus_zero]
      simp only [CSSTower.baseKraus, Bool.false_eq_true, ↓reduceIte]
      rw [DistillCircuit.actsBy_cnot_shift hac, ← he, hx, DistillCircuit.cshiftL_cons]
      congr 1
      abel
    · rw [Pi.zero_apply, hb, hm, he, kraus_zero]
      simp [CSSTower.baseKraus, DistillCircuit.cshiftL_cons, he, DistillCircuit.cshift]

/-- A Pauli `Z^z` on a vector. -/
theorem pmat_zero_mulVec (z : Q → F2) (v : (Q → F2) → ℂ) (s : Q → F2) :
    (CSSTower.pmat 0 z *ᵥ v) s = F2.sign ℂ (z ⬝ᵥ s) * v s := by
  simp only [mulVec, dotProduct, CSSTower.pmat_apply, add_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single s (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
  simp

/-- The preparation of `|+⟩` acts on its qubit by the kernel `(-1)^{c a} / 2`. -/
theorem actsBy_prepX (q : Q) (c : Bool) :
    DistillCircuit.ActsBy (CSSTower.kraus true (.prep q) 0 c) q
      fun _ a => (1 / 2 : ℂ) * F2.sign ℂ (F2.ofBool c * a) := by
  intro v s
  rw [kraus_zero]
  simp only [CSSTower.baseKraus, ↓reduceIte]
  rw [← Matrix.mulVec_mulVec, pmat_zero_mulVec, BS5Compile.measX_mulVec, F2.sum_eq,
    CSSTower.toF_single, BS5Compile.single_dot]
  have hs := BS5Compile.is2_sq
  rcases F2.eq_zero_or_eq_one (s q) with h | h
  · have e : Function.update s q 0 = s := by rw [← h, Function.update_eq_self]
    rw [h, e, zero_add]
    simp only [mul_zero, mul_one, F2.sign_zero, one_mul]
    ring
  · have e : Function.update s q 1 = s := by rw [← h, Function.update_eq_self]
    rw [h, e, show (1 : F2) + 1 = 0 from rfl]
    have h2 := F2.sign_mul_self (R := ℂ) (F2.ofBool c)
    simp only [mul_one, mul_zero, F2.sign_zero]
    linear_combination (1 / 2 : ℂ) * v (Function.update s q 0) * h2

/-- The preparation of `|0⟩` acts on its qubit by the kernel `|0⟩⟨c|`. -/
theorem actsBy_prepZ (q : Q) (c : Bool) :
    DistillCircuit.ActsBy (CSSTower.kraus false (.prep q) 0 c) q
      fun x a => if x = 0 ∧ a = F2.ofBool c then 1 else 0 := by
  rw [kraus_zero]
  exact DistillCircuit.actsBy_prepZ q c

/-- The `X` measurement acts on its qubit by the kernel `|±⟩⟨±|`. -/
theorem actsBy_measX (q : Q) (c : Bool) :
    DistillCircuit.ActsBy (CSSTower.kraus true (.meas q) 0 c) q
      fun x a => pmY (F2.ofBool c) x * pmY (F2.ofBool c) a := by
  intro v s
  rw [BS5Compile.k_measX, BS5Compile.measX_mulVec, F2.sum_eq]
  have hs := BS5Compile.is2_sq
  simp only [pmY]
  rcases F2.eq_zero_or_eq_one (s q) with h | h
  · have e : Function.update s q 0 = s := by rw [← h, Function.update_eq_self]
    rw [h, e, zero_add]
    simp only [mul_zero, F2.sign_zero, mul_one]
    linear_combination (-(v s) - F2.sign ℂ (F2.ofBool c) * v (Function.update s q 1)) * hs
  · have e : Function.update s q 1 = s := by rw [← h, Function.update_eq_self]
    rw [h, e, show (1 : F2) + 1 = 0 from rfl]
    have h2 := F2.sign_mul_self (R := ℂ) (F2.ofBool c)
    simp only [mul_one, mul_zero, F2.sign_zero]
    linear_combination (-(F2.sign ℂ (F2.ofBool c) * v (Function.update s q 0)) -
      F2.sign ℂ (F2.ofBool c) * F2.sign ℂ (F2.ofBool c) * v s) * hs - (1 / 2 : ℂ) * v s * h2

end Program

/-! ### Product vectors over the gadgets of the code qubits -/

/-- **A vector of an `|A⟩` round that is a product over the gadgets**: a function `C` of the
output and the code qubits, times a product over the code qubits `i` of a function `F i` of the
code qubit `i` and its two inputs. -/
noncomputable def pf (C : F2 → (Fin 15 → F2) → ℂ) (F : Fin 15 → F2 → F2 → F2 → ℂ)
    (σ : AQ → F2) : ℂ :=
  C (σ none) (fun i => σ (AQ.c i)) * ∏ i, F i (σ (AQ.c i)) (σ (AQ.a i)) (σ (AQ.y i))

/-- A product vector with the factor of the code qubit `i` set apart. -/
theorem pf_eq_mul (C : F2 → (Fin 15 → F2) → ℂ) (F : Fin 15 → F2 → F2 → F2 → ℂ) (σ : AQ → F2)
    (i : Fin 15) : pf C F σ = C (σ none) (fun i => σ (AQ.c i)) *
      (F i (σ (AQ.c i)) (σ (AQ.a i)) (σ (AQ.y i)) *
        ∏ i' ∈ {i}ᶜ, F i' (σ (AQ.c i')) (σ (AQ.a i')) (σ (AQ.y i'))) := by
  rw [pf, Fintype.prod_eq_mul_prod_compl i]

/-- A product vector whose factor at `i` is replaced by `G`, with that factor set apart. -/
theorem pf_update_eq_mul (C : F2 → (Fin 15 → F2) → ℂ) (F : Fin 15 → F2 → F2 → F2 → ℂ)
    (i : Fin 15) (G : F2 → F2 → F2 → ℂ) (σ : AQ → F2) :
    pf C (Function.update F i G) σ = C (σ none) (fun i => σ (AQ.c i)) *
      (G (σ (AQ.c i)) (σ (AQ.a i)) (σ (AQ.y i)) *
        ∏ i' ∈ {i}ᶜ, F i' (σ (AQ.c i')) (σ (AQ.a i')) (σ (AQ.y i'))) := by
  rw [pf_eq_mul _ _ _ i, Function.update_self]
  congr 2
  refine Finset.prod_congr rfl fun i' hi' => ?_
  rw [Function.update_of_ne (by simpa using hi')]

/-- A product vector on a basis state whose input `|A⟩` of `i` is changed to `x`. -/
theorem pf_update_a (C : F2 → (Fin 15 → F2) → ℂ) (F : Fin 15 → F2 → F2 → F2 → ℂ)
    (σ : AQ → F2) (i : Fin 15) (x : F2) :
    pf C F (Function.update σ (AQ.a i) x) = C (σ none) (fun i => σ (AQ.c i)) *
      (F i (σ (AQ.c i)) x (σ (AQ.y i)) *
        ∏ i' ∈ {i}ᶜ, F i' (σ (AQ.c i')) (σ (AQ.a i')) (σ (AQ.y i'))) := by
  rw [pf_eq_mul _ _ _ i]
  simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
    Function.update_of_ne, Option.some.injEq, Sum.inr.injEq]
  congr 2
  refine Finset.prod_congr rfl fun i' hi' => ?_
  have h : i' ≠ i := by simpa using hi'
  simp [h]

/-- A product vector on a basis state whose input `|Y⟩` of `i` is changed to `x`. -/
theorem pf_update_y (C : F2 → (Fin 15 → F2) → ℂ) (F : Fin 15 → F2 → F2 → F2 → ℂ)
    (σ : AQ → F2) (i : Fin 15) (x : F2) :
    pf C F (Function.update σ (AQ.y i) x) = C (σ none) (fun i => σ (AQ.c i)) *
      (F i (σ (AQ.c i)) (σ (AQ.a i)) x *
        ∏ i' ∈ {i}ᶜ, F i' (σ (AQ.c i')) (σ (AQ.a i')) (σ (AQ.y i'))) := by
  rw [pf_eq_mul _ _ _ i]
  simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
    Function.update_of_ne, Option.some.injEq, Sum.inr.injEq]
  congr 2
  refine Finset.prod_congr rfl fun i' hi' => ?_
  have h : i' ≠ i := by simpa using hi'
  simp [h]

/-- The `CNOT` from the code qubit `i` to its input `|A⟩`. -/
theorem cnotA_pf (C : F2 → (Fin 15 → F2) → ℂ) (F : Fin 15 → F2 → F2 → F2 → ℂ) (i : Fin 15) :
    Clifford.cnot (AQ.c i) (AQ.a i) *ᵥ pf C F =
      pf C (Function.update F i fun x y z => F i x (y + x) z) := by
  funext σ
  rw [MagicRealize.cnot_mulVec (by simp), pf_update_a, pf_update_eq_mul]

/-- The `CNOT` from the code qubit `i` to its input `|Y⟩`. -/
theorem cnotY_pf (C : F2 → (Fin 15 → F2) → ℂ) (F : Fin 15 → F2 → F2 → F2 → ℂ) (i : Fin 15) :
    Clifford.cnot (AQ.c i) (AQ.y i) *ᵥ pf C F =
      pf C (Function.update F i fun x y z => F i x y (z + x)) := by
  funext σ
  rw [MagicRealize.cnot_mulVec (by simp), pf_update_y, pf_update_eq_mul]

/-- The `Z` measurement of the input `|A⟩` of the code qubit `i`. -/
theorem measZA_pf (C : F2 → (Fin 15 → F2) → ℂ) (F : Fin 15 → F2 → F2 → F2 → ℂ) (i : Fin 15)
    (b : F2) : Pauli.measProj (Pauli.Z (AQ.a i)) b *ᵥ pf C F =
      pf C (Function.update F i fun x y z => if y = b then F i x y z else 0) := by
  funext σ
  rw [MagicRealize.measZ_mulVec, pf_update_eq_mul, pf_eq_mul _ _ _ i]
  split_ifs <;> ring

/-- The `Z` measurement of the input `|Y⟩` of the code qubit `i`. -/
theorem measZY_pf (C : F2 → (Fin 15 → F2) → ℂ) (F : Fin 15 → F2 → F2 → F2 → ℂ) (i : Fin 15)
    (b : F2) : Pauli.measProj (Pauli.Z (AQ.y i)) b *ᵥ pf C F =
      pf C (Function.update F i fun x y z => if z = b then F i x y z else 0) := by
  funext σ
  rw [MagicRealize.measZ_mulVec, pf_update_eq_mul, pf_eq_mul _ _ _ i]
  split_ifs <;> ring

/-- The `X` measurement of the input `|Y⟩` of the code qubit `i`. -/
theorem measXY_pf (C : F2 → (Fin 15 → F2) → ℂ) (F : Fin 15 → F2 → F2 → F2 → ℂ) (i : Fin 15)
    (b : F2) : Pauli.measProj (Pauli.X (AQ.y i)) b *ᵥ pf C F =
      pf C (Function.update F i fun x y z =>
        (1 / 2 : ℂ) * (F i x y z + F2.sign ℂ b * F i x y (z + 1))) := by
  funext σ
  rw [BS5Compile.measX_mulVec, pf_update_y, pf_update_eq_mul, pf_eq_mul _ _ _ i]
  ring

/-- **A layer of gadget locations**: if the location of the code qubit `i` replaces the factor
`F i` of a product vector by `T i (F i)`, the layer replaces every factor. -/
theorem kprod_pf (β m : ALoc → Bool) (lab : Fin 15 → ALoc) (op : Fin 15 → Op AQ)
    (T : Fin 15 → (F2 → F2 → F2 → ℂ) → F2 → F2 → F2 → ℂ)
    (h : ∀ i C F, CSSTower.kraus (β (lab i)) (op i) 0 (m (lab i)) *ᵥ pf C F =
      pf C (Function.update F i (T i (F i))))
    (C : F2 → (Fin 15 → F2) → ℂ) (F : Fin 15 → F2 → F2 → F2 → ℂ) :
    kprod β 0 ((List.finRange 15).map fun i => (lab i, op i)) m *ᵥ pf C F =
      pf C (fun i => T i (F i)) := by
  have key : ∀ l : List (Fin 15), l.Nodup → ∀ F : Fin 15 → F2 → F2 → F2 → ℂ,
      kprod β 0 (l.map fun i => (lab i, op i)) m *ᵥ pf C F =
        pf C (fun i => if i ∈ l then T i (F i) else F i) := by
    intro l hl
    induction l with
    | nil => intro F; simp [kprod]
    | cons i l ih =>
      intro F
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      rw [List.map_cons, kprod_cons_mulVec]
      simp only [Pi.zero_apply]
      rw [h, ih hl]
      congr 1
      funext i'
      by_cases e : i' = i
      · subst e
        simp [hi]
      · simp [e]
  rw [key _ (List.nodup_finRange 15)]
  simp

/-! ### The encoder -/

/-- The kernel of the preparation of the code qubit `i` with the outcome bit `c`: `|+⟩` on the
pivots, `|0⟩` elsewhere. -/
noncomputable def kPrep (c : Bool) (i : Fin 15) (x a : F2) : ℂ :=
  if ∃ j, pvA j = i then (1 / 2 : ℂ) * F2.sign ℂ (F2.ofBool c * a) else if x = 0 ∧ a =
    F2.ofBool c then 1 else 0

/-- The product of the inputs `|A⟩` and `|Y⟩` on a basis state. -/
noncomputable def uIn (wa wy : Fin 15 → F2 → ℂ) (σ : AQ → F2) : ℂ :=
  (∏ i, wa i (σ (AQ.a i))) * ∏ i, wy i (σ (AQ.y i))

/-- The vector after the preparations of the output and of the code qubits. -/
theorem prep_mulVec (β m : ALoc → Bool) (hβO : β .pO = true)
    (hβC : ∀ i, β (.pC i) = decide (∃ j, pvA j = i)) (wa wy : Fin 15 → F2 → ℂ) :
    kprod β 0 ([(ALoc.pO, Op.prep none)] ++
      (List.finRange 15).map (fun i => (ALoc.pC i, Op.prep (AQ.c i)))) m *ᵥ aIn wa wy =
      fun σ => (1 / 2 : ℂ) * uIn wa wy σ * ∏ i, kPrep (m (.pC i)) i (σ (AQ.c i)) 0 := by
  have hc : Function.Injective AQ.c := AQ.c_injective
  funext s
  rw [kprod_append, ← Matrix.mulVec_mulVec,
    kprod_layer β m ALoc.pC (fun i => Op.prep (AQ.c i)) AQ.c hc (fun i => kPrep (m (.pC i)) i)
      (fun i => ?_)]
  · have h0 : ∀ σ : AQ → F2, (kprod β 0 [(ALoc.pO, Op.prep none)] m *ᵥ aIn wa wy) σ =
        (1 / 2 : ℂ) * uIn wa wy σ * if ∀ i, σ (AQ.c i) = 0 then 1 else 0 := by
      intro σ
      have e : kprod β 0 [(ALoc.pO, Op.prep (none : AQ))] m =
          CSSTower.kraus true (Op.prep none) 0 (m .pO) := by
        simp [kprod, hβO]
      rw [e, actsBy_prepX, F2.sum_eq]
      simp only [aIn, uIn, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
        Function.update_of_ne, true_and, one_ne_zero, false_and, ite_false, mul_zero, add_zero,
        F2.sign_zero]
      ring
    simp_rw [h0]
    have hu : ∀ t : Fin 15 → F2, uIn wa wy (Function.extend AQ.c t s) = uIn wa wy s := by
      intro t
      simp only [uIn]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
        (Finset.prod_congr rfl fun i _ => ?_)
      · rw [Function.extend_apply' _ _ _ (by simp)]
      · rw [Function.extend_apply' _ _ _ (by simp)]
    simp_rw [hu, hc.extend_apply]
    rw [Finset.sum_eq_single 0]
    · simp only [Pi.zero_apply, implies_true, ite_true, mul_one]
      ring
    · intro t _ ht
      have : ¬ ∀ i, t i = 0 := fun h => ht (funext h)
      simp [this]
    · simp
  · rw [hβC i]
    by_cases h : ∃ j, pvA j = i
    · have e : kPrep (m (.pC i)) i = fun _ a => (1 / 2 : ℂ) * F2.sign ℂ (F2.ofBool (m (.pC i)) * a)
        := by
        funext x a
        simp only [kPrep, h, ite_true]
      rw [e, decide_eq_true h]
      exact actsBy_prepX (AQ.c i) (m (.pC i))
    · have e : kPrep (m (.pC i)) i = fun x a => if x = 0 ∧ a =
        F2.ofBool (m (.pC i)) then 1 else 0 := by
        funext x a
        simp only [kPrep, h, ite_false]
      rw [e, decide_eq_false h]
      exact actsBy_prepZ (AQ.c i) (m (.pC i))

/-- The bits added by the encoder location of the generator `j` at the code qubit `i`. -/
theorem cshift_encOp (j : Fin 4) (i : Fin 15) (s : AQ → F2) :
    DistillCircuit.cshift (encOp AQ.c AQ.c_injective pvA j i) s =
      if gen j i = true ∧ i ≠ pvA j then Pi.single (AQ.c i) (s (AQ.c (pvA j))) else 0 := by
  unfold encOp
  split_ifs <;> rfl

/-- The targets of the encoder are not pivots. -/
theorem ne_pvA_of_gen {j j' : Fin 4} {i : Fin 15} (h : gen j' i = true ∧ i ≠ pvA j') :
    i ≠ pvA j := by
  revert j j' i
  decide

/-- The encoder of the `[15, 4, 8]` simplex code. -/
abbrev encL : List (ALoc × Op AQ) :=
  (List.finRange 4 ×ˢ List.finRange 15).map
    (fun p => (ALoc.en p.1 p.2, encOp AQ.c AQ.c_injective pvA p.1 p.2))

/-- The encoder, generator by generator. -/
theorem encL_eq : encL = (List.finRange 4).flatMap
    (fun j => (List.finRange 15).map
      (fun i => (ALoc.en j i, encOp AQ.c AQ.c_injective pvA j i))) := by
  rw [encL, show List.finRange 4 ×ˢ List.finRange 15 = (List.finRange 4).flatMap
    (fun j => (List.finRange 15).map (fun i => (j, i))) from rfl, List.map_flatMap]
  simp only [List.map_map]
  rfl

/-- The bits added by the encoder: the sum over its locations. -/
theorem cshiftL_encL (s : AQ → F2) :
    DistillCircuit.cshiftL encL s =
      ∑ j : Fin 4, ∑ i : Fin 15, DistillCircuit.cshift (encOp AQ.c AQ.c_injective pvA j i) s := by
  rw [encL_eq, DistillCircuit.cshiftL_flatMap, Fin.sum_univ_def]
  simp only [DistillCircuit.cshiftL_finRange]

/-- The locations of the encoder. -/
theorem mem_encL {x : ALoc × Op AQ} (hx : x ∈ encL) :
    ∃ j i, x = (ALoc.en j i, encOp AQ.c AQ.c_injective pvA j i) := by
  obtain ⟨⟨j, i⟩, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨j, i, rfl⟩

/-- No control of the encoder is a target of the encoder. -/
theorem ctrlOK_encL : DistillCircuit.CtrlOK encL := by
  intro x hx y hy s u
  obtain ⟨j, i, rfl⟩ := mem_encL hx
  obtain ⟨j', i', rfl⟩ := mem_encL hy
  simp only [cshift_encOp]
  split_ifs with h h'
  · rw [Pi.add_apply, Pi.single_eq_of_ne (fun e => ne_pvA_of_gen h' (AQ.c_injective e).symm),
      add_zero]
  · rw [add_zero]
  · rfl

/-- The bit added by the encoder to the code qubit `i`: the pivots of the generators of `i`. -/
theorem cshiftL_encL_c (t : AQ → F2) (i : Fin 15) :
    DistillCircuit.cshiftL encL t (AQ.c i) =
      ∑ j, if gen j i = true ∧ i ≠ pvA j then t (AQ.c (pvA j)) else 0 := by
  rw [cshiftL_encL, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [cshift_encOp]
    split_ifs <;> simp
  · intro i' _ hi'
    rw [cshift_encOp]
    split_ifs
    · exact Pi.single_eq_of_ne (fun e => hi' (AQ.c_injective e).symm) _
    · rfl
  · simp

/-- The encoder adds nothing to the qubits other than the code qubits. -/
theorem cshiftL_encL_of_notMem (t : AQ → F2) {q : AQ} (hq : ∀ i, q ≠ AQ.c i) :
    DistillCircuit.cshiftL encL t q = 0 := by
  rw [cshiftL_encL, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [cshift_encOp]
  split_ifs
  · exact Pi.single_eq_of_ne (hq i) _
  · rfl

/-- The `CNOT`s from the output to the code qubits. -/
abbrev outL : List (ALoc × Op AQ) :=
  (List.finRange 15).map (fun i => (ALoc.eO i, Op.cnot none (AQ.c i) (by simp)))

/-- The bits added by the `CNOT`s from the output: the output bit on every code qubit. -/
theorem cshiftL_outL (t : AQ → F2) :
    DistillCircuit.cshiftL outL t = ∑ i, Pi.single (AQ.c i) (t none) := by
  rw [DistillCircuit.cshiftL_finRange]
  rfl

/-- The bit added by the `CNOT`s from the output to the code qubit `i`. -/
theorem cshiftL_outL_c (t : AQ → F2) (i : Fin 15) :
    DistillCircuit.cshiftL outL t (AQ.c i) = t none := by
  rw [cshiftL_outL, Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    exact Pi.single_eq_of_ne (fun e => hi' (AQ.c_injective e).symm) _
  · simp

/-- The `CNOT`s from the output add nothing to the qubits other than the code qubits. -/
theorem cshiftL_outL_of_notMem (t : AQ → F2) {q : AQ} (hq : ∀ i, q ≠ AQ.c i) :
    DistillCircuit.cshiftL outL t q = 0 := by
  rw [cshiftL_outL, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (hq i) _

/-- No control of the `CNOT`s from the output is one of their targets. -/
theorem ctrlOK_outL : DistillCircuit.CtrlOK outL := by
  intro x hx y hy s u
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i', _, rfl⟩ := List.mem_map.mp hy
  change (Pi.single (AQ.c i) ((s + Pi.single (AQ.c i') (u none) : AQ → F2) none) : AQ → F2) =
    (Pi.single (AQ.c i) (s none) : AQ → F2)
  rw [Pi.add_apply, Pi.single_eq_of_ne (by simp), add_zero]

/-- The weight of the code qubits after the encoder: the product of the kernels of their
preparations at the basis state of the code qubits before the encoder. -/
noncomputable def encW (mp : Fin 15 → Bool) (b : F2) (x : Fin 15 → F2) : ℂ :=
  (1 / 2 : ℂ) * ∏ i, kPrep (mp i) i
    (x i + b + ∑ j, if gen j i = true ∧ i ≠ pvA j then x (pvA j) + b else 0) 0

/-- **The vector after the encoder.** -/
theorem encode_mulVec (β m : ALoc → Bool) (hβE : ∀ j i, β (.en j i) = false)
    (hβO : ∀ i, β (.eO i) = false) (hmE : ∀ j i, m (.en j i) = false)
    (hmO : ∀ i, m (.eO i) = false) (mp : Fin 15 → Bool) (wa wy : Fin 15 → F2 → ℂ) :
    kprod β 0 (encL ++ outL) m *ᵥ
        (fun σ => (1 / 2 : ℂ) * uIn wa wy σ * ∏ i, kPrep (mp i) i (σ (AQ.c i)) 0) =
      pf (encW mp) (fun i _ y z => wa i y * wy i z) := by
  funext s
  rw [kprod_append, ← Matrix.mulVec_mulVec]
  rw [kprod_cnots β m outL ?_ ctrlOK_outL, kprod_cnots β m encL ?_ ctrlOK_encL]
  · have htq : ∀ q : AQ, (∀ i, q ≠ AQ.c i) → ((s + DistillCircuit.cshiftL outL s) +
        DistillCircuit.cshiftL encL (s + DistillCircuit.cshiftL outL s)) q = s q := by
      intro q hq
      rw [Pi.add_apply, cshiftL_encL_of_notMem _ hq, add_zero, Pi.add_apply,
        cshiftL_outL_of_notMem s hq, add_zero]
    have htc : ∀ i, (s + DistillCircuit.cshiftL outL s) (AQ.c i) = s (AQ.c i) + s none :=
      fun i => by rw [Pi.add_apply, cshiftL_outL_c]
    have hu : uIn wa wy ((s + DistillCircuit.cshiftL outL s) +
        DistillCircuit.cshiftL encL (s + DistillCircuit.cshiftL outL s)) = uIn wa wy s := by
      simp only [uIn]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
        (Finset.prod_congr rfl fun i _ => ?_)
      · rw [htq _ (fun _ => by simp)]
      · rw [htq _ (fun _ => by simp)]
    rw [hu, pf, encW, uIn, ← Finset.prod_mul_distrib]
    simp only [Pi.add_apply (s + DistillCircuit.cshiftL outL s), cshiftL_encL_c, htc]
    ring
  · intro x hx
    obtain ⟨j, i, rfl⟩ := mem_encL hx
    refine ⟨hβE j i, hmE j i, ?_⟩
    unfold encOp
    split_ifs with h
    · exact Or.inl ⟨_, _, fun e => h.2 (AQ.c_injective e).symm, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨hβO i, hmO i, Or.inl ⟨_, _, _, rfl⟩⟩

/-! ### The gadgets -/

/-- **The operator applied to the code qubit `i` by its gadget**, on the branch `m`: the
injection of the input `wa i` with the outcome `m (mA i)`, then the input `wy i` measured in the
`Z` basis (outcome `m (mY i)`) or, when `m (mA i)` is `1`, in the `X` basis. -/
noncomputable def gG (m : ALoc → Bool) (wa wy : Fin 15 → F2 → ℂ) (i : Fin 15) (x : F2) : ℂ :=
  wa i (F2.ofBool (m (.mA i)) + x) *
    if m (.mA i) then BS5Compile.is2 * BS5Compile.hatW (wy i) (F2.ofBool (m (.mY i))) *
      F2.sign ℂ (F2.ofBool (m (.mY i)) * x)
    else wy i (F2.ofBool (m (.mY i)) + x)

/-- **The vector after the gadgets**: the code qubits carry the diagonal operators of their
gadgets, the inputs are left in the states of their measurements. -/
theorem gadget_mulVec (β m : ALoc → Bool) (hβA : ∀ i, β (.gA i) = false)
    (hβY : ∀ i, β (.gY i) = false) (hβmA : ∀ i, β (.mA i) = false)
    (hβmY : ∀ i, β (.mY i) = m (.mA i)) (hmA : ∀ i, m (.gA i) = false)
    (hmY : ∀ i, m (.gY i) = false) (C : F2 → (Fin 15 → F2) → ℂ) (wa wy : Fin 15 → F2 → ℂ) :
    kprod β 0 ((List.finRange 15).map (fun i => (ALoc.gA i, Op.cnot (AQ.c i) (AQ.a i) (by simp))) ++
      (List.finRange 15).map (fun i => (ALoc.gY i, Op.cnot (AQ.c i) (AQ.y i) (by simp))) ++
      (List.finRange 15).map (fun i => (ALoc.mA i, Op.meas (AQ.a i))) ++
      (List.finRange 15).map (fun i => (ALoc.mY i, Op.meas (AQ.y i)))) m *ᵥ
        pf C (fun i _ y z => wa i y * wy i z) =
      pf C (fun i x y z => gG m wa wy i x * dlt (F2.ofBool (m (.mA i))) y *
        if m (.mA i) then pmY (F2.ofBool (m (.mY i))) z else dlt (F2.ofBool (m (.mY i))) z) := by
  simp only [kprod_append, ← Matrix.mulVec_mulVec]
  rw [kprod_pf β m ALoc.gA (fun i => Op.cnot (AQ.c i) (AQ.a i) (by simp))
      (fun _ G x y z => G x (y + x) z) (fun i C F => by
        rw [hβA, hmA, kraus_zero]
        exact cnotA_pf C F i),
    kprod_pf β m ALoc.gY (fun i => Op.cnot (AQ.c i) (AQ.y i) (by simp))
      (fun _ G x y z => G x y (z + x)) (fun i C F => by
        rw [hβY, hmY, kraus_zero]
        exact cnotY_pf C F i),
    kprod_pf β m ALoc.mA (fun i => Op.meas (AQ.a i))
      (fun i G x y z => if y = F2.ofBool (m (.mA i)) then G x y z else 0) (fun i C F => by
        rw [hβmA, BS5Compile.k_measZ]
        exact measZA_pf C F i _),
    kprod_pf β m ALoc.mY (fun i => Op.meas (AQ.y i))
      (fun i G => if m (.mA i) then
        (fun x y z => (1 / 2 : ℂ) * (G x y z + F2.sign ℂ (F2.ofBool (m (.mY i))) * G x y (z + 1)))
        else fun x y z => if z = F2.ofBool (m (.mY i)) then G x y z else 0) (fun i C F => by
        rw [hβmY]
        cases m (.mA i)
        · rw [BS5Compile.k_measZ]
          exact measZY_pf C F i _
        · rw [BS5Compile.k_measX]
          exact measXY_pf C F i _)]
  congr 1
  funext i x y z
  simp only [gG]
  cases m (.mA i)
  · simp only [Bool.false_eq_true, ite_false, CSSTower.bf_false, zero_add, dlt]
    split_ifs with h1 h2 <;> simp_all
  · simp only [ite_true, CSSTower.bf_true, dlt]
    by_cases h : y = 1
    · subst h
      have hw := BS5Compile.hatW_spec (wy i) (F2.ofBool (m (.mY i))) z x
      simp only [ite_true, pmY]
      linear_combination wa i (1 + x) * hw
    · simp only [h, ite_false]
      ring

/-- **The `X` measurements of the code qubits** project the code qubits on `|±⟩`: the output is
left in the overlap of the code part of the vector with the measured states. -/
theorem measC_mulVec (β m : ALoc → Bool) (hβ : ∀ i, β (.mC i) = true)
    (C : F2 → (Fin 15 → F2) → ℂ) (G D E : Fin 15 → F2 → ℂ) :
    kprod β 0 ((List.finRange 15).map (fun i => (ALoc.mC i, Op.meas (AQ.c i)))) m *ᵥ
        pf C (fun i x y z => G i x * D i y * E i z) =
      fun s => (∑ t : Fin 15 → F2, C (s none) t * ∏ i, pmY (F2.ofBool (m (.mC i))) (t i) * G i (t
        i)) *
        (∏ i, pmY (F2.ofBool (m (.mC i))) (s (AQ.c i))) * (∏ i, D i (s (AQ.a i))) *
          ∏ i, E i (s (AQ.y i)) := by
  funext s
  rw [kprod_layer β m ALoc.mC (fun i => Op.meas (AQ.c i)) AQ.c AQ.c_injective
    (fun i x a => pmY (F2.ofBool (m (.mC i))) x * pmY (F2.ofBool (m (.mC i))) a)
    (fun i => by rw [hβ]; exact actsBy_measX (AQ.c i) (m (.mC i)))]
  have hx : ∀ (t : Fin 15 → F2) (q : AQ), (∀ i, q ≠ AQ.c i) →
      Function.extend AQ.c t s q = s q := fun t q hq =>
    Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact hq i hi.symm)
  simp only [pf, AQ.c_injective.extend_apply]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hxa : ∀ i, Function.extend AQ.c t s (AQ.a i) = s (AQ.a i) :=
    fun i => hx t _ (fun _ => by simp)
  have hxy : ∀ i, Function.extend AQ.c t s (AQ.y i) = s (AQ.y i) :=
    fun i => hx t _ (fun _ => by simp)
  rw [hx t none (fun _ => by simp)]
  simp only [hxa, hxy, Finset.prod_mul_distrib]
  ring

/-- **The output of an `|A⟩` round** on the branch `m`: the overlap of the encoded code
qubits, carrying the operators of their gadgets, with the measured states `|±⟩`. -/
noncomputable def nuA (wa wy : Fin 15 → F2 → ℂ) (m : ALoc → Bool) (b : F2) : ℂ :=
  ∑ t : Fin 15 → F2, encW (fun i => m (.pC i)) b t *
    ∏ i, pmY (F2.ofBool (m (.mC i))) (t i) * gG m wa wy i (t i)

/-- **Every branch of an `|A⟩` round on which the unitary locations are ideal**: the program
maps the input to the product of `nuA` on the output with the measured states. -/
theorem ablock_mulVec (wa wy : Fin 15 → F2 → ℂ) (m r : ALoc → Bool)
    (hrA : ∀ i, r (.mA i) = m (.mA i)) (hrY : ∀ i, r (.mY i) = m (.mY i))
    (hrC : ∀ i, r (.mC i) = m (.mC i)) (hE : ∀ j i, m (.en j i) = false)
    (hO : ∀ i, m (.eO i) = false) (hA : ∀ i, m (.gA i) = false)
    (hY : ∀ i, m (.gY i) = false) :
    kprod (aBas r) 0 aProg m *ᵥ aIn wa wy = aOut (nuA wa wy m) r := by
  have e : aProg = (([(ALoc.pO, Op.prep none)] ++
      (List.finRange 15).map (fun i => (ALoc.pC i, Op.prep (AQ.c i)))) ++ (encL ++ outL)) ++
      ((List.finRange 15).map (fun i => (ALoc.gA i, Op.cnot (AQ.c i) (AQ.a i) (by simp))) ++
      (List.finRange 15).map (fun i => (ALoc.gY i, Op.cnot (AQ.c i) (AQ.y i) (by simp))) ++
      (List.finRange 15).map (fun i => (ALoc.mA i, Op.meas (AQ.a i))) ++
      (List.finRange 15).map (fun i => (ALoc.mY i, Op.meas (AQ.y i)))) ++
      (List.finRange 15).map (fun i => (ALoc.mC i, Op.meas (AQ.c i))) := by
    simp only [aProg, List.append_assoc]
  have hEnc : kprod (aBas r) 0 (([(ALoc.pO, Op.prep none)] ++
      (List.finRange 15).map (fun i => (ALoc.pC i, Op.prep (AQ.c i)))) ++ (encL ++ outL)) m *ᵥ
        aIn wa wy = pf (encW fun i => m (.pC i)) (fun i _ y z => wa i y * wy i z) := by
    rw [kprod_append, ← Matrix.mulVec_mulVec, prep_mulVec (aBas r) m rfl (fun _ => rfl),
      encode_mulVec (aBas r) m (fun _ _ => rfl) (fun _ => rfl) hE hO]
  rw [e, kprod_append, kprod_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEnc,
    gadget_mulVec (aBas r) m (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hrA hA hY,
    measC_mulVec (aBas r) m (fun _ => rfl)]
  funext s
  simp only [aOut, nuA, hrA, hrY, hrC]

/-- A `CNOT` or wait location of an `|A⟩` round with the outcome `1` makes the branch vanish. -/
theorem kprod_aProg_eq_zero (β m : ALoc → Bool)
    (h : ¬ ((∀ j i, m (.en j i) = false) ∧ (∀ i, m (.eO i) = false) ∧
      (∀ i, m (.gA i) = false) ∧ (∀ i, m (.gY i) = false))) :
    kprod β 0 aProg m = 0 := by
  simp only [not_and_or, not_forall, Bool.not_eq_false] at h
  rcases h with ⟨j, i, hm⟩ | ⟨i, hm⟩ | ⟨i, hm⟩ | ⟨i, hm⟩
  · refine kprod_eq_zero_of_mem β 0 (x := (ALoc.en j i, encOp AQ.c AQ.c_injective pvA j i))
      (by simp [aProg]) m ?_
    rw [Pi.zero_apply, kraus_zero, hm]
    unfold encOp
    split_ifs <;> simp [CSSTower.baseKraus]
  · refine kprod_eq_zero_of_mem β 0
      (x := (ALoc.eO i, Op.cnot none (AQ.c i) (by simp))) (by simp [aProg]) m ?_
    rw [Pi.zero_apply, kraus_zero, hm]
    simp [CSSTower.baseKraus]
  · refine kprod_eq_zero_of_mem β 0
      (x := (ALoc.gA i, Op.cnot (AQ.c i) (AQ.a i) (by simp))) (by simp [aProg]) m ?_
    rw [Pi.zero_apply, kraus_zero, hm]
    simp [CSSTower.baseKraus]
  · refine kprod_eq_zero_of_mem β 0
      (x := (ALoc.gY i, Op.cnot (AQ.c i) (AQ.y i) (by simp))) (by simp [aProg]) m ?_
    rw [Pi.zero_apply, kraus_zero, hm]
    simp [CSSTower.baseKraus]

/-! ### The code words over `F2` -/

/-- The word `b 1 + ∑_j τ_j gen_j` of the coset `b` of the `[15, 4, 8]` simplex code, over
`F2`. -/
def cwF (b : F2) (τ : Fin 4 → F2) (i : Fin 15) : F2 :=
  b + ∑ j, if gen j i = true then τ j else 0

/-- The weights of the coset words modulo `8`, over `F2`. -/
theorem card_cwF (b : F2) (τ : Fin 4 → F2) :
    #{i | ¬cwF b τ i = 0} % 8 = if b = 0 then 0 else 7 := by
  revert b τ
  decide

/-- The generators at the pivots: `gen j (pvA j') = [j = j']`. -/
theorem gen_pvA (j j' : Fin 4) : gen j (pvA j') = decide (j = j') := by
  revert j j'
  decide

/-- Every position of the simplex code of length `15` lies in the support of a generator. -/
theorem exists_gen (i : Fin 15) : ∃ j : Fin 4, gen j i = true := by
  revert i
  decide

/-- The coset word at the pivot of `j`. -/
theorem cwF_pvA (b : F2) (τ : Fin 4 → F2) (j : Fin 4) : cwF b τ (pvA j) = b + τ j := by
  simp [cwF, gen_pvA]

/-- The syndrome bit `j` of a word over `F2`: its sum over the support of the generator `j`. -/
def synF (ν : Fin 15 → F2) (j : Fin 4) : F2 := ∑ i, if gen j i = true then ν i else 0

/-! ### The encoder weight -/

/-- **The weight of the encoder**: it vanishes unless every code qubit outside the pivots was
prepared with the outcome `0` and the word `x` is the coset word of its pivots. -/
theorem encW_eq (mp : Fin 15 → Bool) (b : F2) (x : Fin 15 → F2) :
    encW mp b x = if (∀ i, (¬∃ j, pvA j = i) → mp i = false) ∧
      x = cwF b (fun j => x (pvA j) + b) then (1 / 2) ^ 5 else 0 := by
  have hE : ∀ i, (¬∃ j, pvA j = i) →
      (x i + b + ∑ j, if gen j i = true ∧ i ≠ pvA j then x (pvA j) + b else 0) =
        x i + cwF b (fun j => x (pvA j) + b) i := by
    intro i hi
    have h' : ∀ j, (gen j i = true ∧ i ≠ pvA j) ↔ gen j i = true :=
      fun j => and_iff_left fun e => hi ⟨j, e.symm⟩
    simp only [h', cwF]
    ring
  have h2 : ∀ a c : F2, a + c = 0 ↔ a = c := by decide
  have h3 : ∀ a c : F2, c = a + (c + a) := by decide
  have hx : x = cwF b (fun j => x (pvA j) + b) ↔
      ∀ i, (¬∃ j, pvA j = i) → x i = cwF b (fun j => x (pvA j) + b) i := by
    refine ⟨fun h i _ => congrFun h i, fun h => funext fun i => ?_⟩
    by_cases hi : ∃ j, pvA j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [cwF_pvA]
      exact h3 b _
    · exact h i hi
  have hc : #{i : Fin 15 | ∃ j, pvA j = i} = 4 := by decide
  rw [encW]
  simp only [kPrep, mul_zero, F2.sign_zero, mul_one]
  rw [Finset.prod_ite, Finset.prod_const, hc, Finset.prod_boole]
  have hC : (∀ i ∈ ({i | ¬∃ j, pvA j = i} : Finset (Fin 15)),
      (x i + b + ∑ j, if gen j i = true ∧ i ≠ pvA j then x (pvA j) + b else 0) = 0 ∧
        0 = F2.ofBool (mp i)) ↔ (∀ i, (¬∃ j, pvA j = i) → mp i = false) ∧
      x = cwF b (fun j => x (pvA j) + b) := by
    rw [hx]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun i hi => (YRound.bf_eq_zero_iff _).mp (h i hi).2.symm, fun i hi => ?_⟩
      rw [← h2, ← hE i hi]
      exact (h i hi).1
    · intro h i hi
      refine ⟨?_, ((YRound.bf_eq_zero_iff _).mpr (h.1 i hi)).symm⟩
      rw [hE i hi, h2]
      exact h.2 i hi
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hC.mp h1) h2
  · exact absurd (hC.mpr h2) h1
  · ring

/-- Summing over the words `x` that are the coset words of their pivots is summing over the
coset words. -/
theorem sum_cwF (b : F2) (f : (Fin 15 → F2) → ℂ) :
    ∑ x : Fin 15 → F2, (if x = cwF b (fun j => x (pvA j) + b) then f x else 0) =
      ∑ τ, f (cwF b τ) := by
  have h3 : ∀ a c : F2, a + c + a = c := by decide
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (cwF b) (fun x j => x (pvA j) + b) ?_ ?_ ?_ ?_ ?_
  · intro τ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    congr 1
    funext j
    rw [cwF_pvA, h3]
  · intro x _
    exact Finset.mem_univ _
  · intro τ _
    funext j
    rw [cwF_pvA, h3]
  · intro x hx
    exact (Finset.mem_filter.mp hx).2.symm
  · intro τ _
    rfl

/-- **The output on the branches where the code qubits outside the pivots were prepared with
the outcome `0`**: a sum over the coset words. -/
theorem nuA_eq_sum (wa wy : Fin 15 → F2 → ℂ) (m : ALoc → Bool)
    (hmp : ∀ i, (¬∃ j, pvA j = i) → m (.pC i) = false) (b : F2) :
    nuA wa wy m b = (1 / 2) ^ 5 * ∑ τ : Fin 4 → F2,
      ∏ i, pmY (F2.ofBool (m (.mC i))) (cwF b τ i) * gG m wa wy i (cwF b τ i) := by
  rw [nuA, Finset.mul_sum, ← sum_cwF b fun t => (1 / 2) ^ 5 *
    ∏ i, pmY (F2.ofBool (m (.mC i))) (t i) * gG m wa wy i (t i)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [encW_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.2 h2
  · exact absurd ⟨hmp, h2⟩ h1
  · rw [zero_mul]

/-- The output vanishes on the branches where a code qubit outside the pivots was prepared with
the outcome `1`. -/
theorem nuA_eq_zero (wa wy : Fin 15 → F2 → ℂ) (m : ALoc → Bool)
    (hmp : ¬∀ i, (¬∃ j, pvA j = i) → m (.pC i) = false) : nuA wa wy m = 0 := by
  funext b
  rw [nuA, Pi.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [encW_eq]
  split_ifs with h
  · exact absurd h.1 hmp
  · rw [zero_mul]

/-! ### Phases -/

/-- `ω² = i`. -/
theorem om_mul_om : om * om = Complex.I := by
  calc om * om = om * (Complex.I * star om) := by rw [BS5Compile.I_mul_star_om]
    _ = Complex.I * (om * star om) := by ring
    _ = Complex.I := by rw [BS5Compile.om_mul_star, mul_one]

/-- `ω̄ = -i ω`. -/
theorem star_om_eq : star om = -Complex.I * om := by
  linear_combination (-Complex.I) * BS5Compile.I_mul_star_om + star om * Complex.I_sq

/-- `ω̄⁸ = 1`. -/
theorem star_om_pow_eight : star om ^ 8 = 1 := by
  have h2 : star om ^ 2 = -Complex.I := by
    rw [star_om_eq, mul_pow, sq om, om_mul_om, neg_sq, Complex.I_sq]
    ring
  rw [show 8 = 2 * 4 from rfl, pow_mul, h2, show (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 by ring,
    Complex.I_sq]
  norm_num

/-- `ω̄⁷ = ω`. -/
theorem star_om_pow_seven : star om ^ 7 = om := by
  linear_combination (-(star om ^ 7)) * BS5Compile.om_mul_star + om * star_om_pow_eight

/-- `T S = Z T†` on the diagonal. -/
theorem tD_mul_sD (x : F2) : tD x * sD x = F2.sign ℂ x * teD 1 x := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · simp [tD, sD, teD]
  · simp only [tD, sD, teD, one_ne_zero, ite_false, F2.sign_one, star_om_eq]
    ring

/-- The phase gate on a sum. -/
theorem sD_add (y x : F2) : sD (y + x) = sD y * F2.sign ℂ (y * x) * sD x := by
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    simp [sD, show (1 : F2) + 1 = 0 from rfl]

/-- `T X = ω T†` on the diagonal. -/
theorem tD_one_add (x : F2) : tD (1 + x) = om * teD 1 x := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · simp [tD, teD]
  · simp only [tD, teD, show (1 : F2) + 1 = 0 from rfl, one_ne_zero, ↓reduceIte]
    exact BS5Compile.om_mul_star.symm

/-- The amplitude `(-1)^{μ x} ω̄^x` of a code bit `x` carrying `T†` and the outcome `μ`. -/
noncomputable def eA (μ x : F2) : ℂ := F2.sign ℂ (μ * x) * teD 1 x

/-- Every function of one bit is a combination of the two amplitudes `eA μ` and `eA (μ + 1)`. -/
theorem eA_split (h : F2 → ℂ) (μ : F2) :
    ∃ α β : ℂ, ∀ x, h x = α * eA μ x + β * eA (μ + 1) x := by
  refine ⟨(h 0 + F2.sign ℂ μ * om * h 1) / 2, (h 0 - F2.sign ℂ μ * om * h 1) / 2, fun x => ?_⟩
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · simp only [eA, teD, mul_zero, F2.sign_zero, ite_true, mul_one]
    ring
  · simp only [eA, teD, mul_one, one_ne_zero, ite_false, F2.sign_add, F2.sign_one]
    linear_combination (-(h 1 * om * star om)) * F2.sign_mul_self (R := ℂ) μ -
      h 1 * BS5Compile.om_mul_star

/-- **The product of the amplitudes of the code bits**, all but `i₀` of which are multiples of
`eA (μ i)`: a combination of two products of the amplitudes `eA`, for `μ` and for `μ` flipped at
`i₀`. -/
theorem exists_prod_split {ι : Type} [Fintype ι] [DecidableEq ι] (h : ι → F2 → ℂ)
    (μ : ι → F2) (i₀ : ι) (hg : ∀ i, i ≠ i₀ → ∃ K : ℂ, ∀ x, h i x = K * eA (μ i) x) :
    ∃ α β : ℂ, ∀ x : ι → F2, ∏ i, h i (x i) =
      α * ∏ i, eA (μ i) (x i) + β * ∏ i, eA ((μ + Pi.single i₀ 1 : ι → F2) i) (x i) := by
  choose! K hK using hg
  obtain ⟨α, β, hαβ⟩ := eA_split (h i₀) (μ i₀)
  refine ⟨α * ∏ i ∈ univ.erase i₀, K i, β * ∏ i ∈ univ.erase i₀, K i, fun x => ?_⟩
  have hr : ∀ g : ι → ℂ, ∏ i, g i = g i₀ * ∏ i ∈ univ.erase i₀, g i :=
    fun g => (Finset.mul_prod_erase _ _ (mem_univ i₀)).symm
  have h1 : ∏ i ∈ univ.erase i₀, h i (x i) =
      (∏ i ∈ univ.erase i₀, K i) * ∏ i ∈ univ.erase i₀, eA (μ i) (x i) := by
    rw [← Finset.prod_mul_distrib]
    exact prod_congr rfl fun i hi => hK i (Finset.ne_of_mem_erase hi) (x i)
  have h2 : ∏ i ∈ univ.erase i₀, eA ((μ + Pi.single i₀ 1 : ι → F2) i) (x i) =
      ∏ i ∈ univ.erase i₀, eA (μ i) (x i) :=
    prod_congr rfl fun i hi => by
      rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  rw [hr (fun i => h i (x i)), hr (fun i => eA (μ i) (x i)), hr, hαβ, h1, h2, Pi.add_apply,
    Pi.single_eq_same]
  ring

/-! ### The character sum over the code -/

/-- The inner product of `ν` with a coset word: `b ∑ ν` plus the syndrome of `ν` weighted by
`τ`. -/
theorem sum_mul_cwF (ν : Fin 15 → F2) (b : F2) (τ : Fin 4 → F2) :
    ∑ i, ν i * cwF b τ i = b * ∑ i, ν i + ∑ j, τ j * synF ν j := by
  simp only [cwF, synF, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring) ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

/-- The character sum of one bit over `F2`. -/
theorem sum_sg_mul (s : F2) : ∑ t : F2, F2.sign ℂ (t * s) = if s = 0 then 2 else 0 := by
  rw [F2.sum_eq]
  rcases F2.eq_zero_or_eq_one s with rfl | rfl
  · norm_num
  · simp

/-- The character sum over four bits of an affine function. -/
theorem sum_sg_lin (A : F2) (s : Fin 4 → F2) :
    ∑ τ : Fin 4 → F2, F2.sign ℂ (A + ∑ j, τ j * s j) = F2.sign ℂ A * if ∀ j,
      s j = 0 then 16 else 0 := by
  simp only [F2.sign_add, ← YRound.prod_sg, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun j (t : F2) => F2.sign ℂ (t * s j))]
  simp only [sum_sg_mul, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- The phases `T†` of a coset word: `T` on the coset `1`, `1` on the code. -/
theorem prod_teD_cwF (b : F2) (τ : Fin 4 → F2) : ∏ i, teD 1 (cwF b τ i) = tD b := by
  have h : ∀ a : F2, teD 1 a = if a = 0 then 1 else star om := fun a => by simp [teD]
  simp only [h, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rw [← Nat.div_add_mod #{i | ¬cwF b τ i = 0} 8, pow_add, pow_mul, star_om_pow_eight, one_pow,
    one_mul, card_cwF]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp [tD]
  · simp only [one_ne_zero, ↓reduceIte, tD, star_om_pow_seven]

/-- **The code sum**: summed over the coset `b` of the simplex code, the amplitudes `eA ν`
vanish unless the syndrome of `ν` is zero, and are then `Z^{∑ ν} T |+⟩` up to a factor. -/
theorem sum_prod_eA (ν : Fin 15 → F2) (b : F2) :
    ∑ τ : Fin 4 → F2, ∏ i, eA (ν i) (cwF b τ i) =
      (if ∀ j, synF ν j = 0 then 16 else 0) * F2.sign ℂ (b * ∑ i, ν i) * tD b := by
  simp only [eA, Finset.prod_mul_distrib, prod_teD_cwF, YRound.prod_sg, sum_mul_cwF,
    ← Finset.sum_mul, sum_sg_lin]
  ring

/-! ### The gadgets on their magic states -/

/-- The corrected `X` outcome of the code qubit `i` on the record `r`, as in `aFrame`. -/
def aMu (fa fy : Fin 15 → Bool) (r : ALoc → Bool) (i : Fin 15) : Bool :=
  xor (xor (xor (r (.mC i)) (r (.mY i))) (fa i)) (!r (.mA i) && !fy i)

/-- The frame bit of an `|A⟩` round from the corrected outcomes. -/
theorem aFrame_eq (fa fy : Fin 15 → Bool) (r : ALoc → Bool) :
    aFrame fa fy r = xor (par (aMu fa fy r)) (syn 4 (aMu fa fy r)) := rfl

/-- `F2.ofBool` of an exclusive or. -/
theorem bf_xor (a b : Bool) : F2.ofBool (xor a b) = F2.ofBool a + F2.ofBool b := by
  cases a <;> cases b <;> decide

/-- The amplitudes of `Z^f |A⟩`. -/
theorem magZ_true (f : Bool) (a : F2) : magZ true f a = F2.sign ℂ (F2.ofBool f * a) * (is2 * tD a)
  := rfl

/-- The amplitudes of `Z^f |Y⟩`. -/
theorem magZ_false (f : Bool) (a : F2) : magZ false f a =
  F2.sign ℂ (F2.ofBool f * a) * (is2 * sD a) := rfl

/-- The gadget operator when the injection gave the outcome `0`. -/
theorem gG_of_false (m : ALoc → Bool) (wa wy : Fin 15 → F2 → ℂ) (i : Fin 15) (x : F2)
    (h : m (.mA i) = false) : gG m wa wy i x = wa i x * wy i (F2.ofBool (m (.mY i)) + x) := by
  simp [gG, h]

/-- The gadget operator when the injection gave the outcome `1`. -/
theorem gG_of_true (m : ALoc → Bool) (wa wy : Fin 15 → F2 → ℂ) (i : Fin 15) (x : F2)
    (h : m (.mA i) = true) :
    gG m wa wy i x = wa i (1 + x) * (is2 * hatW (wy i) (F2.ofBool (m (.mY i))) *
      F2.sign ℂ (F2.ofBool (m (.mY i)) * x)) := by
  simp [gG, h]

/-- **A gadget on its magic states**: the amplitude of the code bit `x`, measured with the
outcome of `mC i`, is `eA` of the corrected outcome of `i`, up to a factor independent of `x`. -/
theorem coef_good (m : ALoc → Bool) (wa wy : Fin 15 → F2 → ℂ) (fa fy : Fin 15 → Bool)
    (i : Fin 15) (ha : wa i = magZ true (fa i)) (hy : wy i = magZ false (fy i)) :
    ∃ K : ℂ, ∀ x, pmY (F2.ofBool (m (.mC i))) x * gG m wa wy i x =
      K * eA (F2.ofBool (aMu fa fy m i)) x := by
  simp only [aMu, bf_xor]
  cases hA : m (.mA i)
  · refine ⟨is2 * is2 * is2 * F2.sign ℂ (F2.ofBool (fy i) * F2.ofBool (m (.mY i))) * sD (F2.ofBool
      (m (.mY i))),
      fun x => ?_⟩
    simp only [gG_of_false m wa wy i x hA, Bool.not_false, Bool.true_and, CSSTower.bf_not, ha, hy,
      magZ_true, magZ_false, pmY, eA, sD_add, mul_add, add_mul, one_mul, F2.sign_add]
    linear_combination (is2 * is2 * is2 * F2.sign ℂ (F2.ofBool (fy i) * F2.ofBool (m (.mY i))) *
      sD (F2.ofBool (m (.mY i))) * F2.sign ℂ (F2.ofBool (m (.mC i)) * x) * F2.sign ℂ (F2.ofBool (fa
        i) * x) * F2.sign ℂ (F2.ofBool (fy i) * x) *
      F2.sign ℂ (F2.ofBool (m (.mY i)) * x)) * tD_mul_sD x
  · refine ⟨is2 * is2 * is2 * F2.sign ℂ (F2.ofBool (fa i)) * om * hatW (wy i) (F2.ofBool (m (.mY
      i))), fun x => ?_⟩
    simp only [gG_of_true m wa wy i x hA, Bool.not_true, Bool.false_and, CSSTower.bf_false,
      add_zero, ha, magZ_true, pmY, eA, tD_one_add, mul_add, add_mul, mul_one, F2.sign_add]
    ring

/-! ### The output -/

/-- **The output of an `|A⟩` round**: if the inputs of all code qubits but one are the magic
states with the frame bits told, the output is a multiple of `Z^f |A⟩`, `f` the frame bit. -/
theorem nuA_eq_smul (wa wy : Fin 15 → F2 → ℂ) (fa fy : Fin 15 → Bool) (m : ALoc → Bool)
    (h : ∃ i₀, ∀ i, i ≠ i₀ → wa i = magZ true (fa i) ∧ wy i = magZ false (fy i)) :
    ∃ c : ℂ, nuA wa wy m = c • magZ true (aFrame fa fy m) := by
  obtain ⟨i₀, hg⟩ := h
  by_cases hmp : ∀ i, (¬∃ j, pvA j = i) → m (.pC i) = false
  swap
  · exact ⟨0, by rw [nuA_eq_zero wa wy m hmp, zero_smul]⟩
  obtain ⟨α, β, hαβ⟩ := exists_prod_split (fun i x => pmY (F2.ofBool (m (.mC i))) x * gG m wa wy i
    x)
    (fun i => F2.ofBool (aMu fa fy m i)) i₀
    (fun i hi => coef_good m wa wy fa fy i (hg i hi).1 (hg i hi).2)
  set μ : Fin 15 → F2 := fun i => F2.ofBool (aMu fa fy m i) with hμ
  set μ' : Fin 15 → F2 := μ + Pi.single i₀ 1 with hμ'
  have hαβ' : ∀ x : Fin 15 → F2, ∏ i, pmY (F2.ofBool (m (.mC i))) (x i) * gG m wa wy i (x i) =
      α * ∏ i, eA (μ i) (x i) + β * ∏ i, eA (μ' i) (x i) := hαβ
  have hν : ∀ b, nuA wa wy m b = (1 / 2) ^ 5 * (α * (if ∀ j, synF μ j = 0 then 16 else 0) *
      F2.sign ℂ (b * ∑ i, μ i) + β * (if ∀ j, synF μ' j = 0 then 16 else 0) * F2.sign ℂ (b * ∑ i,
        μ' i)) *
      tD b := by
    intro b
    rw [nuA_eq_sum wa wy m hmp]
    simp only [hαβ', Finset.sum_add_distrib, ← Finset.mul_sum, sum_prod_eA]
    ring
  have hsum' : ∑ i, μ' i = ∑ i, μ i + 1 := by
    simp only [hμ', Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
  have hsyn' : ∀ j, synF μ' j = synF μ j + if gen j i₀ = true then 1 else 0 := by
    intro j
    have e : ∀ i, (if gen j i = true then μ' i else 0) = (if gen j i = true then μ i else 0) +
        (Pi.single i₀ (if gen j i₀ = true then (1 : F2) else 0) : Fin 15 → F2) i := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        split_ifs <;> simp [hμ']
      · simp [hμ', Pi.single_eq_of_ne hi]
    simp only [synF, e, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
  have hsj : ∀ j, F2.ofBool (par fun i => gen j i && aMu fa fy m i) = synF μ j := by
    intro j
    rw [YRound.bf_par, synF]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases gen j i <;> simp [hμ]
  have hsyn : syn 4 (aMu fa fy m) = false ↔ ∀ j, synF μ j = 0 := by
    simp only [syn, decide_eq_false_iff_not, not_exists, Bool.not_eq_true, ← hsj,
      YRound.bf_eq_zero_iff]
  have hframe : F2.ofBool (aFrame fa fy m) = ∑ i, μ i + F2.ofBool (syn 4 (aMu fa fy m)) := by
    rw [aFrame_eq, bf_xor, YRound.bf_par]
  by_cases hs : ∀ j, synF μ j = 0
  · have hs' : ¬∀ j, synF μ' j = 0 := by
      obtain ⟨j, hj⟩ := exists_gen i₀
      intro h'
      have h1 := h' j
      rw [hsyn' j, hs j, hj] at h1
      simp at h1
    refine ⟨α * is2, funext fun b => ?_⟩
    rw [hν, Pi.smul_apply, smul_eq_mul, magZ_true, hframe, hsyn.mpr hs, CSSTower.bf_false,
      add_zero, ite_eq_left hs, ite_eq_right hs',
      mul_comm (∑ i, μ i) b]
    linear_combination (-(α * F2.sign ℂ (b * ∑ i, μ i) * tD b)) * BS5Compile.is2_sq
  · have hsyn1 : syn 4 (aMu fa fy m) = true := by
      cases h1 : syn 4 (aMu fa fy m)
      · exact absurd (hsyn.mp h1) hs
      · rfl
    refine ⟨(1 / 2) ^ 5 * β * (if ∀ j, synF μ' j = 0 then 16 else 0) * 2 * is2,
      funext fun b => ?_⟩
    rw [hν, Pi.smul_apply, smul_eq_mul, magZ_true, hframe, hsyn1, CSSTower.bf_true, ← hsum',
      ite_eq_right hs, mul_comm (∑ i, μ' i) b]
    linear_combination (-(2 * (1 / 2) ^ 5 * β * (if ∀ j, synF μ' j = 0 then 16 else 0) *
      F2.sign ℂ (b * ∑ i, μ' i) * tD b)) * BS5Compile.is2_sq

end ARound

/-- **One round of `|A⟩` distillation, every branch** (Gottesman, Section 13.4). On the inputs
`wa`, `wy`, with the bases chosen on the record, every branch `m` leaves the product of a
vector `ν` on the output with the states of the measured qubits. If the inputs of all code
qubits but one are `Z^{fa i} |A⟩` and `Z^{fy i} |Y⟩`, then `ν` is a multiple of `Z^f |A⟩`, `f`
the frame bit of the record. -/
theorem ablock_spec (wa wy : Fin 15 → F2 → ℂ) (fa fy : Fin 15 → Bool) (m : ALoc → Bool) :
    ∃ ν : F2 → ℂ,
      kprod (aBas (qrec (fun _ => false) 0 aProg m)) 0 aProg m *ᵥ aIn wa wy =
        aOut ν (qrec (fun _ => false) 0 aProg m) ∧
      ((∃ i₀, ∀ i, i ≠ i₀ → wa i = magZ true (fa i) ∧ wy i = magZ false (fy i)) →
        ∃ c : ℂ, ν = c • magZ true (aFrame fa fy (qrec (fun _ => false) 0 aProg m))) := by
  set r := qrec (fun _ => false) 0 aProg m
  have hrA : ∀ i, r (.mA i) = m (.mA i) := fun i =>
    ARound.qrec_zero_of_mem _ (q := AQ.a i) (by simp [aProg]) m
  have hrY : ∀ i, r (.mY i) = m (.mY i) := fun i =>
    ARound.qrec_zero_of_mem _ (q := AQ.y i) (by simp [aProg]) m
  have hrC : ∀ i, r (.mC i) = m (.mC i) := fun i =>
    ARound.qrec_zero_of_mem _ (q := AQ.c i) (by simp [aProg]) m
  by_cases h0 : (∀ j i, m (.en j i) = false) ∧ (∀ i, m (.eO i) = false) ∧
      (∀ i, m (.gA i) = false) ∧ (∀ i, m (.gY i) = false)
  · obtain ⟨hE, hO, hA, hY⟩ := h0
    refine ⟨ARound.nuA wa wy m, ARound.ablock_mulVec wa wy m r hrA hrY hrC hE hO hA hY,
      fun h => ?_⟩
    have hf : aFrame fa fy r = aFrame fa fy m := by simp only [aFrame, hrA, hrY, hrC]
    rw [hf]
    exact ARound.nuA_eq_smul wa wy fa fy m h
  · refine ⟨0, ?_, fun _ => ⟨0, by simp⟩⟩
    rw [ARound.kprod_aProg_eq_zero _ m h0, Matrix.zero_mulVec]
    funext σ
    simp [aOut]

end BS5Fac
