/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Compile
import FTQCLean.FT.Tower.CSS.Circuits.SteaneGadgets
/-!
# One round of distillation of `|Y⟩` as a CSS circuit

Gottesman, Section 13.4. The universal class of the `[[25, 1, 5]]` line tower
(`BS5Tower.UCirc`) has preparations of `|0⟩` and `|+⟩`, `CNOT`s, `Z` and `X` measurements with
bases chosen by classical feed-forward, and no other gate: the phase gate itself consumes a
state `|Y⟩ = S|+⟩`. This file writes one round of distillation in this class, for the two
states it needs:

* **`|Y⟩`, seven to one** (`yProg`): an output qubit `o` in `|+⟩` and seven code qubits are
  prepared in `∑_b |b⟩ |b 1 + v⟩`, `v` in the `[7, 3, 4]` simplex code; every code qubit
  receives the phase gate from one input `|Y⟩` (a `CNOT` into the input and its `Z`
  measurement, exact up to a `Z`); the code qubits are measured in the `X` basis.
* **`|A⟩ = T|+⟩`, fifteen to one** (`BS5Fac.aProg`, in `FactoryA`): the same with the
  `[15, 4, 8]` simplex code and `T†` on every code qubit.

No Pauli correction is applied: the output is `Z^f |Y⟩`, `Z^f |A⟩`, the frame bit `f` a
function of the record of the round and of the frame bits of its inputs (`yFrame`): the
parity of the corrected `X` outcomes, flipped when their syndrome is not zero. This file holds
the definitions common to the two rounds and the round of `|Y⟩`.

## Main statements

* `yblock_spec` (**one round, every branch**): on inputs `w` and `|0⟩`
  elsewhere, every branch leaves a product state: a vector `ν` on the output, `|±⟩` and `|0/1⟩`
  on the measured qubits. If all inputs but those of one code qubit are the magic states with
  the frame bits `f`, then `ν` is a multiple of the magic state with the frame bit of the
  record: one arbitrary input is corrected.
* `card_gen_coset_y`: the weights of the simplex code and of its coset by the all-ones word,
  modulo `4`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4 (magic state distillation; the 7-qubit code for `|Y⟩`, the 15-qubit code for
`|A⟩`), Section 13.2 (injection and its correction).
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec)
open BS5Compile (magY pmY dlt)
open MagicRealize (magA)

namespace BS5Fac

/-! ### The codes -/

/-- **The generators of the simplex code** of length `n`: the row `j` at the position `i` is
the binary digit `j` of `i + 1`. -/
def gen {k n : ℕ} (j : Fin k) (i : Fin n) : Bool := (i.val + 1).testBit j.val

/-- The pivots of the simplex code of length `7`: the positions `0, 1, 3`. -/
def pvY : Fin 3 → Fin 7 := ![0, 1, 3]

/-- The pivots of the simplex code of length `15`: the positions `0, 1, 3, 7`. -/
def pvA : Fin 4 → Fin 15 := ![0, 1, 3, 7]

/-- The word `b 1 + ∑_j t_j gen_j` of the coset `b` of the simplex code. -/
def cw {k n : ℕ} (b : Bool) (t : Fin k → Bool) (i : Fin n) : Bool :=
  xor b (decide (Odd #{j : Fin k | t j = true ∧ gen j i = true}))

/-- The words of the `[7, 3, 4]` simplex code have weight `0` modulo `4`, those of its coset by
the all-ones word weight `3` modulo `4`: the transversal phase gate acts on the code as `S†`. -/
theorem card_gen_coset_y (b : Bool) (t : Fin 3 → Bool) :
    #{i : Fin 7 | cw b t i = true} % 4 = if b then 3 else 0 := by
  revert b t
  decide

/-- **The magic state with a frame bit**: `Z^f |Y⟩` (`kind = false`) or `Z^f |A⟩`
(`kind = true`). -/
noncomputable def magZ (kind f : Bool) (a : F2) : ℂ :=
  F2.sign ℂ (F2.ofBool f * a) * if kind then magA a else magY a

/-- The parity of a word of bits. -/
def par {n : ℕ} (μ : Fin n → Bool) : Bool := decide (Odd #{i | μ i = true})

/-- The syndrome of a word of `X` outcomes is not zero: it is not orthogonal to some generator
of the simplex code. -/
def syn (k : ℕ) {n : ℕ} (μ : Fin n → Bool) : Bool :=
  decide (∃ j : Fin k, par (fun i => gen j i && μ i) = true)

/-- The encoder location of the generator `j` at the code qubit `i`: a `CNOT` from the pivot
of `j`, or a wait. -/
def encOp {Q : Type} {k n : ℕ} (c : Fin n → Q) (hc : Function.Injective c) (pv : Fin k → Fin n)
    (j : Fin k) (i : Fin n) : Op Q :=
  if h : gen j i = true ∧ i ≠ pv j then .cnot (c (pv j)) (c i) fun e => h.2 (hc e).symm
  else .wait (c i)

/-! ### Seven to one, `|Y⟩` -/

/-- The qubits of a `|Y⟩` round: the output (`none`), seven code qubits, seven inputs. -/
abbrev YQ : Type := Option (Fin 7 ⊕ Fin 7)

/-- The code qubit `i`. -/
abbrev YQ.c (i : Fin 7) : YQ := some (.inl i)

/-- The input `i`. -/
abbrev YQ.y (i : Fin 7) : YQ := some (.inr i)

/-- **The locations of a `|Y⟩` round.** -/
inductive YLoc where
  /-- The preparation of the output in `|+⟩`. -/
  | pO
  /-- The preparation of the code qubit `i` (`|+⟩` on the pivots). -/
  | pC (i : Fin 7)
  /-- The encoder: the generator `j` at the code qubit `i`. -/
  | en (j : Fin 3) (i : Fin 7)
  /-- The `CNOT` from the output to the code qubit `i`. -/
  | eO (i : Fin 7)
  /-- The `CNOT` from the code qubit `i` to its input. -/
  | gY (i : Fin 7)
  /-- The `Z` measurement of the input `i`. -/
  | mY (i : Fin 7)
  /-- The `X` measurement of the code qubit `i`. -/
  | mC (i : Fin 7)
  deriving DecidableEq, Fintype

theorem YQ.c_injective : Function.Injective YQ.c := fun _ _ h =>
  Sum.inl_injective (Option.some_injective _ h)

/-- **The program of a `|Y⟩` round.** -/
def yProg : List (YLoc × Op YQ) :=
  [(.pO, .prep none)] ++
  (List.finRange 7).map (fun i => (YLoc.pC i, Op.prep (YQ.c i))) ++
  (List.finRange 3 ×ˢ List.finRange 7).map
    (fun p => (YLoc.en p.1 p.2, encOp YQ.c YQ.c_injective pvY p.1 p.2)) ++
  (List.finRange 7).map (fun i => (YLoc.eO i, Op.cnot none (YQ.c i) (by simp))) ++
  (List.finRange 7).map (fun i => (YLoc.gY i, Op.cnot (YQ.c i) (YQ.y i) (by simp))) ++
  (List.finRange 7).map (fun i => (YLoc.mY i, Op.meas (YQ.y i))) ++
  (List.finRange 7).map (fun i => (YLoc.mC i, Op.meas (YQ.c i)))

/-- **The bases of a `|Y⟩` round**: `|+⟩` on the output and the pivots, `X` measurements of the
code qubits, every `CNOT` from its first qubit. -/
def yBas : YLoc → Bool
  | .pO => true
  | .pC i => decide (∃ j, pvY j = i)
  | .mC _ => true
  | _ => false

/-- **The frame bit of the output of a `|Y⟩` round**, from the frame bits `f` of its inputs and
its record `r`: one plus the parity of the corrected `X` outcomes, flipped when their syndrome
is not zero. -/
def yFrame (f : Fin 7 → Bool) (r : YLoc → Bool) : Bool :=
  let μ : Fin 7 → Bool := fun i => xor (xor (r (.mC i)) (r (.mY i))) (f i)
  !(xor (par μ) (syn 3 μ))

/-- The input of a `|Y⟩` round: the vectors `w` on the inputs, `|0⟩` elsewhere. -/
noncomputable def yIn (w : Fin 7 → F2 → ℂ) (σ : YQ → F2) : ℂ :=
  (∏ i, w i (σ (YQ.y i))) * if σ none = 0 ∧ ∀ i, σ (YQ.c i) = 0 then 1 else 0

/-- The state after a `|Y⟩` round with the record `r`: `ν` on the output, `|±⟩` on the code
qubits and `|0/1⟩` on the inputs. -/
noncomputable def yOut (ν : F2 → ℂ) (r : YLoc → Bool) (σ : YQ → F2) : ℂ :=
  ν (σ none) * (∏ i, pmY (F2.ofBool (r (.mC i))) (σ (YQ.c i))) * ∏ i,
    dlt (F2.ofBool (r (.mY i))) (σ (YQ.y i))

/-! ### The computation of a round -/

namespace YRound
open CSSTower BS5Compile

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- A product vector is the factor at `q` times the product of the others. -/
theorem piVec_eq (a : Q → F2 → ℂ) (q : Q) (σ : Q → F2) :
    piVec a σ = a q (σ q) * ∏ q' ∈ {q}ᶜ, a q' (σ q') :=
  Fintype.prod_eq_mul_prod_compl q _

/-- A product vector with the factor at `q` replaced. -/
theorem piVec_update (a : Q → F2 → ℂ) (q : Q) (g : F2 → ℂ) (σ : Q → F2) :
    piVec (Function.update a q g) σ = g (σ q) * ∏ q' ∈ {q}ᶜ, a q' (σ q') :=
  MagicRealize.prod_update_fun a g σ q

/-- A product vector at a basis word changed at `q`. -/
theorem piVec_apply_update (a : Q → F2 → ℂ) (q : Q) (z : F2) (σ : Q → F2) :
    piVec a (Function.update σ q z) = a q z * ∏ q' ∈ {q}ᶜ, a q' (σ q') := by
  rw [piVec_eq a q, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun q' hq' => ?_
  rw [Function.update_of_ne fun e => (Finset.mem_compl.mp hq') (Finset.mem_singleton.mpr e)]

/-- A `CNOT` with a control in a basis state `|e⟩` shifts the target by `e`. -/
theorem cnot_piVec {x c : Q} (hxc : x ≠ c) {a : Q → F2 → ℂ} {e : F2} (ha : a x = dlt e) :
    Clifford.cnot x c *ᵥ piVec a = piVec (Function.update a c fun d => a c (d + e)) := by
  funext σ
  rw [Clifford.cnot_mulVec_apply hxc, piVec_apply_update, piVec_update]
  by_cases hx : σ x = e
  · rw [hx]
  · have h0 : ∏ q' ∈ {c}ᶜ, a q' (σ q') = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.mpr fun h => hxc (Finset.mem_singleton.mp h))
        (by rw [ha]; simp [dlt, hx])
    rw [h0, mul_zero, mul_zero]

/-- A `Z` measurement with outcome `y` projects one factor on `|y⟩`. -/
theorem measZ_piVec (q : Q) (y : F2) (a : Q → F2 → ℂ) :
    Pauli.measProj (Pauli.Z q) y *ᵥ piVec a = piVec (Function.update a q fun d => dlt y d
      * a q d) := by
  funext σ
  rw [MagicRealize.measZ_mulVec, piVec_update, piVec_eq a q]
  split_ifs with h <;> simp [dlt, h]

/-- An `X` measurement with outcome `y` projects one factor on `|±⟩`. -/
theorem measX_piVec (q : Q) (y : F2) (a : Q → F2 → ℂ) :
    Pauli.measProj (Pauli.X q) y *ᵥ piVec a =
      piVec (Function.update a q ((is2 * hatW (a q) y) • pmY y)) := by
  funext σ
  rw [measX_mulVec, piVec_apply_update, piVec_update, piVec_eq a q, Pi.smul_apply, smul_eq_mul]
  have h := hatW_spec (a q) y (σ q) 0
  simp only [add_zero, mul_zero, F2.sign_zero, mul_one] at h
  rw [pmY]
  linear_combination (∏ q' ∈ {q}ᶜ, a q' (σ q')) * h

/-- The vector left on one qubit by a preparation of `|+⟩` with outcome `m`. -/
noncomputable def prepXf (m : Bool) (f : F2 → ℂ) (d : F2) : ℂ :=
  F2.sign ℂ (F2.ofBool m * d) * ((1 / 2 : ℂ) * (f d + F2.sign ℂ (F2.ofBool m) * f (d + 1)))

/-- The vector left on one qubit by a preparation of `|0⟩` with outcome `m`. -/
def prepZf (m : Bool) (f : F2 → ℂ) (d : F2) : ℂ := dlt 0 d * f (d + F2.ofBool m)

/-- The action of the `Z`-type Pauli operator `Z^b` on a vector. -/
theorem pmatZ_mulVec (b : Q → F2) (v : (Q → F2) → ℂ) (σ : Q → F2) :
    (pmat 0 b *ᵥ v) σ = F2.sign ℂ (b ⬝ᵥ σ) * v σ := by
  simp only [mulVec, dotProduct, pmat_apply, add_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single σ (fun t _ ht => ite_eq_right_iff.mpr fun h => absurd h.symm ht)
    (by simp)]
  simp

/-- A preparation of `|+⟩` with outcome `m` replaces one factor of a product vector. -/
theorem prepX_piVec (q : Q) (m : Bool) (a : Q → F2 → ℂ) :
    baseKraus true (.prep q) m *ᵥ piVec a = piVec (Function.update a q (prepXf m (a q))) := by
  funext σ
  simp only [baseKraus, ↓reduceIte]
  rw [← Matrix.mulVec_mulVec, pmatZ_mulVec, measX_mulVec, piVec_apply_update,
    piVec_update, piVec_eq a q, toF_single, single_dot, prepXf]
  ring

/-- A preparation of `|0⟩` with outcome `m` replaces one factor of a product vector. -/
theorem prepZ_piVec (q : Q) (m : Bool) (a : Q → F2 → ℂ) :
    baseKraus false (.prep q) m *ᵥ piVec a = piVec (Function.update a q (prepZf m (a q))) := by
  funext σ
  simp only [baseKraus, Bool.false_eq_true, ↓reduceIte]
  have hs : σ + toF (Pi.single q m) = Function.update σ q (σ q + F2.ofBool m) := by
    funext q'
    by_cases h : q' = q
    · subst h; simp
    · simp [h]
  rw [← Matrix.mulVec_mulVec, pmat_zero_mulVec_apply, MagicRealize.measZ_mulVec, hs,
      piVec_apply_update,
    piVec_update, prepZf, Function.update_self]
  by_cases h : σ q = 0
  · simp [h, dlt]
  · have h1 : σ q + F2.ofBool m ≠ F2.ofBool m := fun e => h (by simpa using e)
    simp [h, h1, dlt]

/-- The vector left on one qubit by a preparation with basis `β` and outcome `m`. -/
noncomputable def prepF (β m : Bool) : (F2 → ℂ) → F2 → ℂ := if β then prepXf m else prepZf m

/-- A preparation replaces one factor of a product vector. -/
theorem prep_piVec (β : Bool) (q : Q) (m : Bool) (a : Q → F2 → ℂ) :
    baseKraus β (.prep q) m *ᵥ piVec a = piVec (Function.update a q (prepF β m (a q))) := by
  cases β
  · exact prepZ_piVec q m a
  · exact prepX_piVec q m a

/-- The Kraus operator of a location without fault is its ideal Kraus operator. -/
theorem kraus_zero (β : Bool) (op : Op Q) (m : Bool) :
    kraus β op (0 : Fault) m = baseKraus β op m := by
  rw [kraus, STower.faultX_zero, STower.faultZ_zero, toF_zero, pmat_zero_zero,
    Matrix.one_mul]

section Prog

variable {L : Type}

/-- The Kraus operator of a program with a first location. -/
theorem kprod_cons (β : L → Bool) (F : L → Fault) (x : L × Op Q) (P : List (L × Op Q))
    (m : L → Bool) :
    kprod β F (x :: P) m = kprod β F P m * kraus (β x.1) x.2 (F x.1) (m x.1) := by
  unfold kprod
  rw [List.foldl_cons, DistillCircuit.foldl_kmul, Matrix.mul_one]

/-- The Kraus operator of a concatenation of programs, the first on the right. -/
theorem kprod_append (β : L → Bool) (F : L → Fault) (P P' : List (L × Op Q)) (m : L → Bool) :
    kprod β F (P ++ P') m = kprod β F P' m * kprod β F P m := by
  unfold kprod
  rw [List.foldl_append, DistillCircuit.foldl_kmul]

/-- **A layer of locations on a family of vectors**: if every location of the layer maps the
vector `T x` to a multiple of `T (s i x)`, the layer maps `T x` to the product of the multiples
times the vector of the iterated update. -/
theorem kprod_map_mulVec {ι X : Type} (β : L → Bool) (F : L → Fault) (m : L → Bool)
    (g : ι → L × Op Q) (T : X → (Q → F2) → ℂ) (s : ι → X → X) (κ : ι → ℂ)
    (h : ∀ i x, kraus (β (g i).1) (g i).2 (F (g i).1) (m (g i).1) *ᵥ T x = κ i • T (s i x))
    (l : List ι) (x : X) :
    kprod β F (l.map g) m *ᵥ T x = (l.map κ).prod • T (l.foldl (fun x i => s i x) x) := by
  induction l generalizing x with
  | nil => simp [kprod]
  | cons i l ih =>
    rw [List.map_cons, kprod_cons, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih,
      List.map_cons, List.prod_cons, List.foldl_cons, smul_smul, mul_comm]

end Prog

/-- Updating a function along a list without repetition, each value by its own rule. -/
theorem foldl_update_apply {ι β : Type} [DecidableEq ι] (G : ι → β → β) (l : List ι)
    (hl : l.Nodup) (u : ι → β) (j : ι) :
    l.foldl (fun u i => Function.update u i (G i (u i))) u j =
      if j ∈ l then G j (u j) else u j := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih (List.nodup_cons.mp hl).2]
    have ha := (List.nodup_cons.mp hl).1
    by_cases hj : j ∈ l
    · have hja : j ≠ a := fun e => ha (e ▸ hj)
      simp [hj, Function.update_of_ne hja]
    · by_cases hja : j = a
      · subst hja; simp [hj]
      · simp [hj, hja]

/-- Updating a function at every index of `Fin n`, each value by its own rule. -/
theorem foldl_update_finRange {n : ℕ} {β : Type} (G : Fin n → β → β) (u : Fin n → β) :
    (List.finRange n).foldl (fun u i => Function.update u i (G i (u i))) u = fun i => G i (u i) :=
  funext fun j => by rw [foldl_update_apply G _ (List.nodup_finRange n)]; simp

/-! ### Product vectors of a round -/

/-- The factors of a product vector of a `|Y⟩` round: `n` on the output, `u i` on the code
qubit `i`, `v i` on the input `i`. -/
def yco (n : F2 → ℂ) (u v : Fin 7 → F2 → ℂ) : YQ → F2 → ℂ
  | none => n
  | some (.inl i) => u i
  | some (.inr i) => v i

/-- Replacing the factor of the output. -/
theorem update_yco_none (n g : F2 → ℂ) (u v : Fin 7 → F2 → ℂ) :
    Function.update (yco n u v) none g = yco g u v := by
  funext q
  rcases q with _ | i | i <;> simp [yco]

/-- Replacing the factor of the code qubit `i`. -/
theorem update_yco_c (n g : F2 → ℂ) (u v : Fin 7 → F2 → ℂ) (i : Fin 7) :
    Function.update (yco n u v) (YQ.c i) g = yco n (Function.update u i g) v := by
  funext q
  rcases q with _ | j | j
  · simp [yco]
  · by_cases h : j = i
    · subst h; simp [yco]
    · simp [yco, h]
  · simp [yco]

/-- Replacing the factor of the input `i`. -/
theorem update_yco_y (n g : F2 → ℂ) (u v : Fin 7 → F2 → ℂ) (i : Fin 7) :
    Function.update (yco n u v) (YQ.y i) g = yco n u (Function.update v i g) := by
  funext q
  rcases q with _ | j | j
  · simp [yco]
  · simp [yco]
  · by_cases h : j = i
    · subst h; simp [yco]
    · simp [yco, h]

/-- The amplitudes of a product vector of a round. -/
theorem piVec_yco (n : F2 → ℂ) (u v : Fin 7 → F2 → ℂ) (σ : YQ → F2) :
    piVec (yco n u v) σ = n (σ none) * (∏ i, u i (σ (YQ.c i))) * ∏ i, v i (σ (YQ.y i)) := by
  rw [piVec, Fintype.prod_option, Fintype.prod_sum_type, mul_assoc]
  rfl

/-- The input of a round is a product vector. -/
theorem yIn_eq (w : Fin 7 → F2 → ℂ) : yIn w = piVec (yco (dlt 0) (fun _ => dlt 0) w) := by
  funext σ
  rw [piVec_yco, yIn]
  simp only [dlt, Finset.prod_boole, Finset.mem_univ, true_implies]
  by_cases h0 : σ none = 0 <;> by_cases hc : ∀ i, σ (YQ.c i) = 0 <;> simp [h0, hc]

/-! ### The layers of the round -/

/-- A `CNOT` location of a round, on its branch bit `b`. -/
theorem kraus_cnot (a c : YQ) (h : a ≠ c) (l : YLoc) (hl : yBas l = false) (b : Bool)
    (v : (YQ → F2) → ℂ) :
    kraus (yBas l) (.cnot a c h) ((0 : YLoc → Fault) l) b *ᵥ v =
      bz b • (Clifford.cnot a c *ᵥ v) := by
  rw [Pi.zero_apply, kraus_zero, hl]
  cases b <;> simp [baseKraus, bz]

/-- The preparation of the output. -/
def yPO : List (YLoc × Op YQ) := [(.pO, .prep none)]

/-- The preparations of the code qubits. -/
def yPC : List (YLoc × Op YQ) := (List.finRange 7).map fun i => (YLoc.pC i, Op.prep (YQ.c i))

/-- The encoder. -/
def yEnc : List (YLoc × Op YQ) := (List.finRange 3 ×ˢ List.finRange 7).map
  fun p => (YLoc.en p.1 p.2, encOp YQ.c YQ.c_injective pvY p.1 p.2)

/-- The `CNOT`s from the output to the code qubits. -/
def yEO : List (YLoc × Op YQ) :=
  (List.finRange 7).map fun i => (YLoc.eO i, Op.cnot none (YQ.c i) (by simp))

/-- The `CNOT`s from the code qubits to the inputs. -/
def yGY : List (YLoc × Op YQ) :=
  (List.finRange 7).map fun i => (YLoc.gY i, Op.cnot (YQ.c i) (YQ.y i) (by simp))

/-- The `Z` measurements of the inputs. -/
def yMY : List (YLoc × Op YQ) := (List.finRange 7).map fun i => (YLoc.mY i, Op.meas (YQ.y i))

/-- The `X` measurements of the code qubits. -/
def yMC : List (YLoc × Op YQ) := (List.finRange 7).map fun i => (YLoc.mC i, Op.meas (YQ.c i))

/-- The program of a round, layer by layer. -/
theorem yProg_eq : yProg = yPO ++ yPC ++ yEnc ++ yEO ++ yGY ++ yMY ++ yMC := rfl

/-- The preparation of the output. -/
theorem kprod_pO (m : YLoc → Bool) (n : F2 → ℂ) (u v : Fin 7 → F2 → ℂ) :
    kprod yBas 0 yPO m *ᵥ piVec (yco n u v) = piVec (yco (prepXf (m .pO) n) u v) := by
  rw [yPO, kprod_cons, ← Matrix.mulVec_mulVec, Pi.zero_apply, kraus_zero]
  simp only [kprod, List.foldl_nil, Matrix.one_mulVec]
  rw [show yBas .pO = true from rfl, prepX_piVec, update_yco_none]
  rfl

/-- The preparations of the code qubits. -/
theorem kprod_pC (m : YLoc → Bool) (n : F2 → ℂ) (u v : Fin 7 → F2 → ℂ) :
    kprod yBas 0 yPC m *ᵥ piVec (yco n u v) =
      piVec (yco n (fun i => prepF (yBas (.pC i)) (m (.pC i)) (u i)) v) := by
  refine (kprod_map_mulVec yBas 0 m _ (fun u => piVec (yco n u v))
    (fun i u => Function.update u i (prepF (yBas (.pC i)) (m (.pC i)) (u i))) (fun _ => 1)
    (fun i u => ?_) _ u).trans ?_
  · rw [Pi.zero_apply, kraus_zero, prep_piVec, update_yco_c, one_smul]
    rfl
  · rw [foldl_update_finRange]
    simp

/-- The effect of the encoder location `(j, i)` on the code word `x`. -/
def encStep (p : Fin 3 × Fin 7) (x : Fin 7 → F2) : Fin 7 → F2 :=
  if gen p.1 p.2 = true ∧ p.2 ≠ pvY p.1 then Function.update x p.2 (x p.2 + x (pvY p.1)) else x

/-- The code word on the pivots before the encoder. -/
def x0 (t : Fin 3 → Bool) : Fin 7 → F2 := ![F2.ofBool (t 0), F2.ofBool (t 1), 0, F2.ofBool (t 2), 0,
  0, 0]

/-- The encoder writes the word `t` of the simplex code from its pivots. -/
theorem foldl_encStep (t : Fin 3 → Bool) :
    (List.finRange 3 ×ˢ List.finRange 7).foldl (fun x p => encStep p x) (x0 t) =
      fun i => F2.ofBool (cw false t i) := by
  revert t
  decide

/-- Shifting the argument of a basis vector shifts the basis vector. -/
theorem dlt_add (a d e : F2) : dlt a (d + e) = dlt (a + e) d := by
  have h : d + e = a ↔ d = a + e := by
    constructor <;> intro h
    · rw [← h, add_assoc, F2.add_self, add_zero]
    · rw [h, add_assoc, F2.add_self, add_zero]
  simp only [dlt, h]

/-- The encoder on basis states of the code qubits: a classical update of the code word. -/
theorem kprod_en (m : YLoc → Bool) (n : F2 → ℂ) (x : Fin 7 → F2) (v : Fin 7 → F2 → ℂ) :
    kprod yBas 0 yEnc m *ᵥ piVec (yco n (fun i => dlt (x i)) v) =
      (((List.finRange 3 ×ˢ List.finRange 7).map fun p => bz (m (.en p.1 p.2))).prod) •
        piVec (yco n (fun i => dlt ((List.finRange 3 ×ˢ List.finRange 7).foldl
          (fun x p => encStep p x) x i)) v) := by
  refine kprod_map_mulVec yBas 0 m
    (fun p => (YLoc.en p.1 p.2, encOp YQ.c YQ.c_injective pvY p.1 p.2))
    (fun x => piVec (yco n (fun i => dlt (x i)) v)) encStep (fun p => bz (m (.en p.1 p.2)))
    (fun p x => ?_) (List.finRange 3 ×ˢ List.finRange 7) x
  obtain ⟨j, i⟩ := p
  simp only [encOp, encStep]
  split_ifs with h
  · rw [kraus_cnot _ _ _ _ rfl, cnot_piVec (fun e => h.2 (YQ.c_injective e).symm)
      (rfl : yco n _ v (YQ.c (pvY j)) = _), update_yco_c]
    congr 3
    funext i'
    by_cases hi : i' = i
    · subst hi
      simp only [Function.update_self]
      funext d
      exact dlt_add _ _ _
    · simp [hi]
  · rw [Pi.zero_apply, kraus_zero]
    cases m (.en j i) <;> simp [baseKraus, bz]

/-- The `CNOT`s from the output in the basis state `|e⟩` add `e` to every code qubit. -/
theorem kprod_eO (m : YLoc → Bool) (e : F2) (u v : Fin 7 → F2 → ℂ) :
    kprod yBas 0 yEO m *ᵥ piVec (yco (dlt e) u v) =
      ((List.finRange 7).map fun i => bz (m (.eO i))).prod •
        piVec (yco (dlt e) (fun i d => u i (d + e)) v) := by
  refine (kprod_map_mulVec yBas 0 m (fun i => (YLoc.eO i, Op.cnot none (YQ.c i) (by simp)))
    (fun u => piVec (yco (dlt e) u v)) (fun i u => Function.update u i fun d => u i (d + e))
    (fun i => bz (m (.eO i))) (fun i u => ?_) (List.finRange 7) u).trans ?_
  · rw [kraus_cnot _ _ _ _ rfl, cnot_piVec (by simp) (rfl : yco (dlt e) u v none = _),
      update_yco_c]
    rfl
  · rw [foldl_update_finRange (fun (_ : Fin 7) (f : F2 → ℂ) d => f (d + e))]

/-- The `CNOT`s from the code qubits in basis states to the inputs shift the inputs. -/
theorem kprod_gY (m : YLoc → Bool) (n : F2 → ℂ) (x : Fin 7 → F2) (v : Fin 7 → F2 → ℂ) :
    kprod yBas 0 yGY m *ᵥ piVec (yco n (fun i => dlt (x i)) v) =
      ((List.finRange 7).map fun i => bz (m (.gY i))).prod •
        piVec (yco n (fun i => dlt (x i)) (fun i d => v i (d + x i))) := by
  refine (kprod_map_mulVec yBas 0 m (fun i => (YLoc.gY i, Op.cnot (YQ.c i) (YQ.y i) (by simp)))
    (fun v => piVec (yco n (fun i => dlt (x i)) v))
    (fun i v => Function.update v i fun d => v i (d + x i))
    (fun i => bz (m (.gY i))) (fun i v => ?_) (List.finRange 7) v).trans ?_
  · rw [kraus_cnot _ _ _ _ rfl, cnot_piVec (by simp) (rfl : yco n _ v (YQ.c i) = _),
      update_yco_y]
    rfl
  · rw [foldl_update_finRange (fun (i : Fin 7) (f : F2 → ℂ) d => f (d + x i))]

/-- The `Z` measurements of the inputs. -/
theorem kprod_mY (m : YLoc → Bool) (n : F2 → ℂ) (u v : Fin 7 → F2 → ℂ) :
    kprod yBas 0 yMY m *ᵥ piVec (yco n u v) =
      piVec (yco n u fun i d => dlt (F2.ofBool (m (.mY i))) d * v i d) := by
  refine (kprod_map_mulVec yBas 0 m (fun i => (YLoc.mY i, Op.meas (YQ.y i)))
    (fun v => piVec (yco n u v))
    (fun i v => Function.update v i fun d => dlt (F2.ofBool (m (.mY i))) d * v i d)
    (fun _ => 1) (fun i v => ?_) (List.finRange 7) v).trans ?_
  · rw [Pi.zero_apply, kraus_zero, one_smul]
    simp only [yBas, baseKraus, Bool.false_eq_true, ↓reduceIte]
    rw [measZ_piVec, update_yco_y]
    rfl
  · rw [foldl_update_finRange (fun (i : Fin 7) (f : F2 →
      ℂ) d => dlt (F2.ofBool (m (.mY i))) d * f d)]
    simp

/-- The `X` measurements of the code qubits. -/
theorem kprod_mC (m : YLoc → Bool) (n : F2 → ℂ) (u v : Fin 7 → F2 → ℂ) :
    kprod yBas 0 yMC m *ᵥ piVec (yco n u v) =
      piVec (yco n (fun i => (is2 * hatW (u i) (F2.ofBool (m (.mC i))))
        • pmY (F2.ofBool (m (.mC i))))
        v) := by
  refine (kprod_map_mulVec yBas 0 m (fun i => (YLoc.mC i, Op.meas (YQ.c i)))
    (fun u => piVec (yco n u v))
    (fun i u => Function.update u i ((is2 * hatW (u i) (F2.ofBool (m (.mC i)))) • pmY (F2.ofBool (m
      (.mC i)))))
    (fun _ => 1) (fun i u => ?_) (List.finRange 7) u).trans ?_
  · rw [Pi.zero_apply, kraus_zero, one_smul]
    simp only [yBas, baseKraus, ↓reduceIte]
    rw [measX_piVec, update_yco_c]
    rfl
  · rw [foldl_update_finRange
      (fun (i : Fin 7) (f : F2 → ℂ) => (is2 * hatW f (F2.ofBool (m (.mC i)))) • pmY (F2.ofBool (m
        (.mC i))))]
    simp

/-! ### After the preparations -/

/-- The preparation of `|+⟩` on `|0⟩` leaves `|+⟩`, unnormalised, on both outcomes. -/
theorem prepXf_dlt (m : Bool) : prepXf m (dlt 0) = fun _ => 1 / 2 := by
  funext d
  rcases F2.eq_zero_or_eq_one d with rfl | rfl <;> cases m <;>
    simp [prepXf, dlt, show (1 : F2) + 1 = 0 from rfl]

/-- The preparation of `|0⟩` on `|0⟩` leaves `|0⟩` on the outcome `0`, else `0`. -/
theorem prepZf_dlt (m : Bool) : prepZf m (dlt 0) = bz m • dlt 0 := by
  funext d
  rcases F2.eq_zero_or_eq_one d with rfl | rfl <;> cases m <;> simp [prepZf, dlt, bz]

/-- The basis vectors sum to the constant `1`. -/
theorem sum_dlt_bf (s : F2) : ∑ x : Bool, dlt (F2.ofBool x) s = 1 := by
  rw [Fintype.sum_bool]
  rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> simp [dlt, show (0 : F2) ≠ 1 by decide]

/-- Summed over the pivot bits, the code words on the pivots give the uniform vector. -/
theorem sum_prod_dlt_x0 (s : Fin 7 → F2) :
    ∑ t : Fin 3 → Bool, ∏ i, dlt (x0 t i) (s i) =
      dlt 0 (s 2) * dlt 0 (s 4) * dlt 0 (s 5) * dlt 0 (s 6) := by
  have h : ∀ t : Fin 3 → Bool, ∏ i, dlt (x0 t i) (s i) =
      (∏ j, dlt (F2.ofBool (t j)) (s (pvY j))) * (dlt 0 (s 2) * dlt 0 (s 4) * dlt 0 (s 5) *
        dlt 0 (s 6)) := by
    intro t
    simp only [Fin.prod_univ_seven, Fin.prod_univ_three, x0, pvY]
    simp
    ring
  rw [Finset.sum_congr rfl fun t _ => h t, ← Finset.sum_mul,
    ← Fintype.prod_sum (fun j x => dlt (F2.ofBool x) (s (pvY j)))]
  simp only [sum_dlt_bf, Finset.prod_const_one, one_mul]

/-- **The state after the preparations**, as a sum over the output bit `b` and the pivot bits
`t` of product states. -/
theorem piVec_prep_expand (m : YLoc → Bool) (v : Fin 7 → F2 → ℂ) :
    piVec (yco (fun _ => 1 / 2) (fun i => prepF (yBas (.pC i)) (m (.pC i)) (dlt 0)) v) =
      ((1 / 16 : ℂ) * bz (m (.pC 2)) * bz (m (.pC 4)) * bz (m (.pC 5)) * bz (m (.pC 6))) •
        ∑ b : Bool, ∑ t : Fin 3 → Bool, piVec (yco (dlt (F2.ofBool b)) (fun i => dlt (x0 t i)) v) :=
          by
  funext σ
  simp only [Pi.smul_apply, Finset.sum_apply, piVec_yco, smul_eq_mul]
  have e : ∀ b t, dlt (F2.ofBool b) (σ none) * (∏ i, dlt (x0 t i) (σ (YQ.c i))) *
      ∏ i, v i (σ (YQ.y i)) = dlt (F2.ofBool b) (σ none) * ((∏ i, dlt (x0 t i) (σ (YQ.c i))) *
      ∏ i, v i (σ (YQ.y i))) := fun _ _ => mul_assoc _ _ _
  simp only [e, ← Finset.mul_sum, ← Finset.sum_mul, sum_dlt_bf, one_mul,
    sum_prod_dlt_x0 (fun i => σ (YQ.c i))]
  have h0 : yBas (.pC 0) = true := by decide
  have h1 : yBas (.pC 1) = true := by decide
  have h2 : yBas (.pC 2) = false := by decide
  have h3 : yBas (.pC 3) = true := by decide
  have h4 : yBas (.pC 4) = false := by decide
  have h5 : yBas (.pC 5) = false := by decide
  have h6 : yBas (.pC 6) = false := by decide
  simp only [Fin.prod_univ_seven, prepF, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte,
    Bool.false_eq_true, prepXf_dlt, prepZf_dlt, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### The whole round -/

/-- The coset `b` of the simplex code is the code shifted by `b` on every position. -/
theorem bf_cw (b : Bool) (t : Fin 3 → Bool) (i : Fin 7) :
    F2.ofBool (cw b t i) = F2.ofBool (cw false t i) + F2.ofBool b := by
  unfold cw
  generalize decide (Odd #{j : Fin 3 | t j = true ∧ gen j i = true}) = c
  cases b <;> cases c <;> rfl

/-- The code qubit `i` after the round, in the branch `(b, t)`. -/
noncomputable def uFin (m : YLoc → Bool) (b : Bool) (t : Fin 3 → Bool) (i : Fin 7) : F2 → ℂ :=
  (is2 * hatW (dlt (F2.ofBool (cw b t i))) (F2.ofBool (m (.mC i)))) • pmY (F2.ofBool (m (.mC i)))

/-- The input `i` after the round, in the branch `(b, t)`. -/
noncomputable def vFin (m : YLoc → Bool) (w : Fin 7 → F2 → ℂ) (b : Bool) (t : Fin 3 → Bool)
    (i : Fin 7) (d : F2) : ℂ :=
  dlt (F2.ofBool (m (.mY i))) d * w i (d + F2.ofBool (cw b t i))

/-- **The round after the preparations, on one branch `(b, t)` of the sum**: the encoder, the
gadgets and the measurements leave a product vector. -/
theorem kprod_layers (m : YLoc → Bool) (w : Fin 7 → F2 → ℂ) :
    ∃ κ : ℂ, ∀ b t, kprod yBas 0 yMC m *ᵥ (kprod yBas 0 yMY m *ᵥ (kprod yBas 0 yGY m *ᵥ
      (kprod yBas 0 yEO m *ᵥ (kprod yBas 0 yEnc m *ᵥ
        piVec (yco (dlt (F2.ofBool b)) (fun i => dlt (x0 t i)) w))))) =
      κ • piVec (yco (dlt (F2.ofBool b)) (uFin m b t) (vFin m w b t)) := by
  refine ⟨((List.finRange 3 ×ˢ List.finRange 7).map fun p => bz (m (.en p.1 p.2))).prod *
    ((List.finRange 7).map fun i => bz (m (.eO i))).prod *
      ((List.finRange 7).map fun i => bz (m (.gY i))).prod, fun b t => ?_⟩
  have hu : (fun (i : Fin 7) d => dlt (F2.ofBool (cw false t i)) (d + F2.ofBool b)) =
      fun i => dlt (F2.ofBool (cw b t i)) := by
    funext i d
    rw [dlt_add, ← bf_cw]
  rw [kprod_en, foldl_encStep, Matrix.mulVec_smul, kprod_eO, hu]
  simp only [Matrix.mulVec_smul]
  rw [kprod_gY]
  simp only [Matrix.mulVec_smul]
  rw [kprod_mY, kprod_mC, smul_smul, smul_smul]
  rfl

/-- **The state after a round**, as a sum of product vectors over `b` and `t`. -/
theorem kprod_yIn (m : YLoc → Bool) (w : Fin 7 → F2 → ℂ) :
    ∃ κ : ℂ, kprod yBas 0 yProg m *ᵥ yIn w =
      κ • ∑ b : Bool, ∑ t : Fin 3 → Bool, piVec (yco (dlt (F2.ofBool b)) (uFin m b t)
        (vFin m w b t))
        := by
  obtain ⟨κ, hκ⟩ := kprod_layers m w
  refine ⟨((1 / 16 : ℂ) * bz (m (.pC 2)) * bz (m (.pC 4)) * bz (m (.pC 5)) * bz (m (.pC 6))) * κ,
    ?_⟩
  rw [yProg_eq]
  simp only [kprod_append, ← Matrix.mulVec_mulVec]
  rw [yIn_eq, kprod_pO, prepXf_dlt, kprod_pC, piVec_prep_expand]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sum, hκ, Finset.smul_sum, smul_smul]

/-- The amplitude contributed by the code qubit `i` and its input, on the code bit `c`. -/
noncomputable def coefY (m : YLoc → Bool) (w : Fin 7 → F2 → ℂ) (i : Fin 7) (c : Bool) : ℂ :=
  is2 * hatW (dlt (F2.ofBool c)) (F2.ofBool (m (.mC i))) * w i (F2.ofBool (m (.mY i)) + F2.ofBool c)

/-- A function multiplied by a basis vector is evaluated at its basis word. -/
theorem dlt_mul (y d : F2) (f : F2 → ℂ) : dlt y d * f d = dlt y d * f y := by
  by_cases h : d = y
  · rw [h]
  · simp [dlt, h]

/-- The amplitudes of the product vector of one branch after a round. -/
theorem piVec_fin (m : YLoc → Bool) (w : Fin 7 → F2 → ℂ) (b : Bool) (t : Fin 3 → Bool)
    (σ : YQ → F2) :
    piVec (yco (dlt (F2.ofBool b)) (uFin m b t) (vFin m w b t)) σ =
      dlt (F2.ofBool b) (σ none) * (∏ i, coefY m w i (cw b t i)) *
        ((∏ i, pmY (F2.ofBool (m (.mC i))) (σ (YQ.c i))) * ∏ i,
          dlt (F2.ofBool (m (.mY i))) (σ (YQ.y i))) := by
  rw [piVec_yco]
  have hv : ∀ i, vFin m w b t i (σ (YQ.y i)) =
      dlt (F2.ofBool (m (.mY i))) (σ (YQ.y i)) * w i (F2.ofBool (m (.mY i)) + F2.ofBool (cw b t i))
        := fun i =>
    dlt_mul _ _ (fun d => w i (d + F2.ofBool (cw b t i)))
  simp only [uFin, Pi.smul_apply, smul_eq_mul, hv, coefY, Finset.prod_mul_distrib]
  ring

omit [Fintype Q] [DecidableEq Q] in
/-- The record of a measurement location of a program is its outcome plus its flip. -/
theorem qrec_of_mem {L : Type} [DecidableEq L] (β : L → Bool) (F : L → Fault)
    {P : List (L × Op Q)} (m : L → Bool) {l : L} {q : Q} (h : (l, Op.meas q) ∈ P) :
    qrec β F P m l = m l + flipOf (β l) (F l) := by
  induction P using List.reverseRecOn with
  | nil => simp at h
  | append_singleton P x ih =>
    rw [qrec_snoc β F P x m]
    obtain ⟨l', op⟩ := x
    rcases List.mem_append.mp h with h' | h'
    · by_cases hl : l' = l
      · subst hl
        cases op <;> simp [qupd, ih h']
      · cases op <;> simp [qupd, ih h', Function.update_of_ne (Ne.symm hl)]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h')
      simp [qupd]

/-- The record of a round at the `X` measurement of a code qubit is its outcome. -/
theorem qrec_mC (m : YLoc → Bool) (i : Fin 7) : qrec yBas 0 yProg m (.mC i) = m (.mC i) := by
  rw [qrec_of_mem yBas 0 m (q := YQ.c i) (by simp [yProg])]
  simp [flipOf]

/-- The record of a round at the `Z` measurement of an input is its outcome. -/
theorem qrec_mY (m : YLoc → Bool) (i : Fin 7) : qrec yBas 0 yProg m (.mY i) = m (.mY i) := by
  rw [qrec_of_mem yBas 0 m (q := YQ.y i) (by simp [yProg])]
  simp [flipOf]

/-- The output vector of a branch of the round. -/
noncomputable def yNu (κ : ℂ) (m : YLoc → Bool) (w : Fin 7 → F2 → ℂ) (s : F2) : ℂ :=
  κ * ∑ b : Bool, ∑ t : Fin 3 → Bool, dlt (F2.ofBool b) s * ∏ i, coefY m w i (cw b t i)

/-- **Every branch of a round leaves a product state**, with the output `yNu`. -/
theorem kprod_yIn_eq (m : YLoc → Bool) (w : Fin 7 → F2 → ℂ) :
    ∃ κ : ℂ, kprod yBas 0 yProg m *ᵥ yIn w = yOut (yNu κ m w) (qrec yBas 0 yProg m) := by
  obtain ⟨κ, hκ⟩ := kprod_yIn m w
  refine ⟨κ, ?_⟩
  rw [hκ]
  funext σ
  simp only [Pi.smul_apply, Finset.sum_apply, piVec_fin, smul_eq_mul, yOut, qrec_mC, qrec_mY, yNu,
    ← Finset.sum_mul]
  ring

/-! ### Parities over `F2` -/

/-- The parity of the size of a set, as a sum over `F2`. -/
theorem bf_decide_odd {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    F2.ofBool (decide (Odd #{a | p a})) = ∑ a, if p a then 1 else 0 := by
  rw [← Finset.natCast_card_filter]
  generalize #{a | p a} = n
  by_cases h : Odd n
  · simp [F2.ofBool, h, ZMod.natCast_eq_one_iff_odd.mpr h]
  · rw [Nat.not_odd_iff_even] at h
    simp [F2.ofBool, Nat.not_odd_iff_even.mpr h, (ZMod.natCast_eq_zero_iff_even).mpr h]

/-- The parity of a word of bits, as a sum over `F2`. -/
theorem bf_par {n : ℕ} (μ : Fin n → Bool) : F2.ofBool (par μ) = ∑ i, F2.ofBool (μ i) :=
  bf_decide_odd _

/-- The bits of the coset words, as sums over `F2`. -/
theorem bf_cw_sum (b : Bool) (t : Fin 3 → Bool) (i : Fin 7) :
    F2.ofBool (cw b t i) = F2.ofBool b + ∑ j, F2.ofBool (t j) * F2.ofBool (gen j i) := by
  rw [bf_cw, add_comm, cw]
  congr 1
  simp only [Bool.false_bne]
  rw [bf_decide_odd]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases t j <;> cases gen j i <;> simp

/-- The inner product of a coset word with `e`: `b |e|` plus the syndrome of `e` weighted by
`t`. -/
theorem sum_bf_cw_and (b : Bool) (t : Fin 3 → Bool) (e : Fin 7 → Bool) :
    ∑ i, F2.ofBool (cw b t i && e i) =
      F2.ofBool b * F2.ofBool (par e) + ∑ j, F2.ofBool (t j) * F2.ofBool (par fun i => gen j i && e
        i) := by
  simp only [F2.ofBool_and, bf_cw_sum, bf_par, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### The phases of the code words -/

/-- A product of signs is the sign of the sum. -/
theorem prod_sg {ι : Type} (s : Finset ι) (x : ι → F2) : ∏ i ∈ s,
  F2.sign ℂ (x i) = F2.sign ℂ (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, F2.sign_add]

/-- The phase `i (-1)^e` of a code bit `1`, `1` on a code bit `0`. -/
noncomputable def phc (e c : Bool) : ℂ := if c then Complex.I * F2.sign ℂ (F2.ofBool e) else 1

/-- The product of the phases of a word: `i` to its weight times a sign. -/
theorem prod_phc (e c : Fin 7 → Bool) :
    ∏ i, phc (e i) (c i) = Complex.I ^ #{i | c i = true} * F2.sign ℂ (∑ i,
      F2.ofBool (c i && e i)) := by
  have h : ∀ i, phc (e i) (c i) = (if c i = true then Complex.I else 1) * F2.sign ℂ (F2.ofBool (c i
    && e i)) := by
    intro i
    cases c i <;> simp [phc]
  simp only [h, Finset.prod_mul_distrib, prod_sg, Finset.prod_ite, Finset.prod_const, one_pow,
    mul_one]

/-- `i` to the weight of a coset word: `-i` on the coset `1`, `1` on the code. -/
theorem I_pow_card_cw (b : Bool) (t : Fin 3 → Bool) :
    Complex.I ^ #{i : Fin 7 | cw b t i = true} = if b then -Complex.I else 1 := by
  rw [← Nat.div_add_mod #{i : Fin 7 | cw b t i = true} 4, pow_add, pow_mul, Complex.I_pow_four,
    one_pow, one_mul, card_gen_coset_y]
  cases b
  · simp
  · simp [pow_succ]

/-- The character sum of one bit. -/
theorem sum_sg_bf_mul (s : F2) : ∑ x : Bool, F2.sign ℂ (F2.ofBool x * s) = if s = 0 then 2 else 0 :=
  by
  rw [Fintype.sum_bool, F2.ofBool_true, F2.ofBool_false, one_mul, zero_mul, F2.sign_zero, add_comm,
      one_add_sg]

/-- The character sum over three bits of an affine function. -/
theorem sum_sg_lin (A : F2) (s : Fin 3 → F2) :
    ∑ t : Fin 3 → Bool, F2.sign ℂ (A + ∑ j, F2.ofBool (t j) * s j) = F2.sign ℂ A * if ∀ j,
      s j = 0 then 8 else 0 := by
  simp only [F2.sign_add, ← prod_sg, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun j x => F2.sign ℂ (F2.ofBool x * s j))]
  simp only [sum_sg_bf_mul, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- The amplitudes of `Z^f |Y⟩`. -/
theorem magZ_bf (f b : Bool) :
    16 * is2 * magZ false f (F2.ofBool b) = 8 * if b then Complex.I * F2.sign ℂ (F2.ofBool f) else 1
      := by
  simp only [magZ, magY, Bool.false_eq_true, ↓reduceIte]
  rw [show (16 : ℂ) * is2 * (F2.sign ℂ (F2.ofBool f * F2.ofBool b) * (is2 * (if F2.ofBool b =
    0 then 1 else Complex.I))) =
    16 * (is2 * is2) * (F2.sign ℂ (F2.ofBool f * F2.ofBool b) * (if F2.ofBool b =
      0 then 1 else Complex.I)) by ring, is2_sq]
  cases b <;> cases f <;> simp <;> ring

/-- A bit is `0` in `F2` exactly when it is `false`. -/
theorem bf_eq_zero_iff (a : Bool) : F2.ofBool a = 0 ↔ a = false := by
  cases a <;> simp

/-- **The code sum**: summed over the simplex code, the phases of the coset `b` vanish unless
the syndrome of `e` is zero, and are then `Z^{1 + |e|} |Y⟩` up to a factor. -/
theorem sum_prod_phc (e : Fin 7 → Bool) (b : Bool) :
    ∑ t : Fin 3 → Bool, ∏ i, phc (e i) (cw b t i) =
      if syn 3 e then 0 else 16 * is2 * magZ false (!par e) (F2.ofBool b) := by
  simp only [prod_phc, I_pow_card_cw, sum_bf_cw_and]
  rw [← Finset.mul_sum, sum_sg_lin, magZ_bf]
  have hs : (∀ j : Fin 3, F2.ofBool (par fun i => gen j i && e i) = 0) ↔ syn 3 e = false := by
    simp [syn, bf_eq_zero_iff]
  by_cases h : syn 3 e = true
  · have h' : ¬ ∀ j : Fin 3, F2.ofBool (par fun i => gen j i && e i) = 0 := by
      rw [hs, h]; simp
    simp [h, h']
  · have h' : ∀ j : Fin 3, F2.ofBool (par fun i => gen j i && e i) = 0 := by
      rw [hs]; simpa using h
    simp only [h', h]
    cases b <;> cases par e <;> simp <;> ring

/-! ### One input `Z^f |Y⟩` -/

/-- **One gadget on its magic state**: the amplitude of the code bit `c` is the phase `phc`
of the corrected outcome, up to a factor independent of `c`. -/
theorem coef_magZ (μ y f c : Bool) :
    is2 * hatW (dlt (F2.ofBool c)) (F2.ofBool μ) * magZ false f (F2.ofBool y + F2.ofBool c) =
      is2 * magZ false f (F2.ofBool y) * phc (xor (xor μ y) f) c := by
  cases c
  · simp [hatW, dlt, phc]
  · cases μ <;> cases y <;> cases f <;>
      simp [hatW, dlt, phc, magZ, magY, show (1 : F2) + 1 = 0 from rfl, mul_assoc]

/-- Every function of one bit is a combination of the two phases `phc e` and `phc (!e)`. -/
theorem coef_split (g : Bool → ℂ) (e : Bool) :
    ∃ α β : ℂ, ∀ c, g c = α * phc e c + β * phc (!e) c := by
  refine ⟨(g false - Complex.I * F2.sign ℂ (F2.ofBool e) * g true) / 2,
    (g false + Complex.I * F2.sign ℂ (F2.ofBool e) * g true) / 2, fun c => ?_⟩
  have hs : F2.sign ℂ (F2.ofBool e) * F2.sign ℂ (F2.ofBool e) = 1 := F2.sign_mul_self (R := ℂ)  _
  cases c
  · simp [phc]; ring
  · have hn : F2.sign ℂ (F2.ofBool (!e)) = -F2.sign ℂ (F2.ofBool e) := by cases e <;> simp
    simp only [phc, ↓reduceIte, hn]
    linear_combination (Complex.I * Complex.I * g true) * hs + g true * Complex.I_mul_I

/-- Flipping one bit flips the parity. -/
theorem par_flip {n : ℕ} (μ : Fin n → Bool) (i : Fin n) :
    par (Function.update μ i (!μ i)) = !par μ := by
  apply F2.ofBool_injective
  have h : ∀ k, F2.ofBool (Function.update μ i (!μ i) k) = F2.ofBool (μ k) + if k =
    i then 1 else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp [bf_not]
    · simp [hk]
  rw [bf_par, bf_not, bf_par]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Flipping one bit of a word of zero syndrome gives a word of nonzero syndrome: every column
of the simplex code is nonzero. -/
theorem syn_flip (e : Fin 7 → Bool) (i₀ : Fin 7) (h : syn 3 e = false) :
    syn 3 (Function.update e i₀ (!e i₀)) = true := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, gen j i₀ = true := by
    revert i₀
    decide
  have h' : (fun i => gen j i && Function.update e i₀ (!e i₀) i) =
      Function.update (fun i => gen j i && e i) i₀ (!(gen j i₀ && e i₀)) := by
    funext k
    by_cases hk : k = i₀
    · subst hk
      simp [hj]
    · simp [hk]
  simp only [syn, decide_eq_false_iff_not, not_exists, Bool.not_eq_true] at h
  simp only [syn, decide_eq_true_eq]
  exact ⟨j, by rw [h', par_flip, h j]; rfl⟩

/-- Summing a function against the basis vectors evaluates it. -/
theorem sum_dlt_bf_mul (s : F2) (g : F2 → ℂ) : ∑ b : Bool,
  dlt (F2.ofBool b) s * g (F2.ofBool b) = g s := by
  rw [Fintype.sum_bool]
  rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
    simp [dlt, show (0 : F2) ≠ 1 by decide]

/-- **The frame of one round**: if all inputs but `i₀` are `Z^{f i} |Y⟩`, the amplitudes of the
two cosets are those of `Z^F |Y⟩`, `F` the frame bit of the record. -/
theorem sum_coefY_frame (m : YLoc → Bool) (w : Fin 7 → F2 → ℂ) (f : Fin 7 → Bool) (i₀ : Fin 7)
    (hw : ∀ i, i ≠ i₀ → w i = magZ false (f i)) :
    ∃ c : ℂ, ∀ b, ∑ t : Fin 3 → Bool, ∏ i, coefY m w i (cw b t i) =
      c * magZ false (yFrame f (qrec yBas 0 yProg m)) (F2.ofBool b) := by
  set e : Fin 7 → Bool := fun i => xor (xor (m (.mC i)) (m (.mY i))) (f i) with he
  have hF : yFrame f (qrec yBas 0 yProg m) = !(xor (par e) (syn 3 e)) := by
    simp only [yFrame, qrec_mC, qrec_mY, he]
  obtain ⟨α, β, hαβ⟩ := coef_split (coefY m w i₀) (e i₀)
  set e' := Function.update e i₀ (!e i₀) with he'
  set P := ∏ i ∈ {i₀}ᶜ, is2 * magZ false (f i) (F2.ofBool (m (.mY i)))
  have hprod : ∀ c : Fin 7 → Bool, ∏ i, coefY m w i (c i) =
      P * (α * ∏ i, phc (e i) (c i) + β * ∏ i, phc (e' i) (c i)) := by
    intro c
    rw [Fintype.prod_eq_mul_prod_compl i₀, Fintype.prod_eq_mul_prod_compl i₀ (fun i => phc (e i) _),
      Fintype.prod_eq_mul_prod_compl i₀ (fun i => phc (e' i) _)]
    have hrest : ∏ i ∈ {i₀}ᶜ, coefY m w i (c i) = P * ∏ i ∈ {i₀}ᶜ, phc (e i) (c i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i ≠ i₀ := by simpa using hi
      rw [coefY, hw i hi', coef_magZ]
    have hrest' : ∏ i ∈ {i₀}ᶜ, phc (e' i) (c i) = ∏ i ∈ {i₀}ᶜ, phc (e i) (c i) :=
      Finset.prod_congr rfl fun i hi => by
        rw [he', Function.update_of_ne (by simpa using hi)]
    rw [hrest, hrest', hαβ, he', Function.update_self]
    ring
  simp only [hprod]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, sum_prod_phc]
  have hpe' : par e' = !par e := par_flip e i₀
  by_cases hs : syn 3 e = true
  · by_cases hs' : syn 3 e' = true
    · exact ⟨0, fun b => by simp [hs, hs']⟩
    · refine ⟨P * β * (16 * is2), fun b => ?_⟩
      simp only [hs, hs', hF, hpe', Bool.not_not, ↓reduceIte, Bool.xor_true, Bool.false_eq_true]
      ring
  · have hs' : syn 3 e' = true := syn_flip e i₀ (by simpa using hs)
    refine ⟨P * α * (16 * is2), fun b => ?_⟩
    simp only [hs, hs', hF, ↓reduceIte, Bool.false_eq_true, Bool.xor_false]
    ring

end YRound

/-- **One round of `|Y⟩` distillation, every branch** (Gottesman, Section 13.4). On the inputs
`w`, every branch `m` leaves the product of a vector `ν` on the output with `|±⟩` on the code
qubits and `|0/1⟩` on the inputs. If all inputs but one are `Z^{f i} |Y⟩`, then `ν` is a
multiple of `Z^f |Y⟩`, `f` the frame bit of the record. -/
theorem yblock_spec (w : Fin 7 → F2 → ℂ) (f : Fin 7 → Bool) (m : YLoc → Bool) :
    ∃ ν : F2 → ℂ, kprod yBas 0 yProg m *ᵥ yIn w = yOut ν (qrec yBas 0 yProg m) ∧
      ((∃ i₀, ∀ i, i ≠ i₀ → w i = magZ false (f i)) →
        ∃ c : ℂ, ν = c • magZ false (yFrame f (qrec yBas 0 yProg m))) := by
  obtain ⟨κ, hκ⟩ := YRound.kprod_yIn_eq m w
  refine ⟨YRound.yNu κ m w, hκ, ?_⟩
  rintro ⟨i₀, hw⟩
  obtain ⟨c, hc⟩ := YRound.sum_coefY_frame m w f i₀ hw
  refine ⟨κ * c, funext fun s => ?_⟩
  simp only [YRound.yNu, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hc]
  rw [Finset.sum_congr rfl fun b _ => (mul_left_comm (dlt (F2.ofBool b) s) c _), ← Finset.mul_sum,
    YRound.sum_dlt_bf_mul]
  ring

end BS5Fac
