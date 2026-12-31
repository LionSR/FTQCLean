/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP5.FactoryWord
import FTQCLean.FT.LineCP5.FactoryRate
import FTQCLean.FT.LineCP5.FactoryInput
import FTQCLean.FT.LineCP5.MagicAmplitude
/-!
# The distillation factories on the line tolerate the faults of the raw states

Gottesman, Section 13.4 with Section 15.2.2 (the paragraph on magic states on the line). The
circuit of a Clifford and `T` word with `r` rounds of distillation in front of every magic
slot is laid out on a line and every qubit first waits; the raw magic states are the qubits of
the outermost rounds, which the line tower encodes with unprotected encoders. A fault of an
encoder is a Pauli operator on the first wait of the qubit. This file shows that the circuit
tolerates these faults: the fault paths that touch no other location and leave at most one bad
input in every round give only outcomes of the ideal word, and the other paths have a small
amplitude.

## Main definitions

* `BS5Fac.facF`, `BS5Fac.facU`: the word with `r` rounds of distillation, as a circuit with
  slots and as a universal circuit.
* `BS5Fac.lineU`: the same on a line, every qubit first waiting.
* `BS5Fac.hitS`: the raw inputs whose first wait is on a fault path.

## Main statements

* `BS5Fac.bornLaw_lineU`: the ideal outcome distribution is that of the word.
* `BS5Fac.faultLaw_lineU`: Pauli faults on the first waits that leave no bad slot of the
  consumer do not change the outcome distribution.
* `BS5Fac.isTolerant_lineU`: the circuit is tolerant, with the amplitude
  `(1 + facRate r ω) ^ #slots * (1 + c) ^ #locations - 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4, Section 15.2.2.
-/

open Finset Matrix
open CSSTower (Op Fault pmat  toF)
open CSSInput (recDistI rebase)
open BS5Compile (CTGate word)
open BS5Tower (UCirc)
open BS5Inj (MagicU regRate)

set_option synthInstance.maxSize 1024

universe u

namespace BS5Fac

/-! ### Circuits with slots on arbitrary slot vectors -/

namespace FCirc

variable {Out : Type}

/-- **The law of the universal circuit of a circuit with slots on any slot vectors**: on the
pure input with the slot vectors `w`, the outcome distribution of `F.toU hF` is `F.lawOn` with
the frame bits `false`. -/
theorem sum_recDistI_toU [DecidableEq Out] (F : FCirc Out) (hF : F.WF) (w : F.S → F2 → ℂ)
    (x : Out) :
    ∑ κ, (if (F.toU hF).C.readout κ = x then
      recDistI (rebase (F.toU hF).C ((F.toU hF).bas κ))
        (vecMulVec (F.inVec w) (star (F.inVec w))) 0 κ else 0) =
      F.lawOn (fun _ => false) w x := by
  refine sum_congr rfl fun κ _ => if_congr Iff.rfl ?_ rfl
  exact BS5Compile.recDistI_pure (rebase (F.toU hF).C ((F.toU hF).bas κ)) (F.inVec w) κ

/-- **The ideal law of the universal circuit of a circuit with slots** is `lawOn` on the exact
magic states with the frame bits `false`. -/
theorem bornLaw_toU [DecidableEq Out] (F : FCirc Out) (hF : F.WF) (x : Out) :
    (F.toU hF).bornLaw x = F.lawOn (fun _ => false) F.w0 x :=
  F.sum_recDistI_toU hF F.w0 x

/-- Without bad raw inputs there is no bad slot of the consumer. -/
theorem badR_empty : ∀ (r : ℕ) (F : FCirc Out), badR r F ∅ = ∅
  | 0, _ => rfl
  | r + 1, F => by
    change BS5Tower.cellBad F.cells (fun _ => 1)
      (badR r F.distill (∅ : Finset (rounds r F.distill).S)) = ∅
    rw [badR_empty r F.distill]
    ext s
    simp [BS5Tower.cellBad]

/-- The input with exact magic states has norm one. -/
theorem sum_norm_inVec_w0_sq (F : FCirc Out) : ∑ σ, ‖F.inVec F.w0 σ‖ ^ 2 = 1 := by
  rw [sum_norm_inVec_sq]
  refine prod_eq_one fun s _ => ?_
  simp only [w0, magZ, F2.ofBool, Bool.false_eq_true, ↓reduceIte, zero_mul, F2.sign_zero,
    one_mul]
  split_ifs
  · exact MagicRealize.sum_norm_magA_sq
  · exact BS5Compile.sum_norm_magY_sq

/-! ### Pauli operators on the input of a circuit with slots -/

open Classical in
/-- **The bits of `x` off the slots**: `x` on the qubits that are not slots, `false` on the
qubits of the slots. -/
noncomputable def offSlots (F : FCirc Out) (x : F.Q → Bool) (q : F.Q) : Bool :=
  if q ∈ Set.range F.sq then false else x q

/-- **The slot vectors acted on by the Pauli operator `X^x Z^z`** of the qubits of the slots. -/
noncomputable def pauliW (F : FCirc Out) (x z : F.Q → Bool) (w : F.S → F2 → ℂ) (s : F.S)
    (u : F2) : ℂ :=
  F2.sign ℂ (F2.ofBool (z (F.sq s)) * (u + F2.ofBool (x (F.sq s)))) * w s (u + F2.ofBool (x (F.sq
    s)))

@[simp]
theorem offSlots_sq (F : FCirc Out) (x : F.Q → Bool) (s : F.S) : F.offSlots x (F.sq s) = false :=
  by simp [offSlots]

theorem offSlots_of_notMem (F : FCirc Out) (x : F.Q → Bool) {q : F.Q}
    (hq : q ∉ Set.range F.sq) : F.offSlots x q = x q := by
  simp [offSlots, hq]

theorem notMem_of_offSlots (F : FCirc Out) {x : F.Q → Bool} {q : F.Q}
    (hq : F.offSlots x q = true) : q ∉ Set.range F.sq := fun h => by
  simp [offSlots, h] at hq

open Classical in
/-- A sum over the qubits is the sum over the qubits of the slots plus the sum over the other
qubits. -/
theorem sum_eq_sum_sq_add {M : Type*} [AddCommMonoid M] (F : FCirc Out) (f : F.Q → M) :
    ∑ q, f q = ∑ s, f (F.sq s) + ∑ q, if q ∈ Set.range F.sq then 0 else f q := by
  rw [← sum_image fun a _ b _ h => F.sq_inj h, ← sum_add_sum_compl (univ.image F.sq) f, sum_ite,
    sum_const_zero, zero_add]
  congr 1
  refine sum_congr (Finset.ext fun q => ?_) fun _ _ => rfl
  simp

/-- The sign of a sum is the product of the signs. -/
theorem sg_finset_sum {α : Type} (s : Finset α) (f : α → F2) :
    F2.sign ℂ (∑ a ∈ s, f a) = ∏ a ∈ s, F2.sign ℂ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, F2.sign_add, ih]

/-- **A Pauli operator on the input of a circuit with slots** acts on the slots through their
vectors: `X^x Z^z` on the input with the slot vectors `w` is `X^x Z^z` off the slots on the
input with the slot vectors `pauliW x z w`. -/
theorem pmat_mulVec_inVec (F : FCirc Out) (x z : F.Q → Bool) (w : F.S → F2 → ℂ) :
    pmat (toF x) (toF z) *ᵥ F.inVec w =
      pmat (toF (F.offSlots x)) (toF (F.offSlots z)) *ᵥ F.inVec (F.pauliW x z w) := by
  funext t
  have hd : toF z ⬝ᵥ (t + toF x) = ∑ s, F2.ofBool (z (F.sq s)) * (t (F.sq s) + F2.ofBool (x (F.sq
    s))) +
      toF (F.offSlots z) ⬝ᵥ (t + toF (F.offSlots x)) := by
    rw [dotProduct, F.sum_eq_sum_sq_add, dotProduct]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : q ∈ Set.range F.sq
    · simp [offSlots, hq]
    · simp [offSlots_of_notMem _ _ hq, hq]
  have hc : (∀ q, q ∉ Set.range F.sq → (t + toF (F.offSlots x)) q = 0) ↔
      ∀ q, q ∉ Set.range F.sq → (t + toF x) q = 0 :=
    forall_congr' fun q => imp_congr_right fun hq => by
      simp only [Pi.add_apply, CSSTower.toF_apply, offSlots_of_notMem _ _ hq]
  rw [DistillTower.pmat_mulVec_apply, DistillTower.pmat_mulVec_apply, hd, F2.sign_add,
    sg_finset_sum]
  unfold inVec
  simp only [hc]
  simp only [pauliW, Pi.add_apply, CSSTower.toF_apply, offSlots_sq, CSSTower.bf_false, add_zero,
    prod_mul_distrib]
  ring

/-- The Pauli operators keep the squared norms of the slot vectors. -/
theorem sum_norm_pauliW_sq (F : FCirc Out) (x z : F.Q → Bool) (w : F.S → F2 → ℂ) (s : F.S) :
    ∑ u, ‖F.pauliW x z w s u‖ ^ 2 = ∑ u, ‖w s u‖ ^ 2 := by
  simp only [pauliW, norm_mul, BS5Compile.norm_sg, one_mul]
  exact Fintype.sum_equiv (Equiv.addRight (F2.ofBool (x (F.sq s)))) _ _ fun u => rfl

/-- A slot whose qubit carries no Pauli operator keeps its vector. -/
theorem pauliW_of_eq_false (F : FCirc Out) {x z : F.Q → Bool} (w : F.S → F2 → ℂ) {s : F.S}
    (hx : x (F.sq s) = false) (hz : z (F.sq s) = false) : F.pauliW x z w s = w s := by
  funext u
  simp [pauliW, hx, hz]

end FCirc

/-- **The layout on the line keeps the law of the records on every input**: the outcome
distribution of `A.loc e` on the input `ρ` is that of `A` on `ρ`. -/
theorem sum_recDistI_loc {Out : Type} [DecidableEq Out] (A : UCirc Out) {N : ℕ}
    (e : A.C.Q ≃ Fin N) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) (x : Out) :
    ∑ r', (if (A.loc e).C.readout r' = x then
      recDistI (rebase (A.loc e).C ((A.loc e).bas r')) ρ 0 r' else 0) =
    ∑ κ, if A.C.readout κ = x then recDistI (rebase A.C (A.bas κ)) ρ 0 κ else 0 := by
  set path := LineBitTower.linePath e
  have hpath : CSSLine.PathOK path A.C.prog := CSSLine.pathOK_linePath e _
  have e1 : ∀ r' : (A.loc e).C.L → Bool,
      (if (A.loc e).C.readout r' = x then
        recDistI (rebase (A.loc e).C ((A.loc e).bas r')) ρ 0 r' else 0) =
      ∑ κ : A.C.L → Bool, if (fun l => r' (CSSLine.main A.C path l)) = κ then
        (if A.C.readout κ = x then
          recDistI (BS5Tower.convR (rebase A.C (A.bas κ)) path) ρ 0 r' else 0) else 0 := by
    intro r'
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  split_ifs with hx
  · rw [← BS5Tower.convR_record_law (rebase A.C (A.bas κ)) hpath ρ κ]
    exact Finset.sum_congr rfl fun r' _ => rfl
  · simp

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- **The word with `r` rounds of distillation in front of every magic slot.** -/
noncomputable def facF (g : Fin k → CTGate ι) (r : ℕ) : FCirc (ι → F2) :=
  FCirc.rounds r (wordF g)

/-- The same as a universal circuit, on exact raw magic states. -/
noncomputable def facU (g : Fin k → CTGate ι) (r : ℕ) : UCirc (ι → F2) :=
  (facF g r).toU (FCirc.WF.rounds r (wf_wordF g))

/-- **The word with its factories on a line**, every qubit first waiting: the circuit whose
`[[25, 1, 5]]` line tower prepares the raw magic states on the line. -/
noncomputable def lineU (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N) :
    UCirc (ι → F2) :=
  ((facU g r).loc e).withWaits

/-- The input of the circuit: exact raw magic states and `|0⟩` elsewhere. -/
noncomputable def linePsi (g : Fin k → CTGate ι) (r : ℕ) : ((facF g r).Q → F2) → ℂ :=
  (facF g r).inVec (facF g r).w0

/-- The input of the circuit on the line is pure. -/
theorem lineU_rho (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N) :
    (lineU g r e).ρ = vecMulVec (linePsi g r) (star (linePsi g r)) :=
  rfl

/-- The circuit on the line acts on neighbours of the line. -/
theorem lineNN_lineU (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N) :
    CSSLine.LineNN e (lineU g r e).C.prog :=
  lineNN_withWaits ((facU g r).loc e) e (CSSLine.isNN_lineConv (facU g r).C e)

open Classical in
/-- **The raw inputs hit by a fault path**: the slots of the outermost rounds whose first wait
is on the path. -/
noncomputable def hitS (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    (Ω : Finset (lineU g r e).C.L) : Finset (facF g r).S :=
  univ.filter fun s => (Sum.inr ((facF g r).sq s) : (lineU g r e).C.L) ∈ Ω

/-- A raw input is hit by a fault path when its first wait is on the path. -/
theorem mem_hitS (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    (Ω : Finset (lineU g r e).C.L) (s : (facF g r).S) :
    s ∈ hitS g r e Ω ↔ (Sum.inr ((facF g r).sq s) : (lineU g r e).C.L) ∈ Ω := by
  simp only [hitS, mem_filter, mem_univ, true_and]

/-- **The ideal circuit computes the word**: the outcome `y` has the probability
`|⟨y| g_k ⋯ g_1 |0…0⟩|²`. -/
theorem bornLaw_lineU (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    (y : ι → F2) : (lineU g r e).bornLaw y = ‖word g ket0 y‖ ^ 2 := by
  have hT : (facF g r).lawOn (fun _ => false) (facF g r).w0 y =
      ‖word g ket0 y‖ ^ 2 * ∑ σ, ‖(facF g r).inVec (facF g r).w0 σ‖ ^ 2 :=
    FCirc.Tol.rounds r (tol_wordF g) ∅ (FCirc.badR_empty r _) (fun _ => false) _
      (fun _ _ => rfl) y
  calc (lineU g r e).bornLaw y = ((facU g r).loc e).bornLaw y :=
        congrFun (BS5Inj.bornLaw_withWaits _) y
    _ = (facU g r).bornLaw y := congrFun (UCirc.loc_bornLaw (facU g r) e) y
    _ = (facF g r).lawOn (fun _ => false) (facF g r).w0 y := FCirc.bornLaw_toU _ _ y
    _ = _ := by rw [hT, FCirc.sum_norm_inVec_w0_sq, mul_one]

/-- **Faults of the encoders that the factories correct** (Gottesman, Section 13.4): Pauli
faults confined to a path of first waits that leaves no bad slot of the consumer, every round
having at most one bad input, do not change the outcome distribution. -/
theorem faultLaw_lineU (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    (Ω : Finset (lineU g r e).C.L) (h1 : ∀ l, (Sum.inl l : (lineU g r e).C.L) ∉ Ω)
    (h2 : FCirc.badR r (wordF g) (hitS g r e Ω) = ∅) (G : (lineU g r e).C.L → Fault)
    (hG : ∀ l, l ∉ Ω → G l = 0) : (lineU g r e).faultLaw G = (lineU g r e).bornLaw := by
  funext x
  have hW : (facF g r).WF := FCirc.WF.rounds r (wf_wordF g)
  set w := (facF g r).pauliW (waitX ((facU g r).loc e) G) (waitZ ((facU g r).loc e) G)
    (facF g r).w0
  have hw0 : ∀ s, s ∉ hitS g r e Ω → w s = magZ ((facF g r).kind s) false := fun s hs => by
    have h0 : G (.inr ((facF g r).sq s)) = 0 :=
      hG _ fun h => hs ((mem_hitS g r e Ω s).mpr h)
    refine (FCirc.pauliW_of_eq_false _ _ ?_ ?_).trans rfl
    · change (G (.inr ((facF g r).sq s))).1.1.1 = false
      rw [h0]
      rfl
    · change (G (.inr ((facF g r).sq s))).2.1.1 = false
      rw [h0]
      rfl
  have hT : (facF g r).lawOn (fun _ => false) w x =
      ‖word g ket0 x‖ ^ 2 * ∑ σ, ‖(facF g r).inVec w σ‖ ^ 2 :=
    FCirc.Tol.rounds r (tol_wordF g) (hitS g r e Ω) h2 (fun _ => false) w hw0 x
  have hn : ∑ σ, ‖(facF g r).inVec w σ‖ ^ 2 = 1 := by
    rw [FCirc.sum_norm_inVec_sq, ← FCirc.sum_norm_inVec_w0_sq (facF g r),
      FCirc.sum_norm_inVec_sq]
    exact prod_congr rfl fun s _ => FCirc.sum_norm_pauliW_sq _ _ _ _ s
  have h1 := faultLaw_withWaits ((facU g r).loc e) (ψ := linePsi g r) rfl G
    (fun l => hG _ (h1 l)) x
  set P := pmat (toF (waitX ((facU g r).loc e) G)) (toF (waitZ ((facU g r).loc e) G))
  refine ((h1.trans (sum_recDistI_loc (facU g r) e
    (vecMulVec (P *ᵥ linePsi g r) (star (P *ᵥ linePsi g r))) x)).trans ?_).trans
    ((hT.trans (by rw [hn, mul_one])).trans (bornLaw_lineU g r e x).symm)
  rw [← FCirc.sum_recDistI_toU (facF g r) hW]
  refine sum_congr rfl fun κ _ => if_congr Iff.rfl ?_ rfl
  refine (congrArg (fun v => recDistI (rebase (facU g r).C ((facU g r).bas κ))
    (vecMulVec v (star v)) 0 κ) (FCirc.pmat_mulVec_inVec (facF g r) (waitX ((facU g r).loc e) G)
      (waitZ ((facU g r).loc e) G) (facF g r).w0)).trans ?_
  exact recDistI_pauli_firstPrep (rebase (facU g r).C ((facU g r).bas κ))
    ((facF g r).offSlots (waitX ((facU g r).loc e) G))
    ((facF g r).offSlots (waitZ ((facU g r).loc e) G))
    (fun q hq => hW.fresh q (hq.elim (FCirc.notMem_of_offSlots _) (FCirc.notMem_of_offSlots _)))
    ((facF g r).inVec w) κ

/-! ### The amplitude of the fault paths that the factories do not correct -/

/-- The input waits of a circuit with input waits have the amplitude `ω`. -/
theorem regRate_waits_inr {Out : Type} (A : UCirc Out) (c ω : ℝ) (q : A.C.Q) :
    regRate ((MagicU.waits A).R.image (MagicU.waits A).wl) c ω (Sum.inr q) = ω :=
  ite_eq_left (mem_image.mpr ⟨q, mem_univ _, rfl⟩)

/-- The other locations of a circuit with input waits have the amplitude `c`. -/
theorem regRate_waits_inl {Out : Type} (A : UCirc Out) (c ω : ℝ) (l : A.C.L) :
    regRate ((MagicU.waits A).R.image (MagicU.waits A).wl) c ω (Sum.inl l) = c :=
  ite_eq_right fun h => by
    obtain ⟨q, -, hq⟩ := mem_image.mp h
    exact Sum.inr_ne_inl hq

/-- **The raw inputs and the other locations of a fault path** on the line: the slots of the
outermost rounds whose first wait is on the path, and the locations of the path that are not
input waits. The input waits of the qubits that are not slots are dropped. -/
noncomputable def liftPath (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    (Ω : Finset (lineU g r e).C.L) :
    Finset ((FCirc.rounds r (wordF g)).S ⊕ ((facU g r).loc e).C.L) :=
  Finset.disjSum (α := (FCirc.rounds r (wordF g)).S) (hitS g r e Ω)
    (Finset.toLeft (α := ((facU g r).loc e).C.L) (β := (facF g r).Q) Ω)

/-- The raw inputs of the lift of a fault path are those whose first wait is on the path. -/
theorem toLeft_liftPath (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    (Ω : Finset (lineU g r e).C.L) : (liftPath g r e Ω).toLeft = hitS g r e Ω :=
  Finset.toLeft_disjSum

/-- The other locations of the lift of a fault path are its locations that are not input
waits. -/
theorem toRight_liftPath (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    (Ω : Finset (lineU g r e).C.L) :
    (liftPath g r e Ω).toRight =
      Finset.toLeft (α := ((facU g r).loc e).C.L) (β := (facF g r).Q) Ω :=
  Finset.toRight_disjSum

/-- **Moving locally bounded operators along a lift of fault paths.** Let the fault paths be
sets of locations `L` and input waits of the qubits `Q`, and let `lift` send a path to the
slots `S` whose qubit's input wait is on it and to its locations of `L`. If the operators are
locally bounded with the rate `c` on `L` and `ω` on the input waits, their sums over the fibres
of `lift` are locally bounded with the rate `ω` on the slots and `c` on `L`. -/
theorem isLocallyBounded_lift {L Q S : Type} [Fintype L] [DecidableEq L] [Fintype Q]
    [DecidableEq Q] [Fintype S] [DecidableEq S] {sq : S → Q} (hsq : Function.Injective sq)
    (lift : Finset (L ⊕ Q) → Finset (S ⊕ L))
    (hl : ∀ Ω s, Sum.inl s ∈ lift Ω ↔ Sum.inr (sq s) ∈ Ω)
    (hr : ∀ Ω l, Sum.inr l ∈ lift Ω ↔ Sum.inl l ∈ Ω) {E : Type*} [SeminormedAddCommGroup E]
    {ρ : L ⊕ Q → ℝ} {c ω : ℝ} (hρl : ∀ l, ρ (.inl l) = c) (hρr : ∀ q, ρ (.inr q) = ω)
    {W : Finset (L ⊕ Q) → E} (hW : IsLocallyBounded W ρ) :
    IsLocallyBounded (fun Ψ => ∑ Ω with lift Ω = Ψ, W Ω) (Sum.elim (fun _ => ω) fun _ => c) := by
  intro T
  have hsub : ∀ Ω, T ⊆ lift Ω ↔ T.toRight.disjSum (T.toLeft.image sq) ⊆ Ω := fun Ω => by
    rw [disjSum_subset, image_subset_iff]
    constructor
    · intro h
      exact ⟨fun l hl' => mem_toLeft.mpr ((hr Ω l).mp (h (mem_toRight.mp hl'))),
        fun s hs => mem_toRight.mpr ((hl Ω s).mp (h (mem_toLeft.mp hs)))⟩
    · rintro h (s | l) hx
      · exact (hl Ω s).mpr (mem_toRight.mp (h.2 s (mem_toLeft.mpr hx)))
      · exact (hr Ω l).mpr (mem_toLeft.mp (h.1 (mem_toRight.mpr hx)))
  have hp : ∏ x ∈ T, Sum.elim (fun _ => ω) (fun _ => c) x =
      (∏ _l ∈ T.toRight, c) * ∏ _s ∈ T.toLeft, ω := by
    conv_lhs => rw [← toLeft_disjSum_toRight (u := T)]
    rw [prod_disjSum, mul_comm]
    simp only [Sum.elim_inl, Sum.elim_inr]
  have h := hW (T.toRight.disjSum (T.toLeft.image sq))
  rw [prod_disjSum, prod_image fun a _ b _ h => hsq h] at h
  simp only [hρl, hρr] at h
  rw [sum_fiberwise_eq_sum_filter, hp]
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr (filter_congr fun Ω _ => ?_) fun _ _ => rfl
  rw [mem_filter, ← hsub]
  exact and_iff_right (mem_univ _)

/-- **The factories on the line are tolerant** (Gottesman, Section 13.4 with eq. (15.67)): for
the amplitude `ω` on the first waits and `c` on the other locations, the fault paths that the
`r` rounds of distillation do not correct have total amplitude at most
`(1 + facRate r ω) ^ s * (1 + c) ^ n - 1`, where `s` is the number of magic slots of the word
and `n` the number of other locations. -/
theorem isTolerant_lineU (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω) :
    (lineU g r e).IsTolerant.{u}
      (regRate ((MagicU.waits ((facU g r).loc e)).R.image (MagicU.waits ((facU g r).loc e)).wl)
        c ω)
      ((1 + facRate r ω) ^ Fintype.card (wordF g).S *
        (1 + c) ^ Fintype.card ((facU g r).loc e).C.L - 1) := by
  have hloc : ∀ (E : Type u) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (W : Finset (lineU g r e).C.L → E),
      IsLocallyBounded W
        (regRate ((MagicU.waits ((facU g r).loc e)).R.image
          (MagicU.waits ((facU g r).loc e)).wl) c ω) →
      IsLocallyBounded (fun Ω' => ∑ Ω with sumBad r (wordF g) (liftPath g r e Ω) = Ω', W Ω)
        (Sum.elim (fun _ => facRate r ω) fun _ => c) := by
    intro E _ _ W hW
    have h := isLocallyBounded_sumBad r (wordF g) hω (fun _ => hc)
      (isLocallyBounded_lift (facF g r).sq_inj (liftPath g r e)
        (fun Ω s => Finset.inl_mem_disjSum.trans (mem_hitS g r e Ω s))
        (fun Ω l => Finset.inr_mem_disjSum.trans Finset.mem_toLeft)
        (regRate_waits_inl ((facU g r).loc e) c ω) (regRate_waits_inr ((facU g r).loc e) c ω) hW)
    refine fun S => le_trans (le_of_eq ?_) (h S)
    congr 1
    exact sum_congr rfl fun Ω' _ =>
      BitTower.sum_filter_comp_eq (liftPath g r e) (sumBad r (wordF g)) W Ω'
  have hsem : ∀ Ω, sumBad r (wordF g) (liftPath g r e Ω) = ∅ →
      ∀ G : (lineU g r e).C.L → Fault, (∀ l, l ∉ Ω → G l = 0) →
        ∀ x, (lineU g r e).bornLaw x = 0 → (lineU g r e).faultLaw G x = 0 := by
    intro Ω hb G hG x hx
    rw [sumBad, disjSum_eq_empty, toLeft_liftPath, toRight_liftPath] at hb
    have h1 : ∀ l, (Sum.inl l : (lineU g r e).C.L) ∉ Ω := fun l hl => by
      have hl' : l ∈ Finset.toLeft (α := ((facU g r).loc e).C.L) (β := (facF g r).Q) Ω :=
        Finset.mem_toLeft.mpr hl
      rw [hb.2] at hl'
      exact notMem_empty _ hl'
    rw [faultLaw_lineU g r e Ω h1 hb.1 G hG]
    exact hx
  have h := UCirc.isTolerant_of_bad.{u} (lineU g r e)
    (fun Ω => sumBad r (wordF g) (liftPath g r e Ω)) hloc hsem
  simpa only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ] using h

end BS5Fac
