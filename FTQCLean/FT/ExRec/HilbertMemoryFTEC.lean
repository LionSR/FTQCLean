/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryVerifiedPrep

/-!
# The Steane EC gadget from one- and two-qubit locations, records in the memory: Theorem 12.5

`FTQCLean.FT.ExRec.HilbertSteaneFTEC` proves the ECRP and ECCP of the Steane EC gadget with
verified ancillas (`ftGad_isECb`) for a gadget whose records are dephased qubits read by
multi-qubit controlled corrections and whose encoded ancillas are prepared by seven-qubit
locations. This file proves them for the **same gadget made of the locations of
`HilbertMB.MemEC.QOp`, with every record in the noiseless classical memory and the corrections
chosen by nonlinear functions of it (the Hamming decoder), under block-local faults that may
depend on the whole memory** (Gottesman, Definition 10.1 item 5).

## The gadget (`ecOp`, `226` locations on the qubits `MQ`)

The qubits `MQ`: the data block `0` and the ancilla blocks `1`, `2` (`Fin 3 × Fin 7`), and the
two copies of each verification (`Fin 2 × Fin 2 × Fin 7`). The memory read by the gadget is
`R2 = Fin 3 → R1`: the records of the two verifications and of the syndrome extraction.

* `0 … 91`: the verified preparation `vOp` of `|0̄⟩` on the ancilla block `1` (`jV 0`);
* `92 … 183`: the verified preparation of `|0̄⟩` on the ancilla block `2` (`jV 1`);
* `184 … 190`: the Hadamards on the ancilla block `2` (giving `|+̄⟩`);
* `191 … 204`: the transversal `CNOT`s from the ancilla `1` to the data and from the data to the
  ancilla `2`;
* `205 … 218`: the `X` measurements of the ancilla `1`, the `Z` measurements of the ancilla `2`,
  into the memory;
* `219 … 225`: the Pauli corrections of the data qubits, the Hamming decodings of the two
  syndromes (`corrX`, `corrZ`).

## Main results

* `e2`, `csl_e2_liftI`: the register of the channel gadget is that of the memory gadget times its
  classical qubits (records, and the unused kept blocks of the verifications); an operator of the
  channel gadget placed by `ιV κ` or `Sum.inl` is read between record configurations.
* `lift0_cpS`, `eKey`: the locations after the verifications (Hadamards, `CNOT`s, `X` and `Z`
  measurements into the memory, the decoded Pauli corrections), lifted; `verKey`, `ecKey`: all
  the stretches of the memory gadget, lifted to allowed operators of the channel gadget along the
  record trajectory.
* `ecPath_mem`, `cmFtGad_isECbE`, `cmFtGad_isECb` (**Theorem 12.5 for the Steane EC gadget with
  verified ancillas, made of one- and two-qubit locations with its records in a noiseless
  classical memory, under faults depending on the whole memory, plain location count**,
  `t = 1`): every Kraus operator of every realization (any environment, or an environment per
  qubit with block-local faults) satisfies the decoded ECRP and ECCP of the Steane code, with the
  ancillas, the copies and the environment in the syndrome register, with `#F` faults.
* `cmFtGad_isECb_placed`: the same for the gadget placed on part of a larger register, in a
  realization of a larger circuit with a noiseless classical memory (`MemEC.PlacedReal`).
* `cmFtGad_ideal`, `cmFtGad_placed_ideal`: non-vacuity, with any location in the fault path.

## Restrictions

* `t = 1`. The gadget is not inserted into a compiled circuit here: the compilation of the
  family of `QOp` circuits with this gadget on every link, the per-level `CMLevel`, and the
  multi-level threshold with EC remain; see the module docstring of
  `FTQCLean.FT.ExRec.HilbertMemoryECBase`.
* A faulty measurement writes one outcome into the memory (the records are classical and read
  noiselessly); the channel gadget of `HilbertSteaneFTEC`, with its private copies of the records
  in qubits, is used only as an intermediate (`e2`, `ftSl_mem`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1 (item 5), 10.2, 10.3, 10.17, 10.18, Section 12.3.1
(Figures 12.8–12.9), Theorem 12.5, Section 13.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemEC

open HilbertStrip SteaneCh BlockCode EnvSlice PauliFrame.ECCircuit PauliFrame.TInjection

/-! ### The register -/

/-- **The qubits of the memory EC gadget**: the data block `0`, the ancilla blocks `1`, `2`, and
the copies `c + 1` of the verification `κ`. -/
abbrev MQ : Type := (Fin 3 × Fin 7) ⊕ (Fin 2 × Fin 2 × Fin 7)

/-- The other qubits of the channel gadget: the records of the syndrome extraction, and for each
verification its (unused) block `0` and its records. -/
abbrev CQ : Type := RIdx ⊕ (Fin 2 × (Fin 7 ⊕ RIdx))

/-- The qubits of the channel gadget from those of the memory gadget and the others. -/
def e2f : MQ ⊕ CQ → ECQ2
  | .inl (.inl p) => .inl (.inl p)
  | .inl (.inr (κ, c, i)) => .inr (κ, .inl (c.succ, i))
  | .inr (.inl q) => .inl (.inr q)
  | .inr (.inr (κ, .inl i)) => .inr (κ, .inl (0, i))
  | .inr (.inr (κ, .inr q)) => .inr (κ, .inr q)

/-- Its inverse. -/
def e2g : ECQ2 → MQ ⊕ CQ
  | .inl (.inl p) => .inl (.inl p)
  | .inl (.inr q) => .inr (.inl q)
  | .inr (κ, .inl (c, i)) =>
    if h : c = 0 then .inr (.inr (κ, .inl i)) else .inl (.inr (κ, c.pred h, i))
  | .inr (κ, .inr q) => .inr (.inr (κ, .inr q))

/-- **The register of the channel gadget is that of the memory gadget times the records.** -/
def e2 : MQ ⊕ CQ ≃ ECQ2 where
  toFun := e2f
  invFun := e2g
  left_inv x := by
    rcases x with ((p | ⟨κ, c, i⟩) | (q | ⟨κ, (i | q)⟩))
    · rfl
    · simp [e2f, e2g, Fin.succ_ne_zero]
    · rfl
    · rfl
    · rfl
  right_inv x := by
    rcases x with ((p | q) | ⟨κ, (⟨c, i⟩ | q)⟩)
    · rfl
    · rfl
    · by_cases h : c = 0
      · subst h
        rfl
      · simp [e2g, e2f, h]
    · rfl

/-- **The qubits of the verification `κ`** in the memory gadget: its kept block is the ancilla
block `κ + 1`, its copies are the copies of `κ`. -/
def jV (κ : Fin 2) (p : Fin 3 × Fin 7) : MQ :=
  if h : p.1 = 0 then .inl (κ.succ, p.2) else .inr (κ, p.1.pred h, p.2)

theorem jV_injective (κ : Fin 2) : Function.Injective (jV κ) := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  simp only [jV] at h
  by_cases hc : c = 0 <;> by_cases hc' : c' = 0
  · subst hc hc'
    simp only [dite_true, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
    rw [h]
  · simp [hc, hc'] at h
  · simp [hc, hc'] at h
  · simp only [hc, hc', dite_false, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := h
    rw [Prod.mk.injEq]
    exact ⟨(Fin.pred_inj (ha := hc) (hb := hc')).1 h1, h2⟩

/-- The records of the verification `κ` among the other qubits. -/
def jrV (κ : Fin 2) (q : RIdx) : CQ := .inr (κ, .inr q)

theorem ιV_inl_eq (κ : Fin 2) (a : Fin 3 × Fin 7) :
    ιV κ (Sum.inl a) = e2 (Sum.inl (jV κ a)) := by
  obtain ⟨c, i⟩ := a
  by_cases hc : c = 0
  · subst hc
    rfl
  · change ιV κ (Sum.inl (c, i)) = e2f (Sum.inl (jV κ (c, i)))
    rw [ιV_inl_ne κ hc]
    simp [jV, hc, e2f]

theorem ιV_inr_eq (κ : Fin 2) (q : RIdx) : ιV κ (Sum.inr q) = e2 (Sum.inr (jrV κ q)) := rfl

/-! ### Operators of the channel gadget read between record configurations -/

/-- **An operator of the channel gadget placed by `ι`, read between two configurations of the
other qubits**: if `ι` sends the quantum part along `jq` and the records along `jr`, the slice is
the slice of the operator between the records read through `jr`, placed along `jq`, provided the
configurations agree on the other qubits. -/
theorem csl_e2_liftI {ι : ECQ → ECQ2} {jq : Fin 3 × Fin 7 → MQ} {jr : RIdx → CQ}
    (h1 : ∀ a, ι (Sum.inl a) = e2 (Sum.inl (jq a)))
    (h2 : ∀ q, ι (Sum.inr q) = e2 (Sum.inr (jr q))) (c c' : CQ → F2) (Z : Matrix Reg Reg ℂ) :
    csl e2 c c' (liftI ι Z) = (if ∀ g, (∀ q, jr q ≠ g) → c g = c' g then (1 : ℂ) else 0) •
      liftI jq (rslR (c ∘ jr) (c' ∘ jr) Z) := by
  ext σ τ
  have hcomp : ∀ (σ : MQ → F2) (c : CQ → F2), glueE e2 σ c ∘ ι = Sum.elim (σ ∘ jq) (c ∘ jr) := by
    intro σ c
    funext x
    rcases x with a | q
    · simp only [Function.comp_apply, h1, glueE_inl, Sum.elim_inl]
    · simp only [Function.comp_apply, h2, glueE_inr, Sum.elim_inr]
  have hoff : OffImg ι (glueE e2 σ c) (glueE e2 τ c') ↔
      OffImg jq σ τ ∧ ∀ g, (∀ q, jr q ≠ g) → c g = c' g := by
    constructor
    · intro h
      refine ⟨fun a ha => ?_, fun g hg => ?_⟩
      · have := h (e2 (Sum.inl a)) fun x hx => by
          rcases x with a' | q
          · rw [h1] at hx
            exact ha a' (by simpa using e2.injective hx)
          · rw [h2] at hx
            exact absurd (e2.injective hx) (by simp)
        rwa [glueE_inl, glueE_inl] at this
      · have := h (e2 (Sum.inr g)) fun x hx => by
          rcases x with a' | q
          · rw [h1] at hx
            exact absurd (e2.injective hx) (by simp)
          · rw [h2] at hx
            exact hg q (by simpa using e2.injective hx)
        rwa [glueE_inr, glueE_inr] at this
    · rintro ⟨ha, hg⟩ b hb
      obtain ⟨x, rfl⟩ := e2.surjective b
      rcases x with a | g
      · rw [glueE_inl, glueE_inl]
        exact ha a fun a' h' => hb (Sum.inl a') (by rw [h1, h'])
      · rw [glueE_inr, glueE_inr]
        exact hg g fun q h' => hb (Sum.inr q) (by rw [h2, h'])
  rw [csl_apply, liftI, Matrix.of_apply, Matrix.smul_apply, liftI, Matrix.of_apply, hcomp, hcomp,
    smul_eq_mul]
  by_cases hA : OffImg jq σ τ
  · by_cases hB : ∀ g, (∀ q, jr q ≠ g) → c g = c' g
    · rw [ite_eq_left (hoff.2 ⟨hA, hB⟩), ite_eq_left hB, ite_eq_left hA, one_mul]
      rfl
    · rw [ite_eq_right fun h => hB (hoff.1 h).2, ite_eq_right hB, zero_mul]
  · rw [ite_eq_right fun h => hA (hoff.1 h).1, ite_eq_right hA, mul_zero]

/-! ### The records in the memory -/

/-- **The memory read by the EC gadget**: the records of the two verifications and of the
syndrome extraction. -/
abbrev R2 : Type := Fin 3 → R1

/-- The records in the private copies of the channel gadget; the unused blocks in `|0⟩`. -/
def enc2 (r : R2) : CQ → F2
  | .inl q => r 2 (q.1, q.2.1)
  | .inr (_, .inl _) => 0
  | .inr (κ, .inr q) => r κ.castSucc (q.1, q.2.1)

theorem enc2_comp_jrV (r : R2) (κ : Fin 2) : enc2 r ∘ jrV κ = enc1 (r κ.castSucc) := rfl

theorem enc2_comp_inl (r : R2) : enc2 r ∘ Sum.inl = enc1 (r 2) := rfl

theorem enc1_injective : Function.Injective enc1 := fun r r' h => by
  funext p
  exact congrFun h (p.1, p.2, 0)

/-- **The records of one part of the gadget, the others unchanged.** -/
theorem eq_enc2_update_iff {g : Fin 3} {jr : RIdx → CQ}
    (hc : ∀ r, enc2 r ∘ jr = enc1 (r g))
    (hoff : ∀ r s x, (∀ q, jr q ≠ x) → enc2 (Function.update r g s) x = enc2 r x)
    (r : R2) (s : R1) (c : CQ → F2) :
    ((∀ x, (∀ q, jr q ≠ x) → c x = enc2 r x) ∧ c ∘ jr = enc1 s) ↔
      c = enc2 (Function.update r g s) := by
  constructor
  · rintro ⟨h1, h2⟩
    funext x
    by_cases hx : ∃ q, jr q = x
    · obtain ⟨q, rfl⟩ := hx
      have e1 := congrFun h2 q
      have e2' := congrFun (hc (Function.update r g s)) q
      simp only [Function.comp_apply, Function.update_self] at e1 e2'
      rw [e1, e2']
    · push Not at hx
      rw [h1 x hx, hoff r s x hx]
  · rintro rfl
    refine ⟨fun x hx => hoff r s x hx, ?_⟩
    rw [hc, Function.update_self]

theorem jrV_injective (κ : Fin 2) : Function.Injective (jrV κ) := fun q q' h => by
  simpa [jrV] using h

theorem enc2_update_off_jrV (κ : Fin 2) (r : R2) (s : R1) (x : CQ)
    (hx : ∀ q, jrV κ q ≠ x) : enc2 (Function.update r κ.castSucc s) x = enc2 r x := by
  rcases x with q | ⟨κ', (i | q)⟩
  · simp [enc2, Function.update_of_ne (show (2 : Fin 3) ≠ κ.castSucc by fin_cases κ <;> decide)]
  · rfl
  · have hκ : κ' ≠ κ := fun h => hx q (by rw [h]; rfl)
    have hκ' : κ'.castSucc ≠ κ.castSucc := fun h => hκ (Fin.castSucc_injective _ h)
    simp only [enc2, Function.update_of_ne hκ']

theorem enc2_update_off_inl (r : R2) (s : R1) (x : CQ) (hx : ∀ q, (Sum.inl q : CQ) ≠ x) :
    enc2 (Function.update r 2 s) x = enc2 r x := by
  rcases x with q | ⟨κ', (i | q)⟩
  · exact absurd rfl (hx q)
  · rfl
  · have hκ : κ'.castSucc ≠ (2 : Fin 3) := by fin_cases κ' <;> decide
    simp only [enc2, Function.update_of_ne hκ]

/-! ### The syndrome extraction in the memory model -/

theorem lift0_key (w v : V) (k : Fin 7) (x : F2) :
    ((b1 w = b1 v ∧ b2 w = b2 v) ∧ b0 w = b0 v + Pi.single k x) ↔
      ((∀ c, c ≠ ((0 : Fin 3), k) → w c = v c) ∧ w (0, k) = v (0, k) + x) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h0⟩
    refine ⟨fun c hc => ?_, by simpa [b0] using congrFun h0 k⟩
    obtain ⟨c1, c2⟩ := c
    fin_cases c1
    · have := congrFun h0 c2
      have hc2 : c2 ≠ k := fun h => hc (by rw [h]; rfl)
      simpa [b0, hc2] using this
    · exact congrFun h1 c2
    · exact congrFun h2 c2
  · rintro ⟨h, hi⟩
    refine ⟨⟨funext fun j => h _ (by simp), funext fun j => h _ (by simp)⟩, funext fun j => ?_⟩
    by_cases hj : j = k
    · subst hj
      simpa [b0] using hi
    · simpa [b0, hj] using h (0, j) (fun h' => hj (Prod.ext_iff.1 h').2)

/-- **The correction of the data qubit `k` of the channel gadget** is the Pauli
`X^{corrX} Z^{corrZ}` on it. -/
theorem lift0_cpS (ρ : Rg) (k : Fin 7) :
    lift0 (Pauli.toMatrix (cpS ρ fun i => i = k)) =
      place1 ((0 : Fin 3), k) (pauliM (corrX ρ k) (corrZ ρ k)) := by
  ext w v
  rw [CompiledEC.place1_apply]
  have hx : (cpS ρ fun i => i = k).x = Pi.single k (corrX ρ k) := by
    funext i
    by_cases hi : i = k
    · subst hi
      simp [cpS]
    · simp [cpS, hi]
  have hz : (cpS ρ fun i => i = k).z ⬝ᵥ b0 v = corrZ ρ k * v (0, k) := by
    simp [cpS, dotProduct, b0]
  have hph : (cpS ρ fun i => i = k).phase = 0 := rfl
  simp only [lift0, Matrix.of_apply, Pauli.toMatrix_apply, hx, hz, hph, pauliM]
  rw [← ite_and, ← ite_and]
  by_cases h : (b1 w = b1 v ∧ b2 w = b2 v) ∧ b0 w = b0 v + Pi.single k (corrX ρ k)
  · rw [ite_eq_left h, ite_eq_left ((lift0_key w v k _).1 h)]
    simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((lift0_key w v k _).2 h')]

/-- **The locations of the EC gadget after the verifications**, on the qubits of the EC gadget,
the records of the syndrome extraction in `R1`: the Hadamards on the ancilla `2` (`0 … 6`), the
`CNOT`s from the ancilla `1` to the data (`7 … 13`) and from the data to the ancilla `2`
(`14 … 20`), the `X` measurements of the ancilla `1` (`21 … 27`) and the `Z` measurements of
the ancilla `2` (`28 … 34`), and the decoded Pauli corrections of the data (`35 … 41`). -/
noncomputable def eTail (t : ℕ) : QOp (Fin 3 × Fin 7) R1 :=
  if t < 7 then .had (2, fin7 t)
  else if t < 14 then .cx (1, fin7 (t - 7)) (0, fin7 (t - 7))
  else if t < 21 then .cx (0, fin7 (t - 14)) (2, fin7 (t - 14))
  else if t < 28 then .measX (sV (t - 21)) (fun r o => Function.update r (vSlot (t - 21)) o)
  else if t < 35 then .meas (sV (t - 21)) (fun r o => Function.update r (vSlot (t - 21)) o)
  else .pauli (0, fin7 (t - 35))
    (fun r => (corrX (enc1 r) (fin7 (t - 35)), corrZ (enc1 r) (fin7 (t - 35))))

/-- The channel location of the EC gadget corresponding to `eTail t`. -/
noncomputable def eGate (t : ℕ) : KFam Reg :=
  if t < 7 then KFam.unitFam (hOp (fin7 t)) else ecGate (2 + (t - 7))

/-- Its qubits. -/
def eSupp (t : ℕ) : Finset ECQ :=
  if t < 7 then ({(2, fin7 t)} : Finset (Fin 3 × Fin 7)).disjSum ∅ else ecSupp (2 + (t - 7))

/-- The operators allowed at the channel location `76 + t` of the EC gadget, on its register. -/
noncomputable def eLocSet (F : Finset ℕ) (t : ℕ) : Set (Matrix Reg Reg ℂ) :=
  if 76 + t ∈ F then faultSet (eSupp t) else Set.range (eGate t).op

theorem measOp_eq_of_lt {s : ℕ} (hs : s < 7) (m : F2) (r0 : Fin 7 → F2) :
    measOp s m r0 = kr (place1 (sV s) (hX m))
      (piKronecker fun q => if idxR q = s then wrF m (r0 q.2.2) else 1) := by
  rw [measOp, mF, ite_eq_left hs]
  rfl

theorem measOp_eq_of_ge {s : ℕ} (hs : ¬s < 7) (m : F2) (r0 : Fin 7 → F2) :
    measOp s m r0 = kr (place1 (sV s) (hZ m))
      (piKronecker fun q => if idxR q = s then wrF m (r0 q.2.2) else 1) := by
  rw [measOp, mF, ite_eq_right hs]
  rfl

/-- **A location of the syndrome extraction of the memory gadget** is, between the record
configurations before and after it, the slice of an operator allowed at the corresponding location
of the channel gadget. -/
theorem eKey {F F' : Finset ℕ} (t : ℕ) (ht : t < 42) (hFF : t ∈ F → 76 + t ∈ F')
    (r r' : R1) (Y' : Matrix V V ℂ) (hY : Y' ∈ mLocSet eTail F t r r') :
    ∃ Z, Z ∈ Submodule.span ℂ (eLocSet F' t) ∧
      ∀ c, rslR c (enc1 r) Z = if c = enc1 r' then Y' else 0 := by
  have hF' : 76 + t ∉ F' → t ∉ F := fun h h' => h (hFF h')
  -- a location acting on the qubits `S` without records, ideal operator `U`
  have hunit : ∀ (a : QOp (Fin 3 × Fin 7) R1) (S : Finset (Fin 3 × Fin 7)) (U : Matrix V V ℂ),
      eTail t = a → a.supp = S → (∀ r o, a.upd r o = r) → (∀ r o, a.gate r o = U) →
      eSupp t = S.disjSum ∅ → (76 + t ∉ F' → eGate t = KFam.unitFam (kr U 1)) →
      ∃ Z, Z ∈ Submodule.span ℂ (eLocSet F' t) ∧
        ∀ c, rslR c (enc1 r) Z = if c = enc1 r' then Y' else 0 := by
    intro a S U ha hS hu hg hsupp hgate
    rw [mLocSet_eq' ha] at hY
    have hr : r' = r := by
      split_ifs at hY
      · obtain ⟨-, o, ho⟩ := hY
        rw [ho, hu]
      · obtain ⟨o, ho, -⟩ := hY
        rw [ho, hu]
    by_cases hl : 76 + t ∈ F'
    · refine ⟨kr Y' 1, ?_, fun c => by rw [rslR_kr_one, hr]⟩
      rw [eLocSet, ite_eq_left hl, hsupp]
      have hs : ManyBody.IsSupportedOn Y' S := by
        split_ifs at hY
        · exact hS ▸ hY.1
        · obtain ⟨o, -, rfl⟩ := hY
          exact hS ▸ QOp.isSupportedOn_gate a r o
      exact kr_mem_span_faultSet hs (ManyBody.isSupportedOn_one (∅ : Finset RIdx))
        (fun a ha => by simpa using ha) (fun b hb => absurd hb (Finset.notMem_empty b))
    · rw [ite_eq_right (hF' hl)] at hY
      obtain ⟨o, -, rfl⟩ := hY
      refine ⟨kr U 1, ?_, fun c => by rw [rslR_kr_one, hr, hg]⟩
      rw [eLocSet, ite_eq_right hl, hgate hl]
      exact Submodule.subset_span ⟨(), rfl⟩
  by_cases h1 : t < 7
  · -- the Hadamards on the ancilla `2`
    exact hunit (.had (2, fin7 t)) {(2, fin7 t)} (place1 (2, fin7 t) hadM)
      (by rw [eTail, ite_eq_left h1]) rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (by rw [eSupp, ite_eq_left h1]) (fun _ => by rw [eGate, ite_eq_left h1]; rfl)
  by_cases h2 : t < 14
  · obtain ⟨s, rfl⟩ : ∃ s, t = 7 + s := ⟨t - 7, by omega⟩
    exact hunit (.cx (1, fin7 s) (0, fin7 s)) {(1, fin7 s), (0, fin7 s)}
      (cxQ (1, fin7 s) (0, fin7 s))
      (by rw [eTail, ite_eq_right h1, ite_eq_left h2, Nat.add_sub_cancel_left])
      rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (by rw [eSupp, ite_eq_right h1, Nat.add_sub_cancel_left, ecSupp_cx1 (by omega)])
      (fun _ => by
        rw [eGate, ite_eq_right h1, Nat.add_sub_cancel_left, ecGate_cx1 (by omega), cxOp,
          cx1_eq_cxQ])
  by_cases h3 : t < 21
  · obtain ⟨s, rfl⟩ : ∃ s, t = 14 + s := ⟨t - 14, by omega⟩
    exact hunit (.cx (0, fin7 s) (2, fin7 s)) {(0, fin7 s), (2, fin7 s)}
      (cxQ (0, fin7 s) (2, fin7 s)) (by rw [eTail, ite_eq_right h1, ite_eq_right h2,
      ite_eq_left h3, Nat.add_sub_cancel_left]) rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (by rw [eSupp, ite_eq_right h1, show 2 + (14 + s - 7) = 9 + s by omega,
        ecSupp_cx2 (by omega)])
      (fun _ => by
        rw [eGate, ite_eq_right h1, show 2 + (14 + s - 7) = 9 + s by omega,
          ecGate_cx2 (by omega), cxOp, cx1_eq_cxQ])
  by_cases h5 : t < 35
  · -- the measurements of the ancillas
    obtain ⟨s, rfl⟩ : ∃ s, t = 21 + s := ⟨t - 21, by omega⟩
    have hs : s < 14 := by omega
    have hidx : 2 + (21 + s - 7) = 16 + s := by omega
    have hsupp : eSupp (21 + s) = ({sV s} : Finset (Fin 3 × Fin 7)).disjSum
        (univ.filter fun q : RIdx => idxR q = s) := by
      rw [eSupp, ite_eq_right h1, hidx, ecSupp_meas hs]
    have hgate : eGate (21 + s) = ⟨F2 × (Fin 7 → F2), fun p => measOp s p.1 p.2⟩ := by
      rw [eGate, ite_eq_right h1, hidx, ecGate_meas hs]
    -- the ideal Kraus operator on the measured qubit
    set K : F2 → Matrix F2 F2 ℂ := fun o => if s < 7 then hX o else hZ o with hK
    have hop : ∃ a : QOp (Fin 3 × Fin 7) R1, eTail (21 + s) = a ∧ a.supp = {sV s} ∧
        (∀ r (o : a.O), ∃ o' : F2, a.upd r o = Function.update r (vSlot s) o' ∧
          a.gate r o = place1 (sV s) (K o')) := by
      by_cases hs7 : s < 7
      · refine ⟨.measX (sV s) (fun r o => Function.update r (vSlot s) o), ?_, rfl,
          fun r o => ⟨o, rfl, by simp [QOp.gate, hK, hs7]⟩⟩
        rw [eTail, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left (by omega),
          Nat.add_sub_cancel_left]
      · refine ⟨.meas (sV s) (fun r o => Function.update r (vSlot s) o), ?_, rfl,
          fun r o => ⟨o, rfl, by simp [QOp.gate, hK, hs7]⟩⟩
        rw [eTail, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (by omega),
          ite_eq_left h5, Nat.add_sub_cancel_left]
    obtain ⟨a, ha, haS, hag⟩ := hop
    have hmeas : ∀ (o : F2) (r0 : Fin 7 → F2), measOp s o r0 = kr (place1 (sV s) (K o))
        (piKronecker fun q => if idxR q = s then wrF o (r0 q.2.2) else 1) := by
      intro o r0
      by_cases hs7 : s < 7
      · rw [measOp_eq_of_lt hs7]
        simp [hK, hs7]
      · rw [measOp_eq_of_ge hs7]
        simp [hK, hs7]
    rw [mLocSet_eq' ha] at hY
    by_cases hl : 76 + (21 + s) ∈ F'
    · have hYs : ManyBody.IsSupportedOn Y' {sV s} ∧ ∃ o : F2, r' = Function.update r (vSlot s) o :=
        by
        split_ifs at hY
        · obtain ⟨hY1, o, ho⟩ := hY
          obtain ⟨o', ho', -⟩ := hag r o
          exact ⟨haS ▸ hY1, o', by rw [ho, ho']⟩
        · obtain ⟨o, ho, rfl⟩ := hY
          obtain ⟨o', ho', hg'⟩ := hag r o
          exact ⟨by rw [hg']; exact isSupportedOn_place1 _ _, o', by rw [ho, ho']⟩
      obtain ⟨hY1, o, hr⟩ := hYs
      refine ⟨kr Y' (piKronecker fun q : RIdx => if idxR q = s then wrF o (r (vSlot s)) else 1),
        ?_, fun c => ?_⟩
      · rw [eLocSet, ite_eq_left hl, hsupp]
        exact kr_mem_span_faultSet hY1 (isSupportedOn_wz s _)
          (fun a ha => by simpa using ha) (fun b hb => by simpa using hb)
      · rw [rslR_kr, wz_apply hs, hr]
        split_ifs <;> simp
    · rw [ite_eq_right (hF' hl)] at hY
      obtain ⟨o, ho, rfl⟩ := hY
      obtain ⟨o', ho', hg'⟩ := hag r o
      refine ⟨measOp s o' (fun _ => r (vSlot s)), ?_, fun c => ?_⟩
      · rw [eLocSet, ite_eq_right hl, hgate]
        exact Submodule.subset_span ⟨(o', fun _ => r (vSlot s)), rfl⟩
      · rw [hmeas, rslR_kr, wz_apply hs o' r c, ho, ho', hg']
        split_ifs <;> simp
  · -- the corrections of the data
    obtain ⟨s, rfl⟩ : ∃ s, t = 35 + s := ⟨t - 35, by omega⟩
    have hs : s < 7 := by omega
    have hidx : 2 + (35 + s - 7) = 30 + s := by omega
    have ha : eTail (35 + s) = .pauli (0, fin7 s)
        (fun r => (corrX (enc1 r) (fin7 s), corrZ (enc1 r) (fin7 s))) := by
      rw [eTail, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (by omega),
        ite_eq_right h5, Nat.add_sub_cancel_left]
    rw [mLocSet_eq' ha] at hY
    by_cases hl : 76 + (35 + s) ∈ F'
    · have hYs : ManyBody.IsSupportedOn Y' {((0 : Fin 3), fin7 s)} ∧ r' = r := by
        split_ifs at hY
        · exact ⟨hY.1, hY.2.choose_spec⟩
        · obtain ⟨o, hr, rfl⟩ := hY
          exact ⟨isSupportedOn_place1 _ _, hr⟩
      obtain ⟨hY1, hr⟩ := hYs
      refine ⟨kr Y' 1, ?_, fun c => by rw [rslR_kr_one, hr]⟩
      rw [eLocSet, ite_eq_left hl, eSupp, ite_eq_right h1, hidx, ecSupp_corr hs]
      exact kr_mem_span_faultSet hY1 (ManyBody.isSupportedOn_one (∅ : Finset RIdx))
        (fun a ha => by simpa using ha) (fun b hb => absurd hb (Finset.notMem_empty b))
    · rw [ite_eq_right (hF' hl)] at hY
      obtain ⟨o, hr, rfl⟩ := hY
      refine ⟨corrOp (fin7 s), ?_, fun c => ?_⟩
      · rw [eLocSet, ite_eq_right hl, eGate, ite_eq_right h1, hidx, ecGate_corr hs]
        exact Submodule.subset_span ⟨(), rfl⟩
      · rw [corrOp, rslR_ctrl, hr]
        change _ = if c = enc1 r then place1 ((0 : Fin 3), fin7 s)
          (pauliM (corrX (enc1 r) (fin7 s)) (corrZ (enc1 r) (fin7 s))) else 0
        split_ifs with hc
        · rw [hc, lift0_cpS]
        · rfl

/-! ### The gadget -/

/-- **The `226` locations of the Steane EC gadget with verified ancillas in the memory model**: the
two verified preparations (`92` locations each, on the ancilla blocks `1`, `2` and their copies,
writing the records `0`, `1` of the memory), then the syndrome extraction `eTail` (`42`
locations, writing and reading the records `2`). -/
noncomputable def ecOp (m : ℕ) : QOp MQ R2 :=
  if m < 92 then ((vOp m).map (jV 0)).mapMem (fun r => r 0) (fun r s => Function.update r 0 s)
  else if m < 184 then
    ((vOp (m - 92)).map (jV 1)).mapMem (fun r => r 1) (fun r s => Function.update r 1 s)
  else ((eTail (m - 184)).map Sum.inl).mapMem (fun r => r 2) (fun r s => Function.update r 2 s)

theorem ecOp_ver0 {m : ℕ} (hm : m < 92) :
    ecOp (0 + m) = ((vOp m).map (jV 0)).mapMem (fun r => r (0 : Fin 2).castSucc)
      (fun r s => Function.update r (0 : Fin 2).castSucc s) := by
  rw [Nat.zero_add, ecOp, ite_eq_left hm]
  rfl

theorem ecOp_ver1 {m : ℕ} (hm : m < 92) :
    ecOp (92 + m) = ((vOp m).map (jV 1)).mapMem (fun r => r (1 : Fin 2).castSucc)
      (fun r s => Function.update r (1 : Fin 2).castSucc s) := by
  rw [ecOp, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  rfl

theorem ecOp_ec {t : ℕ} (ht : t < 42) :
    ecOp (184 + t) = ((eTail t).map Sum.inl).mapMem (fun r => r 2)
      (fun r s => Function.update r 2 s) := by
  rw [ecOp, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The channel location of the stretch of a memory location of a verification. -/
def vGrp (m : ℕ) : ℕ := if m < 57 then m / 19 else m - 54

/-- The channel location of the stretch of a memory location of the gadget. -/
def grpE (m : ℕ) : ℕ := if m < 92 then vGrp m else if m < 184 then 38 + vGrp (m - 92) else m - 108

/-- The first memory location of the stretch of the channel location `l`. -/
def gSt (l : ℕ) : ℕ := if l ≤ 38 then vSt l else if l ≤ 76 then 92 + vSt (l - 38) else 108 + l

theorem gSt_v0 {l : ℕ} (hl : l ≤ 38) : gSt l = 0 + vSt l := by
  rw [gSt, ite_eq_left hl, Nat.zero_add]

theorem gSt_v1 {l : ℕ} (hl : l ≤ 38) : gSt (38 + l) = 92 + vSt l := by
  unfold gSt vSt
  split_ifs <;> omega

theorem gSt_e {t : ℕ} : gSt (76 + t) = 184 + t := by
  unfold gSt vSt
  split_ifs <;> omega

theorem vSt_step {l : ℕ} (hl : l < 38) : vSt l ≤ vSt (l + 1) ∧ vSt (l + 1) ≤ 92 := by
  unfold vSt
  split_ifs <;> omega

theorem liftI_zero' {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (ι : α → β) :
    liftI ι (0 : Matrix (α → F2) (α → F2) ℂ) = 0 := by
  ext
  simp [liftI]

/-- **Allowed operators of a part of the channel gadget, placed, are allowed operators of the
channel gadget.** -/
theorem liftI_mem_ftLocSet {ι : ECQ → ECQ2} (hι : Function.Injective ι) {L : ℕ} {G : KFam Reg}
    {S : Finset ECQ} (hg : ftGate L = liftK ι G) (hs : ftSupp L = S.map ⟨ι, hι⟩)
    {F' : Finset ℕ} {P : Prop} [Decidable P] (hP : P ↔ L ∈ F') {Z : Matrix Reg Reg ℂ}
    (hZ : Z ∈ Submodule.span ℂ (if P then faultSet S else Set.range G.op)) :
    liftI ι Z ∈ Submodule.span ℂ (ftLocSet F' L) := by
  refine mem_of_span_of_linear (liftI ι) (liftI_add ι) (liftI_smul ι) hZ fun M hM => ?_
  by_cases hp : P
  · rw [ite_eq_left hp] at hM
    obtain ⟨B, rfl⟩ := hM
    have h1 := isSupportedOn_liftI hι ((show ManyBody.IsSupportedOn (X := fun _ : ECQ => F2)
        (piKronecker fun i ↦ if i ∈ S then B i else 1) S from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi))
    rw [← hs] at h1
    rw [ftLocSet, ite_eq_left (hP.1 hp), faultSet2]
    exact mem_span_piKron_of_isSupportedOn h1
  · rw [ite_eq_right hp] at hM
    obtain ⟨k, rfl⟩ := hM
    rw [ftLocSet, ite_eq_right fun h => hp (hP.2 h), hg]
    exact Submodule.subset_span ⟨k, rfl⟩

/-- **The lifts of the stretches of a verification of the memory gadget.** -/
theorem verKey (κ : Fin 2) (off off' : ℕ)
    (hop : ∀ m < 92, ecOp (off + m) = ((vOp m).map (jV κ)).mapMem (fun r => r κ.castSucc)
      (fun r s => Function.update r κ.castSucc s))
    (hg : ∀ l < 38, ftGate (off' + l) = liftK (ιV κ) (vGate l))
    (hs : ∀ l < 38, ftSupp (off' + l) = (vSupp l).map ⟨ιV κ, ιV_injective κ⟩)
    {F F' : Finset ℕ} (hFF : ∀ m < 92, off + m ∈ F → off' + vGrp m ∈ F') (rs : ℕ → R2)
    (Y : ℕ → Matrix (MQ → F2) (MQ → F2) ℂ)
    (hY : ∀ m < 92, Y (off + m) ∈ mLocSet ecOp F (off + m) (rs (off + m)) (rs (off + m + 1))) :
    ∃ YV : ℕ → Matrix V V ℂ, (∀ m < 92, Y (off + m) = liftI (jV κ) (YV m)) ∧
      ∀ l < 38, ∃ Z', Z' ∈ Submodule.span ℂ (ftLocSet F' (off' + l)) ∧
        ∀ c, csl e2 c (enc2 (rs (off + vSt l))) Z' =
          if c = enc2 (rs (off + vSt (l + 1))) then liftI (jV κ) (vG YV l) else 0 := by
  obtain ⟨YV, hYV1, hYV2, hYV3⟩ := convPath (jV_injective κ) (get := fun r => r κ.castSucc)
    (set := fun r s => Function.update r κ.castSucc s) (fun r => Function.update_eq_self _ _)
    (fun r s => Function.update_self _ _ _) hop hY
  refine ⟨YV, hYV1, fun l hl => ?_⟩
  set FV := (F.filter (off ≤ ·)).image (· - off) with hFV
  set Fκ : Finset ℕ := (F'.filter (off' ≤ ·)).image (· - off') with hFκ
  have hFF1 : ∀ l < 3, ∀ i < 19, 19 * l + i ∈ FV → l ∈ Fκ := by
    intro l hl i hi h
    have h1 := hFF (19 * l + i) (by omega) ((mem_shift_iff F off _).1 h)
    rw [show vGrp (19 * l + i) = l by unfold vGrp; split_ifs <;> omega] at h1
    exact (mem_shift_iff F' off' l).2 h1
  have hFF2 : ∀ t < 35, 57 + t ∈ FV → 3 + t ∈ Fκ := by
    intro t ht h
    have h1 := hFF (57 + t) (by omega) ((mem_shift_iff F off _).1 h)
    rw [show vGrp (57 + t) = 3 + t by unfold vGrp; split_ifs <;> omega] at h1
    exact (mem_shift_iff F' off' _).2 h1
  obtain ⟨Z, hZ, hZc⟩ := vKeys hFF1 hFF2 (fun m => rs (off + m) κ.castSucc) YV hYV2 l hl
  refine ⟨liftI (ιV κ) Z, liftI_mem_ftLocSet (ιV_injective κ) (hg l hl) (hs l hl)
    (mem_shift_iff F' off' l) hZ, fun c => ?_⟩
  -- the records of the other parts do not change along the stretch
  have hst := vSt_step hl
  have htraj : rs (off + vSt (l + 1)) = Function.update (rs (off + vSt l)) κ.castSucc
      (rs (off + vSt (l + 1)) κ.castSucc) := by
    have h := traj_set (get := fun r : R2 => r κ.castSucc)
      (set := fun r s => Function.update r κ.castSucc s) (fun r => Function.update_eq_self _ _)
      (fun r s s' => Function.update_idem _ _ _) rs (off + vSt l) (vSt (l + 1) - vSt l)
      (fun m hm => by
        have := hYV3 (vSt l + m) (by omega)
        rwa [← Nat.add_assoc] at this)
    rwa [show off + vSt l + (vSt (l + 1) - vSt l) = off + vSt (l + 1) by omega] at h
  rw [csl_e2_liftI (ιV_inl_eq κ) (ιV_inr_eq κ), enc2_comp_jrV]
  rw [hZc (c ∘ jrV κ)]
  have hiff := eq_enc2_update_iff (fun r => enc2_comp_jrV r κ) (enc2_update_off_jrV κ)
    (rs (off + vSt l)) (rs (off + vSt (l + 1)) κ.castSucc) c
  rw [← htraj] at hiff
  by_cases hA : ∀ g, (∀ q, jrV κ q ≠ g) → c g = enc2 (rs (off + vSt l)) g
  · by_cases hB : c ∘ jrV κ = enc1 (rs (off + vSt (l + 1)) κ.castSucc)
    · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left (hiff.1 ⟨hA, hB⟩), one_smul]
    · rw [ite_eq_right hB, ite_eq_right fun h => hB (hiff.2 h).2, liftI_zero', smul_zero]
  · rw [ite_eq_right hA, ite_eq_right fun h => hA (hiff.2 h).1, zero_smul]

theorem ftGate_e {t : ℕ} (ht : t < 42) : ftGate (76 + t) = liftK Sum.inl (eGate t) := by
  by_cases h : t < 7
  · rw [ftGate_had h, eGate, ite_eq_left h]
  · rw [show 76 + t = 83 + (t - 7) by omega, ftGate_ec (by omega), eGate, ite_eq_right h]

theorem ftSupp_e {t : ℕ} (ht : t < 42) :
    ftSupp (76 + t) = (eSupp t).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  by_cases h : t < 7
  · rw [ftSupp_had h, eSupp, ite_eq_left h]
  · rw [show 76 + t = 83 + (t - 7) by omega, ftSupp_ec (by omega), eSupp, ite_eq_right h]

/-- **The lifts of the locations of the syndrome extraction of the memory gadget.** -/
theorem ecKey {F F' : Finset ℕ} (hFF : ∀ t < 42, 184 + t ∈ F → 76 + t ∈ F') (rs : ℕ → R2)
    (Y : ℕ → Matrix (MQ → F2) (MQ → F2) ℂ)
    (hY : ∀ t < 42, Y (184 + t) ∈ mLocSet ecOp F (184 + t) (rs (184 + t)) (rs (184 + t + 1))) :
    ∀ t < 42, ∃ Z', Z' ∈ Submodule.span ℂ (ftLocSet F' (76 + t)) ∧
      ∀ c, csl e2 c (enc2 (rs (184 + t))) Z' =
        if c = enc2 (rs (184 + t + 1)) then Y (184 + t) else 0 := by
  obtain ⟨YE, hYE1, hYE2, hYE3⟩ := convPath (Sum.inl_injective) (get := fun r : R2 => r 2)
    (set := fun r s => Function.update r 2 s) (fun r => Function.update_eq_self _ _)
    (fun r s => Function.update_self _ _ _) (fun t ht => ecOp_ec ht) hY
  intro t ht
  obtain ⟨Z, hZ, hZc⟩ := eKey (F' := F') t ht
    (fun h => hFF t ht ((mem_shift_iff F 184 t).1 h)) _ _ (YE t) (hYE2 t ht)
  refine ⟨liftI Sum.inl Z, liftI_mem_ftLocSet Sum.inl_injective (ftGate_e ht) (ftSupp_e ht)
    Iff.rfl hZ, fun c => ?_⟩
  rw [csl_e2_liftI (jq := Sum.inl) (jr := Sum.inl) (fun _ => rfl) (fun _ => rfl),
    enc2_comp_inl, hZc, hYE1 t ht]
  have hiff := eq_enc2_update_iff (g := 2) (jr := Sum.inl) enc2_comp_inl enc2_update_off_inl
    (rs (184 + t)) (rs (184 + t + 1) 2) c
  rw [← hYE3 t ht] at hiff
  by_cases hA : ∀ g, (∀ q, (Sum.inl q : CQ) ≠ g) → c g = enc2 (rs (184 + t)) g
  · by_cases hB : c ∘ Sum.inl = enc1 (rs (184 + t + 1) 2)
    · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left (hiff.1 ⟨hA, hB⟩), one_smul]
    · rw [ite_eq_right hB, ite_eq_right fun h => hB (hiff.2 h).2, liftI_zero', smul_zero]
  · rw [ite_eq_right hA, ite_eq_right fun h => hA (hiff.2 h).1, zero_smul]

/-! ### Theorem 12.5 for the memory gadget -/

/-- The configuration of the qubits of the memory gadget from the data, the two ancillas and the
copies. -/
def glM (d a b : Fin 7 → F2) (y : Fin 2 × Fin 2 × Fin 7 → F2) : MQ → F2 :=
  Sum.elim (gl d a b) y

/-- **The slice of an operator of the memory gadget between configurations of the ancillas and of
the copies**, an operator on the data block. -/
def dslM (a b : Fin 7 → F2) (y : Fin 2 × Fin 2 × Fin 7 → F2) (a' b' : Fin 7 → F2)
    (y' : Fin 2 × Fin 2 × Fin 7 → F2) (P : Matrix (MQ → F2) (MQ → F2) ℂ) :
    Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  Matrix.of fun d d' => P (glM d a b y) (glM d' a' b' y')

theorem dslM_add (a b : Fin 7 → F2) (y : Fin 2 × Fin 2 × Fin 7 → F2) (a' b' : Fin 7 → F2)
    (y' : Fin 2 × Fin 2 × Fin 7 → F2) (P P' : Matrix (MQ → F2) (MQ → F2) ℂ) :
    dslM a b y a' b' y' (P + P') = dslM a b y a' b' y' P + dslM a b y a' b' y' P' := by
  ext
  rfl

theorem dslM_smul (a b : Fin 7 → F2) (y : Fin 2 × Fin 2 × Fin 7 → F2) (a' b' : Fin 7 → F2)
    (y' : Fin 2 × Fin 2 × Fin 7 → F2) (k : ℂ) (P : Matrix (MQ → F2) (MQ → F2) ℂ) :
    dslM a b y a' b' y' (k • P) = k • dslM a b y a' b' y' P := by
  ext
  rfl

/-- The configuration of the qubits of the verifications of the channel gadget: the copies from
the memory gadget, the unused blocks and the records from the other qubits. -/
def xOf (y : Fin 2 × Fin 2 × Fin 7 → F2) (c : CQ → F2) : XQ → F2
  | (κ, .inl (c', i)) => if h : c' = 0 then c (.inr (κ, .inl i)) else y (κ, c'.pred h, i)
  | (κ, .inr q) => c (.inr (κ, .inr q))

theorem glueE_glM (d a b : Fin 7 → F2) (y : Fin 2 × Fin 2 × Fin 7 → F2) (c : CQ → F2) :
    glueE e2 (glM d a b y) c = Sum.elim (Sum.elim (gl d a b) (c ∘ Sum.inl)) (xOf y c) := by
  funext x
  rcases x with ((p | q) | ⟨κ, (⟨c', i⟩ | q)⟩)
  · rfl
  · rfl
  · by_cases h : c' = 0
    · subst h
      rfl
    · change Sum.elim (glM d a b y) c (e2g (Sum.inr (κ, Sum.inl (c', i)))) =
        xOf y c (κ, Sum.inl (c', i))
      simp [e2g, xOf, h, glM]
  · rfl

theorem dslM_csl (a b : Fin 7 → F2) (y : Fin 2 × Fin 2 × Fin 7 → F2) (a' b' : Fin 7 → F2)
    (y' : Fin 2 × Fin 2 × Fin 7 → F2) (c c' : CQ → F2) (M : Matrix Reg2 Reg2 ℂ) :
    dslM a b y a' b' y' (csl e2 c c' M) =
      vsl a b a' b' (rslR (c ∘ Sum.inl) (c' ∘ Sum.inl) (xsl (xOf y c) (xOf y' c') M)) := by
  ext d d'
  simp only [dslM, csl_apply, glueE_glM, Matrix.of_apply, vsl, rslR_apply, xsl]

/-- **Theorem 12.5 for the channel gadget with allowed operators combined.** -/
theorem ftSl_mem_span {F : Finset ℕ} (hF1 : F.card ≤ 1) {Y : ℕ → Matrix Reg2 Reg2 ℂ}
    (hY : ∀ l < 118, Y l ∈ Submodule.span ℂ (ftLocSet F l)) (a b a' b' : Fin 7 → F2)
    (r r' : Rg) (x x' : XQ → F2) :
    vsl a b a' b' (rslR r r' (xsl x x' (prodUpTo Y 118))) ∈
      Submodule.span ℂ (Stab.steaneECOps F.card) :=
  mem_of_span_of_linear (fun M => vsl a b a' b' (rslR r r' (xsl x x' M)))
    (fun M N => by rw [xsl_add, rslR_add, vsl_add])
    (fun k M => by rw [xsl_smul, rslR_smul, vsl_smul]) (prodUpTo_mem_span _ 118 Y hY)
    (fun M ⟨Y', hY', hM⟩ => hM ▸ ftSl_mem hF1 hY' a b a' b' r r' x x')

/-- **The Steane EC gadget of the memory model along one path of the memory**: for every product of
one operator per location (ideal for the memory read outside `F`, arbitrary on the qubits of the
location on `F`, the memory updated noiselessly from the reported outcomes) with at most one
faulty location, the slices between configurations of the ancillas and copies are combinations of
Kraus operators of `steaneEC` with `#F` faults. -/
theorem ecPath_mem {F : Finset ℕ} (hF : F.card ≤ 1) (rs : ℕ → R2)
    (Y : ℕ → Matrix (MQ → F2) (MQ → F2) ℂ)
    (hY : ∀ m < 226, Y m ∈ mLocSet ecOp F m (rs m) (rs (m + 1))) (a b : Fin 7 → F2)
    (y : Fin 2 × Fin 2 × Fin 7 → F2) (a' b' : Fin 7 → F2) (y' : Fin 2 × Fin 2 × Fin 7 → F2) :
    dslM a b y a' b' y' (prodUpTo Y 226) ∈ Submodule.span ℂ (Stab.steaneECOps F.card) := by
  classical
  set F' := F.image grpE with hF'
  have hcard : F'.card ≤ F.card := Finset.card_image_le
  have hFF0 : ∀ m < 92, 0 + m ∈ F → 0 + vGrp m ∈ F' := fun m hm h =>
    Finset.mem_image.2 ⟨0 + m, h, by rw [grpE, ite_eq_left (by omega), Nat.zero_add,
      Nat.zero_add]⟩
  have hFF1 : ∀ m < 92, 92 + m ∈ F → 38 + vGrp m ∈ F' := fun m hm h =>
    Finset.mem_image.2 ⟨92 + m, h, by rw [grpE, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]⟩
  have hFFE : ∀ t < 42, 184 + t ∈ F → 76 + t ∈ F' := fun t ht h =>
    Finset.mem_image.2 ⟨184 + t, h, by
      rw [grpE, ite_eq_right (by omega), ite_eq_right (by omega)]
      omega⟩
  obtain ⟨YV0, hY0, k0⟩ := verKey 0 0 0 (fun m hm => ecOp_ver0 hm) (fun l hl => ftGate_ver0 hl)
    (fun l hl => ftSupp_ver0 hl) hFF0 rs Y (fun m hm => hY (0 + m) (by omega))
  obtain ⟨YV1, hY1, k1⟩ := verKey 1 92 38 (fun m hm => ecOp_ver1 hm)
    (fun l hl => ftGate_ver1 hl) (fun l hl => ftSupp_ver1 hl) hFF1 rs Y
    (fun m hm => hY (92 + m) (by omega))
  have kE := ecKey hFFE rs Y (fun t ht => hY (184 + t) (by omega))
  set cs : ℕ → CQ → F2 := fun l => enc2 (rs (gSt l)) with hcs
  set G : ℕ → Matrix (MQ → F2) (MQ → F2) ℂ := fun l =>
    if l < 38 then liftI (jV 0) (vG YV0 l) else if l < 76 then liftI (jV 1) (vG YV1 (l - 38))
      else Y (108 + l) with hG
  have key : ∀ l < 118, ∃ Z', Z' ∈ Submodule.span ℂ (ftLocSet F' l) ∧
      ∀ c, csl e2 c (cs l) Z' = if c = cs (l + 1) then G l else 0 := by
    intro l hl
    by_cases h0 : l < 38
    · obtain ⟨Z', hZ', hc⟩ := k0 l h0
      rw [Nat.zero_add] at hZ'
      refine ⟨Z', hZ', fun c => ?_⟩
      simp only [hcs, hG, gSt_v0 (show l ≤ 38 by omega), gSt_v0 (show l + 1 ≤ 38 by omega),
        ite_eq_left h0]
      exact hc c
    by_cases h1 : l < 76
    · obtain ⟨l', rfl⟩ : ∃ l', l = 38 + l' := ⟨l - 38, by omega⟩
      obtain ⟨Z', hZ', hc⟩ := k1 l' (by omega)
      refine ⟨Z', hZ', fun c => ?_⟩
      have e1 : gSt (38 + l' + 1) = 92 + vSt (l' + 1) := by
        rw [show 38 + l' + 1 = 38 + (l' + 1) by omega, gSt_v1 (by omega)]
      simp only [hcs, hG, gSt_v1 (show l' ≤ 38 by omega), e1, ite_eq_right h0, ite_eq_left h1,
        Nat.add_sub_cancel_left]
      exact hc c
    · obtain ⟨t, rfl⟩ : ∃ t, l = 76 + t := ⟨l - 76, by omega⟩
      obtain ⟨Z', hZ', hc⟩ := kE t (by omega)
      refine ⟨Z', hZ', fun c => ?_⟩
      have e1 : gSt (76 + t + 1) = 184 + t + 1 := by
        rw [show 76 + t + 1 = 76 + (t + 1) by omega, gSt_e]
        rfl
      have e2 : 108 + (76 + t) = 184 + t := by omega
      simp only [hcs, hG, gSt_e, e1, ite_eq_right h0, ite_eq_right h1, e2]
      exact hc c
  choose! Z hZspan hZc using key
  have htraj := csl_prodUpTo e2 Z G cs 118 (fun l hl c => hZc l hl c) (cs 118)
  rw [ite_eq_left rfl] at htraj
  have hV : ∀ (κ : Fin 2) (off : ℕ) (YV : ℕ → Matrix V V ℂ),
      (∀ m < 92, Y (off + m) = liftI (jV κ) (YV m)) →
      prodUpTo (fun l => liftI (jV κ) (vG YV l)) 38 = prodUpTo (fun m => Y (off + m)) 92 := by
    intro κ off YV hYV
    rw [prodUpTo_liftI' (jV_injective κ), vG_prod, ← prodUpTo_liftI' (jV_injective κ)]
    exact prodUpTo_congr fun m hm => (hYV m hm).symm
  have hprod : prodUpTo G 118 = prodUpTo Y 226 := by
    change prodUpTo G (76 + 42) = prodUpTo Y (184 + 42)
    rw [prodUpTo_add, prodUpTo_add, show prodUpTo G 76 = prodUpTo G (38 + 38) from rfl,
      prodUpTo_add, show prodUpTo Y 184 = prodUpTo Y (92 + 92) from rfl, prodUpTo_add]
    refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
    · refine prodUpTo_congr fun t ht => ?_
      simp only [hG, ite_eq_right (show ¬76 + t < 38 by omega),
        ite_eq_right (show ¬76 + t < 76 by omega)]
      congr 1
      omega
    · rw [← hV 1 92 YV1 hY1]
      refine prodUpTo_congr fun l hl => ?_
      simp only [hG, ite_eq_right (show ¬38 + l < 38 by omega),
        ite_eq_left (show 38 + l < 76 by omega), Nat.add_sub_cancel_left]
    · have h := hV 0 0 YV0 hY0
      simp only [Nat.zero_add] at h
      rw [← h]
      exact prodUpTo_congr fun l hl => by simp only [hG, ite_eq_left hl]
  rw [← hprod, ← htraj, dslM_csl]
  exact Submodule.span_mono (steaneECOps_mono hcard)
    (ftSl_mem_span (hcard.trans hF) hZspan a b a' b' _ _ _ _)

/-- The syndrome register of the memory gadget with the environment `E`: the two ancilla blocks,
the copies, and the environment. -/
abbrev EME (E : Type) : Type :=
  ((Fin 7 → F2) × (Fin 7 → F2) × (Fin 2 × Fin 2 × Fin 7 → F2)) × E

/-- The syndrome register with an environment per qubit. -/
abbrev EM (Eb : Type) : Type := EME (MQ → Eb)

noncomputable instance (E : Type) : DecidableEq (EME E) := Classical.decEq _

/-- The register of the memory gadget as the data block times the syndrome register. -/
def eqM (E : Type) : (Fin 7 → F2) × EME E ≃ (MQ → F2) × E where
  toFun p := (glM p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2, p.2.2)
  invFun q := (b0 (q.1 ∘ Sum.inl), ((b1 (q.1 ∘ Sum.inl), b2 (q.1 ∘ Sum.inl), q.1 ∘ Sum.inr), q.2))
  left_inv p := by
    obtain ⟨d, ⟨a, b, y⟩, e⟩ := p
    simp [glM]
  right_inv q := by
    obtain ⟨σ, e⟩ := q
    refine Prod.ext ?_ rfl
    funext x
    rcases x with p | p
    · change gl (b0 (σ ∘ Sum.inl)) (b1 (σ ∘ Sum.inl)) (b2 (σ ∘ Sum.inl)) p = σ (Sum.inl p)
      rw [gl_b]
      rfl
    · rfl

/-- An operator of the memory gadget on the data block times the syndrome register. -/
def blkOpM {E : Type} (N : Matrix ((MQ → F2) × E) ((MQ → F2) × E) ℂ) :
    Matrix ((Fin 7 → F2) × EME E) ((Fin 7 → F2) × EME E) ℂ :=
  N.submatrix (eqM E) (eqM E)

theorem esl_blkOpM {E : Type} (N : Matrix ((MQ → F2) × E) ((MQ → F2) × E) ℂ)
    (a b : Fin 7 → F2) (y : Fin 2 × Fin 2 × Fin 7 → F2) (e : E) (a' b' : Fin 7 → F2)
    (y' : Fin 2 × Fin 2 × Fin 7 → F2) (e' : E) :
    esl ((a, b, y), e) ((a', b', y'), e') (blkOpM N) = dslM a b y a' b' y' (esl e e' N) :=
  rfl

/-- **Theorem 12.5 for the Steane EC gadget with verified ancillas, made of one- and two-qubit
locations with its records in a noiseless classical memory, under faults that may depend on the
whole memory, with the plain location count** (Gottesman, Definitions 10.1 item 5, 10.2, 10.3,
10.17, 10.18, Theorem 12.5, Section 13.1, `t = 1`): for every realization of the gadget with
faults confined to `F` and any environment `E` (every environment slice of a location acting on
its qubits), every Kraus operator satisfies the decoded ECRP and ECCP of the Steane code, the
ancillas, the copies and the environment in the syndrome register, with `#F` faults. -/
theorem cmFtGad_isECbE {κ : Type} [Fintype κ] [DecidableEq κ]
    {Fr : Steane713.code.Frame (Fin 1) κ} {z : Fr.toLogicalFrame.ZeroState}
    (hMin : Fr.IsMinWeight) {Mr E : Type} [Fintype E] [DecidableEq E] (e₀ : EME E)
    {F : Finset ℕ} (G : GadRealE ecOp 226 Mr E F) (mr : Mr) (p : (G.gad.fam mr).idx) :
    ((Stab.blockCode Fr z).envExt (EME E) e₀).IsECb 1 (blkOpM ((G.gad.fam mr).op p)) F.card := by
  by_cases hF : F.card ≤ 1
  · refine Stab.steaneEC_envExt_isECb hMin e₀ fun u u' => ?_
    obtain ⟨⟨a, b, y⟩, e⟩ := u
    obtain ⟨⟨a', b', y'⟩, e'⟩ := u'
    rw [esl_blkOpM]
    refine mem_of_span_of_linear (dslM a b y a' b' y') (dslM_add a b y a' b' y')
      (dslM_smul a b y a' b' y') (G.esl_mem mr p e e') fun M hM => ?_
    obtain ⟨rs, Y, -, -, hY, rfl⟩ := hM
    exact ecPath_mem hF rs Y hY a b y a' b' y'
  · exact isECb_of_lt _ (t := 1) (by omega) _

/-- **Theorem 12.5 for the memory gadget under block-local faults** (an environment per qubit,
`IsBlockLocal`). -/
theorem cmFtGad_isECb {κ : Type} [Fintype κ] [DecidableEq κ] {Fr : Steane713.code.Frame (Fin 1) κ}
    {z : Fr.toLogicalFrame.ZeroState} (hMin : Fr.IsMinWeight) {Mr Eb : Type} [Fintype Eb]
    [DecidableEq Eb] (e₀ : EM Eb) {F : Finset ℕ} (G : GadReal ecOp 226 Mr Eb F) (mr : Mr)
    (p : (G.gad.fam mr).idx) :
    ((Stab.blockCode Fr z).envExt (EM Eb) e₀).IsECb 1 (blkOpM ((G.gad.fam mr).op p)) F.card :=
  cmFtGad_isECbE hMin e₀ G.toE mr p

/-- **Theorem 12.5 for the memory gadget placed on part of a larger register** (a block of a
compiled circuit and its workspace, in a realization of the larger circuit with block-local faults
depending on its whole classical memory), the rest of the register and all environments in the
syndrome register. -/
theorem cmFtGad_isECb_placed {κ : Type} [Fintype κ] [DecidableEq κ]
    {Fr : Steane713.code.Frame (Fin 1) κ} {z : Fr.toLogicalFrame.ZeroState}
    (hMin : Fr.IsMinWeight) {Q' : Type} [Fintype Q'] [DecidableEq Q'] {ι : MQ → Q'}
    {hι : Function.Injective ι} {Mr Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (e₀ : EME ((Compl ι → F2) × (Q' → Eb))) {F : Finset ℕ}
    (P : PlacedReal ecOp 226 hι Mr Eb F) (mr : Mr) (p : (P.gad.fam mr).idx) :
    ((Stab.blockCode Fr z).envExt (EME ((Compl ι → F2) × (Q' → Eb))) e₀).IsECb 1
      (blkOpM ((((P.gad.fam mr).op p)).submatrix (regE hι Eb) (regE hι Eb))) F.card := by
  have h := fun mr => cmFtGad_isECbE (z := z) hMin e₀ P.toE mr
  rw [P.toE_gad] at h
  exact h mr p

/-- **Non-vacuity**: the fault-free realization, as a realization with any single location in the
fault path, satisfies the ECRP and ECCP with one fault, for the Steane code of the depth-one
tower. -/
theorem cmFtGad_ideal (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) (l : ℕ) (r : R2)
    (p : ((GadReal.ideal ecOp 226 Eb {l}).gad.fam r).idx) :
    ((Stab.blockCode DepthOne.sFrame DepthOne.sZero).envExt (EM Eb) e₀).IsECb 1
      (blkOpM (((GadReal.ideal ecOp 226 Eb {l}).gad.fam r).op p)) 1 := by
  simpa using cmFtGad_isECb DepthOne.sFrame_isMinWeight e₀ (GadReal.ideal ecOp 226 Eb {l}) r p

/-- **Non-vacuity of the placed form**: the gadget placed on any block of a larger register, fault
free, also as a realization with any single location in the fault path. -/
theorem cmFtGad_placed_ideal {Q' : Type} [Fintype Q'] [DecidableEq Q'] {ι : MQ → Q'}
    (hι : Function.Injective ι) (Eb : Type) [Fintype Eb] [DecidableEq Eb]
    (e₀ : EME ((Compl ι → F2) × (Q' → Eb))) (l : ℕ) (r : R2)
    (p : ((PlacedReal.ideal ecOp 226 hι Eb {l}).gad.fam r).idx) :
    ((Stab.blockCode DepthOne.sFrame DepthOne.sZero).envExt (EME ((Compl ι → F2) × (Q' → Eb)))
      e₀).IsECb 1 (blkOpM (((((PlacedReal.ideal ecOp 226 hι Eb {l}).gad.fam r).op p)).submatrix
        (regE hι Eb) (regE hι Eb))) 1 := by
  simpa using cmFtGad_isECb_placed DepthOne.sFrame_isMinWeight e₀
    (PlacedReal.ideal ecOp 226 hι Eb {l}) r p

end MemEC

end HilbertMB
