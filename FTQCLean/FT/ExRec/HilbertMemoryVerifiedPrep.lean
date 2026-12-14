/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryECBase
import FTQCLean.FT.ExRec.HilbertCompiledEC

/-!
# The verified preparation of `|0̄⟩` from one- and two-qubit locations, records in the memory

`FTQCLean.FT.ExRec.HilbertSteaneVerifiedPrep` proves that its verified preparation of `|0̄⟩`
(`ver_mem`) leaves at most a single-qubit error on the kept block when one location is faulty.
There, each block is prepared by one seven-qubit location, the outcomes of the comparisons are
written into dephased qubits (seven private copies each) and the corrections are controlled by
them. This file builds the **same preparation from the locations of `HilbertMB.MemEC.QOp`** (the
preparation of `|0⟩`, the Hadamard, the `CNOT`, the `Z` measurement into the noiseless memory, a
Pauli chosen by an arbitrary function of the memory) and proves the same conclusion **under
block-local faults that may depend on the whole classical memory**.

## The gadget (`vOp`, `92` locations on the qubits `Fin 3 × Fin 7`)

* `0 … 56`: the Steane encoder `encOp` on the kept block `0` and on the copies `1`, `2`;
* `57 … 70`: the transversal `CNOT`s from the kept block to the two copies;
* `71 … 84`: the `Z` measurements of the copies, the outcome of the qubit `j` of the copy `κ + 1`
  written into the memory slot `(κ, j)` (`R1`, `vSlot`);
* `85 … 91`: the Pauli `X^{g_i}` on the kept qubit `i`, `g = gfun u v` read from the two records
  (`corrBit`): the Hamming-type decoding of a comparison, applied only when the two agree modulo
  the simplex code, a nonlinear function of the memory.

## Main results

* `cx1_eq_cxQ`, `lift0_xw_single`, `liftI_blkQ_ketBra`, `wz_apply`: the operators of the gadget of
  `HilbertSteaneVerifiedPrep` read between configurations of its records.
* `encGroup_key`, `tailKey`: every stretch of the memory gadget corresponding to one location of
  the channel gadget is, between the record configurations before and after it, the slice of an
  operator allowed at that location (ideal, or arbitrary on its qubits and record copies).
* `vKeys`, `vG_prod`: the lifts of all the stretches, and the product of the stretches.
* `vPath_mem`, `cmVer_memE`, `cmVer_mem` (**the verified preparation in the memory model, one
  fault**): for every realization (`MemEC.GadRealE`, any environment; `MemEC.GadReal`, an
  environment per qubit) with faults on at most one location, possibly depending on the whole
  classical memory, every Kraus operator, sliced between configurations of the copies and of the
  environment, is an operator on the kept block whose columns are single-qubit errors on `|0̄⟩`;
  without fault, multiples of `|0̄⟩`.
* `cmVer_mem_placed`: the same for the gadget placed on part of a larger register
  (`MemEC.PlacedReal`), the rest of the register in the environment.
* `cmVer_ideal`: non-vacuity (the fault-free realization, with any location in the fault path).

## Restrictions

* `t = 1`. The comparison records are read noiselessly; a faulty measurement may write any outcome
  (its records are then consistent, unlike the private copies of the channel gadget, a special
  case of it).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (item 5), Definitions 10.2, 10.3, Section 13.1 (verified
preparation of encoded ancillas, here without post-selection).
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemEC

open HilbertStrip SteaneCh BlockCode EnvSlice PauliFrame.ECCircuit PauliFrame.TInjection

/-! ### The gadget -/

/-- **The records of the verification in the memory**: `(κ, j)` is the outcome of the `Z`
measurement of the qubit `j` of the copy `κ + 1`. -/
abbrev R1 : Type := Fin 2 × Fin 7 → F2

/-- The records copied into the seven private copies of the channel gadget. -/
def enc1 (r : R1) : Rg := fun q => r (q.1, q.2.1)

/-- The memory slot of the measurement `t` of the copies. -/
def vSlot (t : ℕ) : Fin 2 × Fin 7 := (if t < 7 then 0 else 1, fin7 t)

/-- **The correction bit of the kept qubit `i`** from the two records (`gfun`). -/
def corrBit (i : Fin 7) (r : R1) : F2 := gfun (fun j => r (0, j)) (fun j => r (1, j)) i

theorem gbit_enc1 (r : R1) (i : Fin 7) : gbit (enc1 r) i = corrBit i r := rfl

/-- The qubits of the block `c`. -/
def blkQ (c : Fin 3) : Fin 7 → Fin 3 × Fin 7 := fun i => (c, i)

theorem blkQ_injective (c : Fin 3) : Function.Injective (blkQ c) := fun _ _ h =>
  (Prod.ext_iff.1 h).2

/-- The locations of the gadget after the encoders. -/
def vTail (t : ℕ) : QOp (Fin 3 × Fin 7) R1 :=
  if t < 7 then .cx (0, fin7 t) (1, fin7 t)
  else if t < 14 then .cx (0, fin7 (t - 7)) (2, fin7 (t - 7))
  else if t < 28 then .meas (sV (t - 14)) (fun r o => Function.update r (vSlot (t - 14)) o)
  else .pauli (0, fin7 (t - 28)) (fun r => (corrBit (fin7 (t - 28)) r, 0))

/-- **The `92` locations of the verified preparation in the memory model.** -/
def vOp (m : ℕ) : QOp (Fin 3 × Fin 7) R1 :=
  if m < 57 then (encOp (m % 19)).map (blkQ ⟨m / 19 % 3, Nat.mod_lt _ (by norm_num)⟩)
  else vTail (m - 57)

theorem vOp_enc {l i : ℕ} (hl : l < 3) (hi : i < 19) :
    vOp (19 * l + i) = (encOp i).map (blkQ ⟨l, hl⟩) := by
  rw [vOp, ite_eq_left (by omega)]
  have h1 : (19 * l + i) % 19 = i := by omega
  have h2 : (19 * l + i) / 19 % 3 = l := by omega
  simp only [h1, h2]

theorem vOp_tail (t : ℕ) : vOp (57 + t) = vTail t := by
  rw [vOp, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-! ### The operators of the channel gadget read between record configurations -/

theorem cx1_eq_cxQ (c g : Fin 3) (k : Fin 7) : cx1 c g k = cxQ (c, k) (g, k) := by
  unfold cx1 cxQ
  congr 1
  funext v q
  by_cases h : q = (g, k) <;> simp [cnot1Map, cxMap, h]

theorem lift0_xw_single (i : Fin 7) (b : F2) :
    lift0 (xw (Pi.single i b)) = place1 ((0 : Fin 3), i) (pauliM b 0) := by
  ext w v
  rw [CompiledEC.place1_apply]
  simp only [lift0, xw, DepthOne.permM_apply, Matrix.of_apply, pauliM, zero_mul, ZMod.val_zero,
    pow_zero]
  have key : ((b1 w = b1 v ∧ b2 w = b2 v) ∧ b0 w = b0 v + Pi.single i b) ↔
      ((∀ c, c ≠ ((0 : Fin 3), i) → w c = v c) ∧ w (0, i) = v (0, i) + b) := by
    constructor
    · rintro ⟨⟨h1, h2⟩, h0⟩
      refine ⟨fun c hc => ?_, by simpa [b0] using congrFun h0 i⟩
      obtain ⟨c1, c2⟩ := c
      fin_cases c1
      · have := congrFun h0 c2
        have hc2 : c2 ≠ i := fun h => hc (by rw [h]; rfl)
        simpa [b0, hc2] using this
      · exact congrFun h1 c2
      · exact congrFun h2 c2
    · rintro ⟨h, hi⟩
      refine ⟨⟨funext fun j => h _ (by simp), funext fun j => h _ (by simp)⟩, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simpa [b0] using hi
      · simpa [b0, hj] using h (0, j) (fun h' => hj (Prod.ext_iff.1 h').2)
  rw [← ite_and, ← ite_and]
  by_cases h : (b1 w = b1 v ∧ b2 w = b2 v) ∧ b0 w = b0 v + Pi.single i b
  · rw [ite_eq_left h, ite_eq_left (key.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (key.2 h')]

theorem liftI_blkQ_ketBra (c : Fin 3) (ζ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) :
    liftI (blkQ c) (ketBra ζ x) = resetV c ζ x := by
  ext w v
  have hoff : OffImg (blkQ c) w v ↔ ∀ q : Fin 3 × Fin 7, q.1 ≠ c → w q = v q := by
    constructor
    · intro h q hq
      exact h q fun i hi => hq (by rw [← hi]; rfl)
    · intro h q hq
      exact h q fun hc => hq q.2 (by rw [← hc]; rfl)
  simp only [liftI, ketBra, resetV, Matrix.of_apply]
  by_cases h1 : OffImg (blkQ c) w v
  · rw [ite_eq_left h1]
    by_cases h2 : v ∘ blkQ c = x
    · rw [ite_eq_left h2, ite_eq_left ⟨h2, hoff.1 h1⟩]
      rfl
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.1]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 (hoff.2 h.2)]

theorem idxR_eq_iff {t : ℕ} (ht : t < 14) (q : RIdx) : idxR q = t ↔ (q.1, q.2.1) = vSlot t := by
  obtain ⟨κ, j, i⟩ := q
  have hj := j.isLt
  simp only [idxR, vSlot, Prod.mk.injEq, Fin.ext_iff, fin7]
  fin_cases κ <;> split_ifs <;> simp <;> omega

/-- **The record part of a measurement of the channel gadget, read from consistent records.** -/
theorem wz_apply {t : ℕ} (ht : t < 14) (m : F2) (r : R1) (c : Rg) :
    (piKronecker fun q : RIdx => if idxR q = t then wrF m (r (vSlot t)) else 1) c (enc1 r) =
      if c = enc1 (Function.update r (vSlot t) m) then 1 else 0 := by
  rw [piKronecker_apply]
  have hf : ∀ q : RIdx, (if idxR q = t then wrF m (r (vSlot t)) else 1) (c q) (enc1 r q) =
      if c q = enc1 (Function.update r (vSlot t) m) q then 1 else 0 := by
    intro q
    by_cases hq : idxR q = t
    · have hs := (idxR_eq_iff ht q).1 hq
      rw [ite_eq_left hq]
      simp only [wrF, Matrix.of_apply, enc1, hs, Function.update_self, and_true]
    · have hs : (q.1, q.2.1) ≠ vSlot t := fun h => hq ((idxR_eq_iff ht q).2 h)
      rw [ite_eq_right hq, Matrix.one_apply]
      simp only [enc1, Function.update_of_ne hs]
      by_cases h : c q = r (q.1, q.2.1) <;> simp [h]
  rw [Finset.prod_congr rfl fun q _ => hf q, Finset.prod_ite_zero, Finset.prod_const_one]
  congr 1
  apply propext
  constructor
  · intro h
    exact funext fun q => h q (mem_univ q)
  · rintro rfl q _
    rfl

theorem isSupportedOn_wz (t : ℕ) (W : RIdx → Matrix F2 F2 ℂ) :
    ManyBody.IsSupportedOn (piKronecker fun q : RIdx => if idxR q = t then W q else 1)
      (univ.filter fun q : RIdx => idxR q = t) := by
  have h := (show ManyBody.IsSupportedOn (X := fun _ : RIdx => F2) (piKronecker fun i ↦ if i ∈
      (univ.filter fun q : RIdx => idxR q = t) then W i else 1) (univ.filter fun q : RIdx => idxR q
      = t) from
      ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
  convert h using 2
  funext q
  simp

theorem kr_add_left (A A' : Matrix V V ℂ) (B : Matrix Rg Rg ℂ) :
    kr (A + A') B = kr A B + kr A' B := by
  ext σ τ
  simp only [kr_apply, Matrix.add_apply, add_mul]

theorem kr_smul_left' (c : ℂ) (A : Matrix V V ℂ) (B : Matrix Rg Rg ℂ) :
    kr (c • A) B = c • kr A B := by
  ext σ τ
  simp only [kr_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem kr_add_right (A : Matrix V V ℂ) (B B' : Matrix Rg Rg ℂ) :
    kr A (B + B') = kr A B + kr A B' := by
  ext σ τ
  simp only [kr_apply, Matrix.add_apply, mul_add]

theorem kr_smul_right (c : ℂ) (A : Matrix V V ℂ) (B : Matrix Rg Rg ℂ) :
    kr A (c • B) = c • kr A B := by
  ext σ τ
  simp only [kr_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **An operator on some qubits times an operator on some records is a combination of product
operators on them.** -/
theorem kr_mem_span_faultSet {A : Matrix V V ℂ} {B : Matrix Rg Rg ℂ}
    {S : Finset (Fin 3 × Fin 7)} {T : Finset RIdx} {U : Finset ECQ}
    (hA : ManyBody.IsSupportedOn A S) (hB : ManyBody.IsSupportedOn B T) (hS : ∀ a ∈ S, Sum.inl a ∈
        U)
    (hT : ∀ b ∈ T, Sum.inr b ∈ U) : kr A B ∈ Submodule.span ℂ (faultSet U) := by
  refine mem_of_span_of_linear (fun A => kr A B) (fun A A' => kr_add_left A A' B)
    (fun c A => kr_smul_left' c A B) (mem_span_piKron_of_isSupportedOn hA) ?_
  rintro _ ⟨a, rfl⟩
  refine mem_of_span_of_linear (fun B => kr _ B) (fun B B' => kr_add_right _ B B')
    (fun c B => kr_smul_right c _ B) (mem_span_piKron_of_isSupportedOn hB) ?_
  rintro _ ⟨b, rfl⟩
  refine Submodule.subset_span ⟨Sum.elim (fun i => if i ∈ S then a i else 1)
    (fun j => if j ∈ T then b j else 1), ?_⟩
  dsimp only
  rw [piKron_ECQ]
  congr 2 <;> funext q
  · by_cases hq : q ∈ S
    · simp [hq, hS q hq]
    · by_cases hq' : Sum.inl q ∈ U <;> simp [hq, hq']
  · by_cases hq : q ∈ T
    · simp [hq, hT q hq]
    · by_cases hq' : Sum.inr q ∈ U <;> simp [hq, hq']

theorem rslR_kr_one (c ρ : Rg) (A : Matrix V V ℂ) :
    rslR c ρ (kr A 1) = if c = ρ then A else 0 := by
  rw [rslR_kr, Matrix.one_apply]
  split_ifs <;> simp

/-! ### The stretches of the gadget -/

theorem encOp_noMeas {R : Type} (i : ℕ) : (encOp i : QOp (Fin 7) R).NoMeas := by
  unfold encOp
  split <;> trivial

/-- A location of the encoder does not touch the memory. -/
theorem encOp_upd {R : Type} {Q' : Type} (j : Fin 7 → Q') (i : ℕ) (r : R)
    (o : ((encOp i : QOp (Fin 7) R).map j).O) : ((encOp i).map j).upd r o = r :=
  QOp.upd_of_noMeas _ (QOp.noMeas_map j _ (encOp_noMeas i)) r o

theorem encOp_supp_sub (c : Fin 3) (i : ℕ) :
    ((encOp i : QOp (Fin 7) R1).map (blkQ c)).supp ⊆ blkSet c := by
  rw [QOp.map_supp (blkQ_injective c)]
  intro q hq
  obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hq
  simp [blkSet, blkQ]

theorem isSupportedOn_prodUpTo_of {X : Type} [Fintype X] [DecidableEq X] {S : Finset X}
    (Y : ℕ → Matrix (X → F2) (X → F2) ℂ) :
    ∀ n, (∀ i < n, ManyBody.IsSupportedOn (Y i) S) → ManyBody.IsSupportedOn (prodUpTo Y n) S
  | 0, _ => ManyBody.isSupportedOn_one S
  | n + 1, h => (h n (by omega)).mul (isSupportedOn_prodUpTo_of Y n fun i hi => h i (by omega))

/-- **An encoder stretch of the memory gadget**: the records do not change, and the product of its
`19` locations is the slice of an operator allowed at the preparation location of the channel
gadget. -/
theorem encGroup_key {F F' : Finset ℕ} (l : ℕ) (hl : l < 3)
    (hFF : ∀ i < 19, 19 * l + i ∈ F → l ∈ F') (rs : ℕ → R1) (Y : ℕ → Matrix V V ℂ)
    (hY : ∀ i < 19, Y (19 * l + i) ∈ mLocSet vOp F (19 * l + i) (rs (19 * l + i))
      (rs (19 * l + i + 1))) :
    rs (19 * l + 19) = rs (19 * l) ∧ ∃ Z, Z ∈ Submodule.span ℂ (vLocSet F' l) ∧
      ∀ c, rslR c (enc1 (rs (19 * l))) Z =
        if c = enc1 (rs (19 * l)) then prodUpTo (fun i => Y (19 * l + i)) 19 else 0 := by
  set c0 : Fin 3 := ⟨l, hl⟩ with hc0
  have hop : ∀ i < 19, vOp (19 * l + i) = (encOp i).map (blkQ c0) := fun i hi => vOp_enc hl hi
  have hrs : ∀ i ≤ 19, rs (19 * l + i) = rs (19 * l) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨o, ho⟩ := mLocSet_upd (hY i (by omega))
      rw [← ih (by omega), ← Nat.add_assoc, ho]
      revert o
      rw [hop i (by omega)]
      intro o _
      exact encOp_upd _ i _ o
  refine ⟨hrs 19 le_rfl, ?_⟩
  have hsupp : ∀ i < 19, ManyBody.IsSupportedOn (Y (19 * l + i)) (blkSet c0) := fun i hi => by
    have h := mLocSet_supp (hY i hi)
    rw [hop i hi] at h
    exact h.mono (encOp_supp_sub c0 i)
  by_cases hlF : l ∈ F'
  · refine ⟨kr (prodUpTo (fun i => Y (19 * l + i)) 19) 1, ?_, fun c => rslR_kr_one _ _ _⟩
    rw [vLocSet, ite_eq_left hlF, show l = c0.val from rfl, vSupp_prep c0]
    exact kr_mem_span_faultSet (isSupportedOn_prodUpTo_of _ 19 hsupp)
      (ManyBody.isSupportedOn_one (∅ : Finset RIdx)) (fun a ha => by simpa using ha)
      (fun b hb => absurd hb (Finset.notMem_empty b))
  · have hgood : ∀ i < 19, ∃ W, Y (19 * l + i) = liftI (blkQ c0) W ∧
        ∃ o, W = (encOp i : QOp (Fin 7) R1).gate (rs (19 * l + i)) o := by
      intro i hi
      obtain ⟨o, -, ho⟩ := mLocSet_good (hY i hi) fun h => hlF (hFF i hi h)
      revert o
      rw [hop i hi]
      intro o ho
      obtain ⟨o', ho'⟩ := QOp.exists_liftI_gate (blkQ_injective c0) (encOp i) _ o
      exact ⟨_, ho.trans ho', o', rfl⟩
    choose! W hW1 hW2 using hgood
    obtain ⟨x, hx⟩ := encGad_eq (fun i => rs (19 * l + i)) W hW2
    have hprod : prodUpTo (fun i => Y (19 * l + i)) 19 = encK • resetV c0 sxInd x := by
      rw [prodUpTo_congr fun i hi => hW1 i hi, prodUpTo_liftI' (blkQ_injective c0), hx,
        liftI_smul, liftI_blkQ_ketBra]
    obtain ⟨κ, hκ, hz⟩ := zeta0_eq
    refine ⟨(encK * κ⁻¹) • prepOp c0 zeta0 x, ?_, fun c => ?_⟩
    · rw [vLocSet, ite_eq_right hlF, show l = c0.val from rfl, vGate_prep c0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    · rw [rslR_smul, prepOp, rslR_kr_one, hprod, hz, resetV_smul]
      split_ifs
      · rw [smul_smul, mul_assoc, inv_mul_cancel₀ hκ, mul_one]
      · rw [smul_zero]

/-- **A location of the memory gadget after the encoders** is, between the record configurations
before and after it, the slice of an operator allowed at the corresponding location of the channel
gadget. -/
theorem tailKey {F F' : Finset ℕ} (t : ℕ) (ht : t < 35) (hFF : 57 + t ∈ F → 3 + t ∈ F')
    (r r' : R1) (Y' : Matrix V V ℂ) (hY : Y' ∈ mLocSet vOp F (57 + t) r r') :
    ∃ Z, Z ∈ Submodule.span ℂ (vLocSet F' (3 + t)) ∧
      ∀ c, rslR c (enc1 r) Z = if c = enc1 r' then Y' else 0 := by
  have hF' : 3 + t ∉ F' → 57 + t ∉ F := fun h h' => h (hFF h')
  by_cases h1 : t < 7
  · -- the `CNOT`s to the first copy
    have hop : vOp (57 + t) = .cx (0, fin7 t) (1, fin7 t) := by
      rw [vOp_tail, vTail, ite_eq_left h1]
    rw [mLocSet_eq' hop] at hY
    by_cases hl : 3 + t ∈ F'
    · refine ⟨kr Y' 1, ?_, fun c => ?_⟩
      · rw [vLocSet, ite_eq_left hl, vSupp_cxB h1]
        have hs : ManyBody.IsSupportedOn Y' {(0, fin7 t), (1, fin7 t)} := by
          split_ifs at hY with hm
          · exact hY.1
          · obtain ⟨o, -, rfl⟩ := hY
            exact isSupportedOn_cxQ _ _
        exact kr_mem_span_faultSet hs (ManyBody.isSupportedOn_one (∅ : Finset RIdx))
          (fun a ha => by simpa using ha) (fun b hb => absurd hb (Finset.notMem_empty b))
      · have hr : r' = r := by
          split_ifs at hY with hm
          · exact hY.2.choose_spec
          · exact hY.choose_spec.1
        rw [rslR_kr_one, hr]
    · rw [ite_eq_right (hF' hl)] at hY
      obtain ⟨o, hr, rfl⟩ := hY
      refine ⟨cxOp 0 1 (fin7 t), ?_, fun c => ?_⟩
      · rw [vLocSet, ite_eq_right hl, vGate_cxB h1]
        exact Submodule.subset_span ⟨(), rfl⟩
      · rw [cxOp, rslR_kr_one, cx1_eq_cxQ, hr]
        rfl
  by_cases h2 : t < 14
  · -- the `CNOT`s to the second copy
    obtain ⟨t', rfl⟩ : ∃ t', t = 7 + t' := ⟨t - 7, by omega⟩
    have ht' : t' < 7 := by omega
    have hop : vOp (57 + (7 + t')) = .cx (0, fin7 t') (2, fin7 t') := by
      rw [vOp_tail, vTail, ite_eq_right h1, ite_eq_left h2, Nat.add_sub_cancel_left]
    have hidx : 3 + (7 + t') = 10 + t' := by omega
    rw [mLocSet_eq' hop] at hY
    rw [hidx] at hF' ⊢
    by_cases hl : 10 + t' ∈ F'
    · refine ⟨kr Y' 1, ?_, fun c => ?_⟩
      · rw [vLocSet, ite_eq_left hl, vSupp_cxC ht']
        have hs : ManyBody.IsSupportedOn Y' {(0, fin7 t'), (2, fin7 t')} := by
          split_ifs at hY with hm
          · exact hY.1
          · obtain ⟨o, -, rfl⟩ := hY
            exact isSupportedOn_cxQ _ _
        exact kr_mem_span_faultSet hs (ManyBody.isSupportedOn_one (∅ : Finset RIdx))
          (fun a ha => by simpa using ha) (fun b hb => absurd hb (Finset.notMem_empty b))
      · have hr : r' = r := by
          split_ifs at hY with hm
          · exact hY.2.choose_spec
          · exact hY.choose_spec.1
        rw [rslR_kr_one, hr]
    · rw [ite_eq_right (hF' hl)] at hY
      obtain ⟨o, hr, rfl⟩ := hY
      refine ⟨cxOp 0 2 (fin7 t'), ?_, fun c => ?_⟩
      · rw [vLocSet, ite_eq_right hl, vGate_cxC ht']
        exact Submodule.subset_span ⟨(), rfl⟩
      · rw [cxOp, rslR_kr_one, cx1_eq_cxQ, hr]
        rfl
  by_cases h3 : t < 28
  · -- the measurements of the copies
    obtain ⟨t', rfl⟩ : ∃ t', t = 14 + t' := ⟨t - 14, by omega⟩
    have ht' : t' < 14 := by omega
    have hop : vOp (57 + (14 + t')) =
        .meas (sV t') (fun r o => Function.update r (vSlot t') o) := by
      rw [vOp_tail, vTail, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
        Nat.add_sub_cancel_left]
    have hidx : 3 + (14 + t') = 17 + t' := by omega
    rw [mLocSet_eq' hop] at hY
    rw [hidx] at hF' ⊢
    by_cases hl : 17 + t' ∈ F'
    · have hs : ManyBody.IsSupportedOn Y' {sV t'} ∧ ∃ o : F2, r' = Function.update r (vSlot t') o :=
        by
        split_ifs at hY with hm
        · exact hY
        · obtain ⟨o, hr, rfl⟩ := hY
          exact ⟨isSupportedOn_place1 _ _, o, hr⟩
      obtain ⟨hs, o, hr⟩ := hs
      refine ⟨kr Y' (piKronecker fun q : RIdx => if idxR q = t' then wrF o (r (vSlot t')) else 1),
        ?_, fun c => ?_⟩
      · rw [vLocSet, ite_eq_left hl, vSupp_meas ht']
        exact kr_mem_span_faultSet hs (isSupportedOn_wz t' _)
          (fun a ha => by simpa using ha) (fun b hb => by simpa using hb)
      · rw [rslR_kr, wz_apply ht', hr]
        split_ifs <;> simp
    · rw [ite_eq_right (hF' hl)] at hY
      obtain ⟨o, hr, rfl⟩ := hY
      refine ⟨zmeasOp t' o (fun _ => r (vSlot t')), ?_, fun c => ?_⟩
      · rw [vLocSet, ite_eq_right hl, vGate_meas ht']
        exact Submodule.subset_span ⟨(o, fun _ => r (vSlot t')), rfl⟩
      · unfold zmeasOp
        rw [rslR_kr]
        beta_reduce
        rw [wz_apply ht' o r c, hr]
        change _ = if c = enc1 (Function.update r (vSlot t') o) then
          place1 (sV t') (hZ o) else 0
        split_ifs <;> simp [place1]
  · -- the corrections of the kept block
    obtain ⟨t', rfl⟩ : ∃ t', t = 28 + t' := ⟨t - 28, by omega⟩
    have ht' : t' < 7 := by omega
    have hop : vOp (57 + (28 + t')) =
        .pauli (0, fin7 t') (fun r => (corrBit (fin7 t') r, 0)) := by
      rw [vOp_tail, vTail, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
        Nat.add_sub_cancel_left]
    have hidx : 3 + (28 + t') = 31 + t' := by omega
    rw [mLocSet_eq' hop] at hY
    rw [hidx] at hF' ⊢
    by_cases hl : 31 + t' ∈ F'
    · have hs : ManyBody.IsSupportedOn Y' {((0 : Fin 3), fin7 t')} ∧ r' = r := by
        split_ifs at hY with hm
        · exact ⟨hY.1, hY.2.choose_spec⟩
        · obtain ⟨o, hr, rfl⟩ := hY
          exact ⟨isSupportedOn_place1 _ _, hr⟩
      obtain ⟨hs, hr⟩ := hs
      refine ⟨kr Y' 1, ?_, fun c => by rw [rslR_kr_one, hr]⟩
      rw [vLocSet, ite_eq_left hl, vSupp_corr ht']
      exact kr_mem_span_faultSet hs (ManyBody.isSupportedOn_one (∅ : Finset RIdx))
        (fun a ha => by simpa using ha) (fun b hb => absurd hb (Finset.notMem_empty b))
    · rw [ite_eq_right (hF' hl)] at hY
      obtain ⟨o, hr, rfl⟩ := hY
      refine ⟨vcorrOp (fin7 t'), ?_, fun c => ?_⟩
      · rw [vLocSet, ite_eq_right hl, vGate_corr ht']
        exact Submodule.subset_span ⟨(), rfl⟩
      · rw [vcorrOp, rslR_ctrl, hr]
        change _ = if c = enc1 r then place1 ((0 : Fin 3), fin7 t')
          (pauliM (corrBit (fin7 t') r) 0) else 0
        split_ifs with hc
        · rw [hc, gbit_enc1, lift0_xw_single]
        · rfl

/-! ### The verified preparation in the memory model -/

theorem rslR_eq_csl (r r' : Rg) (M : Matrix Reg Reg ℂ) :
    rslR r r' M = csl (Equiv.refl ECQ) r r' M :=
  rfl

/-- The first memory location of the stretch of the channel location `l`. -/
def vSt (l : ℕ) : ℕ := if l ≤ 3 then 19 * l else l + 54

/-- The product of the memory locations of the stretch of the channel location `l`. -/
noncomputable def vG (Y : ℕ → Matrix V V ℂ) (l : ℕ) : Matrix V V ℂ :=
  if l < 3 then prodUpTo (fun i => Y (19 * l + i)) 19 else Y (l + 54)

/-- **The stretches of the memory gadget, one per location of the channel gadget.** -/
theorem vG_prod (Y : ℕ → Matrix V V ℂ) : prodUpTo (vG Y) 38 = prodUpTo Y 92 := by
  rw [show (38 : ℕ) = 3 + 35 from rfl, prodUpTo_add, show (92 : ℕ) = 57 + 35 from rfl,
    prodUpTo_add]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prodUpTo_congr fun t ht => ?_
    simp only [vG, ite_eq_right (show ¬(3 + t < 3) by omega)]
    congr 1
    omega
  · have g0 : vG Y 0 = prodUpTo Y 19 := by
      simp only [vG, ite_eq_left (show (0 : ℕ) < 3 by norm_num)]
      exact prodUpTo_congr fun i _ => by simp
    have g1 : vG Y 1 = prodUpTo (fun i => Y (19 + i)) 19 := by
      simp only [vG, ite_eq_left (show (1 : ℕ) < 3 by norm_num)]
    have g2 : vG Y 2 = prodUpTo (fun i => Y (19 + 19 + i)) 19 := by
      simp only [vG, ite_eq_left (show (2 : ℕ) < 3 by norm_num)]
    rw [show prodUpTo (vG Y) 3 = vG Y 2 * (vG Y 1 * (vG Y 0 * 1)) from rfl, g0, g1, g2,
      Matrix.mul_one, show (57 : ℕ) = 19 + 19 + 19 from rfl, prodUpTo_add, prodUpTo_add]

/-- **The lift of every stretch of the memory gadget to an allowed operator of the channel
gadget**, moving the records along their trajectory. -/
theorem vKeys {F F' : Finset ℕ} (hFF1 : ∀ l < 3, ∀ i < 19, 19 * l + i ∈ F → l ∈ F')
    (hFF2 : ∀ t < 35, 57 + t ∈ F → 3 + t ∈ F') (rs : ℕ → R1) (Y : ℕ → Matrix V V ℂ)
    (hY : ∀ m < 92, Y m ∈ mLocSet vOp F m (rs m) (rs (m + 1))) :
    ∀ l < 38, ∃ Z, Z ∈ Submodule.span ℂ (vLocSet F' l) ∧
      ∀ c, rslR c (enc1 (rs (vSt l))) Z = if c = enc1 (rs (vSt (l + 1))) then vG Y l else 0 := by
  intro l hl
  by_cases hl3 : l < 3
  · obtain ⟨hr, Z, hZ, hZc⟩ := encGroup_key l hl3 (hFF1 l hl3) rs Y
      (fun i hi => hY _ (by omega))
    refine ⟨Z, hZ, fun c => ?_⟩
    have e1 : vSt l = 19 * l := by rw [vSt, ite_eq_left (by omega)]
    have e2 : vSt (l + 1) = 19 * l + 19 := by rw [vSt, ite_eq_left (by omega)]; ring
    simp only [vG, e1, e2, hr, ite_eq_left hl3]
    exact hZc c
  · obtain ⟨t, rfl⟩ : ∃ t, l = 3 + t := ⟨l - 3, by omega⟩
    obtain ⟨Z, hZ, hZc⟩ := tailKey t (by omega) (hFF2 t (by omega)) (rs (57 + t))
      (rs (57 + t + 1)) (Y (57 + t)) (hY _ (by omega))
    refine ⟨Z, hZ, fun c => ?_⟩
    have e1 : vSt (3 + t) = 57 + t := by
      unfold vSt
      split_ifs <;> omega
    have e2 : vSt (3 + t + 1) = 57 + t + 1 := by
      unfold vSt
      split_ifs <;> omega
    have e3 : 3 + t + 54 = 57 + t := by omega
    simp only [vG, e1, e2, ite_eq_right hl3, e3]
    exact hZc c

/-- **The verified preparation of `|0̄⟩` in the memory model, along one path of the memory**: for
every product of one operator per location (ideal for the memory read outside `F`, arbitrary on
the qubits of the location on `F`, the memory updated noiselessly from the reported outcomes) with
at most one faulty location, the slices between configurations of the copies are operators on the
kept block whose columns are single-qubit errors on `|0̄⟩`; without fault, multiples of `|0̄⟩`. -/
theorem vPath_mem {F : Finset ℕ} (hF : F.card ≤ 1) (rs : ℕ → R1) (Y : ℕ → Matrix V V ℂ)
    (hY : ∀ m < 92, Y m ∈ mLocSet vOp F m (rs m) (rs (m + 1))) (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (prodUpTo Y 92) ∈ colSub sxV1 ∧
      ((∀ m < 92, m ∉ F) → vsl b c b' c' (prodUpTo Y 92) ∈
        colSub (Submodule.span ℂ {sxInd})) := by
  classical
  set F' : Finset ℕ := (F.filter (· < 57)).image (· / 19) ∪
    (F.filter fun m => ¬m < 57).image (· - 54) with hF'def
  have hFF1 : ∀ l < 3, ∀ i < 19, 19 * l + i ∈ F → l ∈ F' := fun l hl i hi h =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨h, by omega⟩,
      by omega⟩)
  have hFF2 : ∀ t, 57 + t ∈ F → 3 + t ∈ F' := fun t h =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨h, by omega⟩,
      by omega⟩)
  have hcard : F'.card ≤ 1 := by
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans ?_)
    rw [Finset.card_filter_add_card_filter_not]
    exact hF
  have hgood : (∀ m < 92, m ∉ F) → ∀ l < 38, l ∉ F' := by
    intro h l hl hlF
    rcases Finset.mem_union.1 hlF with h' | h'
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h'
      exact h m (by have := (Finset.mem_filter.1 hm).2; omega) (Finset.mem_filter.1 hm).1
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h'
      exact h m (by have := (Finset.mem_filter.1 hm).2; omega) (Finset.mem_filter.1 hm).1
  set cs : ℕ → Rg := fun l => enc1 (rs (vSt l)) with hcs
  choose! Z hZspan hZc using vKeys hFF1 (fun t _ => hFF2 t) rs Y hY
  have htraj := csl_prodUpTo (Equiv.refl ECQ) Z (vG Y) cs 38 (fun l hl c => hZc l hl c) (cs 38)
  rw [ite_eq_left rfl] at htraj
  have hrepr : vsl b c b' c' (prodUpTo Y 92) =
      vsl b c b' c' (rslR (cs 38) (cs 0) (prodUpTo Z 38)) := by
    rw [rslR_eq_csl, htraj, vG_prod]
  have hspan := prodUpTo_mem_span (vLocSet F') 38 Z fun l hl => hZspan l hl
  have hlin : ∀ (P : Submodule ℂ (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)),
      (∀ M ∈ prodSet (vLocSet F') 38, vsl b c b' c' (rslR (cs 38) (cs 0) M) ∈ P) →
      vsl b c b' c' (prodUpTo Y 92) ∈ P := by
    intro P hP
    rw [hrepr]
    exact mem_of_span_of_linear (fun M => vsl b c b' c' (rslR (cs 38) (cs 0) M))
      (fun M N => by rw [rslR_add, vsl_add]) (fun k M => by rw [rslR_smul, vsl_smul]) hspan hP
  refine ⟨hlin _ fun M ⟨Y', hY', hM⟩ => ?_, fun h => hlin _ fun M ⟨Y', hY', hM⟩ => ?_⟩
  · rw [hM]
    exact (ver_mem hcard hY' b c b' c' (cs 38) (cs 0)).1
  · rw [hM]
    exact (ver_mem hcard hY' b c b' c' (cs 38) (cs 0)).2 (hgood h)

/-- **The verified preparation of `|0̄⟩` from one- and two-qubit locations, with its records in a
noiseless classical memory, under block-local faults depending on the memory** (Gottesman,
Section 13.1 without post-selection, Definitions 10.1 item 5, 10.2, 10.3, `t = 1`): for every
realization with at most one faulty location, any environment `E`, every Kraus operator of the
gadget, sliced between configurations of the environment and of the two copies, is an operator on
the kept block whose columns are single-qubit errors on `|0̄⟩`; without fault, multiples of
`|0̄⟩`. -/
theorem cmVer_memE {Mr E : Type} [Fintype E] [DecidableEq E] {F : Finset ℕ}
    (G : GadRealE vOp 92 Mr E F) (hF : F.card ≤ 1) (mr : Mr) (p : (G.gad.fam mr).idx)
    (e e' : E) (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (esl e e' ((G.gad.fam mr).op p)) ∈ colSub sxV1 ∧
      ((∀ m < 92, m ∉ F) → vsl b c b' c' (esl e e' ((G.gad.fam mr).op p)) ∈
        colSub (Submodule.span ℂ {sxInd})) := by
  have h := G.esl_mem mr p e e'
  have hlin : ∀ (P : Submodule ℂ (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)),
      (∀ M ∈ pathSet (mLocSet vOp F) 92 (G.rd mr) (G.rd (G.gad.nxt mr p)),
        vsl b c b' c' M ∈ P) → vsl b c b' c' (esl e e' ((G.gad.fam mr).op p)) ∈ P :=
    fun P hP => mem_of_span_of_linear (vsl b c b' c') (vsl_add b c b' c') (vsl_smul b c b' c') h hP
  constructor
  · refine hlin _ fun M hM => ?_
    obtain ⟨rs, Y, -, -, hY, rfl⟩ := hM
    exact (vPath_mem hF rs Y hY b c b' c').1
  · intro hF0
    refine hlin _ fun M hM => ?_
    obtain ⟨rs, Y, -, -, hY, rfl⟩ := hM
    exact (vPath_mem hF rs Y hY b c b' c').2 hF0

/-- **The verified preparation of `|0̄⟩` from one- and two-qubit locations, with its records in a
noiseless classical memory, under block-local faults depending on the memory**, with an
environment per qubit. -/
theorem cmVer_mem {Mr Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ}
    (G : GadReal vOp 92 Mr Eb F) (hF : F.card ≤ 1) (mr : Mr) (p : (G.gad.fam mr).idx)
    (e e' : Fin 3 × Fin 7 → Eb) (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (esl e e' ((G.gad.fam mr).op p)) ∈ colSub sxV1 ∧
      ((∀ m < 92, m ∉ F) → vsl b c b' c' (esl e e' ((G.gad.fam mr).op p)) ∈
        colSub (Submodule.span ℂ {sxInd})) :=
  cmVer_memE G.toE hF mr p e e' b c b' c'

/-- **The verified preparation placed on part of a larger register** (for instance a block of a
compiled circuit and its workspace), the rest of the register in the environment: the conclusion
of `cmVer_mem` for every Kraus operator of the stretch of the larger circuit. -/
theorem cmVer_mem_placed {Q' : Type} [Fintype Q'] [DecidableEq Q'] {ι : Fin 3 × Fin 7 → Q'}
    {hι : Function.Injective ι} {Mr Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ}
    (P : PlacedReal vOp 92 hι Mr Eb F) (hF : F.card ≤ 1) (mr : Mr) (p : (P.gad.fam mr).idx)
    (u u' : (Compl ι → F2) × (Q' → Eb)) (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (esl u u' ((((P.gad.fam mr).op p)).submatrix (regE hι Eb) (regE hι Eb))) ∈
        colSub sxV1 ∧
      ((∀ m < 92, m ∉ F) → vsl b c b' c' (esl u u' ((((P.gad.fam mr).op p)).submatrix
        (regE hι Eb) (regE hι Eb))) ∈ colSub (Submodule.span ℂ {sxInd})) := by
  have h := fun mr => cmVer_memE P.toE hF mr
  rw [P.toE_gad] at h
  exact h mr p u u' b c b' c'

/-- **Non-vacuity**: the fault-free realization, also as a realization with the fault path `{l}`
for any location `l`, satisfies the conclusion of `cmVer_mem`. -/
theorem cmVer_ideal (Eb : Type) [Fintype Eb] [DecidableEq Eb] (l : ℕ) (r : R1)
    (p : ((GadReal.ideal vOp 92 Eb {l}).gad.fam r).idx) (e e' : Fin 3 × Fin 7 → Eb)
    (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (esl e e' (((GadReal.ideal vOp 92 Eb {l}).gad.fam r).op p)) ∈ colSub sxV1 :=
  (cmVer_mem _ (by simp) r p e e' b c b' c').1

end MemEC

end HilbertMB
