/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificates.Reflect.Tableau
import FTQCLean.FT.Tower.Certificates.Tableau.Target

/-!
# Certificates of factorization checked on bit masks

This file turns the hypotheses of `Tableau.factorCert_of_target` and of
`Tableau.sgnBit_eq_zero_of_mem_detRecords` into Boolean checks on the mirrored tableau run
(`Reflect.runM`), for every fragment written as an instruction list and every numbering of its
qubits and of the reference qubits.

* **Products.** A product of masked operators (`Reflect.prodM`) decodes to the product of the
  decoded operators (`Reflect.decP_prodM`). Operators are selected from a list by index lists
  (`Reflect.prodIdx`).
* **Factorization** (`Reflect.factorCert_of_checkCert`). A description of the output of a
  fragment is a list `Tm` of masked operators fixing it. The generators of the certificate are
  products of elements of `Tm`, so they fix the output; each one is usable for slices along the
  ancillas, either as a diagonal operator supported on the ancillas, or as an operator acting
  trivially on the ancillas with the Pauli part and the sign bits of a product of elements of the
  run. The Boolean check `Reflect.checkCert` verifies this, the echelon form and the spanning
  condition, for data `Reflect.CertData` of index lists, readers and coefficients.
* **Detectors** (`Reflect.sgnBit_eq_zero_of_detCheck`). A parity of outcomes that is the sign bit
  of a product of elements of the run with Pauli part `1` vanishes on the detector-consistent
  records.
* **Fixing an indicator** (`Reflect.fixes_of_indCheck`). An operator `i^k X^x Z^z` fixes the
  indicator of the common kernel of checks `H` when `x` is in the kernel, `z` is a sum of checks
  and the phase of the operator on the kernel is `1`.

The data of the checks (index lists, readers, coefficients) are computed by an elimination over
`F₂` (`Reflect.search`, `Reflect.detSearch`, `Reflect.solve`), which is not verified: only its
output is checked, by the kernel.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 3.2
(stabilizers and the states they fix), Section 6.4 (the Gottesman–Knill simulation, detectors).

## Main definitions

* `FTQCLean.Tower.Reflect.prodM`, `FTQCLean.Tower.Reflect.prodIdx`: products of masked operators.
* `FTQCLean.Tower.Reflect.CertData`, `FTQCLean.Tower.Reflect.checkCert`,
  `FTQCLean.Tower.Reflect.search`: certificates of factorization on masks.
* `FTQCLean.Tower.Reflect.detCheck`, `FTQCLean.Tower.Reflect.detSearch`: detectors on masks.
* `FTQCLean.Tower.Reflect.indCheck`: operators fixing an indicator.

## Main statements

* `FTQCLean.Tower.Reflect.factorCert_of_checkCert`.
* `FTQCLean.Tower.Reflect.sgnBit_eq_zero_of_detCheck`.
* `FTQCLean.Tower.Reflect.fixes_of_indCheck`.
* `FTQCLean.Tower.Reflect.decP_stepM_emb`: one mirrored step of an instruction placed along an
  embedding.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower.Reflect

open Noiseless _root_.FTQCLean.Tower.Tableau

/-! ### Products of masked operators -/

/-- The masked operator `1`. -/
def oneM : MP := ⟨0, 0, 0, []⟩

/-- The product of a list of masked operators, the first factor leftmost. -/
def prodM (pos : List ℕ) : List MP → MP
  | [] => oneM
  | m :: ms => mulM pos m (prodM pos ms)

/-- The element of a list at an index, `1` past the end. -/
def getM (L : List MP) (i : ℕ) : MP := L.getD i oneM

/-- The product of the elements of `L` at the indices `idx`. -/
def prodIdx (pos : List ℕ) (L : List MP) (idx : List ℕ) : MP := prodM pos (idx.map (getM L))

/-- The vector of a mask: `x ⬝ u` as a function of the qubit `q`. -/
def decV {Q' : Type} (N : Num Q') (m : ℕ) : Q' → F2 := fun q => F2.ofBool (m.testBit (N.ι q))

/-- Whether every element of a list occurs an even number of times. -/
def evenR (l : List ℕ) : Bool := l.all fun n => l.count n % 2 == 0

/-- The exclusive or of the elements of `L` selected by the bits of `sel`. -/
def xorSel : ℕ → List ℕ → ℕ
  | _, [] => 0
  | sel, m :: L => (if sel % 2 = 1 then m else 0) ^^^ xorSel (sel / 2) L

variable {Q' : Type} [Fintype Q'] [DecidableEq Q'] (N : Num Q')

omit [Fintype Q'] [DecidableEq Q'] in
theorem decP_oneM : decP N oneM = SPauli.one := by
  simp only [decP, oneM, SPauli.one, SPauli.mk.injEq, and_true]
  ext q <;> simp

omit [DecidableEq Q'] in
theorem decP_prodM {pos : List ℕ} (hpos : Enum N pos) (ms : List MP) :
    decP N (prodM pos ms) = SPauli.prod (ms.map (decP N)) := by
  classical
  induction ms with
  | nil => exact decP_oneM N
  | cons m ms ih => rw [prodM, decP_mulM N hpos, ih]; rfl

theorem getM_mem {L : List MP} {i : ℕ} (hi : i < L.length) : getM L i ∈ L := by
  rw [getM, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem b2f_testBit_xor (a b k : ℕ) :
    F2.ofBool ((a ^^^ b).testBit k) = F2.ofBool (a.testBit k) + F2.ofBool (b.testBit k) := by
  rw [Nat.testBit_xor, F2.ofBool_xor]

theorem b2f_testBit_xorSel (sel : ℕ) (L : List ℕ) (k : ℕ) :
    F2.ofBool ((xorSel sel L).testBit k) =
      ∑ i ∈ range L.length, F2.ofBool (sel.testBit i) * F2.ofBool ((L.getD i 0).testBit k) := by
  induction L generalizing sel with
  | nil => simp [xorSel]
  | cons m L ih =>
    rw [xorSel, b2f_testBit_xor, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.testBit_div_two, Nat.testBit_zero]
    rw [add_comm]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one sel with h | h
    · simp [h]
    · simp [h]

theorem getD_of_le {α : Type} (l : List α) (n : ℕ) (d : α) (h : l.length ≤ n) :
    l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

/-- A natural number cast to `ZMod 4` is determined by its residue modulo `4`. -/
theorem natCast_zmod4_eq_of_mod {a b : ℕ} (h : a % 4 = b % 4) : (a : ZMod 4) = (b : ZMod 4) := by
  rw [← ZMod.natCast_mod a, ← ZMod.natCast_mod b, h]

/-! ### Sign bits -/

theorem evenR_spec {l : List ℕ} (h : evenR l = true) : ∀ n ∈ l, l.count n % 2 = 0 := by
  intro n hn
  have := List.all_eq_true.1 h n hn
  simpa using this

omit [Fintype Q'] [DecidableEq Q'] in
theorem decV_xorSel (sel : ℕ) (H : List ℕ) :
    decV N (xorSel sel H) = ∑ i ∈ range H.length, F2.ofBool (sel.testBit i) • decV N (H.getD i 0) :=
      by
  funext q
  rw [decV, b2f_testBit_xorSel, Finset.sum_apply]
  rfl

omit [DecidableEq Q'] in
theorem dotProduct_decV_xorSel (sel : ℕ) (H : List ℕ) (u : Q' → F2)
    (hu : ∀ h ∈ H, decV N h ⬝ᵥ u = 0) : decV N (xorSel sel H) ⬝ᵥ u = 0 := by
  rw [decV_xorSel, sum_dotProduct]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [smul_dotProduct, hu _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Finset.mem_range.1 hi),
      Option.getD_some]
    exact List.getElem_mem _), smul_zero]

/-! ### Operators fixing an indicator -/

/-- The check that the decoded operator of `m` fixes the indicator of the common kernel of the
decoded checks `H`: no sign positions, `x` in the kernel, `z` the sum of the checks selected by
`sel`, and phase `1` on the kernel. -/
def indCheck (pos : List ℕ) (H : List ℕ) (m : MP) (sel : ℕ) : Bool :=
  m.r.isEmpty && H.all (fun h => !dotM pos h m.x) && m.z == xorSel sel H &&
    (m.ph + (if dotM pos m.z m.x then 2 else 0)) % 4 == 0

/-- The indicator of the common kernel of the decoded checks `H`, scaled by `c`. -/
noncomputable def kerInd (H : List ℕ) (c : ℂ) : (Q' → F2) → ℂ :=
  fun u => if ∀ h ∈ H, decV N h ⬝ᵥ u = 0 then c else 0

omit [DecidableEq Q'] in
/-- **Dot products with a decoded mask**, as the sum over the numbers of the bits of the mask. -/
theorem dotProduct_decV_eq {pos : List ℕ} (hpos : Enum N pos) (m : ℕ) (u : Q' → F2) :
    decV N m ⬝ᵥ u = ((pos.filter m.testBit).map fun i => u (N.dq i)).sum := by
  have h1 : ∀ l : List ℕ, ((l.filter m.testBit).map fun i => u (N.dq i)).sum =
      (l.map fun i => F2.ofBool (m.testBit i) * u (N.dq i)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases hi : m.testBit i <;> simp [hi, ih]
  rw [h1, ← List.sum_toFinset _ hpos.nodup, dotProduct]
  have himg : pos.toFinset = Finset.univ.image N.ι := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨N.dq i, hpos.cover i h⟩, fun ⟨q, hq⟩ => hq ▸ hpos.mem q⟩
  rw [himg, Finset.sum_image fun x _ y _ h => N.ι_injective h]
  simp [decV, N.dq_ι]

theorem I_pow_mul_sgnC_eq_one (n : ℕ) (d : Bool) (h : (n + (if d then 2 else 0)) % 4 = 0) :
    Complex.I ^ ((n : ZMod 4).val) * F2.sign ℂ (F2.ofBool d) = 1 := by
  rw [ZMod.val_natCast]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    rw [h]
    simp
  · simp only [↓reduceIte] at h
    have h2 : n % 4 = 2 := by omega
    rw [h2]
    simp

/-- **An operator fixing the indicator of a kernel**, from the check `indCheck`. -/
theorem fixes_of_indCheck {pos : List ℕ} (hpos : Enum N pos) (H : List ℕ) (c : ℂ) (m : MP)
    (sel : ℕ) (h : indCheck pos H m sel = true) (τ : ℕ → F2) :
    (decP N m).Fixes τ (kerInd N H c) := by
  simp only [indCheck, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  obtain ⟨⟨⟨hr, hx⟩, hz⟩, hph⟩ := h
  have hx' : ∀ g ∈ H, decV N g ⬝ᵥ (decP N m).p.x = 0 := fun g hg => by
    have := dotM_eq N hpos g m.x
    rw [hx g hg, F2.ofBool_false] at this
    exact this.symm
  unfold SPauli.Fixes
  rw [show (decP N m).r = [] from hr, sgnBit_nil, F2.sign_zero, one_smul]
  funext u
  rw [SPauli.toMatrix_mulVec_apply]
  have hcond : (∀ g ∈ H, decV N g ⬝ᵥ (u + (decP N m).p.x) = 0) ↔
      ∀ g ∈ H, decV N g ⬝ᵥ u = 0 := by
    refine forall₂_congr fun g hg => ?_
    rw [dotProduct_add, hx' g hg, add_zero]
  unfold kerInd
  by_cases hu : ∀ g ∈ H, decV N g ⬝ᵥ u = 0
  · rw [ite_eq_left (hcond.2 hu), ite_eq_left hu]
    have hzu : (decP N m).p.z ⬝ᵥ u = 0 := by
      change decV N m.z ⬝ᵥ u = 0
      rw [hz]
      exact dotProduct_decV_xorSel N sel H u hu
    have hzx : (decP N m).p.z ⬝ᵥ (decP N m).p.x = F2.ofBool (dotM pos m.z m.x) :=
      (dotM_eq N hpos m.z m.x).symm
    rw [dotProduct_add, hzu, zero_add, hzx]
    change Complex.I ^ ((m.ph : ZMod 4).val) * F2.sign ℂ (F2.ofBool (dotM pos m.z m.x)) * c = c
    rw [I_pow_mul_sgnC_eq_one _ _ hph, one_mul]
  · rw [ite_eq_right (mt hcond.1 hu), ite_eq_right hu, mul_zero]

omit [Fintype Q'] [DecidableEq Q'] in
theorem decV_zero : decV N 0 = 0 := by
  funext q
  simp [decV]

omit [DecidableEq Q'] in
theorem kerInd_zero (H : List ℕ) (c : ℂ) : kerInd N H c 0 = c := by
  simp [kerInd]

omit [Fintype Q'] in
theorem decV_two_pow {i : ℕ} (hi : N.ι (N.dq i) = i) : decV N (2 ^ i) = Pi.single (N.dq i) 1 := by
  funext q
  simp only [decV, Nat.testBit_two_pow, Pi.single_apply]
  by_cases hq : q = N.dq i
  · subst hq
    simp [hi]
  · have : i ≠ N.ι q := fun e => hq (by rw [e, N.dq_ι])
    simp [hq, this]

/-- The decoded `Z` on the qubit numbered `i` with sign positions `r` fixes a vector whose support
reads the sign bit at that qubit. -/
theorem fixes_zM {i : ℕ} (hi : N.ι (N.dq i) = i) (r : List ℕ) (τ : ℕ → F2)
    (ψ : (Q' → F2) → ℂ) (h : ∀ u, ψ u ≠ 0 → u (N.dq i) = sgnBit r τ) :
    (decP N ⟨0, 2 ^ i, 0, r⟩).Fixes τ ψ := by
  have hx : (decP N ⟨0, 2 ^ i, 0, r⟩).p.x = 0 := by funext q; simp [decP]
  have hz : (decP N ⟨0, 2 ^ i, 0, r⟩).p.z = Pi.single (N.dq i) 1 := decV_two_pow N hi
  have hph : (decP N ⟨0, 2 ^ i, 0, r⟩).p.phase = 0 := by simp [decP]
  unfold SPauli.Fixes
  funext u
  rw [SPauli.toMatrix_mulVec_apply, hx, add_zero, hz, single_one_dotProduct, hph, Pi.smul_apply,
    smul_eq_mul]
  by_cases hu : ψ u = 0
  · simp [hu]
  · rw [h u hu]
    simp [decP]

/-- The decoded `X` on the qubit numbered `i` with sign positions `r` fixes a vector that changes
by the sign bit under the flip of that qubit. -/
theorem fixes_xM {i : ℕ} (hi : N.ι (N.dq i) = i) (r : List ℕ) (τ : ℕ → F2)
    (ψ : (Q' → F2) → ℂ) (h : ∀ u, ψ (u + Pi.single (N.dq i) 1) = F2.sign ℂ (sgnBit r τ) * ψ u) :
    (decP N ⟨2 ^ i, 0, 0, r⟩).Fixes τ ψ := by
  have hz : (decP N ⟨2 ^ i, 0, 0, r⟩).p.z = 0 := by funext q; simp [decP]
  have hx : (decP N ⟨2 ^ i, 0, 0, r⟩).p.x = Pi.single (N.dq i) 1 := decV_two_pow N hi
  have hph : (decP N ⟨2 ^ i, 0, 0, r⟩).p.phase = 0 := by simp [decP]
  unfold SPauli.Fixes
  funext u
  rw [SPauli.toMatrix_mulVec_apply, hz, zero_dotProduct, hx, hph, h u, Pi.smul_apply, smul_eq_mul]
  simp [decP]

/-! ### Detectors -/

/-- The check that the product of the elements of `runL` at the indices `idx` has Pauli part `1`
and the sign positions `D` up to positions occurring an even number of times. -/
def detCheck (pos : List ℕ) (runL : List MP) (D : List ℕ) (idx : List ℕ) : Bool :=
  idx.all (· < runL.length) &&
    (let h := prodIdx pos runL idx
     h.x == 0 && h.z == 0 && h.ph % 4 == 0 && evenR (h.r ++ D))

section Frag

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] (N₀ : Num Q)
  (N : Num (Q ⊕ R)) {pos : List ℕ} (hpos : Enum N pos) (hN : ∀ q, N.ι (.inl q) = N₀.ι q)
include hpos hN

/-- **Detectors on masks**: a parity of outcomes certified by `detCheck` vanishes on the
detector-consistent records. -/
theorem sgnBit_eq_zero_of_detCheck (L : List RawOp) (hL : ∀ o ∈ L, N₀.Valid o) (S₀m : List MP)
    {t : (N₀.frag L hL).Loc → F2}
    (ht : t ∈ detRecords (N₀.frag L hL) R (S₀m.map (decP N))) (D idx : List ℕ)
    (h : detCheck pos (runM pos L 0 S₀m) D idx = true) :
    sgnBit D (Frag.posOfLoc (N₀.frag L hL) t) = 0 := by
  simp only [detCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hidx, ⟨⟨⟨hx, hz⟩, hph⟩, hev⟩⟩ := h
  set runL := runM pos L 0 S₀m
  set l := (idx.map (getM runL)).map (decP N)
  have hl : ∀ f ∈ l, f ∈ Tableau.run (fragCirc (N₀.frag L hL) R) 0 (S₀m.map (decP N)) := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    exact mem_run_of_mem_runM N₀ N hpos hN L hL 0 S₀m (getM_mem (hidx i hi))
  have hprod : SPauli.prod l = decP N (prodIdx pos runL idx) := by
    rw [prodIdx, decP_prodM N hpos]
  have hp : (SPauli.prod l).p = 1 := by
    rw [hprod]
    simp only [decP]
    ext q
    · simp [hx]
    · simp [hz]
    · simpa using natCast_zmod4_eq_of_mod (b := 0) hph
  have h0 := sgnBit_eq_zero_of_mem_detRecords ht l hl hp
  rw [hprod] at h0
  rw [← sgnBit_eq_of_even_append _ _ (evenR_spec hev)]
  exact h0

end Frag

/-! ### Mirrored steps along an embedding -/

section Emb

variable {Q₀ Q' : Type} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q'] [DecidableEq Q']
  (N₀ : Num Q₀) (N : Num Q') (ε : Q₀ ↪ Q') {pos : List ℕ} (hpos : Enum N pos)
  (hN : ∀ q, N.ι (ε q) = N₀.ι q)
include hpos hN

omit [Fintype Q₀] [DecidableEq Q₀] in
/-- **One mirrored step decodes to one step of the tableau run**, for an instruction placed along
an embedding `ε` (`Reflect.decP_stepM` is the case of the embedding of the qubits of a fragment
into the qubits and the reference qubits). -/
theorem decP_stepM_emb (o : RawOp) (ho : N₀.Valid o) (n : ℕ) (S : List MP) :
    (stepM pos o n S).map (decP N) =
      stepI ((N₀.toOp o ho).map ε).instr n (S.map (decP N)) := by
  rcases o with ⟨k, q0, q1⟩
  have h0 : N.ι (ε (N₀.dq q0)) = q0 := (hN _).trans ho.1
  have h1 : N.ι (ε (N₀.dq q1)) = q1 := (hN _).trans ho.2.1
  have hZ : ∀ m : MP, m.x.testBit q0 = m.x.testBit (N.ι (ε (N₀.dq q0))) := fun m => by rw [h0]
  have hX : ∀ m : MP, m.z.testBit q0 = m.z.testBit (N.ι (ε (N₀.dq q0))) := fun m => by rw [h0]
  have hpow : ∀ q : Q', F2.ofBool ((2 ^ q0).testBit (N.ι q)) =
      (Pi.single (ε (N₀.dq q0)) (1 : F2) : Q' → F2) q := by
    intro q
    rw [Nat.testBit_two_pow, Pi.single_apply]
    by_cases hq : q = ε (N₀.dq q0)
    · subst hq; simp [h0]
    · rw [ite_eq_right hq]
      have : q0 ≠ N.ι q := fun e => hq (N.ι_injective (by rw [h0]; exact e.symm))
      simp [this]
  cases k
  · -- prep0
    change S.map (decP N) = (S.map (decP N)).map fun e => ⟨(CliffordGate.pauli 1).apply e.p, e.r⟩
    simp [CliffordGate.apply]
  · -- prepPlus
    change (S.map (hM q0)).map (decP N) = (S.map (decP N)).map
      fun e => ⟨(CliffordGate.H (ε (N₀.dq q0))).apply e.p, e.r⟩
    conv_lhs => rw [← h0]
    simp only [List.map_map, List.map_inj_left, Function.comp_apply]
    intro a _
    rw [decP_hM]
    rfl
  · -- wait
    change S.map (decP N) = (S.map (decP N)).map fun e => ⟨(CliffordGate.pauli 1).apply e.p, e.r⟩
    simp [CliffordGate.apply]
  · -- H
    change (S.map (hM q0)).map (decP N) = (S.map (decP N)).map
      fun e => ⟨(CliffordGate.H (ε (N₀.dq q0))).apply e.p, e.r⟩
    conv_lhs => rw [← h0]
    simp only [List.map_map, List.map_inj_left, Function.comp_apply]
    intro a _
    rw [decP_hM]
    rfl
  · -- S
    change (S.map (sM q0)).map (decP N) = (S.map (decP N)).map
      fun e => ⟨(CliffordGate.S (ε (N₀.dq q0))).apply e.p, e.r⟩
    conv_lhs => rw [← h0]
    simp only [List.map_map, List.map_inj_left, Function.comp_apply]
    intro a _
    rw [decP_sM]
    rfl
  · -- cnot
    have hne : ε (N₀.dq q0) ≠ ε (N₀.dq q1) := fun h =>
      ho.2.2.1 rfl (by rw [← h0, ← h1, h])
    change (S.map (cM q0 q1)).map (decP N) = (S.map (decP N)).map
      fun e => ⟨(CliffordGate.CNOT (ε (N₀.dq q0)) (ε (N₀.dq q1)) hne).apply e.p, e.r⟩
    conv_lhs => rw [← h0, ← h1]
    simp only [List.map_map, List.map_inj_left, Function.comp_apply]
    intro a _
    rw [decP_cM]
    rfl
  · -- measZ
    refine decP_measStepM N hpos (Pauli.Z (ε (N₀.dq q0))) _ (fun m => ?_) _ n ?_ S
    · rw [anti_Z, hZ]
    · simp only [decP, SPauli.mk.injEq, and_true]
      ext q
      · simp [GenPauli.Z, GenPauli.ofZ]
      · exact hpow q
      · rfl
  · -- measX
    refine decP_measStepM N hpos (Pauli.X (ε (N₀.dq q0))) _ (fun m => ?_) _ n ?_ S
    · rw [anti_X, hX]
    · simp only [decP, SPauli.mk.injEq, and_true]
      ext q
      · exact hpow q
      · simp [GenPauli.X, GenPauli.ofX]
      · rfl

end Emb

/-! ### Certificates of factorization -/

/-- The data of a certificate of factorization on masks: index lists into the description `Tm` of
the output for the diagonal operators and the translations, the readers, the coefficients of every
qubit number in terms of the diagonal operators and the readers, and for every generator an index
list into the run. -/
structure CertData where
  /-- The diagonal operators, as index lists into `Tm`. -/
  dg : List (List ℕ)
  /-- The translations, as index lists into `Tm`. -/
  tr : List (List ℕ)
  /-- The readers, as masks. -/
  rd : List ℕ
  /-- For every qubit number, the masks of its coefficients on the diagonal operators and on the
  readers. -/
  ab : List (ℕ × ℕ)
  /-- For every generator (diagonal operators first), an index list into the run. -/
  rep : List (List ℕ)

/-- The check that a masked operator is diagonal, with phase `1`, no sign positions, and
supported on the ancilla numbers `anc`. -/
def diagAncOK (pos anc : List ℕ) (m : MP) : Bool :=
  m.x == 0 && m.ph % 4 == 0 && m.r.isEmpty && pos.all (fun n => !m.z.testBit n || anc.contains n)

/-- The check that `g` acts trivially on the ancilla numbers `anc` and has the Pauli part and the
sign bits of the product of the elements of `runL` at the indices `idx`. -/
def repOK (pos anc : List ℕ) (runL : List MP) (g : MP) (idx : List ℕ) : Bool :=
  idx.all (· < runL.length) &&
    (let h := prodIdx pos runL idx
     h.x == g.x && h.z == g.z && h.ph % 4 == g.ph % 4 && evenR (h.r ++ g.r) &&
       anc.all (fun n => !g.x.testBit n && !g.z.testBit n))

/-- The check that `g` is usable for slices along the ancillas. -/
def usableOK (pos anc : List ℕ) (runL : List MP) (g : MP) (idx : List ℕ) : Bool :=
  diagAncOK pos anc g || repOK pos anc runL g idx

/-- The check of the spanning condition at the qubit number `n` for the sum `comb`. -/
def spanAt (pos : List ℕ) (n comb : ℕ) : Bool := pos.all fun n' => comb.testBit n' == (n' == n)

/-- **The check of a certificate of factorization** on masks, for the run `runL`, the description
`Tm` of the output, the ancilla numbers `anc` and the base configuration `cm`. -/
def checkCert (pos anc : List ℕ) (runL Tm : List MP) (cm : ℕ) (D : CertData) : Bool :=
  let dgM := D.dg.map (prodIdx pos Tm)
  let trM := D.tr.map (prodIdx pos Tm)
  D.rd.length == trM.length &&
  (List.range dgM.length).all (fun i => (getM dgM i).x == 0 && (getM dgM i).ph % 2 == 0 &&
    usableOK pos anc runL (getM dgM i) (D.rep.getD i [])) &&
  (List.range trM.length).all (fun j =>
    usableOK pos anc runL (getM trM j) (D.rep.getD (dgM.length + j) [])) &&
  (List.range trM.length).all (fun j => (List.range trM.length).all fun k =>
    dotM pos (D.rd.getD j 0) (getM trM k).x == (j == k)) &&
  (List.range dgM.length).all (fun i => (List.range trM.length).all fun j =>
    !dotM pos (getM dgM i).z (getM trM j).x) &&
  pos.all (fun n => force (xorSel (D.ab.getD n (0, 0)).1 (dgM.map (·.z)) ^^^
    xorSel (D.ab.getD n (0, 0)).2 D.rd) (spanAt pos n)) &&
  (List.range trM.length).all (fun j => !dotM pos (D.rd.getD j 0) cm)

section Frag

variable {Q R J : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] [Fintype J]
  [DecidableEq J] (N₀ : Num Q) (N : Num (Q ⊕ R)) {pos : List ℕ} (hpos : Enum N pos)
  (hN : ∀ q, N.ι (.inl q) = N₀.ι q)
include hpos hN

omit [Fintype J] [DecidableEq J] in
theorem usable_of_usableOK (L : List RawOp) (hL : ∀ o ∈ L, N₀.Valid o) (S₀m : List MP)
    (a : J ↪ Q) (anc : List ℕ) (hanc₁ : ∀ j, N.ι (.inl (a j)) ∈ anc)
    (hanc₂ : ∀ n ∈ anc, ∃ j, N.ι (.inl (a j)) = n) (g : MP) (idx : List ℕ)
    (h : usableOK pos anc (runM pos L 0 S₀m) g idx = true) :
    Usable (N₀.frag L hL) a (S₀m.map (decP N)) (decP N g) := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [diagAncOK, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
    obtain ⟨⟨⟨hx, hph⟩, hr⟩, hz⟩ := h
    refine Or.inr ⟨?_, ?_, hr, fun q hq => ?_⟩
    · funext q; simp [decP, hx]
    · change ((g.ph : ℕ) : ZMod 4) = 0
      rw [← Nat.cast_zero]
      exact natCast_zmod4_eq_of_mod (by simpa using hph)
    · change F2.ofBool (g.z.testBit (N.ι q)) = 0
      rcases hz (N.ι q) (hpos.mem q) with h0 | h1
      · rw [h0, F2.ofBool_false]
      · obtain ⟨j, hj⟩ := hanc₂ _ h1
        exact absurd (N.ι_injective hj) (hq j)
  · simp only [repOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hidx, ⟨⟨⟨⟨hx, hz⟩, hph⟩, hev⟩, hanc⟩⟩ := h
    set runL := runM pos L 0 S₀m
    refine Or.inl ⟨⟨(idx.map (getM runL)).map (decP N), fun f hf => ?_, ?_, fun u => ?_⟩,
      fun j => ?_, fun j => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hf
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
      exact mem_run_of_mem_runM N₀ N hpos hN L hL 0 S₀m (getM_mem (hidx i hi))
    · rw [← decP_prodM N hpos]
      change (decP N (prodIdx pos runL idx)).p = _
      simp only [decP]
      rw [hx, hz, natCast_zmod4_eq_of_mod hph]
    · rw [← decP_prodM N hpos]
      exact sgnBit_eq_of_even_append _ _ (evenR_spec hev) u
    · change F2.ofBool (g.x.testBit _) = 0
      rw [(hanc _ (hanc₁ j)).1, F2.ofBool_false]
    · change F2.ofBool (g.z.testBit _) = 0
      rw [(hanc _ (hanc₁ j)).2, F2.ofBool_false]

omit hN in
theorem fixes_prodIdx (Tm : List MP) (τ : ℕ → F2) (ψ : (Q ⊕ R → F2) → ℂ)
    (hT : ∀ g ∈ Tm.map (decP N), g.Fixes τ ψ) (idx : List ℕ) :
    (decP N (prodIdx pos Tm idx)).Fixes τ ψ := by
  rw [prodIdx, decP_prodM N hpos]
  refine SPauli.fixes_prod fun f hf => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hf
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
  by_cases hi : i < Tm.length
  · exact hT _ (List.mem_map_of_mem (getM_mem hi))
  · rw [getM, getD_of_le _ _ _ (by omega), decP_oneM]
    exact SPauli.fixes_one τ ψ

omit [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] hpos hN in
theorem phase_decP_of_even (m : MP) (h : m.ph % 2 = 0) :
    (decP N m).p.phase = 2 * ((F2.ofBool (m.ph % 4 == 2)).val : ZMod 4) := by
  change ((m.ph : ℕ) : ZMod 4) = _
  rw [← ZMod.natCast_mod]
  have : m.ph % 4 = 0 ∨ m.ph % 4 = 2 := by omega
  rcases this with h0 | h2
  · rw [h0]; rfl
  · rw [h2]; rfl

omit [DecidableEq J] in
/-- **A certificate of factorization from a check on masks.** For a fragment written as an
instruction list, with the initial tableau `S₀m` fixing the input `E` and the list `Tm` fixing the
output `W` at the record `t`, every data passing `checkCert` give a certificate of factorization
of the branch operator of `t` on `E` through `W`, along the ancillas `a`. -/
theorem factorCert_of_checkCert (L : List RawOp) (hL : ∀ o ∈ L, N₀.Valid o) (a : J ↪ Q)
    (anc : List ℕ) (hanc₁ : ∀ j, N.ι (.inl (a j)) ∈ anc)
    (hanc₂ : ∀ n ∈ anc, ∃ j, N.ι (.inl (a j)) = n) (S₀m Tm : List MP)
    (E W : Matrix (Q → F2) (R → F2) ℂ) (t : (N₀.frag L hL).Loc → F2)
    (hE : ∀ e ∈ S₀m.map (decP N), e.Fixes (Frag.posOfLoc (N₀.frag L hL) t) (vec E))
    (hT : ∀ g ∈ Tm.map (decP N), g.Fixes (Frag.posOfLoc (N₀.frag L hL) t) (vec W))
    (cm : ℕ) (hc : vec W (decV N cm) ≠ 0) (D : CertData)
    (hD : checkCert pos anc (runM pos L 0 S₀m) Tm cm D = true) :
    Nonempty (FactorCert a ((N₀.frag L hL).locOp t * E) W) := by
  set runL := runM pos L 0 S₀m
  set dgM := D.dg.map (prodIdx pos Tm) with hdgM
  set trM := D.tr.map (prodIdx pos Tm) with htrM
  simp only [checkCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', force_eq, spanAt] at hD
  obtain ⟨⟨⟨⟨⟨⟨hrdlen, hd⟩, ht⟩, hcx⟩, hzx⟩, hspan⟩, hrc⟩ := hD
  rw [← hdgM, ← htrM] at *
  have hdgT : ∀ i, getM dgM i = prodIdx pos Tm (D.dg.getD i []) := fun i => by
    rw [getM, hdgM, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases D.dg[i]? <;> rfl
  have htrT : ∀ j, getM trM j = prodIdx pos Tm (D.tr.getD j []) := fun j => by
    rw [getM, htrM, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases D.tr[j]? <;> rfl
  have hfixW : ∀ idx, (decP N (prodIdx pos Tm idx)).Fixes (Frag.posOfLoc (N₀.frag L hL) t) (vec W)
      :=
    fixes_prodIdx N hpos Tm _ _ hT
  refine factorCert_of_target (N₀.frag L hL) a (S₀m.map (decP N)) E W t hE
    (r := dgM.length) (s := trM.length)
    (fun i => decP N (getM dgM i)) (fun i => F2.ofBool ((getM dgM i).ph % 4 == 2))
    (fun j => decP N (getM trM j)) (fun j => decV N (D.rd.getD j 0))
    (fun i => usable_of_usableOK N₀ N hpos hN L hL S₀m a anc hanc₁ hanc₂ _ _ (hd i i.isLt).2)
    (fun j => usable_of_usableOK N₀ N hpos hN L hL S₀m a anc hanc₁ hanc₂ _ _ (ht j j.isLt))
    (fun i => by funext q; simp [decP, (hd i i.isLt).1.1])
    (fun i => phase_decP_of_even N _ (hd i i.isLt).1.2)
    (fun j k => by
      have h := congrArg F2.ofBool (hcx j j.isLt k k.isLt)
      rw [dotM_eq N hpos] at h
      refine h.trans ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [ite_eq_right hjk]
        have : (j.val == k.val) = false := by simpa using Fin.val_ne_of_ne hjk
        rw [this, F2.ofBool_false])
    (fun i j => by
      have h := congrArg F2.ofBool (hzx i i.isLt j j.isLt)
      rw [dotM_eq N hpos, F2.ofBool_false] at h
      exact h)
    (fun q i => F2.ofBool ((D.ab.getD (N.ι q) (0, 0)).1.testBit i))
    (fun q j => F2.ofBool ((D.ab.getD (N.ι q) (0, 0)).2.testBit j))
    (fun q q' => by
      have h := congrArg F2.ofBool (hspan (N.ι q) (hpos.mem q) (N.ι q') (hpos.mem q'))
      rw [b2f_testBit_xor, b2f_testBit_xorSel, b2f_testBit_xorSel] at h
      rw [Fin.sum_univ_eq_sum_range (fun i => F2.ofBool ((D.ab.getD (N.ι q) (0, 0)).1.testBit i) *
        (decP N (getM dgM i)).p.z q'), Fin.sum_univ_eq_sum_range (fun j =>
        F2.ofBool ((D.ab.getD (N.ι q) (0, 0)).2.testBit j) * decV N (D.rd.getD j 0) q')]
      rw [List.length_map, hrdlen] at h
      have e1 : ∀ i, ((dgM.map (·.z)).getD i 0) = (getM dgM i).z := fun i => by
        rw [getM, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
        cases dgM[i]? <;> rfl
      simp only [e1] at h
      refine h.trans ?_
      by_cases hqq : q' = q
      · subst hqq; simp
      · rw [ite_eq_right hqq]
        have : (N.ι q' == N.ι q) = false := by
          simpa using fun e => hqq (N.ι_injective e)
        rw [this, F2.ofBool_false])
    (fun i => by rw [hdgT]; exact hfixW _)
    (fun j => by rw [htrT]; exact hfixW _)
    (decV N cm)
    (fun j => by
      have h := congrArg F2.ofBool (hrc j j.isLt)
      rw [dotM_eq N hpos, F2.ofBool_false] at h
      exact h)
    hc

end Frag

/-! ### Searching for certificates -/

/-- The mask of the sign positions occurring an odd number of times. -/
def rpar : List ℕ → ℕ
  | [] => 0
  | n :: r => 2 ^ n ^^^ rpar r

/-- The `x` part, the `z` part and the sign positions of a masked operator as one vector. -/
def vecM (m : MP) : ℕ := m.x ||| (m.z <<< 64) ||| (rpar m.r <<< 128)

/-- Reduction of `v` (with combination `c`) by rows `(pivot, vector, combination)` in reduced
echelon form. -/
def reduceR (rows : List (ℕ × ℕ × ℕ)) (v c : ℕ) : ℕ × ℕ :=
  rows.foldl (fun vc row => if vc.1.testBit row.1 then (vc.1 ^^^ row.2.1, vc.2 ^^^ row.2.2)
    else vc) (v, c)

/-- Insertion of a vector into rows in reduced echelon form; a vector reducing to `0` adds its
combination to the list of relations. -/
def insertR (acc : List (ℕ × ℕ × ℕ) × List ℕ) (v c : ℕ) : List (ℕ × ℕ × ℕ) × List ℕ :=
  match reduceR acc.1 v c with
  | (v', c') =>
    if v' = 0 then (acc.1, acc.2 ++ [c'])
    else (acc.1.map (fun row => if row.2.1.testBit (Nat.log2 v') then
        (row.1, row.2.1 ^^^ v', row.2.2 ^^^ c') else row) ++ [(Nat.log2 v', v', c')], acc.2)

/-- Rows in reduced echelon form of a list of vectors, starting at the index `i`, and the
relations among them. -/
def buildRowsAux : List ℕ → ℕ → List (ℕ × ℕ × ℕ) × List ℕ → List (ℕ × ℕ × ℕ) × List ℕ
  | [], _, acc => acc
  | v :: vs, i, acc => buildRowsAux vs (i + 1) (insertR acc v (2 ^ i))

/-- Rows in reduced echelon form of a list of vectors, and the relations among them. -/
def buildRows (vs : List ℕ) : List (ℕ × ℕ × ℕ) × List ℕ := buildRowsAux vs 0 ([], [])

/-- A combination of the vectors `vs` with sum `t`, if there is one. -/
def solve (vs : List ℕ) (t : ℕ) : Option ℕ :=
  match reduceR (buildRows vs).1 t 0 with
  | (v, c) => if v = 0 then some c else none

/-- The indices below `n` of the bits of `c`. -/
def bits (c n : ℕ) : List ℕ := (List.range n).filter c.testBit

/-- **The search for a certificate of factorization** (not verified; its output is checked by
`checkCert`): the translations and diagonal operators of the reduced echelon form of the `x`
parts of `Tm`, the readers at the pivots, the coefficients of every qubit number, and for every
generator that is not diagonal on the ancillas a product of elements of `runL` with the same
`x` part, `z` part and sign positions. -/
def search (pos anc : List ℕ) (runL Tm : List MP) : CertData :=
  let b := buildRows (Tm.map (·.x))
  let dg := b.2.map (bits · Tm.length)
  let tr := b.1.map (fun row => bits row.2.2 Tm.length)
  let rd := b.1.map (fun row => 2 ^ row.1)
  let dgM := dg.map (prodIdx pos Tm)
  let trM := tr.map (prodIdx pos Tm)
  let zs := dgM.map (·.z) ++ rd
  let ab := (List.range (pos.foldr max 0 + 1)).map fun n =>
    match solve zs (2 ^ n) with
    | some c => (c % 2 ^ dgM.length, c >>> dgM.length)
    | none => (0, 0)
  let rv := runL.map vecM
  let rep := (dgM ++ trM).map fun g =>
    if diagAncOK pos anc g then [] else match solve rv (vecM g) with
      | some c => bits c runL.length
      | none => []
  ⟨dg, tr, rd, ab, rep⟩

/-- The search for a detector with the sign positions `D` (not verified; its output is checked by
`detCheck`). -/
def detSearch (runL : List MP) (D : List ℕ) : List ℕ :=
  match solve (runL.map vecM) (rpar D <<< 128) with
  | some c => bits c runL.length
  | none => []

/-- The search for the checks selected by an operator fixing an indicator (not verified; its
output is checked by `indCheck`). -/
def indSearch (H : List ℕ) (m : MP) : ℕ := (solve H m.z).getD 0

/-! ### Numberings of the qubits and the reference qubits -/

namespace Num

variable {Q R : Type}

/-- The numbering `N` shifted by `base`. -/
def shift (N : Num R) (base : ℕ) : Num R where
  ι r := base + N.ι r
  dq n := N.dq (n - base)
  dq_ι r := by simp [N.dq_ι]

/-- The numbering of `Q ⊕ R`: `N₀` on `Q`, and `N₁` shifted by `base` on `R`, for a `base` above
every number of `N₀`. -/
def sum (N₀ : Num Q) (N₁ : Num R) (base : ℕ) (h : ∀ q, N₀.ι q < base) : Num (Q ⊕ R) where
  ι q := match q with
    | .inl q => N₀.ι q
    | .inr r => base + N₁.ι r
  dq n := if n < base then .inl (N₀.dq n) else .inr (N₁.dq (n - base))
  dq_ι q := by
    rcases q with q | r
    · simp [h q, N₀.dq_ι]
    · simp [N₁.dq_ι]

/-- The numbering of `Fin n` by the values. -/
def fin (n : ℕ) (hn : 0 < n) : Num (Fin n) where
  ι j := j.val
  dq m := ⟨m % n, Nat.mod_lt _ hn⟩
  dq_ι j := Fin.ext (Nat.mod_eq_of_lt j.isLt)

/-- The numbering of `Unit` by `0`. -/
def unit : Num Unit where
  ι _ := 0
  dq _ := ()
  dq_ι _ := rfl

end Num

theorem enum_range {Q' : Type} (N : Num Q') (M : ℕ)
    (h₁ : ∀ q, N.ι q < M) (h₂ : ∀ i < M, N.ι (N.dq i) = i) : Enum N (List.range M) :=
  ⟨List.nodup_range, fun q => List.mem_range.2 (h₁ q),
    fun i hi => h₂ i (List.mem_range.1 hi)⟩

/-! ### Encoders as indicators of kernels -/

section Enc

variable {Q' : Type} [Fintype Q'] [DecidableEq Q'] (N : Num Q')

/-- The mask of the sum of the qubits of a list, each counted modulo `2`. -/
def maskQ (qs : List Q') : ℕ := qs.foldr (fun q m => 2 ^ N.ι q ^^^ m) 0

omit [DecidableEq Q'] in
theorem dotProduct_decV_maskQ (qs : List Q') (u : Q' → F2) :
    decV N (maskQ N qs) ⬝ᵥ u = (qs.map u).sum := by
  classical
  induction qs with
  | nil =>
    have h0 : decV N 0 = 0 := by funext q; simp [decV]
    simp [maskQ, h0]
  | cons q qs ih =>
    have h : decV N (maskQ N (q :: qs)) = Pi.single q 1 + decV N (maskQ N qs) := by
      funext q'
      simp only [maskQ, List.foldr_cons, decV, Pi.add_apply]
      rw [b2f_testBit_xor, Nat.testBit_two_pow, Pi.single_apply]
      by_cases hq : q' = q
      · subst hq; simp
      · rw [ite_eq_right hq]
        have : N.ι q ≠ N.ι q' := fun e => hq (N.ι_injective e).symm
        simp [this]
    rw [h, add_dotProduct, single_one_dotProduct, ih, List.map_cons, List.sum_cons]

variable {P S A B : Type} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype A]
  [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The checks of the encoder of a register whose blocks are encoded by an encoder with checks
`checks` and logical operator `lg` (`Reflect.vec_encLoc_eq_kerInd`), on the qubits `S` and the
reference qubits `P`: every ancilla, every check on every block, and the logical operator of
every block times its reference qubit. -/
def encH (N : Num (S ⊕ P)) (blkL : P → B → S) (ancL : A → S) (checks : List (List B))
    (lg : List B) (lA : List A) (lP : List P) : List ℕ :=
  lA.map (fun a => maskQ N [.inl (ancL a)]) ++ lP.flatMap fun p =>
    checks.map (fun ch => maskQ N (ch.map fun b => .inl (blkL p b))) ++
      [maskQ N ((lg.map fun b => .inl (blkL p b)) ++ [.inr p])]

omit [DecidableEq P] [DecidableEq S] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- **The Choi vector of the encoder of a register is the indicator of a kernel**, when the
encoder of a block is the indicator of the words satisfying the checks `checks` whose logical
operator `lg` reads the logical value. -/
theorem vec_encLoc_eq_kerInd (N : Num (S ⊕ P)) (blkL : P → B → S) (ancL : A → S)
    (ω : Matrix (B → F2) F2 ℂ) (checks : List (List B)) (lg : List B) (c : ℂ)
    (hω : ∀ y w, ω y w =
      if (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ (lg.map y).sum + w = 0 then c else 0)
    (lA : List A) (hlA : ∀ a, a ∈ lA) (lP : List P) (hlP : ∀ p, p ∈ lP) :
    Tableau.vec (encLoc blkL ancL (fun _ => ω)) =
      kerInd N (encH N blkL ancL checks lg lA lP) (c ^ Fintype.card P) := by
  funext z
  simp only [Tableau.vec, encLoc, kerInd, hω, Finset.prod_ite_zero, Finset.prod_const,
    Finset.card_univ]
  rw [ite_zero_mul_ite_zero, one_mul]
  congr 1
  apply propext
  simp only [encH, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true,
    dotProduct_decV_maskQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.map_append, List.sum_append, List.map_map, Function.comp_def]
  exact and_congr ⟨fun h a _ => h a, fun h a => h a (hlA a)⟩
    ⟨fun h p _ => h p (Finset.mem_univ p), fun h p _ => h p (hlP p)⟩

end Enc

/-- The record of the fragment of an instruction list read by positions. -/
theorem posRec_frag {Q : Type} (N : Num Q) (L : List RawOp)
    (hL : ∀ o ∈ L, N.Valid o) (t : (N.frag L hL).Loc → F2) (n : ℕ) :
    Frag.posOfLoc (N.frag L hL) t n = if h : n < L.length then t ⟨n, h⟩ else 0 := by
  unfold Frag.posOfLoc
  simp only [Num.frag, List.length_finRange, List.getElem_finRange]
  rfl

/-! ### Runs on the reference qubits -/

/-- The masked operator `m` without its sign positions from `n` on. -/
def stripM (n : ℕ) (m : MP) : MP := ⟨m.x, m.z, m.ph, m.r.filter (· < n)⟩

/-- The operations of a list of valid raw instructions. -/
def Num.toOps {Q : Type} (N₀ : Num Q) : (L : List RawOp) → (∀ o ∈ L, N₀.Valid o) → List (Op Q)
  | [], _ => []
  | o :: L, h => N₀.toOp o (h o List.mem_cons_self) ::
      N₀.toOps L (fun o ho => h o (List.mem_cons_of_mem _ ho))

theorem Num.prod_map_toOps_pair {Q : Type} (N₀ : Num Q) (o₁ o₂ : RawOp)
    (h : ∀ o ∈ [o₁, o₂], N₀.Valid o) {M : Type*} [Monoid M] (f : Op Q → M) :
    ((N₀.toOps [o₁, o₂] h).map f).prod =
      f (N₀.toOp o₁ (h o₁ List.mem_cons_self)) * f (N₀.toOp o₂ (h o₂ (by simp))) := by
  simp [Num.toOps]

/-! ### The logical operation on reference qubits -/

/-- The numbering of the reference qubits `Fin k.arity` of a fragment from the number `base`
on (one reference qubit per block, after the qubits of the fragment). -/
def Num.ref (k : Kind) (base : ℕ) : Num (Fin k.arity) :=
  (Num.fin k.arity k.arity_pos).shift base

/-- The logical operation of a kind on the reference qubits from `base` on, as a raw
instruction. -/
def refOp (k : Kind) (base : ℕ) : RawOp := ⟨k, base, base + (k.arity - 1)⟩

theorem valid_refOp (k : Kind) (base : ℕ) : ∀ o ∈ [refOp k base], (Num.ref k base).Valid o := by
  simp only [List.mem_singleton, forall_eq]
  cases k <;> simp [Num.Valid, Num.ref, Num.shift, Num.fin, refOp, Kind.arity]

/-- The operation of `refOp k base` on the reference qubits is the operation of kind `k` on its
own qubits. -/
theorem toOp_refOp (k : Kind) (base : ℕ) :
    (Num.ref k base).toOp (refOp k base) ((valid_refOp k base) _ List.mem_cons_self) =
      ⟨k, .refl _⟩ := by
  cases k <;>
  · simp only [Num.toOp, refOp, Op.mk.injEq, heq_eq_eq, true_and]
    ext j
    simp only [Function.Embedding.refl_apply, Num.emb, Function.Embedding.coeFn_mk, Num.ref,
      Num.shift, Num.fin]
    rcases j with ⟨j, hj⟩
    simp only [Kind.arity] at hj
    interval_cases j <;> simp [Kind.arity]

section Ref

variable {Q₀ Q' : Type} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q'] [DecidableEq Q']
  (N₀ : Num Q₀) (N : Num Q') (ε : Q₀ ↪ Q') {pos : List ℕ} (hpos : Enum N pos)
  (hN : ∀ q, N.ι (ε q) = N₀.ι q)
include hpos hN

omit [Fintype Q₀] [DecidableEq Q₀] in
/-- **The mirrored run decodes to the tableau run**, for instructions placed along an
embedding. -/
theorem decP_runM_emb (L : List RawOp) (hL : ∀ o ∈ L, N₀.Valid o) (k : ℕ) (S : List MP) :
    (runM pos L k S).map (decP N) =
      Tableau.run ((N₀.toOps L hL).map fun o => (o.map ε).instr) k (S.map (decP N)) := by
  induction L generalizing k S with
  | nil => rfl
  | cons o L ih =>
    simp only [runM, Num.toOps, List.map_cons, Tableau.run]
    rw [ih _ (k + 1), decP_stepM_emb N₀ N ε hpos hN]

end Ref

section RefFrag

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] (N₀ : Num R)
  (N : Num (Q ⊕ R)) {pos : List ℕ} (hpos : Enum N pos) (hN : ∀ r, N.ι (.inr r) = N₀.ι r)
include hpos hN

/-- **Operations on the reference qubits, on masks**: the mirrored run of instructions on the
reference qubits from the position `n`, without its sign positions from `n` on, describes the
input `A` followed by the product of the matrices of the operations at outcome `0`, at a record
vanishing from `n` on. -/
theorem fixes_runM_ref (L : List RawOp) (hL : ∀ o ∈ L, N₀.Valid o) (n : ℕ) (τ : ℕ → F2)
    (hτ : ∀ m, n ≤ m → τ m = 0) (S : List MP) (A : Matrix (Q → F2) (R → F2) ℂ)
    (hS : ∀ e ∈ S.map (decP N), e.Fixes τ (vec A)) :
    ∀ g ∈ ((runM pos L n S).map (stripM n)).map (decP N),
      g.Fixes τ (vec (A * ((N₀.toOps L hL).map (·.locMat 0)).prod)) := by
  intro g hg
  rw [List.map_map] at hg
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hg
  have hm' : decP N m ∈ (runM pos L n S).map (decP N) := List.mem_map_of_mem hm
  rw [decP_runM_emb N₀ N Function.Embedding.inr hpos hN L hL] at hm'
  have h := fixes_run_ref _ n τ hτ _ A hS _ hm'
  exact h.of_sgnBit rfl (sgnBit_filter_lt m.r n τ hτ).symm

end RefFrag

/-- **Every operator of a list fixes the indicator of a kernel**, from the check `indCheck` on
each of them. -/
theorem fixes_of_all {pos : List ℕ} (hpos : Enum N pos) (H : List ℕ) (c : ℂ) (L : List MP)
    (h : (L.all fun m => indCheck pos H m (indSearch H m)) = true) :
    ∀ e ∈ L.map (decP N), ∀ τ, e.Fixes τ (kerInd N H c) := by
  intro e he τ
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
  exact fixes_of_indCheck N hpos H c m _ (List.all_eq_true.1 h m hm) τ

end FTQCLean.Tower.Reflect
