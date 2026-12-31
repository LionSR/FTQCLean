/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP5.MagicTolerant
import FTQCLean.FT.Tower.BaconShor5InjectCompile
/-!
# Pauli faults on the input waits of a universal circuit

Gottesman, Sections 13.4 and 15.2.2. On the line every qubit of a universal circuit first
waits (`BS5Tower.UCirc.withWaits`), and the faults of the unprotected encoders of the raw
states reach these waits. This file reduces Pauli faults confined to the input waits to a
change of the input state, and shows that the change does not matter on the qubits that the
circuit prepares before using them.

## Main statements

* `BS5Fac.faultLaw_withWaits`: with Pauli faults `X^x Z^z` on the input waits only, the
  outcome distribution is the ideal one on the input `X^x Z^z ψ`.
* `BS5Fac.recDistI_pauli_firstPrep`: a Pauli operator on qubits that are prepared before
  being used does not change the distribution of the records.
* `BS5Fac.lineNN_withWaits`: the input waits keep the `CNOT`s on neighbours of the line.
* `BS5Fac.recDistI_waitC_fault`, `BS5Fac.recDistI_pmat_conj_of_firstPrep`: the same two facts
  for every input density matrix and every record.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4, Section 15.2.2.
-/

open Finset Matrix
open CSSTower (Circuit Op Fault pmat toF)
open CSSInput (recDistI rebase)
open BS5Tower (UCirc)

namespace BS5Fac

variable {Out : Type}

/-- The `X` part of Pauli faults on the input waits. -/
def waitX (A : UCirc Out) (G : A.withWaits.C.L → Fault) (q : A.C.Q) : Bool :=
  (G (.inr q)).1.1.1

/-- The `Z` part of Pauli faults on the input waits. -/
def waitZ (A : UCirc Out) (G : A.withWaits.C.L → Fault) (q : A.C.Q) : Bool :=
  (G (.inr q)).2.1.1

/-! ### Pauli operators -/

section Pauli

open CSSTower

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The product of two Pauli operators**: `X^a Z^b X^a' Z^b' = (-1)^(b · a') X^(a + a')
Z^(b + b')`. -/
theorem pmat_mul_pmat (a b a' b' : Q → F2) :
    pmat a b * pmat a' b' = F2.sign ℂ (b ⬝ᵥ a') • pmat (a + a') (b + b') := by
  ext u v
  rw [pmat_mul_apply, pmat_apply, Matrix.smul_apply, pmat_apply, smul_eq_mul]
  by_cases h : u + a = v + a'
  · have h' : u = v + (a + a') := by
      have e := congrArg (· + a) h
      simp only [add_assoc, F2.vec_add_self, add_zero] at e
      rw [e, add_comm a a']
    rw [ite_eq_left h, ite_eq_left h', ← F2.sign_add, ← F2.sign_add, h]
    congr 1
    simp only [dotProduct_add, add_dotProduct]
    ring
  · have h' : ¬ u = v + (a + a') := fun he => h (by
      rw [he, add_comm a a', ← add_assoc, add_assoc (v + a') a a, F2.vec_add_self, add_zero])
    rw [ite_eq_right h, ite_eq_right h']
    simp

/-- Conjugating by two Pauli operators in turn is conjugating by their product: the sign of the
product cancels. -/
theorem pmat_conj_pmat_conj (a b a' b' : Q → F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    pmat a b * (pmat a' b' * ρ * (pmat a' b')ᴴ) * (pmat a b)ᴴ =
      pmat (a + a') (b + b') * ρ * (pmat (a + a') (b + b'))ᴴ := by
  rw [← CSSTower.conj_mul, pmat_mul_pmat, Matrix.smul_mul, Matrix.smul_mul, conjTranspose_smul,
    Matrix.mul_smul, smul_smul, star_sg, F2.sign_mul_self, one_smul]

/-- Conjugating a pure state by a matrix applies the matrix to its vector. -/
theorem mul_vecMulVec_mul_conjTranspose {n : Type} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) :
    M * vecMulVec v (star v) * Mᴴ = vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

end Pauli

/-! ### Faulty input waits -/

section Waits

open CSSTower BS5Inj

variable (C : Circuit Out)

/-- **The Pauli operator of the faults `G` on the input waits of the qubits of `xs`**: the
product of their single-qubit Pauli faults, up to a sign. -/
noncomputable def waitPauli (G : C.L ⊕ C.Q → Fault) (xs : List C.Q) :
    Matrix (C.Q → F2) (C.Q → F2) ℂ :=
  pmat (xs.map fun q => toF (Pi.single q (G (.inr q)).1.1.1)).sum
    (xs.map fun q => toF (Pi.single q (G (.inr q)).2.1.1)).sum

/-- Without faults the input waits have the trivial Pauli operator. -/
theorem waitPauli_zero (xs : List C.Q) : waitPauli C 0 xs = 1 := by
  simp only [waitPauli, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, Pi.single_zero, toF_zero,
    List.map_const', List.sum_replicate, smul_zero]
  exact map_one _

/-- **Faulty input waits act by the Pauli operator of their faults**: the input waits of the
qubits of `xs` with the faults `G` conjugate `ρ` by `waitPauli C G xs` on the branches where they
all have the outcome `0`, and give `0` on the others. -/
theorem kprod_waits_conj (β' : C.L ⊕ C.Q → Bool) (G : C.L ⊕ C.Q → Fault)
    (m' : C.L ⊕ C.Q → Bool) (xs : List C.Q) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    kprod β' G (xs.map fun q => ((Sum.inr q : C.L ⊕ C.Q), Op.wait q)) m' * ρ *
        (kprod β' G (xs.map fun q => ((Sum.inr q : C.L ⊕ C.Q), Op.wait q)) m')ᴴ =
      if ∀ q ∈ xs, m' (.inr q) = false then waitPauli C G xs * ρ * (waitPauli C G xs)ᴴ
      else 0 := by
  induction xs generalizing ρ with
  | nil =>
    have h1 : waitPauli C G [] = 1 := map_one _
    simp [kprod, h1]
  | cons q xs ih =>
    have hk : kprod β' G ((q :: xs).map fun q => ((Sum.inr q : C.L ⊕ C.Q), Op.wait q)) m' =
        kprod β' G (xs.map fun q => ((Sum.inr q : C.L ⊕ C.Q), Op.wait q)) m' *
          kraus (β' (.inr q)) (Op.wait q) (G (.inr q)) (m' (.inr q)) := by
      unfold kprod
      rw [List.map_cons, List.foldl_cons,
        foldl_mul_right (fun x : (C.L ⊕ C.Q) × Op C.Q => kraus (β' x.1) x.2 (G x.1) (m' x.1)),
        Matrix.mul_one]
    rw [hk, CSSTower.conj_mul, ih]
    by_cases hm : m' (.inr q) = true
    · have h0 : kraus (β' (.inr q)) (Op.wait q) (G (.inr q)) (m' (.inr q)) = 0 := by
        simp [kraus, baseKraus, hm]
      have hn : ¬ ∀ q' ∈ q :: xs, m' (.inr q') = false := fun h => by
        simp [h q List.mem_cons_self] at hm
      rw [h0, ite_eq_right hn]
      simp
    · have h1 : kraus (β' (.inr q)) (Op.wait q) (G (.inr q)) (m' (.inr q)) =
          pmat (toF (Pi.single q (G (.inr q)).1.1.1)) (toF (Pi.single q (G (.inr q)).2.1.1)) := by
        simp [kraus, baseKraus, faultX, faultZ, hm]
      have hiff : (∀ q' ∈ q :: xs, m' (.inr q') = false) ↔ ∀ q' ∈ xs, m' (.inr q') = false := by
        simp only [List.mem_cons, forall_eq_or_imp, Bool.not_eq_true] at hm ⊢
        exact and_iff_right hm
      rw [h1, if_congr hiff rfl rfl]
      split_ifs
      · rw [waitPauli, waitPauli, pmat_conj_pmat_conj, List.map_cons, List.map_cons, List.sum_cons,
          List.sum_cons, add_comm (toF _), add_comm (toF _)]
      · rfl

/-- The input waits record nothing, and the faults outside them are zero: the record of a branch
of the circuit with input waits does not see the faults `G`. -/
theorem qrec_waitProg_fault (β' : C.L ⊕ C.Q → Bool) {G : C.L ⊕ C.Q → Fault}
    (hG : ∀ l, G (.inl l) = 0) (m' : C.L ⊕ C.Q → Bool) :
    qrec β' G (waitProg C) m' = qrec β' 0 (waitProg C) m' := by
  unfold qrec
  refine foldl_congr_mem (fun x hx r => ?_) 0
  rw [waitProg, waitList, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    rfl
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    change qupd _ _ (m' _ + flipOf _ (G (.inl y.1))) r = _
    rw [hG]
    rfl

/-- **The Kraus operators of a branch with faulty input waits**: with faults `G` vanishing
outside the input waits, the branch conjugates `ρ` as the ideal branch conjugates `ρ`
conjugated by the Pauli operator of the faults. -/
theorem kprod_waitProg_conj (β' : C.L ⊕ C.Q → Bool) {G : C.L ⊕ C.Q → Fault}
    (hG : ∀ l, G (.inl l) = 0) (m' : C.L ⊕ C.Q → Bool) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    kprod β' G (waitProg C) m' * ρ * (kprod β' G (waitProg C) m')ᴴ =
      kprod β' 0 (waitProg C) m' *
          (waitPauli C G univ.toList * ρ * (waitPauli C G univ.toList)ᴴ) *
        (kprod β' 0 (waitProg C) m')ᴴ := by
  have hsplit : ∀ F : C.L ⊕ C.Q → Fault, kprod β' F (waitProg C) m' =
      kprod β' F (C.prog.map fun x => ((Sum.inl x.1 : C.L ⊕ C.Q), x.2)) m' *
        kprod β' F (waitList C) m' := by
    intro F
    unfold kprod
    rw [waitProg, List.foldl_append,
      foldl_mul_right (fun x : (C.L ⊕ C.Q) × Op C.Q => kraus (β' x.1) x.2 (F x.1) (m' x.1))]
  have hmain : kprod β' G (C.prog.map fun x => ((Sum.inl x.1 : C.L ⊕ C.Q), x.2)) m' =
      kprod β' 0 (C.prog.map fun x => ((Sum.inl x.1 : C.L ⊕ C.Q), x.2)) m' := by
    unfold kprod
    refine foldl_congr_mem (fun x hx M => ?_) 1
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    change kraus _ _ (G (.inl y.1)) _ * M = _
    rw [hG]
    rfl
  rw [hsplit, hsplit, hmain, CSSTower.conj_mul, CSSTower.conj_mul, waitList, kprod_waits_conj,
    kprod_waits_conj, waitPauli_zero, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

/-- **Pauli faults on the input waits move to the input**: with faults `G` vanishing outside the
input waits, the record distribution of the circuit with input waits on `ρ` is the ideal one on
`ρ` conjugated by the Pauli operator of the faults. -/
theorem recDistI_waitC_fault (b : C.L ⊕ C.Q → Bool) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    {G : C.L ⊕ C.Q → Fault} (hG : ∀ l, G (.inl l) = 0) (r' : C.L ⊕ C.Q → Bool) :
    recDistI (rebase (waitC C) b) ρ G r' =
      recDistI (rebase (waitC C) b)
        (waitPauli C G univ.toList * ρ * (waitPauli C G univ.toList)ᴴ) 0 r' := by
  have hq : ∀ m', (rebase (waitC C) b).qrecord G m' = (rebase (waitC C) b).qrecord 0 m' :=
    fun m' => qrec_waitProg_fault C b hG m'
  have hk : ∀ m', (rebase (waitC C) b).krausOf G m' * ρ * ((rebase (waitC C) b).krausOf G m')ᴴ =
      (rebase (waitC C) b).krausOf 0 m' *
          (waitPauli C G univ.toList * ρ * (waitPauli C G univ.toList)ᴴ) *
        ((rebase (waitC C) b).krausOf 0 m')ᴴ :=
    fun m' => kprod_waitProg_conj C b hG m' ρ
  unfold recDistI
  simp only [hq, hk]

end Waits

/-- **The input waits do not change the ideal law, on every input**: the ideal outcome
distribution of a universal circuit with input waits on the input `ρ` is that of the circuit. -/
theorem sum_recDistI_withWaits [DecidableEq Out] (A : UCirc Out)
    (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) (x : Out) :
    ∑ r' : A.C.L ⊕ A.C.Q → Bool, (if A.C.readout (fun l => r' (.inl l)) = x then
        recDistI (rebase (BS5Inj.waitC A.C) (Sum.elim (A.bas fun l => r' (.inl l))
          fun _ => false)) ρ 0 r' else 0) =
      ∑ r, if A.C.readout r = x then recDistI (rebase A.C (A.bas r)) ρ 0 r else 0 := by
  have e : ∀ r' : A.C.L ⊕ A.C.Q → Bool,
      (if A.C.readout (fun l => r' (.inl l)) = x then
        recDistI (rebase (BS5Inj.waitC A.C) (Sum.elim (A.bas fun l => r' (.inl l))
          fun _ => false)) ρ 0 r' else 0) =
      if ∀ q, r' (.inr q) = false then
        (if A.C.readout (fun l => r' (.inl l)) = x then
          recDistI (rebase A.C (A.bas fun l => r' (.inl l))) ρ 0 (fun l => r' (.inl l))
          else 0) else 0 := by
    intro r'
    rw [BS5Inj.recDistI_waitC A.C (A.bas fun l => r' (.inl l)) ρ r']
    split_ifs <;> rfl
  refine (Finset.sum_congr rfl fun r' _ => e r').trans ?_
  refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A.C.L A.C.Q Bool) _
    (fun p => if ∀ q, p.2 q = false then (if A.C.readout p.1 = x then
      recDistI (rebase A.C (A.bas p.1)) ρ 0 p.1 else 0) else 0) fun r' => rfl).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (0 : A.C.Q → Bool)]
  · simp
  · intro w _ hw
    have : ¬ ∀ q, w q = false := fun h => hw (funext fun q => h q)
    simp [this]
  · simp

/-- The Pauli operator of the faults on all the input waits is `X^x Z^z`, `x` and `z` the `X`
and `Z` parts of the faults. -/
theorem waitPauli_univ (A : UCirc Out) (G : A.withWaits.C.L → Fault) :
    waitPauli A.C G univ.toList = pmat (toF (waitX A G)) (toF (waitZ A G)) := by
  simp only [waitPauli, Finset.sum_map_toList, CSSTower.toF_single, Finset.univ_sum_single]
  rfl

/-- **Pauli faults on the input waits change the input**: if the faults `G` vanish outside the
input waits, the outcome distribution of the circuit with input waits on the pure input `ψ` is
the ideal outcome distribution on `X^x Z^z ψ`, `x` and `z` the `X` and `Z` parts of the
faults. -/
theorem faultLaw_withWaits [DecidableEq Out] (A : UCirc Out) {ψ : (A.C.Q → F2) → ℂ}
    (hψ : A.ρ = vecMulVec ψ (star ψ)) (G : A.withWaits.C.L → Fault)
    (hG : ∀ l, G (.inl l) = 0) (x : Out) :
    A.withWaits.faultLaw G x = ∑ r, if A.C.readout r = x then
      recDistI (rebase A.C (A.bas r))
        (vecMulVec (pmat (toF (waitX A G)) (toF (waitZ A G)) *ᵥ ψ)
          (star (pmat (toF (waitX A G)) (toF (waitZ A G)) *ᵥ ψ))) 0 r else 0 := by
  unfold UCirc.faultLaw
  have e : ∀ r' : A.C.L ⊕ A.C.Q → Bool,
      (if A.withWaits.C.readout r' = x then
        recDistI (rebase A.withWaits.C (A.withWaits.bas r')) A.withWaits.ρ G r' else 0) =
      if A.C.readout (fun l => r' (.inl l)) = x then
        recDistI (rebase (BS5Inj.waitC A.C) (Sum.elim (A.bas fun l => r' (.inl l))
          fun _ => false)) (waitPauli A.C G univ.toList * A.ρ * (waitPauli A.C G univ.toList)ᴴ)
          0 r' else 0 := by
    intro r'
    change (if A.C.readout (fun l => r' (.inl l)) = x then
      recDistI (rebase (BS5Inj.waitC A.C) (Sum.elim (A.bas fun l => r' (.inl l))
        fun _ => false)) A.ρ G r' else 0) = _
    rw [recDistI_waitC_fault A.C _ _ hG]
  refine (Finset.sum_congr rfl fun r' _ => e r').trans ?_
  refine (sum_recDistI_withWaits A _ x).trans ?_
  rw [waitPauli_univ, hψ, mul_vecMulVec_mul_conjTranspose]

/-- **Two-bit runs from points differing on prepared qubits have the same records**: if every
qubit on which `a` or `b` is `1` is prepared by its first location (or never used), the record of
the two-bit run from `(x + a, z + b)` is that from `(x, z)`. -/
theorem grecord_add_of_firstPrep (C : Circuit Out) {a b : C.Q → Bool}
    (h : ∀ q, a q = true ∨ b q = true → BS5Inj.FirstPrep C.prog q) (F : C.L → Fault)
    (x z : C.Q → Bool) (ω : C.L → Bool) :
    CSSInput.grecord C (x + a) (z + b) F ω = CSSInput.grecord C x z F ω := by
  have hfa : ∀ (y c : C.Q → Bool), (∀ q, c q = true → BS5Inj.FirstPrep C.prog q) →
      ∀ q, (y + c) q ≠ y q → BS5Inj.FirstPrep C.prog q := fun y c hc q hq =>
    hc q (by cases hcq : c q <;> simp_all)
  funext l
  simp only [CSSInput.grecord, CSSInput.grec, CSSInput.grun]
  rw [BS5Inj.run_fresh _ C.prog _ ω ⟨x + a, 0⟩ ⟨x, 0⟩ rfl
      (hfa x a fun q hq => h q (Or.inl hq)),
    BS5Inj.run_fresh _ C.prog _ ω ⟨z + b, 0⟩ ⟨z, 0⟩ rfl
      (hfa z b fun q hq => h q (Or.inr hq))]

/-- **Conjugating the input by a Pauli operator on prepared qubits does not change the records**:
if every qubit on which `X^a Z^b` acts is prepared by its first location (or never used), the
record distribution on `X^a Z^b ρ (X^a Z^b)†` is that on `ρ`, for all Pauli faults. -/
theorem recDistI_pmat_conj_of_firstPrep (C : Circuit Out) {a b : C.Q → Bool}
    (h : ∀ q, a q = true ∨ b q = true → BS5Inj.FirstPrep C.prog q)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (r : C.L → Bool) :
    recDistI C (pmat (toF a) (toF b) * ρ * (pmat (toF a) (toF b))ᴴ) F r = recDistI C ρ F r := by
  have hw : ∀ σ, recDistI C σ F r =
      (CSSInput.wtr C F (fun r' => if r' = r then 1 else 0) σ).re := by
    intro σ
    unfold recDistI CSSInput.wtr
    refine congrArg Complex.re (congrArg trace (Finset.sum_congr rfl fun m _ => ?_))
    by_cases hm : C.qrecord F m = r <;> simp [hm]
  have hpt : ∀ x z : C.Q → Bool,
      CSSInput.wtr C F (fun r' => if r' = r then 1 else 0) (CSSTower.ppoB (x + a) (z + b)) =
        CSSInput.wtr C F (fun r' => if r' = r then 1 else 0) (CSSTower.ppoB x z) := by
    intro x z
    simp only [CSSInput.wtr_ppoB, grecord_add_of_firstPrep C h]
  have hsum : pmat (toF a) (toF b) * ρ * (pmat (toF a) (toF b))ᴴ =
      ∑ x : C.Q → Bool, ∑ z : C.Q → Bool,
        CSSInput.ppCoef ρ x z • CSSTower.ppoB (x + a) (z + b) := by
    conv_lhs => rw [← CSSInput.sum_ppCoef_smul ρ]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      CSSTower.pmat_conj_ppoB]
  rw [hw, hw, hsum]
  refine congrArg Complex.re ?_
  conv_rhs => rw [← CSSInput.sum_ppCoef_smul ρ]
  rw [CSSInput.wtr_finsum, CSSInput.wtr_finsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [CSSInput.wtr_sum, CSSInput.wtr_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [hpt]

/-- **A Pauli operator on prepared qubits is harmless**: if every qubit on which `X^x Z^z` acts
is prepared by its first location (or never used), the distribution of the records on the
input `X^x Z^z v` is that on `v`. -/
theorem recDistI_pauli_firstPrep (C : Circuit Out) (x z : C.Q → Bool)
    (h : ∀ q, x q = true ∨ z q = true → BS5Inj.FirstPrep C.prog q) (v : (C.Q → F2) → ℂ)
    (r : C.L → Bool) :
    recDistI C (vecMulVec (pmat (toF x) (toF z) *ᵥ v) (star (pmat (toF x) (toF z) *ᵥ v))) 0 r =
      recDistI C (vecMulVec v (star v)) 0 r := by
  rw [← mul_vecMulVec_mul_conjTranspose]
  exact recDistI_pmat_conj_of_firstPrep C h _ 0 r

/-- The input waits keep the `CNOT`s on neighbours of the line. -/
theorem lineNN_withWaits (A : UCirc Out) {N : ℕ} (e : A.C.Q ≃ Fin N)
    (h : CSSLine.LineNN e A.C.prog) : CSSLine.LineNN e A.withWaits.C.prog := by
  intro x hx a b hab hx2
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    cases hx2
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h y hy a b hab hx2

end BS5Fac
