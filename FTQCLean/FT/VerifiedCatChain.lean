/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat
import FTQCLean.FT.HilbertCatPreparation

/-!
# Verified cat states with any number of faults, and Lemma 13.5 for every `t`

`FTQCLean.FT.HilbertCatPreparation` proves equation (12.6) in Hilbert space for an abstract cat
encoder: after `t` rounds of the parity checks of Figure 12.4, the accepted state lies in the
error space `(catStab (n + 1)).errorSpace s` of the cat stabilizer code, where `s ≤ t` is the
number of faulty locations. The cat-state rounds of Lemma 13.5
(`StabCode.Frame.catRounds_knill_isFTMeas`, `StabCode.Frame.catRounds_isFTPrep`) instead assume
that the cat state of round `i` passes the `sc i`-filter of the cat code
(`hγ : γ i ∈ filterSpace (catCode ι) (sc i)`). `FTQCLean.FT.VerifiedCat` discharges `hγ` only
for `s ≤ 1`. This file closes the gap for every number of faults.

## The model

* The encoder of Figure 12.3a on `n + 1` qubits (`chainPrep`): `|0⟩ + |1⟩` on qubit `0`, `|0⟩`
  elsewhere, then the `CNOT` chain `(0, 1), (1, 2), …, (n - 1, n)`. It is a `LocGadget` with one
  location per qubit preparation and one per `CNOT`, each followed by an arbitrary operator.
* A branch of the verified preparation (`VerCat`): arbitrary fault operators on the encoder and on
  the four locations of every parity check of `tv` rounds. Each check measures an adjacent pair
  and is post-selected on even parity. The accepted state is `VerCat.state`.
* Its fault count (`VerCat.faults`) is the number of faulty locations when it is at most `tv`.
  Otherwise it is at least `n + 1`, and the `n + 1`-filter of the cat code is everything. With
  `tv = t` the count is exact whenever the total number of faults is at most `t`, which is the
  only regime in which the fault-tolerance properties say anything.

## Main results

* `VerifiedCatChain.errorSpace_catStab_le_filterSpace`: the error space of the cat stabilizer
  code lies in the filter of the cat code. This is the bridge from equation (12.6) to `hγ`.
* `VerifiedCatChain.chainPrep_realizesPrep`: every Pauli branch of the Hilbert encoder is a
  multiple of the cat state, with the Pauli frame of a branch of the frame encoder `chainEnc`
  with at most as many faults. This is the hypothesis of `verifiedCat_hilbert_mem_errorSpace`.
* `VerifiedCatChain.VerCat.mem_filterSpace`: **every branch of the verified cat preparation, with
  any number of faults, passes the filter of the cat code for its number of faults.**
* `VerifiedCatChain.reindexVec_mem_filterSpace`: relabelling the cat qubits preserves the filters,
  so verified cats on `Fin (m + 1)` serve any block `ι ≃ Fin (m + 1)`.
* `VerifiedCatChain.catRounds_knill_isFTMeas`, `VerifiedCatChain.catRounds_isFTPrep`:
  **Lemma 13.5 for every stabilizer code and every `t`, with verified cat states**, so no
  hypothesis on the cat states remains.
* `VerifiedCatChain.VerCat.twoFaults`, `VerifiedCatChain.VerCat.faults_twoFaults`: a concrete
  seven-qubit branch with two faults (one in the encoder, one in a check), so the theorems apply
  with `s ≥ 2`.

## Restrictions

* The parity checks are those of Figure 12.4: `t` rounds of the `n` adjacent pairs, as in
  `FTQCLean.FT.HilbertCatPreparation`.
* The cat-state rounds are those of `FTQCLean.FT.HilbertCliffordMeasurement`: the measured
  operator is a transversal product `⨂ W i` of involutions, one cat qubit per data qubit.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.1.3 (Figures 12.3a
  and 12.4, equation (12.6)), Lemma 13.5, Corollary 10.2.
-/

open Finset Matrix QCode CliffordCat

namespace VerifiedCatChain

open PauliFrame PauliFrame.CatMeasCircuit PauliFrame.CatPrepCircuit PauliFrame.ECCircuit
  PauliFrame.MeasCircuit

/-! ### From the error spaces of the cat stabilizer to the filters of the cat code -/

section Bridge

variable {n : ℕ}

theorem zero_ne_one_fin : (0 : Fin (n + 1) → F2) ≠ 1 := fun h => by
  simpa using congrFun h 0

theorem catVec_ne_zero : catVec (Fin (n + 1)) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [catVec] at h0

/-- **The code space of the cat stabilizer is spanned by the cat state.** -/
theorem mem_catCode_of_mem_codeSpace {ψ : (Fin (n + 1) → F2) → ℂ}
    (hψ : ψ ∈ (Gadget.catStab (n + 1)).codeSpace) : ψ ∈ catCode (Fin (n + 1)) := by
  set V := (Gadget.catStab (n + 1)).codeSpace
  have hv : (⟨catVec (Fin (n + 1)), catVec_mem_codeSpace⟩ : V) ≠ 0 := fun h =>
    catVec_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv).mp
    (Gadget.finrank_codeSpace_catStab (n + 1)) ⟨ψ, hψ⟩
  have hc' : c • catVec (Fin (n + 1)) = ψ := congrArg Subtype.val hc
  rw [← hc']
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

/-- **The bridge from error spaces to filters** (Gottesman, Definition 10.7): a state with at
most `s` Pauli errors on the cat state lies in the `s`-filter of the cat code. -/
theorem errorSpace_catStab_le_filterSpace (s : ℕ) :
    (Gadget.catStab (n + 1)).errorSpace s ≤
      filterSpace (X := fun _ : Fin (n + 1) => F2) (catCode (Fin (n + 1))) s := by
  rw [StabCode.errorSpace, Submodule.span_le]
  rintro _ ⟨E, hE, ψ, hψ, rfl⟩
  exact mulVec_mem_filterSpace ((Pauli.isSupportedOn_toMatrix E).mem_weightAtMostOperators hE)
    (mem_catCode_of_mem_codeSpace hψ)

/-- **Every state passes the `s`-filter of the cat code once `s` reaches the number of cat
qubits.** -/
theorem filterSpace_catCode_eq_top {s : ℕ} (hs : n + 1 ≤ s) :
    filterSpace (X := fun _ : Fin (n + 1) => F2) (catCode (Fin (n + 1))) s = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  set E : Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ :=
    Matrix.of fun x y => if y = 0 then v x else 0
  have hE : E ∈ ManyBody.weightAtMostOperators (fun _ : Fin (n + 1) => F2) s :=
    (ManyBody.isSupportedOn_univ E).mem_weightAtMostOperators (by simpa using hs)
  have hEv : E *ᵥ catVec (Fin (n + 1)) = v := by
    funext x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
    · simp [E, catVec]
    · intro y _ hy
      simp [E, hy]
    · simp
  rw [← hEv]
  exact mulVec_mem_filterSpace hE (Submodule.mem_span_singleton_self _)

end Bridge

/-! ### The encoder of Figure 12.3a as a circuit with locations -/

section Descending

variable {M : Type*} [Monoid M]

/-- The descending product `f (k - 1) ⋯ f 1 f 0` (the first factor acts first). -/
def descProd (f : ℕ → M) : ℕ → M
  | 0 => 1
  | k + 1 => f k * descProd f k

theorem prod_ofFn_rev (f : ℕ → M) :
    ∀ k, (List.ofFn fun i : Fin k => f (Fin.rev i).val).prod = descProd f k
  | 0 => rfl
  | k + 1 => by
    rw [List.ofFn_succ, List.prod_cons, descProd, ← prod_ofFn_rev f k]
    congr 2
    refine List.ofFn_inj.mpr (funext fun i => ?_)
    congr 1
    simp only [Fin.val_rev, Fin.val_succ]
    omega

end Descending

section Chain

variable (n : ℕ)

/-- **The locations of the encoder of Figure 12.3a**: the preparation of each of the `n + 1`
qubits (`inl k`) and the `CNOT (k → k + 1)` (`inr k`). -/
abbrev ChainLoc := Fin (n + 1) ⊕ Fin n

/-- The qubits of a location of the encoder. -/
def chainSupp : ChainLoc n → Finset (Fin (n + 1))
  | Sum.inl k => {k}
  | Sum.inr j => {j.castSucc, j.succ}

/-- The gate of step `k` of the chain: `CNOT (k → k + 1)` for `k < n`. -/
noncomputable def gateM (k : ℕ) : Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ :=
  if h : k < n then cnotM (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ else 1

/-- The fault operator after step `k` of the chain. -/
def faultAt {A : Type*} [One A] (N : Fin n → A) (k : ℕ) : A :=
  if h : k < n then N ⟨k, h⟩ else 1

/-- The initial state `|+⟩|0 … 0⟩` (unnormalized): `|0 … 0⟩ + |1 0 … 0⟩`. -/
noncomputable def initVec : (Fin (n + 1) → F2) → ℂ :=
  Pi.single 0 1 + Pi.single (Pi.single 0 1) 1

/-- The `CNOT` chain with its fault operators, as a multilinear map of the fault operators:
`N ↦ N_{n-1} CNOT_{n-1} ⋯ N_0 CNOT_0`. -/
noncomputable def gatesML :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ)
      (Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ) :=
  ((MultilinearMap.mkPiAlgebraFin ℂ n _).compLinearMap
    fun j => LinearMap.mulRight ℂ (gateM n (Fin.rev j).val)).domDomCongr Fin.revPerm

theorem gatesML_apply (N : Fin n → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ) :
    gatesML n N = descProd (fun k => faultAt n N k * gateM n k) n := by
  rw [← prod_ofFn_rev]
  change (List.ofFn fun j => N (Fin.revPerm j) * gateM n (Fin.rev j).val).prod = _
  congr 1
  refine List.ofFn_inj.mpr (funext fun j => ?_)
  rw [faultAt, dite_eq_left (Fin.rev j).isLt, Fin.revPerm_apply]

/-- **The non-fault-tolerant cat encoder of Figure 12.3a as a circuit with locations**: prepare
`|+⟩` on qubit `0` and `|0⟩` on the others, each followed by a fault location on its qubit, then
the chain `CNOT (0 → 1), …, CNOT (n - 1 → n)`, each followed by a fault location on its two
qubits. -/
noncomputable def chainPrep : LocGadget (Fin (n + 1)) (ChainLoc n) ((Fin (n + 1) → F2) → ℂ) where
  supp := chainSupp n
  eval := mlSumElim (mulVecBil (X := Fin (n + 1) → F2)).flip
    ((applyLin (initVec n)).compMultilinearMap (prodML (Fin (n + 1)) _)) (gatesML n)

theorem chainPrep_eval (N : ChainLoc n → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ) :
    (chainPrep n).eval N = descProd (fun k => faultAt n (fun j => N (Sum.inr j)) k * gateM n k) n
      *ᵥ (prodML (Fin (n + 1)) _ (fun k => N (Sum.inl k)) *ᵥ initVec n) := by
  change gatesML n _ *ᵥ _ = _
  rw [gatesML_apply]
  rfl

/-! #### The fault-free chain -/

/-- The string `1 … 1 0 … 0` with ones on the qubits `0, …, k`. -/
def onesUpTo (k : ℕ) : Fin (n + 1) → F2 := fun i => if i.val ≤ k then 1 else 0

theorem single_comp_cnotQ {c g : Fin (n + 1)} (h : c ≠ g) (y : Fin (n + 1) → F2) :
    (Pi.single y (1 : ℂ) : (Fin (n + 1) → F2) → ℂ) ∘ cnotQ c g = Pi.single (cnotQ c g y) 1 := by
  funext x
  simp only [Function.comp_apply, Pi.single_apply]
  congr 1
  exact propext ⟨fun hx => by rw [← hx, cnotQ_cnotQ h], fun hx => by rw [hx, cnotQ_cnotQ h]⟩

theorem descProd_gateM_initVec : ∀ k ≤ n,
    descProd (gateM n) k *ᵥ initVec n = Pi.single 0 1 + Pi.single (onesUpTo n k) 1
  | 0, _ => by
    rw [descProd, Matrix.one_mulVec, initVec]
    congr 2
    funext i
    simp only [onesUpTo, Nat.le_zero, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
  | k + 1, hk => by
    rw [descProd, ← Matrix.mulVec_mulVec, descProd_gateM_initVec k (by omega), gateM,
      dite_eq_left (show k < n by omega), cnotM, permMat_mulVec]
    have hne : (⟨k, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, by omega⟩ := fun h => by
      simp [Fin.ext_iff] at h
    rw [Pi.add_def]
    change (Pi.single (0 : Fin (n + 1) → F2) (1 : ℂ)) ∘ _ +
      (Pi.single (onesUpTo n k) (1 : ℂ)) ∘ _ = _
    rw [single_comp_cnotQ n hne, single_comp_cnotQ n hne]
    congr 2
    · funext i
      simp [cnotQ]
    · funext i
      simp only [cnotQ, onesUpTo, Pi.add_apply, Pi.single_apply, Fin.ext_iff, le_refl,
        ite_true]
      split_ifs <;> first | rfl | omega

/-- **The fault-free encoder prepares the cat state**. -/
theorem descProd_gateM_initVec_eq_catVec :
    descProd (gateM n) n *ᵥ initVec n = catVec (Fin (n + 1)) := by
  rw [descProd_gateM_initVec n n le_rfl, catVec]
  congr 2
  funext i
  simp [onesUpTo, Nat.le_of_lt_succ i.isLt]

/-! #### Pauli branches of the encoder realize the frame encoder -/

section PauliBranch

variable {n}

/-- The conjugation of a Pauli operator by the gate of step `k`. -/
def cnotAt (k : ℕ) (P : Pauli (Fin (n + 1))) : Pauli (Fin (n + 1)) :=
  if h : k < n then cnotConjQ (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ P else P

/-- The Pauli operator `E` before the chain pushed through its first `k` steps, together with the
faults `P` of the steps. -/
def pushP (P : Fin n → Pauli (Fin (n + 1))) (E : Pauli (Fin (n + 1))) : ℕ → Pauli (Fin (n + 1))
  | 0 => E
  | k + 1 => faultAt n P k * cnotAt k (pushP P E k)

theorem faultAt_toMatrix (P : Fin n → Pauli (Fin (n + 1))) (k : ℕ) :
    faultAt n (fun j => Pauli.toMatrix (P j)) k = Pauli.toMatrix (faultAt n P k) := by
  unfold faultAt
  split_ifs
  · rfl
  · rw [map_one]

theorem gateM_mulVec_toMatrix (k : ℕ) (Q : Pauli (Fin (n + 1)))
    (f : (Fin (n + 1) → F2) → ℂ) :
    gateM n k *ᵥ (Pauli.toMatrix Q *ᵥ f) = Pauli.toMatrix (cnotAt k Q) *ᵥ (gateM n k *ᵥ f) := by
  unfold gateM cnotAt
  split_ifs with h
  · exact cnotM_mulVec_toMatrix (fun h' => by simp [Fin.ext_iff] at h') Q f
  · rw [Matrix.one_mulVec, Matrix.one_mulVec]

/-- **Pushing a Pauli error through the faulty chain.** -/
theorem descProd_push (P : Fin n → Pauli (Fin (n + 1))) (E : Pauli (Fin (n + 1)))
    (χ : (Fin (n + 1) → F2) → ℂ) : ∀ k,
    descProd (fun k => faultAt n (fun j => Pauli.toMatrix (P j)) k * gateM n k) k *ᵥ
        (Pauli.toMatrix E *ᵥ χ) =
      Pauli.toMatrix (pushP P E k) *ᵥ (descProd (gateM n) k *ᵥ χ)
  | 0 => by simp [descProd, pushP]
  | k + 1 => by
    rw [descProd, descProd, ← Matrix.mulVec_mulVec, descProd_push P E χ k,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gateM_mulVec_toMatrix, faultAt_toMatrix,
      Matrix.mulVec_mulVec, ← map_mul]
    rfl

theorem toSymp_cnotAt (k : ℕ) (Q : Pauli (Fin (n + 1))) :
    (cnotAt k Q).toSymp = chainStep n k Q.toSymp := by
  unfold cnotAt chainStep
  split_ifs <;> rfl

/-- The frame faults of a Pauli branch of the encoder: the components of the Pauli fault of each
location on its qubits. -/
def toFaults (Pf : ChainLoc n → Pauli (Fin (n + 1))) : ChainFaults n where
  prep k := ((Pf (Sum.inl k)).x k, (Pf (Sum.inl k)).z k)
  gate j := (((Pf (Sum.inr j)).x j.castSucc, (Pf (Sum.inr j)).z j.castSucc),
    ((Pf (Sum.inr j)).x j.succ, (Pf (Sum.inr j)).z j.succ))

theorem toSymp_of_support_subset_single {Q : Pauli (Fin (n + 1))} {a : Fin (n + 1)}
    (h : Q.support ⊆ {a}) : Q.toSymp = pt a (Q.x a, Q.z a) := by
  have h0 : ∀ i, i ≠ a → Q.x i = 0 ∧ Q.z i = 0 := fun i hi => by
    by_contra hc
    have : i ∈ Q.support := by
      rw [GenPauli.mem_support]
      tauto
    exact hi (Finset.mem_singleton.mp (h this))
  apply Symp.ext_xz <;> funext i
  · rw [x_pt]
    split_ifs with hi
    · rw [hi]; rfl
    · exact (h0 i hi).1
  · rw [z_pt]
    split_ifs with hi
    · rw [hi]; rfl
    · exact (h0 i hi).2

theorem toSymp_of_support_subset_pair {Q : Pauli (Fin (n + 1))} {a b : Fin (n + 1)}
    (hab : a ≠ b) (h : Q.support ⊆ {a, b}) :
    Q.toSymp = pt a (Q.x a, Q.z a) + pt b (Q.x b, Q.z b) := by
  have h0 : ∀ i, i ≠ a → i ≠ b → Q.x i = 0 ∧ Q.z i = 0 := fun i ha hb => by
    by_contra hc
    have : i ∈ Q.support := by
      rw [GenPauli.mem_support]
      tauto
    rcases Finset.mem_insert.mp (h this) with h' | h'
    · exact ha h'
    · exact hb (Finset.mem_singleton.mp h')
  apply Symp.ext_xz <;> funext i
  · simp only [map_add, Pi.add_apply, x_pt, GenPauli.x_toSymp]
    by_cases ha : i = a
    · subst ha
      simp [hab]
    · by_cases hb : i = b
      · subst hb
        simp [ha]
      · simp [ha, hb, (h0 i ha hb).1]
  · simp only [map_add, Pi.add_apply, z_pt, GenPauli.z_toSymp]
    by_cases ha : i = a
    · subst ha
      simp [hab]
    · by_cases hb : i = b
      · subst hb
        simp [ha]
      · simp [ha, hb, (h0 i ha hb).2]

theorem toSymp_list_prod (L : List (Pauli (Fin (n + 1)))) :
    L.prod.toSymp = (L.map GenPauli.toSymp).sum := by
  induction L with
  | nil => simp
  | cons P L ih => rw [List.prod_cons, GenPauli.toSymp_mul, ih, List.map_cons, List.sum_cons]

theorem toSymp_lprod {L : Type*} [Fintype L] (P : L → Pauli (Fin (n + 1))) :
    (lprod P).toSymp = ∑ l, (P l).toSymp := by
  rw [lprod, toSymp_list_prod, List.map_ofFn, List.sum_ofFn]
  exact (Fintype.equivFin L).symm.sum_comp (fun l => (P l).toSymp)

variable {Ψ : Finset (ChainLoc n)} {Pf : ChainLoc n → Pauli (Fin (n + 1))}

theorem support_subset (hPf : (chainPrep n).IsPauliFault Ψ Pf) (l : ChainLoc n) :
    (Pf l).support ⊆ chainSupp n l := by
  by_cases hl : l ∈ Ψ
  · exact hPf.1 l hl
  · rw [hPf.2 l hl]
    intro i hi
    simp [GenPauli.mem_support] at hi

theorem toSymp_prep (hPf : (chainPrep n).IsPauliFault Ψ Pf) (k : Fin (n + 1)) :
    (Pf (Sum.inl k)).toSymp = pt k ((toFaults Pf).prep k) :=
  toSymp_of_support_subset_single (support_subset hPf (Sum.inl k))

theorem toSymp_faultAt (hPf : (chainPrep n).IsPauliFault Ψ Pf) (k : ℕ) :
    (faultAt n (fun j => Pf (Sum.inr j)) k).toSymp = gateFault n k (toFaults Pf) := by
  unfold faultAt gateFault
  split_ifs with h
  · exact toSymp_of_support_subset_pair (fun h' => by simp [Fin.ext_iff] at h')
      (support_subset hPf (Sum.inr ⟨k, h⟩))
  · exact GenPauli.toSymp_one

theorem toSymp_pushP (hPf : (chainPrep n).IsPauliFault Ψ Pf) : ∀ k,
    (pushP (fun j => Pf (Sum.inr j)) (lprod fun k => Pf (Sum.inl k)) k).toSymp =
      chainFrame (toFaults Pf) k
  | 0 => by
    rw [pushP, toSymp_lprod, chainFrame]
    exact Finset.sum_congr rfl fun k _ => toSymp_prep hPf k
  | k + 1 => by
    rw [pushP, GenPauli.toSymp_mul, toSymp_cnotAt, toSymp_pushP hPf k, toSymp_faultAt hPf]
    exact add_comm _ _

/-- The faults of the frame branch of a Pauli branch are at most the faulty locations. -/
theorem faults_toFaults_le (hPf : (chainPrep n).IsPauliFault Ψ Pf) :
    (chainEnc n).faults (toFaults Pf) ≤ Ψ.card := by
  change #{k | (toFaults Pf).prep k ≠ 0} + #{j | (toFaults Pf).gate j ≠ 0} ≤ Ψ.card
  have h1 : ∀ k, (toFaults Pf).prep k ≠ 0 → Sum.inl k ∈ Ψ := fun k hk => by
    by_contra hl
    refine hk ?_
    simp [toFaults, hPf.2 _ hl]
  have h2 : ∀ j, (toFaults Pf).gate j ≠ 0 → Sum.inr j ∈ Ψ := fun j hj => by
    by_contra hl
    refine hj ?_
    simp [toFaults, hPf.2 _ hl]
  set A := (univ.filter fun k => (toFaults Pf).prep k ≠ 0).map Function.Embedding.inl
  set B := (univ.filter fun j => (toFaults Pf).gate j ≠ 0).map Function.Embedding.inr
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hA hB
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨b, -, hb⟩ := Finset.mem_map.mp hB
    exact Sum.inr_ne_inl hb
  have hsub : A ∪ B ⊆ Ψ := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact h1 a (Finset.mem_filter.mp ha).2
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
      exact h2 b (Finset.mem_filter.mp hb).2
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at this
  exact this

/-- **The Pauli branches of the encoder of Figure 12.3a realize the frame encoder `chainEnc`**
(Gottesman, Section 12.1.3): a Pauli branch on the fault path `Ψ` is a multiple of the cat state
with the Pauli frame of a branch of `chainEnc` with at most `#Ψ` faults. -/
theorem chainPrep_realizesPrep (hPf : (chainPrep n).IsPauliFault Ψ Pf) :
    RealizesPrep (chainEnc n) Ψ.card (catVec (Fin (n + 1))) ((chainPrep n).pauliBranch Pf) := by
  set E := pushP (fun j => Pf (Sum.inr j)) (lprod fun k => Pf (Sum.inl k)) n
  obtain ⟨c, hc⟩ := toMatrix_eq_smul_ofSymp E
  refine ⟨toFaults Pf, faults_toFaults_le hPf, c, ?_⟩
  rw [LocGadget.pauliBranch, chainPrep_eval, prodML_toMatrix_lprod, descProd_push,
    descProd_gateM_initVec_eq_catVec, hc, Matrix.smul_mulVec]
  change _ = c • frameState (chainFrame (toFaults Pf) n) _
  rw [frameState, ← toSymp_pushP hPf n]

/-- The fault-free branch of the frame encoder. -/
def noFaults : ChainFaults n := ⟨0, 0⟩

theorem chainEnc_faults_noFaults : (chainEnc n).faults noFaults = 0 := by
  change #{k | (0 : Fin (n + 1) → F2 × F2) k ≠ 0} + #{j | (0 : Fin n → _) j ≠ 0} = 0
  simp

end PauliBranch

end Chain

/-! ### The verified cat state with any number of faults -/

section Verified

variable (n : ℕ)

/-- **A Kraus branch of the verified cat preparation** of Section 12.1.3 on `n + 1` qubits: fault
operators on the locations of the encoder of Figure 12.3a (`chainPrep`) and on the four locations
(ancilla preparation, two `CNOT`s, measurement) of every parity check of Figure 12.4. The checks
of round `i` test the adjacent pairs `(j, j + 1)` in turn, each post-selected on even parity. -/
structure VerCat where
  /-- The faulty locations of the encoder. -/
  Ψe : Finset (ChainLoc n)
  /-- The fault operators of the encoder. -/
  Ne : ChainLoc n → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ
  hNe : (chainPrep n).IsFaultFamily Ψe Ne
  /-- The faulty locations of the check `j` of round `i`. -/
  Φ : ℕ → ℕ → Finset ParLoc
  /-- The fault operators of the check `j` of round `i`. -/
  N : ℕ → ℕ → ParLoc → Matrix (Fin (n + 1) ⊕ Unit → F2) (Fin (n + 1) ⊕ Unit → F2) ℂ
  hN : ∀ i j, (parityCircuit (chainLo n j) (chainHi n j) 0).IsFaultFamily (Φ i j) (N i j)

variable {n}

/-- The accepted (unnormalized) cat state of a branch with `tv` rounds of checks. -/
noncomputable def VerCat.state (b : VerCat n) (tv : ℕ) : (Fin (n + 1) → F2) → ℂ :=
  allApply n (fun i j => (parityCircuit (chainLo n j) (chainHi n j) 0).eval (b.N i j))
    ((chainPrep n).eval b.Ne) tv

/-- The number of faulty locations of a branch with `tv` rounds of checks. -/
def VerCat.count (b : VerCat n) (tv : ℕ) : ℕ :=
  b.Ψe.card + ∑ i ∈ range tv, ∑ j ∈ range n, (b.Φ i j).card

/-- The number of faults charged to a branch: its number of faulty locations when the
verification can handle them (`≤ tv`), and at least `n + 1` otherwise. -/
def VerCat.faults (b : VerCat n) (tv : ℕ) : ℕ :=
  if b.count tv ≤ tv then b.count tv else max (b.count tv) (n + 1)

theorem VerCat.count_le_faults (b : VerCat n) (tv : ℕ) : b.count tv ≤ b.faults tv := by
  unfold VerCat.faults
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem VerCat.faults_eq_count {b : VerCat n} {tv : ℕ} (h : b.count tv ≤ tv) :
    b.faults tv = b.count tv := by
  rw [VerCat.faults, ite_eq_left h]

/-- **Equation (12.6) in Hilbert space for the verified cat with the encoder of Figure 12.3a**:
with `s ≤ tv` faulty locations in the encoder and the `tv` rounds of checks, the accepted state is
the cat state with an error on at most `s` cat qubits (the `s`-filter of the cat code). -/
theorem VerCat.state_mem_errorSpace {b : VerCat n} {tv : ℕ} (h : b.count tv ≤ tv) :
    b.state tv ∈ (Gadget.catStab (n + 1)).errorSpace (b.count tv) :=
  verifiedCat_hilbert_mem_errorSpace (chainPrep n) (fun _ _ hPf => chainPrep_realizesPrep hPf)
    (fun _ h => chainEnc_mem_catHat h) chainEnc_faults_noFaults
    (chainEnc_out_of_faults_eq_zero chainEnc_faults_noFaults) tv b.Ψe b.Ne b.hNe b.Φ b.N b.hN h

/-- **The verified cat state passes the filter of the cat code for its number of faults**, for
every branch with any number of faults: the hypothesis `hγ` of the cat rounds of Lemma 13.5. -/
theorem VerCat.mem_filterSpace (b : VerCat n) (tv : ℕ) :
    b.state tv ∈ filterSpace (X := fun _ : Fin (n + 1) => F2) (catCode (Fin (n + 1)))
      (b.faults tv) := by
  by_cases h : b.count tv ≤ tv
  · rw [VerCat.faults_eq_count h]
    exact errorSpace_catStab_le_filterSpace _ (VerCat.state_mem_errorSpace h)
  · rw [filterSpace_catCode_eq_top (by unfold VerCat.faults; rw [ite_eq_right h]; omega)]
    exact Submodule.mem_top

/-- The fault-free branch: the identity at every location. -/
noncomputable def VerCat.none (n : ℕ) : VerCat n where
  Ψe := ∅
  Ne _ := 1
  hNe := ⟨fun l hl => absurd hl (Finset.notMem_empty l),
    fun _ _ => Submodule.mem_span_singleton_self 1⟩
  Φ _ _ := ∅
  N _ _ _ := 1
  hN _ _ := ⟨fun l hl => absurd hl (Finset.notMem_empty l),
    fun _ _ => Submodule.mem_span_singleton_self 1⟩

theorem VerCat.faults_none (tv : ℕ) : (VerCat.none n).faults tv = 0 := by
  have h : (VerCat.none n).count tv = 0 := by simp [VerCat.count, VerCat.none]
  rw [VerCat.faults_eq_count (by omega), h]

/-- **A two-fault branch of the verified `7`-qubit cat state**: an arbitrary operator after the
preparation of qubit `3` and an arbitrary operator on the two qubits of `CNOT (1 → 2)`. With two
rounds of checks it is charged exactly its two faults. -/
noncomputable def VerCat.twoFaults : VerCat 6 where
  Ψe := {Sum.inl 3, Sum.inr 1}
  Ne l := if l = Sum.inl 3 then
      Matrix.piKronecker fun i => if i ∈ ({3} : Finset (Fin 7)) then Matrix.of fun _ _ => 1 else 1
    else if l = Sum.inr 1 then
      Matrix.piKronecker fun i => if i ∈ ({1, 2} : Finset (Fin 7)) then Matrix.of fun _ _ => 1 else
          1
    else 1
  hNe := by
    refine ⟨fun l hl => ?_, fun l hl => ?_⟩
    · have h3 : (chainPrep 6).supp (Sum.inl 3) = {3} := rfl
      have h12 : (chainPrep 6).supp (Sum.inr 1) = {1, 2} := by decide
      rcases Finset.mem_insert.mp hl with rfl | hl
      · rw [h3]
        simpa using (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ ({3} : Finset (Fin 7))
            then _ else 1) ({3} : Finset (Fin 7)) from
            ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
      · rw [Finset.mem_singleton.mp hl, h12]
        simpa using (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ ({1, 2} : Finset
            (Fin 7)) then _ else 1) ({1, 2} : Finset (Fin 7)) from
            ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
    · have h1 : l ≠ Sum.inl 3 := fun h => hl (by simp [h])
      have h2 : l ≠ Sum.inr 1 := fun h => hl (by simp [h])
      simp only [h1, h2, ↓reduceIte]
      exact Submodule.mem_span_singleton_self 1
  Φ _ _ := ∅
  N _ _ _ := 1
  hN _ _ := ⟨fun l hl => absurd hl (Finset.notMem_empty l),
    fun _ _ => Submodule.mem_span_singleton_self 1⟩

theorem VerCat.faults_twoFaults : VerCat.twoFaults.faults 2 = 2 := by
  have h : VerCat.twoFaults.count 2 = 2 := by
    simp [VerCat.count, VerCat.twoFaults]
  rw [VerCat.faults_eq_count (by omega), h]

end Verified

/-! ### Relabelling the cat qubits -/

section Reindex

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- A state of the cat qubits `κ` read on the qubits `ι` through `e : κ ≃ ι` (cat qubit `k`
becomes qubit `e k`). -/
def reindexVec (e : κ ≃ ι) (γ : (κ → F2) → ℂ) : (ι → F2) → ℂ := fun x => γ (x ∘ e)

/-- `reindexVec` as a linear map. -/
def reindexLin (e : κ ≃ ι) : ((κ → F2) → ℂ) →ₗ[ℂ] ((ι → F2) → ℂ) where
  toFun := reindexVec e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reindexVec_catVec (e : κ ≃ ι) : reindexVec e (catVec κ) = catVec ι := by
  funext x
  have h0 : x ∘ e = 0 ↔ x = 0 := ⟨fun h => funext fun i => by
    simpa using congrFun h (e.symm i), fun h => by rw [h]; rfl⟩
  have h1 : x ∘ e = 1 ↔ x = 1 := ⟨fun h => funext fun i => by
    simpa using congrFun h (e.symm i), fun h => by rw [h]; rfl⟩
  simp only [reindexVec, catVec, Pi.add_apply, Pi.single_apply, h0, h1]

theorem reindexVec_mulVec (e : κ ≃ ι) (E : Matrix (κ → F2) (κ → F2) ℂ) (ψ : (κ → F2) → ℂ) :
    reindexVec e (E *ᵥ ψ) =
      E.submatrix (· ∘ e) (· ∘ e) *ᵥ reindexVec e ψ := by
  funext x
  simp only [reindexVec, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl F2)).symm _ _ fun y => by
    simp [Equiv.arrowCongr]).symm

/-- **Relabelling the cat qubits preserves the filters of the cat code.** -/
theorem reindexVec_mem_filterSpace (e : κ ≃ ι) {s : ℕ} {γ : (κ → F2) → ℂ}
    (h : γ ∈ filterSpace (X := fun _ : κ => F2) (catCode κ) s) :
    reindexVec e γ ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) s := by
  change γ ∈ (filterSpace (X := fun _ : ι => F2) (catCode ι) s).comap (reindexLin e)
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨E, hE, ψ, hψ, rfl⟩
  change reindexVec e (E *ᵥ ψ) ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) s
  rw [reindexVec_mulVec]
  refine mulVec_mem_filterSpace ?_ ?_
  · have hle : ManyBody.weightAtMostOperators (fun _ : κ => F2) s ≤ (ManyBody.weightAtMostOperators
      (fun _ : ι => F2) s).comap
        ({ toFun := fun A : Matrix (κ → F2) (κ → F2) ℂ => A.submatrix (· ∘ e) (· ∘ e)
           map_add' := fun A B => by rw [Matrix.submatrix_add]; rfl
           map_smul' := fun c A => by ext; simp } :
          Matrix (κ → F2) (κ → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ) := by
      refine iSup_le fun S A hA => ?_
      exact (ManyBody.IsSupportedOn.submatrix_equiv hA e).mem_weightAtMostOperators
        (by rw [Finset.card_map]; exact S.property)
    exact hle hE
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hψ
    change reindexLin e (c • catVec κ) ∈ catCode ι
    rw [map_smul]
    exact Submodule.smul_mem _ c (by
      change reindexVec e (catVec κ) ∈ catCode ι
      rw [reindexVec_catVec]
      exact Submodule.mem_span_singleton_self _)

end Reindex

/-! ### Lemma 13.5 with verified cat states, for every `t` -/

section Lemma135

open PauliFrame.ECCircuit

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {m : ℕ}

/-- **Lemma 13.5 (measurement form) with Knill EC and verified cat states, for every stabilizer
code and every `t`** (Gottesman, Lemma 13.5 and Section 12.1.3). The cat state of round `i` is
the accepted output of a Kraus branch `cb i` of the verified preparation (the encoder of
Figure 12.3a and `t` rounds of the parity checks of Figure 12.4, arbitrary faults everywhere),
read on the qubits of the block through `e`; its faults are counted in the total. No hypothesis on
the cat states remains. -/
theorem catRounds_knill_isFTMeas {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKronecker W * F.encoderMatrix z = F.encoderMatrix z * Ubar)
    (e : Fin (m + 1) ≃ ι) (cb : ℕ → VerCat m)
    {T T' : ℕ → Finset ι} {G : ℕ → ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → ι → Matrix F2 F2 ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (mm : ℕ → ι → F2) (mx mz : ℕ → ι → F2)
    {Φ : ℕ → Finset (KnillLoc ι (Fin 2 × ι))} {A : ℕ → KnillLoc ι (Fin 2 × ι) → Type*}
    {K : ∀ j l, A j l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : ∀ j, (knillCircuit (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) (idealPrep (bellState S)) (mx j) (mz j)).IsKrausFault
        (Φ j) (K j)) (a : ∀ j l, A j l) :
    (F.toIdealDecoder z hMin hd).IsFTMeas
      (logProj Ubar (majority (2 * t + 1) fun i => ∑ j, mm i j))
      (repProd (fun i => round W (reindexVec e ((cb i).state t)) (G i) (M i) (mm i)) (fun j =>
        (knillCircuit (Subtype.val : S.hat → Symp ι F2)
          (minWeightSympDecoder Subtype.val) (idealPrep (bellState S)) (mx j) (mz j)).krausOp
            (K j) (a j)) (2 * t))
      (∑ i ∈ range (2 * t + 1), ((cb i).faults t + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), (Φ j).card) :=
  F.catRounds_knill_isFTMeas z hMin hd hW hU
    (fun i => reindexVec_mem_filterSpace e ((cb i).mem_filterSpace t)) hG hM mm mx mz hK a

/-- **Lemma 13.5 (preparation form) with verified cat states, for every stabilizer code and every
`t`**: an EC branch on an arbitrary input, then `2 t + 1` rounds with verified cat states
interleaved with EC branches, kept when the majority is the eigenvalue `b₀` whose eigenspace is
spanned by `v`. -/
theorem catRounds_isFTPrep {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKronecker W * F.encoderMatrix z = F.encoderMatrix z * Ubar)
    (e : Fin (m + 1) ≃ ι) (cb : ℕ → VerCat m)
    {T T' : ℕ → Finset ι} {G : ℕ → ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → ι → Matrix F2 F2 ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (mm : ℕ → ι → F2)
    {B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B j) (sB j))
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    {v : (lam → F2) → ℂ}
    (hv : ∀ y, ∃ a : ℂ, logProj Ubar (majority (2 * t + 1) fun i => ∑ j, mm i j) *ᵥ y = a • v)
    (ψ : (ι → F2) → ℂ) :
    (F.toIdealDecoder z hMin hd).IsFTPrep v
      (repProd (fun i => round W (reindexVec e ((cb i).state t)) (G i) (M i) (mm i)) B (2 * t) *ᵥ
        (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * t + 1), ((cb i).faults t + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), sB j)) :=
  F.catRounds_isFTPrep z hMin hd hW hU
    (fun i => reindexVec_mem_filterSpace e ((cb i).mem_filterSpace t)) hG hM mm hB hB₀ hv ψ

end Lemma135

end VerifiedCatChain
