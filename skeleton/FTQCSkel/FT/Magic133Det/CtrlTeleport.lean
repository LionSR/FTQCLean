import FTQCLean.FT.Ancilla.VectorAncilla
import FTQCLean.FT.Magic133.VerShorState
import FTQCSkel.FT.Magic133Det.Selection

/-!
# Teleportation with a correction selected by a cat state (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §13.1.3 (Protocol 13.1,
Theorem 13.2) and §13.3 (Lemma 13.5). The data is teleported through the ancilla selected in
`FTQCSkel.FT.Magic133Det.Selection` by the ordinary, uncontrolled circuit: transversal `CNOT`,
Bell measurement with record `(mx | mz)`, classical decoding. The record does not depend on the
cat value, so no coherent classical processing is needed. Only the Pauli correction depends on
the cat value `a`: at the qubit `i` of the output block, the factor at `i` of the decoded record
for `a = 0` and of its image under the frame action of `Ū` for `a = 1`; one more location
carries the phase `φ^a` that makes the two fault-free circuits agree up to `Ū^a`.

For each cat value the circuit is the teleportation circuit of `PauliFrame.Ancilla.teleVec`
for `Ū^a`, with faults at the faulty locations, so Theorem 13.2 with a given ancilla
(`PauliFrame.Ancilla.teleVec_hilbert_isGa`) applies to both.

Unit `g13.td_tele`.
-/

open Finset Matrix

namespace Magic133Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla

variable {ι κ' lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- The operators on the data block `0` and the two ancilla blocks `1` and `2`. -/
abbrev Op3 (ι : Type) [Fintype ι] [DecidableEq ι] : Type :=
  Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ

/-- The locations of the teleportation that do not depend on the cat value: the transversal
`CNOT` and the wait locations of the two measured blocks. -/
abbrev TeleLoc (ι : Type) : Type := ι ⊕ (ι ⊕ ι)

/-- The locations of the correction: one for each qubit of the output block, and the phase. -/
abbrev CorrLoc (ι : Type) : Type := ι ⊕ Unit

/-- A location of the teleportation as a location of the body of `teleVec`. -/
def teleLocEmb : TeleLoc ι → BodyLoc ι :=
  Sum.elim Sum.inl (Sum.elim (fun i => Sum.inr (Sum.inl i)) fun i => Sum.inr (Sum.inr (Sum.inl i)))

/-- The part of the teleportation before the correction, with the operators `Nb` at its
locations. -/
noncomputable def bodyOp (Nb : TeleLoc ι → Op3 ι) : Op3 ι :=
  knillBody 1 (Sum.elim (fun i => Nb (Sum.inl i)) (Sum.elim (fun i => Nb (Sum.inr (Sum.inl i)))
    (Sum.elim (fun i => Nb (Sum.inr (Sum.inr i))) fun _ => 1)))

/-- The frame action selected by the cat value: the identity for `a = 0`, `w` for `a = 1`. -/
def selAction (w : Symp ι F2 →+ Symp ι F2) (a : ZMod 2) : Symp ι F2 →+ Symp ι F2 :=
  if a = 0 then AddMonoidHom.id _ else w

/-- The gate of a correction location selected by the cat value `a`: the factor at the qubit
`i` of the output block of the Pauli correction for the action `selAction w a`, or the phase
`φ^a`. -/
noncomputable def corrGate (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (φ : ℂ) (mx mz : ι → F2) (p : CorrLoc ι) (a : ZMod 2) :
    Op3 ι :=
  Sum.elim (fun i => Pauli.toMatrix (siteP (teleCorr M δ (selAction w a) mx mz) (2, i)))
    (fun _ => if a = 0 then 1 else φ • 1) p

/-- The operators allowed at a faulty correction location: any operator on its qubit of the
output block; the phase location carries a scalar. -/
def corrLoc (p : CorrLoc ι) : Submodule ℂ (Op3 ι) :=
  Sum.elim (fun i => Subalgebra.toSubmodule
    (supportedOperators (fun _ : Fin 3 × ι => F2) {((2 : Fin 3), i)}).toSubalgebra)
    (fun _ => Submodule.span ℂ {1}) p

/-- **The teleportation as a bilinear function of the ancilla and of the correction**: the
ancilla, the body with the operators `Nb`, the correction `R`, and the Bell measurement with
record `(mx | mz)`. -/
noncomputable def teleBil (mx mz : ι → F2) (Nb : TeleLoc ι → Op3 ι) :
    ((Fin 2 × ι → F2) → ℂ) →ₗ[ℂ] Op3 ι →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ :=
  (circBil (contract (knillEquiv ι) mz mx)).compl₂ (LinearMap.mulRight ℂ (bodyOp Nb))

/-- The body operators `Nb` are faults on the fault path `Φ`: on `Φ` an operator of the qubits
of its location, off `Φ` a scalar. -/
def IsBodyFault (Φ : Finset (TeleLoc ι)) (Nb : TeleLoc ι → Op3 ι) : Prop :=
  (∀ l ∈ Φ, (Nb l).IsSupportedOn (bodySupp (teleLocEmb l))) ∧ ∀ l ∉ Φ, ∃ c : ℂ, Nb l = c • 1

theorem teleBil_apply (mx mz : ι → F2) (Nb : TeleLoc ι → Op3 ι) (Γ : (Fin 2 × ι → F2) → ℂ)
    (R : Op3 ι) :
    teleBil mx mz Nb Γ R = contract (knillEquiv ι) mz mx * (R * bodyOp Nb) * embedLin Γ :=
  rfl

/-! ### Products of commuting factors -/

/-- Over a list without repetition, the product of the factors `N x * P x` is the product of the
`N x` times the product of the `P x`, when each `P x` commutes with the `N y` of the other
entries. -/
theorem list_prod_map_mul {L A : Type*} [Monoid A] {N P : L → A} {l : List L} (hl : l.Nodup)
    (h : ∀ x y, x ≠ y → Commute (P x) (N y)) :
    (l.map fun x => N x * P x).prod = (l.map N).prod * (l.map P).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hc : Commute (P a) (l.map N).prod :=
      Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact h a b fun hab => hl.1 (hab ▸ hb)
    simp only [List.map_cons, List.prod_cons, ih hl.2, mul_assoc]
    rw [← mul_assoc (P a), hc.eq, mul_assoc]

/-- The ordered product of the factors `N x * P x` is the product of the `N x` times the product
of the `P x`, when each `P x` commutes with the `N y` at the other locations. -/
theorem prodML_mul {L A : Type*} [Fintype L] [Ring A] [Algebra ℂ A] {N P : L → A}
    (h : ∀ x y, x ≠ y → Commute (P x) (N y)) :
    prodML L A (fun x => N x * P x) = prodML L A N * prodML L A P := by
  simp only [prodML_eq_list_prod]
  exact list_prod_map_mul (List.nodup_ofFn.2 (Fintype.equivFin L).symm.injective) h

/-- The ordered product of pairwise commuting operators is their product in the order of any
list that enumerates the locations once. -/
theorem prodML_eq_list_prod_of_nodup {L A : Type*} [Fintype L] [Ring A] [Algebra ℂ A]
    {N : L → A} (hN : Pairwise fun x y => Commute (N x) (N y)) {l : List L} (hl : l.Nodup)
    (hall : ∀ x, x ∈ l) : prodML L A N = (l.map N).prod := by
  have h1 : (List.ofFn (Fintype.equivFin L).symm).Nodup :=
    List.nodup_ofFn.2 (Fintype.equivFin L).symm.injective
  rw [prodML_eq_list_prod]
  refine List.Perm.prod_eq' (((List.perm_ext_iff_of_nodup h1 hl).2 fun x => ?_).map N) ?_
  · simp only [List.mem_ofFn, hall x, iff_true]
    exact (Fintype.equivFin L).symm.surjective x
  · exact List.pairwise_map.2 (h1.imp fun hne => hN hne)

/-- The ordered product of pairwise commuting operators at the locations `L ⊕ Unit` is the
product over `L` followed by the operator at the extra location. -/
theorem prodML_sum_unit {L A : Type*} [Fintype L] [Ring A] [Algebra ℂ A] {N : L ⊕ Unit → A}
    (hN : Pairwise fun x y => Commute (N x) (N y)) :
    prodML (L ⊕ Unit) A N = prodML L A (fun i => N (Sum.inl i)) * N (Sum.inr ()) := by
  have h1 : (List.ofFn (Fintype.equivFin L).symm).Nodup :=
    List.nodup_ofFn.2 (Fintype.equivFin L).symm.injective
  rw [prodML_eq_list_prod_of_nodup hN
    (l := (List.ofFn (Fintype.equivFin L).symm).map Sum.inl ++ [Sum.inr ()]) ?_ ?_,
    prodML_eq_list_prod, List.map_append, List.prod_append, List.map_map]
  · simp only [List.map_cons, List.map_nil, List.prod_singleton]
    rfl
  · refine List.Nodup.append (h1.map Sum.inl_injective) (List.nodup_singleton _) ?_
    simp
  · rintro (x | u)
    · simp only [List.mem_append, List.mem_map, List.mem_ofFn]
      exact Or.inl ⟨x, (Fintype.equivFin L).symm.surjective x, rfl⟩
    · simp

/-! ### The selected correction -/

/-- The factor of a Pauli operator on the qubit `q` acts on `q` only. -/
theorem support_siteP_subset {Q : Type} [Fintype Q] [DecidableEq Q] (E : Pauli Q) (q : Q) :
    (siteP E q).support ⊆ {q} := by
  intro a ha
  rw [GenPauli.mem_support] at ha
  rw [Finset.mem_singleton]
  by_contra hne
  simp [siteP, hne] at ha

/-- Operators on two distinct qubits commute. -/
theorem commute_of_isSupportedOn_singleton {A B : Op3 ι} {q q' : Fin 3 × ι} (hq : q ≠ q')
    (hA : A.IsSupportedOn {q}) (hB : B.IsSupportedOn {q'}) : Commute A B :=
  ManyBody.commute_of_mem_supportedOperators_of_disjoint (X := fun _ : Fin 3 × ι => F2) hA hB
    (Finset.disjoint_singleton.2 hq)

/-- The Pauli correction of gate teleportation is a phase times the product of its factors on
the qubits of the output block. -/
theorem exists_toMatrix_lprod_siteP_teleCorr (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (mx mz : ι → F2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      Pauli.toMatrix (lprod fun i => siteP (teleCorr M δ w mx mz) ((2 : Fin 3), i)) =
        c • Pauli.toMatrix (teleCorr M δ w mx mz) := by
  have h : (lprod fun i => siteP (teleCorr M δ w mx mz) ((2 : Fin 3), i)).toSymp =
      (teleCorr M δ w mx mz).toSymp := by
    rw [toSymp_lprod_eq_sum]
    ext (⟨b, j⟩ | ⟨b, j⟩) <;> by_cases hb : b = 2 <;>
      simp [GenPauli.toSymp, Symp.mk, siteP, teleCorr, blockPauli, Finset.sum_apply,
        Pi.single_apply, hb]
  obtain ⟨k, hk⟩ := exists_eq_scalar_mul_of_toSymp_eq h
  refine ⟨Complex.I ^ k.val, by simp, ?_⟩
  conv_lhs => rw [hk]
  rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

/-- Every selected correction gate is an operator of its location. -/
theorem corrGate_mem_corrLoc (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (φ : ℂ) (mx mz : ι → F2) (p : CorrLoc ι) (a : ZMod 2) :
    corrGate M δ w φ mx mz p a ∈ corrLoc p := by
  rcases p with i | u
  · exact (Pauli.isSupportedOn_toMatrix _).mono (support_siteP_subset _ _)
  · change (if a = 0 then (1 : Op3 ι) else φ • 1) ∈ Submodule.span ℂ {1}
    split_ifs
    · exact Submodule.mem_span_singleton_self _
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **The correction with faults is the Pauli correction with faults**: the product of the
operators of the correction locations, those of `A` arbitrary, is a multiple (the phase and the
phases of the factors) of a product of operators on the qubits of `A` of the output block times
the Pauli correction. -/
theorem exists_prodML_corr_eq (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (φ : ℂ) (mx mz : ι → F2) (a : ZMod 2)
    {A : Finset (CorrLoc ι)} {R : CorrLoc ι → Op3 ι}
    (hR : ∀ p ∉ A, R p = corrGate M δ w φ mx mz p a) (hRA : ∀ p ∈ A, R p ∈ corrLoc p) :
    ∃ (c : ℂ) (N : ι → Op3 ι),
      (∀ i, Sum.inl i ∈ A → (N i).IsSupportedOn {((2 : Fin 3), i)}) ∧
      (∀ i, Sum.inl i ∉ A → N i = 1) ∧
      prodML (CorrLoc ι) (Op3 ι) R =
        c • (prodML ι (Op3 ι) N * Pauli.toMatrix (teleCorr M δ (selAction w a) mx mz)) := by
  set C := teleCorr M δ (selAction w a) mx mz
  set P : ι → Op3 ι := fun i => Pauli.toMatrix (siteP C ((2 : Fin 3), i))
  have hR' : ∀ p, R p ∈ corrLoc p := fun p => by
    by_cases hp : p ∈ A
    · exact hRA p hp
    · rw [hR p hp]
      exact corrGate_mem_corrLoc M δ w φ mx mz p a
  have hRi : ∀ i, (R (Sum.inl i)).IsSupportedOn {((2 : Fin 3), i)} := fun i => hR' (Sum.inl i)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hR' (Sum.inr ()))
  have hPi : ∀ i, (P i).IsSupportedOn {((2 : Fin 3), i)} := fun i =>
    (Pauli.isSupportedOn_toMatrix _).mono (support_siteP_subset _ _)
  have hne : ∀ {i j : ι}, i ≠ j → ((2 : Fin 3), i) ≠ (2, j) := fun h h' => h (Prod.ext_iff.1 h').2
  set N : ι → Op3 ι := fun i => if Sum.inl i ∈ A then R (Sum.inl i) * (P i)ᴴ else 1
  have hN : ∀ i, (N i).IsSupportedOn {((2 : Fin 3), i)} := fun i => by
    by_cases hi : Sum.inl i ∈ A
    · simp only [N, hi, ite_true]
      exact (hRi i).mul (hPi i).conjTranspose
    · simp only [N, hi, ite_false]
      exact Matrix.isSupportedOn_one _
  have hNP : ∀ i, R (Sum.inl i) = N i * P i := fun i => by
    by_cases hi : Sum.inl i ∈ A
    · simp only [N, hi, ite_true]
      rw [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.1 (Pauli.toMatrix_mem_unitaryGroup _), Matrix.mul_one]
    · simp only [N, hi, ite_false, Matrix.one_mul]
      exact hR _ hi
  obtain ⟨c, -, hc⟩ := exists_toMatrix_lprod_siteP_teleCorr M δ (selAction w a) mx mz
  refine ⟨r * c, N, fun i _ => hN i, fun i hi => by simp [N, hi], ?_⟩
  have hcomm : Pairwise fun x y : CorrLoc ι => Commute (R x) (R y) := by
    rintro (i | u) (j | v) hxy
    · exact commute_of_isSupportedOn_singleton (hne fun h => hxy (congrArg Sum.inl h)) (hRi i)
        (hRi j)
    · rw [← hr]
      exact (Commute.one_right _).smul_right r
    · rw [← hr]
      exact (Commute.one_left _).smul_left r
    · exact absurd rfl hxy
  rw [prodML_sum_unit hcomm, ← hr]
  simp only [hNP]
  rw [prodML_mul fun i j hij => commute_of_isSupportedOn_singleton (hne hij) (hPi i) (hN j)]
  change prodML ι (Op3 ι) N * prodML ι _ (fun i => Pauli.toMatrix (siteP C ((2 : Fin 3), i))) *
    _ = _
  rw [prodML_toMatrix_lprod, hc, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    mul_comm]

/-- The restriction along the identity of the qubits is the identity map. -/
theorem restrictLin_id (X : Op3 ι) : restrictLin id X = X := by
  ext u v
  simp [restrictLin, extendZero]

/-- **The teleportation with a corrupted Pauli correction is the gadget `teleVec`**: with the
operators `Nb` in the body and the operators `N` on the qubits of the output block before the
Pauli correction, it is the Kraus operator of `teleVec` with these operators at its locations. -/
theorem teleBil_eq (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (mx mz : ι → F2) (Nb : TeleLoc ι → Op3 ι)
    (Γ : (Fin 2 × ι → F2) → ℂ) (N : ι → Op3 ι) :
    teleBil mx mz Nb Γ (prodML ι (Op3 ι) N * Pauli.toMatrix (teleCorr M δ w mx mz)) =
      (teleVec M δ w Γ mx mz).krausOp (fun l (_ : Unit) => Sum.elim (fun i => Nb (Sum.inl i))
        (Sum.elim (fun i => Nb (Sum.inr (Sum.inl i)))
          (Sum.elim (fun i => Nb (Sum.inr (Sum.inr i))) N)) l) fun _ => () := by
  have h1 : prodML ι (Op3 ι) (fun _ => 1) = 1 := by
    rw [prodML_apply]
    simp
  simp only [teleBil_apply, LocGadget.krausOp, teleVec, vecGadget, teleBody, bodyOp, knillBody,
    LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply, restrictLin_id,
    mlSumElim_apply, seqBil, LinearMap.flip_apply, LinearMap.mul_apply', layer,
    LinearMap.mulRight_apply, Sum.elim_inl, Sum.elim_inr, h1, circBil, LinearMap.mk₂_apply]
  noncomm_ring

variable [Fintype κ] [DecidableEq κ]

/-- **Theorem 13.2 for the teleportation with a selected correction.** Let `Ū` implement the
logical involution `U_L` and act on the Pauli frame by `w`. For the cat value `a`, with an
ancilla within `s` Pauli errors of the ancilla of `Ū^a`, faults of the body on `Φ` and arbitrary
operators of the correction locations `A` in place of the selected gates, the circuit satisfies
the gate properties for `U_L^a` with `s + #Φ + #A` faults. -/
theorem teleBil_isGa {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} {w : Symp ι F2 →+ Symp ι F2}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hM : Submodule.span F2 (Set.range M) = S.hat) (hd : S.DistGE (2 * t + 1))
    (hδ : IsSympDecoder M t δ) (hU : ImplementsAction S Ubar w) (hw : IsFrameAction S.hat w)
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hUL : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L) (φ : ℂ) (mx mz : ι → F2)
    (a : ZMod 2) {Γ : (Fin 2 × ι → F2) → ℂ} {s : ℕ} (hΓ : Γ ∈ nearSpace (selAnc S Ubar a) s)
    {Φ : Finset (TeleLoc ι)} {Nb : TeleLoc ι → Op3 ι} (hNb : IsBodyFault Φ Nb)
    {A : Finset (CorrLoc ι)} {R : CorrLoc ι → Op3 ι}
    (hR : ∀ p ∉ A, R p = corrGate M δ w φ mx mz p a) (hRA : ∀ p ∈ A, R p ∈ corrLoc p) :
    Gadget.IsGa F z t (if a = 0 then 1 else U_L)
      (teleBil mx mz Nb Γ (prodML (CorrLoc ι) (Op3 ι) R)) (s + Φ.card + A.card) := by
  obtain ⟨c, N, hNA, hN1, hprod⟩ := exists_prodML_corr_eq M δ w φ mx mz a hR hRA
  have hU' : ImplementsAction S (if a = 0 then 1 else Ubar) (selAction w a) := by
    unfold selAction
    split_ifs
    exacts [implementsAction_one S, hU]
  have hw' : IsFrameAction S.hat (selAction w a) := by
    unfold selAction
    split_ifs
    exacts [⟨fun v hv => hv, fun n hn => hn⟩, hw]
  have hUL' : (if a = 0 then 1 else Ubar) * F.encoderMatrix z =
      F.encoderMatrix z * if a = 0 then 1 else U_L := by
    split_ifs
    · rw [Matrix.one_mul, Matrix.mul_one]
    · exact hUL
  set K : BodyLoc ι → Op3 ι := Sum.elim (fun i => Nb (Sum.inl i))
    (Sum.elim (fun i => Nb (Sum.inr (Sum.inl i))) (Sum.elim (fun i => Nb (Sum.inr (Sum.inr i))) N))
  set Φ' : Finset (BodyLoc ι) :=
    Φ.image teleLocEmb ∪ A.toLeft.image fun i => Sum.inr (Sum.inr (Sum.inr i)) with hΦ'
  have hKN : ∀ i, K (Sum.inr (Sum.inr (Sum.inr i))) = N i := fun _ => rfl
  have hsupp : ∀ l, (K l).IsSupportedOn (bodySupp l) := by
    have hNbt : ∀ t, (Nb t).IsSupportedOn (bodySupp (teleLocEmb t)) := fun t => by
      by_cases ht : t ∈ Φ
      · exact hNb.1 t ht
      · obtain ⟨c, hc⟩ := hNb.2 t ht
        rw [hc]
        exact (Matrix.isSupportedOn_one _).smul c
    rintro (i | i | i | i)
    · exact hNbt (Sum.inl i)
    · exact hNbt (Sum.inr (Sum.inl i))
    · exact hNbt (Sum.inr (Sum.inr i))
    · by_cases hi : Sum.inl i ∈ A
      · exact hNA i hi
      · rw [hKN, hN1 i hi]
        exact Matrix.isSupportedOn_one _
  have hscal : ∀ l ∉ Φ', K l ∈ Submodule.span ℂ {(1 : Op3 ι)} := by
    have hNbt : ∀ t, teleLocEmb t ∉ Φ' → Nb t ∈ Submodule.span ℂ {(1 : Op3 ι)} := fun t ht => by
      obtain ⟨c, hc⟩ := hNb.2 t fun h => ht (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    rintro (i | i | i | i) hl
    · exact hNbt (Sum.inl i) hl
    · exact hNbt (Sum.inr (Sum.inl i)) hl
    · exact hNbt (Sum.inr (Sum.inr i)) hl
    · have hi : Sum.inl i ∉ A := fun h =>
        hl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_toLeft.2 h)))
      rw [hKN, hN1 i hi]
      exact Submodule.mem_span_singleton_self _
  have hKf : (teleVec M δ (selAction w a) Γ mx mz).IsKrausFault Φ' fun l (_ : Unit) => K l :=
    fun _ => ⟨fun l _ => by
      change (K l).IsSupportedOn ((bodySupp l).image id)
      rw [Finset.image_id]
      exact hsupp l, fun l hl => hscal l hl⟩
  have hcard : Φ'.card ≤ Φ.card + A.card := by
    have h1 := Finset.card_union_le (Φ.image teleLocEmb)
      (A.toLeft.image fun i => (Sum.inr (Sum.inr (Sum.inr i)) : BodyLoc ι))
    have h2 := Φ.card_image_le (f := teleLocEmb)
    have h3 := A.toLeft.card_image_le (f := fun i => (Sum.inr (Sum.inr (Sum.inr i)) : BodyLoc ι))
    have h4 := A.card_toLeft_add_card_toRight
    rw [hΦ']
    omega
  have key := teleVec_hilbert_isGa hM hd hδ hU' hw' F z hMin hUL' hΓ mx mz hKf fun _ => ()
  rw [hprod, map_smul, teleBil_eq]
  exact Gadget.mem_gaSpace.1 (Submodule.smul_mem _ c
    (Gadget.mem_gaSpace.2 (isGa_mono' key (by omega))))

omit [Fintype κ] [DecidableEq κ] in
-- SKEL unit=g13.td_tele size=L route=fault-free teleportation is a multiple of Ū^a on the code
/-- **The phase of the selected correction**: for every Bell record there is a phase `φ` with
which the two fault-free circuits act on the code as the same multiple of the identity and of
`U_L`. The multiple is the amplitude of the Bell record, which does not depend on the gate. -/
theorem exists_corrPhase {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} {w : Symp ι F2 →+ Symp ι F2}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hM : Submodule.span F2 (Set.range M) = S.hat)
    (hδ : IsSympDecoder M t δ) (hU : ImplementsAction S Ubar w) (hw : IsFrameAction S.hat w)
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hUL : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    (hUU : U_L ∈ Matrix.unitaryGroup (lam → F2) ℂ) (mx mz : ι → F2) :
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∃ c : ℂ, ∀ a : ZMod 2,
      teleBil mx mz (fun _ => 1) (selAnc S Ubar a)
          (prodML (CorrLoc ι) (Op3 ι) fun p => corrGate M δ w φ mx mz p a) *
        F.encoderMatrix z = c • (F.encoderMatrix z * if a = 0 then 1 else U_L) := by
  sorry

end Magic133Det
