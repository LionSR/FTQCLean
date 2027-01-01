/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.TeleportedClifford.Selection

/-!
# Selecting one of two prepared ancillas with one-qubit locations on the spare pair (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §13.3 (Lemma 13.5 for a code
without transversal Clifford gates) and §13.1.3. As in
`FTQCLean.FT.Gadget.TeleportedClifford.Selection`, two ancilla pairs are prepared, the encoded Bell
pair `|Φ̄⟩` and `(I ⊗ Ū)|Φ̄⟩`, and for the cat value `a = 1` they are exchanged by transversal
swaps. Every qubit `q` of the pair that is not teleported through (the spare) receives a one-qubit
gate `W a q` selected by the cat value, and is then read out. The spare is `(I ⊗ Ū)|Φ̄⟩` for `a = 0`
and `|Φ̄⟩` for `a = 1`; when the gates `W 0`, `W 1` are chosen so that the two states give every
record with amplitudes of the same modulus (`Magic133Det.exists_readoutBasis`), the record carries
no information on the cat value, and the quotient of the two amplitudes is a phase, removed by the
phase location of the correction.

Every location of the selection acts on at most two qubits: a swap on the two copies of an
ancilla qubit, a readout gate on one qubit of the spare.

Unit `g13.tt_select`.
-/

open Finset Matrix

namespace Magic133Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The locations of the selection with one-qubit readout gates: one swap for each ancilla
qubit, then one gate for each qubit of the spare pair. -/
abbrev RSelLoc (ι : Type) : Type := (Fin 2 × ι) ⊕ (Fin 2 × ι)

/-- The one-qubit operator `N` on the qubit `q` of the spare pair. -/
def spareSite (N : Matrix F2 F2 ℂ) (q : Fin 2 × ι) : Op4 ι :=
  Matrix.piKron (Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) ((1 : Fin 2), q) N)

/-- The selection as a function of the operators of its locations: the swaps, then the gates on
the qubits of the spare pair. -/
noncomputable def rselML (ι : Type) [Fintype ι] [DecidableEq ι] :
    MultilinearMap (RingHom.id ℂ) (fun _ : RSelLoc ι => Op4 ι) (Op4 ι) :=
  mlSumElim (LinearMap.mul ℂ (Op4 ι)).flip (prodML (Fin 2 × ι) (Op4 ι))
    (prodML (Fin 2 × ι) (Op4 ι))

/-- The gate of a location selected by the cat value `a`: the swap for `a = 1` and nothing for
`a = 0`; on the qubit `q` of the spare pair, the one-qubit gate `W a q`. -/
def rselGate (W : ZMod 2 → Fin 2 × ι → Matrix F2 F2 ℂ) (p : RSelLoc ι) (a : ZMod 2) : Op4 ι :=
  Sum.elim (fun q => if a = 0 then 1 else swapPairs q) (fun q => spareSite (W a q) q) p

/-- The operators allowed at a faulty location: any operator on the two swapped qubits, or any
operator on the qubit of the spare pair. -/
def rselLoc (p : RSelLoc ι) : Submodule ℂ (Op4 ι) :=
  Subalgebra.toSubmodule (supportedOperators (fun _ : Fin 2 × (Fin 2 × ι) => F2)
    (Sum.elim (fun q => {((0 : Fin 2), q), (1, q)}) (fun q => {((1 : Fin 2), q)})
      p)).toSubalgebra

/-- The selection is the product of the swaps, followed by the product of the gates on the
qubits of the spare pair. -/
theorem rselML_apply (R : RSelLoc ι → Op4 ι) :
    rselML ι R = prodML (Fin 2 × ι) (Op4 ι) (fun q => R (Sum.inr q)) *
      prodML (Fin 2 × ι) (Op4 ι) fun q => R (Sum.inl q) := by
  rw [rselML, mlSumElim_apply, LinearMap.flip_apply, LinearMap.mul_apply']

/-- The one-qubit operator `N` on the qubit `q` of the spare pair acts on that qubit only. -/
theorem isSupportedOn_spareSite (N : Matrix F2 F2 ℂ) (q : Fin 2 × ι) :
    (spareSite N q).IsSupportedOn {((1 : Fin 2), q)} := by
  have h : Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) ((1 : Fin 2), q) N =
      fun x => if x ∈ ({((1 : Fin 2), q)} : Finset (Fin 2 × (Fin 2 × ι))) then N else 1 := by
    funext x
    by_cases hx : x = (1, q)
    · subst hx
      simp
    · simp [hx]
  rw [spareSite, h]
  exact Matrix.isSupportedOn_piKron_ite _ fun _ => N

/-- Every selected gate is an operator of its location. -/
theorem rselGate_mem_rselLoc (W : ZMod 2 → Fin 2 × ι → Matrix F2 F2 ℂ) (p : RSelLoc ι)
    (a : ZMod 2) : rselGate W p a ∈ rselLoc p := by
  rcases p with q | q
  · change (if a = 0 then 1 else swapPairs q) ∈ rselLoc (Sum.inl q)
    split_ifs
    · exact (Subalgebra.mem_toSubmodule _).2 (one_mem _)
    · exact isSupportedOn_swapPairs q
  · exact isSupportedOn_spareSite (W a q) q

/-- The product operator with the factors `W q` on the spare pair and the identity on the pair
teleported through is the operator `⨂ W` on the spare pair. -/
theorem piKron_ite_eq_spareOp (W : Fin 2 × ι → Matrix F2 F2 ℂ) :
    Matrix.piKron (fun x : Fin 2 × (Fin 2 × ι) => if x.1 = 1 then W x.2 else 1) =
      spareOp (Matrix.piKron W) := by
  ext u v
  have h0 : ∏ q : Fin 2 × ι, (1 : Matrix F2 F2 ℂ) (u (0, q)) (v (0, q)) =
      if (fun q => u (0, q)) = fun q => v (0, q) then 1 else 0 := by
    simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ,
      forall_const, funext_iff]
  rw [Matrix.piKron_apply, Fintype.prod_prod_type, Fin.prod_univ_two]
  simp only [Fin.isValue, zero_ne_one, ite_false, ite_true, h0, spareOp, Matrix.of_apply,
    Matrix.piKron_apply, ite_mul, one_mul, zero_mul]

/-- Over a list of distinct qubits, the product of the one-qubit gates `W q` on the qubits `q` of
the spare pair is the product operator with the factor `W q` at the qubits `(1, q)` with `q` in
the list, and the identity elsewhere. -/
theorem list_prod_spareSite (W : Fin 2 × ι → Matrix F2 F2 ℂ) {l : List (Fin 2 × ι)}
    (hl : l.Nodup) :
    (l.map fun q => spareSite (W q) q).prod =
      Matrix.piKron fun x : Fin 2 × (Fin 2 × ι) => if x.1 = 1 ∧ x.2 ∈ l then W x.2 else 1 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2, spareSite, Matrix.piKron_mul]
    refine congrArg _ (funext fun x => ?_)
    obtain ⟨k, r⟩ := x
    by_cases hx : (k, r) = ((1 : Fin 2), q)
    · rw [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      simp [hl.1]
    · rw [Function.update_of_ne hx, Matrix.one_mul]
      by_cases hk : k = 1
      · have hr : r ≠ q := fun h => hx (by rw [hk, h])
        simp [hk, hr]
      · simp [hk]

/-- The one-qubit gates `W q` on the qubits of the spare pair apply `⨂ W` to the spare pair. -/
theorem prodML_spareSite_mulVec_pairVec (W : Fin 2 × ι → Matrix F2 F2 ℂ)
    (Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ) :
    prodML (Fin 2 × ι) (Op4 ι) (fun q => spareSite (W q) q) *ᵥ pairVec Γ₀ Γ₁ =
      pairVec Γ₀ (Matrix.piKron W *ᵥ Γ₁) := by
  have hmem : ∀ q, q ∈ List.ofFn (Fintype.equivFin (Fin 2 × ι)).symm := fun q =>
    List.mem_ofFn.2 ((Fintype.equivFin _).symm.surjective q)
  rw [prodML_eq_list_prod,
    list_prod_spareSite W (List.nodup_ofFn.2 (Fintype.equivFin _).symm.injective)]
  simp only [hmem, and_true]
  rw [piKron_ite_eq_spareOp, spareOp_mulVec_pairVec]

/-- Without faults, the swaps exchange the two pairs for `a = 1` and do nothing for `a = 0`. -/
theorem prodML_rselGate_mulVec_pairVec (W : ZMod 2 → Fin 2 × ι → Matrix F2 F2 ℂ) (a : ZMod 2)
    (Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ) :
    prodML (Fin 2 × ι) (Op4 ι) (fun q => rselGate W (Sum.inl q) a) *ᵥ pairVec Γ₀ Γ₁ =
      if a = 0 then pairVec Γ₀ Γ₁ else pairVec Γ₁ Γ₀ := by
  split_ifs with ha
  · have h : (fun q => rselGate W (Sum.inl q) a) = fun _ => (1 : Op4 ι) :=
      funext fun q => by simp [rselGate, ha]
    rw [h, prodML_eq_list_prod, List.map_const', List.prod_replicate, one_pow,
      Matrix.one_mulVec]
  · have h : (fun q => rselGate W (Sum.inl q) a) =
        fun q => if q ∈ (univ : Finset (Fin 2 × ι)) then swapPairs q else 1 := by
      funext q
      simp [rselGate, ha]
    rw [h, prodML_swapPairs_mulVec]
    funext u
    simp only [pairVec, exch, mem_univ, ite_true]
    rw [mul_comm]
    rfl

/-- **The fault-free selection**: the selected ancilla is the required one, with the amplitude
of the record `b` in the spare pair after its gates: the spare is the ancilla of `Ū` for
`a = 0` and the Bell pair for `a = 1`. -/
theorem selLin_rselGate (S : StabCode ι) (Ubar : Matrix (ι → F2) (ι → F2) ℂ)
    (W : ZMod 2 → Fin 2 × ι → Matrix F2 F2 ℂ) (b : Fin 2 × ι → F2) (a : ZMod 2) :
    selLin (bellState S) (cliffordAncState S Ubar) b (rselML ι fun p => rselGate W p a) =
      (if a = 0 then (Matrix.piKron (W 0) *ᵥ cliffordAncState S Ubar) b
        else (Matrix.piKron (W 1) *ᵥ bellState S) b) • selAnc S Ubar a := by
  change takePair b (rselML ι (fun p => rselGate W p a) *ᵥ _) = _
  rw [rselML_apply, ← Matrix.mulVec_mulVec, prodML_rselGate_mulVec_pairVec]
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a with rfl | rfl
  · change takePair b (prodML _ _ (fun q => spareSite (W 0 q) q) *ᵥ _) = _
    simp only [ite_true, prodML_spareSite_mulVec_pairVec, takePair_pairVec, selAnc,
      cliffordAncState_one]
  · change takePair b (prodML _ _ (fun q => spareSite (W 1 q) q) *ᵥ _) = _
    simp [prodML_spareSite_mulVec_pairVec, takePair_pairVec, selAnc]

/-- **The selection with faults**: with the two pairs within `s₀` and `s₁` Pauli errors of the
Bell pair and of the ancilla of `Ū`, and arbitrary operators of the locations `A` in place of
their gates, the selected ancilla is within `s₀ + s₁ + #A` Pauli errors of the required one. -/
theorem selLin_rsel_mem_nearSpace {S : StabCode ι} {Ubar : Matrix (ι → F2) (ι → F2) ℂ}
    (W : ZMod 2 → Fin 2 × ι → Matrix F2 F2 ℂ) {Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ}
    {s₀ s₁ : ℕ} (hΓ₀ : Γ₀ ∈ nearSpace (bellState S) s₀)
    (hΓ₁ : Γ₁ ∈ nearSpace (cliffordAncState S Ubar) s₁) (b : Fin 2 × ι → F2) (a : ZMod 2)
    {A : Finset (RSelLoc ι)} {R : RSelLoc ι → Op4 ι} (hR : ∀ p ∉ A, R p = rselGate W p a)
    (hRA : ∀ p ∈ A, R p ∈ rselLoc p) :
    selLin Γ₀ Γ₁ b (rselML ι R) ∈ nearSpace (selAnc S Ubar a) (s₀ + s₁ + A.card) := by
  have hRp : ∀ p, R p ∈ rselLoc p := fun p => by
    by_cases hp : p ∈ A
    · exact hRA p hp
    · rw [hR p hp]
      exact rselGate_mem_rselLoc W p a
  set T : Finset (Fin 2 × ι) := univ.filter fun q => Sum.inl q ∈ A with hT
  set D : Finset (Fin 2 × (Fin 2 × ι)) := univ.filter fun x => x.2 ∈ T with hD
  have hTA : T.card ≤ A.card :=
    card_le_card_of_injOn Sum.inl (fun q hq => (mem_filter.1 hq).2) Sum.inl_injective.injOn
  have hDT : (univ.filter fun q : Fin 2 × ι => ((0 : Fin 2), q) ∈ D) = T := by
    ext q
    simp [hD]
  have hsub : ∀ q ∈ T, ({((0 : Fin 2), q), (1, q)} : Finset (Fin 2 × (Fin 2 × ι))) ⊆ D :=
    fun q hq x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simpa [hD] using hq
  -- the faulty swaps, and the gates at the other qubits
  let f : Fin 2 × ι → Op4 ι := fun q => if q ∈ T then R (Sum.inl q) else 1
  let g : Fin 2 × ι → Op4 ι := fun q => if q ∈ T then 1 else rselGate W (Sum.inl q) a
  have hfg : (fun q => R (Sum.inl q)) = fun q => f q * g q := funext fun q => by
    by_cases hq : q ∈ T
    · simp [f, g, hq]
    · have hqA : Sum.inl q ∉ A := fun h => hq (mem_filter.2 ⟨mem_univ _, h⟩)
      simp [f, g, hq, hR _ hqA]
  have hcomm : ∀ i j, Commute (g i) (f j) := fun i j => by
    by_cases hi : i ∈ T
    · simp [g, hi]
    by_cases hj : j ∈ T
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [g, f, hi, hj, ite_false, ite_true]
      exact commute_of_isSupportedOn_of_disjoint (rselGate_mem_rselLoc W (Sum.inl i) a)
        (hRp (Sum.inl j)) (disjoint_pair hij)
    · simp [f, hj]
  have hM : prodML (Fin 2 × ι) (Op4 ι) (fun q => R (Sum.inl q)) =
      prodML (Fin 2 × ι) (Op4 ι) f * prodML (Fin 2 × ι) (Op4 ι) g := by
    rw [hfg, prodML_eq_list_prod, prodML_eq_list_prod, prodML_eq_list_prod,
      list_prod_map_mul_of_commute _ hcomm]
  have hf : (prodML (Fin 2 × ι) (Op4 ι) f).IsSupportedOn D := isSupportedOn_prodML fun q => by
    by_cases hq : q ∈ T
    · simp only [f, hq, ite_true]
      exact (hRp (Sum.inl q) : (R (Sum.inl q)).IsSupportedOn _).mono (hsub q hq)
    · simp only [f, hq, ite_false]
      exact one_mem (supportedOperators (fun _ : Fin 2 × (Fin 2 × ι) => F2) D)
  -- the swaps without faults exchange the two pairs, up to an operator on `D`
  have hswap : ∃ (K : Op4 ι) (Γ Γ' : (Fin 2 × ι → F2) → ℂ) (s : ℕ), K.IsSupportedOn D ∧
      prodML (Fin 2 × ι) (Op4 ι) g *ᵥ pairVec Γ₀ Γ₁ = K *ᵥ pairVec Γ Γ' ∧
      Γ ∈ nearSpace (selAnc S Ubar a) s ∧ s ≤ s₀ + s₁ := by
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a with rfl | rfl
    · have hg : g = fun _ => 1 := funext fun q => by simp [g, rselGate]
      refine ⟨1, Γ₀, Γ₁, s₀, one_mem (supportedOperators (fun _ => F2) D), ?_, ?_,
        Nat.le_add_right _ _⟩
      · rw [hg, prodML_eq_list_prod, List.map_const', List.prod_replicate, one_pow]
      · simpa [selAnc, cliffordAncState_one] using hΓ₀
    · have hg : g = fun q => if q ∈ Tᶜ then swapPairs q else 1 := funext fun q => by
        by_cases hq : q ∈ T <;> simp [g, rselGate, hq]
      refine ⟨prodML (Fin 2 × ι) (Op4 ι) (fun q => if q ∈ T then swapPairs q else 1), Γ₁, Γ₀,
        s₁, isSupportedOn_prodML fun q => ?_, ?_, ?_, Nat.le_add_left _ _⟩
      · by_cases hq : q ∈ T
        · simp only [hq, ite_true]
          exact (isSupportedOn_swapPairs q).mono (hsub q hq)
        · simp only [hq, ite_false]
          exact one_mem (supportedOperators (fun _ : Fin 2 × (Fin 2 × ι) => F2) D)
      · rw [hg, prodML_swapPairs_mulVec, prodML_swapPairs_mulVec]
        funext u
        simp only [pairVec, exch, mem_compl]
        rw [mul_comm]
        congr 1
        · congr 1
          funext q
          by_cases hq : q ∈ T <;> simp [hq]
        · congr 1
          funext q
          by_cases hq : q ∈ T <;> simp [hq]
      · simpa [selAnc] using hΓ₁
  obtain ⟨K, Γ, Γ', s, hK, hKeq, hΓ, hs⟩ := hswap
  have key : ∀ v, takePair v (prodML (Fin 2 × ι) (Op4 ι) (fun q => R (Sum.inl q)) *ᵥ
      pairVec Γ₀ Γ₁) ∈ nearSpace (selAnc S Ubar a) (s₀ + s₁ + A.card) := fun v => by
    rw [hM, ← Matrix.mulVec_mulVec, hKeq, Matrix.mulVec_mulVec]
    have hFK : (prodML (Fin 2 × ι) (Op4 ι) f * K).IsSupportedOn D :=
      Matrix.IsSupportedOn.mul hf hK
    refine nearSpace_mono _ ?_ (takePair_mulVec_mem_nearSpace (s := s) hFK (fun w => ?_) v)
    · rw [hDT]
      omega
    · rw [takePair_pairVec]
      exact Submodule.smul_mem _ _ hΓ
  -- the operators on the spare pair, faulty or not, act on the spare pair only
  have hR1 : (prodML (Fin 2 × ι) (Op4 ι) fun q => R (Sum.inr q)).IsSupportedOn
      (univ.filter fun x : Fin 2 × (Fin 2 × ι) => x.1 = 1) := isSupportedOn_prodML fun q =>
    (hRp (Sum.inr q) : (R (Sum.inr q)).IsSupportedOn _).mono (by simp)
  have h0 : (univ.filter fun q : Fin 2 × ι => ((0 : Fin 2), q) ∈
      univ.filter fun x : Fin 2 × (Fin 2 × ι) => x.1 = 1) = ∅ := by
    ext q
    simp
  have h := takePair_mulVec_mem_nearSpace hR1 key b
  rw [h0, card_empty, add_zero, Matrix.mulVec_mulVec, ← rselML_apply] at h
  exact h

end Magic133Det
