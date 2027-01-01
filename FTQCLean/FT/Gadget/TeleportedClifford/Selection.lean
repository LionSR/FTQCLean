/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.VectorAncilla

/-!
# The two ancilla pairs of a teleported Clifford gate selected by a cat state

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §13.3 (Lemma 13.5 for a code
without transversal Clifford gates) and §13.1.3 (teleportation through an ancilla). The
controlled logical Clifford gate `Ū^a` is obtained by teleporting through an ancilla chosen by
the cat value `a`: two ancilla pairs are prepared, the encoded Bell pair `|Φ̄⟩` (pair `0`, the
one teleported through) and `(I ⊗ Ū)|Φ̄⟩` (pair `1`, the spare), and for `a = 1` the two pairs
are exchanged by transversal swaps, one location per ancilla qubit. This file has the operators
on the two pairs (`Op4`), the swaps, the readout of the spare pair (`takePair`, `selLin`), the
unitary `V` of the pair with `V|Φ̄⟩ = (I ⊗ Ū)|Φ̄⟩` (`exists_resetGate`, from which the readout
gates are chosen), and the bounds on the Pauli errors that operators supported on few qubits
add. The locations of the selection, a swap on the two copies of an ancilla qubit and a
one-qubit readout gate on each qubit of the spare pair, are those of
`FTQCLean.FT.Gadget.TeleportedClifford.TieSelect`.

The book does not describe this construction: in its proof of Lemma 13.5 for a gadget that is
not transversal (L11779–11789) the Clifford gadget is a fault-tolerant gadget whose ancilla
qubits are assumed, without loss of generality, to be reset to their initial values at the
end of the gadget (L11783–11784), with every gate controlled by its own cat qubit.

Unit `g13.td_select`.
-/

open Finset Matrix

namespace Magic133Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The operators on the two ancilla pairs: pair `0` is teleported through, pair `1` is spare. -/
abbrev Op4 (ι : Type) [Fintype ι] [DecidableEq ι] : Type :=
  Matrix (Fin 2 × (Fin 2 × ι) → F2) (Fin 2 × (Fin 2 × ι) → F2) ℂ

/-- The two ancilla pairs side by side. -/
def pairVec (Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ) : (Fin 2 × (Fin 2 × ι) → F2) → ℂ :=
  fun u => Γ₀ (fun q => u (0, q)) * Γ₁ (fun q => u (1, q))

/-- The swap of the qubit `q` of the two ancilla pairs. -/
def swapPairs (q : Fin 2 × ι) : Op4 ι :=
  Matrix.of fun x y => if x = y ∘ Equiv.swap ((0 : Fin 2), q) (1, q) then 1 else 0

/-- The operator `V` on the spare pair, the identity on the pair teleported through. -/
def spareOp (V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ) : Op4 ι :=
  Matrix.of fun x y => if (fun q => x (0, q)) = fun q => y (0, q) then
    V (fun q => x (1, q)) (fun q => y (1, q)) else 0

/-- The readout `b` of the spare pair: the amplitude of the pair teleported through. -/
def takePair (b : Fin 2 × ι → F2) :
    ((Fin 2 × (Fin 2 × ι) → F2) → ℂ) →ₗ[ℂ] ((Fin 2 × ι → F2) → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun u p => if p.1 = 0 then u p.2 else b p.2

/-- The selected ancilla, as a linear function of the selection operator: the selection applied
to the two pairs, with the readout `b` of the spare. -/
noncomputable def selLin (Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ) (b : Fin 2 × ι → F2) :
    Op4 ι →ₗ[ℂ] ((Fin 2 × ι → F2) → ℂ) where
  toFun N := takePair b (N *ᵥ pairVec Γ₀ Γ₁)
  map_add' N N' := by rw [Matrix.add_mulVec, map_add]
  map_smul' c N := by rw [Matrix.smul_mulVec, map_smul, RingHom.id_apply]

/-- The ancilla required by the cat value `a`: the Bell pair for `a = 0`, the ancilla of `Ū`
for `a = 1`. -/
noncomputable def selAnc (S : StabCode ι) (Ubar : Matrix (ι → F2) (ι → F2) ℂ) (a : ZMod 2) :
    (Fin 2 × ι → F2) → ℂ :=
  cliffordAncState S (if a = 0 then 1 else Ubar)

/-- A swap exchanges the two pairs at one qubit: on a state it permutes the coordinates. -/
theorem swapPairs_mulVec (q : Fin 2 × ι) (Ξ : (Fin 2 × (Fin 2 × ι) → F2) → ℂ) :
    swapPairs q *ᵥ Ξ = fun u => Ξ (u ∘ Equiv.swap ((0 : Fin 2), q) (1, q)) := by
  funext u
  have h : ∀ y : Fin 2 × (Fin 2 × ι) → F2,
      u = y ∘ Equiv.swap ((0 : Fin 2), q) (1, q) ↔ y = u ∘ Equiv.swap ((0 : Fin 2), q) (1, q) :=
    fun y => by
      constructor <;> rintro rfl <;> funext x <;> simp
  simp only [Matrix.mulVec, dotProduct, swapPairs, Matrix.of_apply, h, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The swap of the qubit `q` of the two pairs acts on the two copies of `q` only. -/
theorem isSupportedOn_swapPairs (q : Fin 2 × ι) :
    (swapPairs q).IsSupportedOn {((0 : Fin 2), q), (1, q)} := by
  set σ := Equiv.swap ((0 : Fin 2), q) (1, q)
  have hfix : ∀ v ∉ ({((0 : Fin 2), q), (1, q)} : Finset (Fin 2 × (Fin 2 × ι))), σ v = v :=
    fun v hv => by
      simp only [mem_insert, mem_singleton, not_or] at hv
      exact Equiv.swap_apply_of_ne_of_ne hv.1 hv.2
  have hmem : ∀ v ∈ ({((0 : Fin 2), q), (1, q)} : Finset (Fin 2 × (Fin 2 × ι))),
      σ v ∈ ({((0 : Fin 2), q), (1, q)} : Finset (Fin 2 × (Fin 2 × ι))) := fun v hv => by
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [σ]
  have hiff : ∀ x y : Fin 2 × (Fin 2 × ι) → F2,
      (∀ v ∉ ({((0 : Fin 2), q), (1, q)} : Finset _), x v = y v) →
      (x = y ∘ σ ↔ ∀ v ∈ ({((0 : Fin 2), q), (1, q)} : Finset _), x v = y (σ v)) :=
    fun x y hxy => ⟨fun h v _ => by rw [h]; rfl, fun h => funext fun v => by
      by_cases hv : v ∈ ({((0 : Fin 2), q), (1, q)} : Finset _)
      · exact h v hv
      · simp only [Function.comp_apply, hfix v hv]
        exact hxy v hv⟩
  refine ⟨fun x y ⟨v, hv, hne⟩ => ?_, fun x y x' y' h1 h2 h3 h4 => ?_⟩
  · refine ite_eq_right fun h => hne ?_
    rw [h, Function.comp_apply, hfix v hv]
  · simp only [swapPairs, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    rw [hiff x y h3, hiff x' y' h4]
    exact forall₂_congr fun v hv => by rw [h1 v hv, h2 _ (hmem v hv)]

/-- A configuration of two blocks of qubits `Q` is the pair of its two blocks. -/
def splitEquiv (Q : Type) : (Fin 2 × Q → F2) ≃ (Q → F2) × (Q → F2) :=
  (Equiv.curry _ _ _).trans (piFinTwoEquiv fun _ => Q → F2)

/-- The two blocks of a configuration. -/
theorem splitEquiv_apply {Q : Type} (u : Fin 2 × Q → F2) :
    splitEquiv Q u = (fun q => u (0, q), fun q => u (1, q)) :=
  rfl

/-- The configuration with the two given blocks. -/
theorem splitEquiv_symm_apply {Q : Type} (x y : Q → F2) (p : Fin 2 × Q) :
    (splitEquiv Q).symm (x, y) p = if p.1 = 0 then x p.2 else y p.2 := by
  obtain ⟨k, q⟩ := p
  have h := (splitEquiv Q).apply_symm_apply (x, y)
  rw [splitEquiv_apply, Prod.mk.injEq] at h
  fin_cases k
  · exact congrFun h.1 q
  · exact congrFun h.2 q

/-- The first block of the configuration with the given blocks. -/
theorem splitEquiv_symm_apply_zero {Q : Type} (x y : Q → F2) (q : Q) :
    (splitEquiv Q).symm (x, y) (0, q) = x q := by
  rw [splitEquiv_symm_apply]
  rfl

/-- The second block of the configuration with the given blocks. -/
theorem splitEquiv_symm_apply_one {Q : Type} (x y : Q → F2) (q : Q) :
    (splitEquiv Q).symm (x, y) (1, q) = y q := by
  rw [splitEquiv_symm_apply]
  rfl

/-- The squared norm of a vectorized operator is the trace of `Mᴴ M`. -/
theorem sum_star_vecState_mul (M : Matrix (ι → F2) (ι → F2) ℂ) :
    ∑ x, star (vecState M x) * vecState M x = (Mᴴ * M).trace := by
  rw [← (splitEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [vecState, splitEquiv_symm_apply, Matrix.mul_apply]

/-- **A unitary of the pair maps the encoded Bell pair to the ancilla of `Ū`** when `Ū` acts on
the code space as a unitary logical gate `U_L`. -/
theorem exists_resetGate {lam κ : Type} [Fintype lam] [DecidableEq lam] {S : StabCode ι}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : U_L ∈ Matrix.unitaryGroup (lam → F2) ℂ)
    (hUL : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L) :
    ∃ V ∈ Matrix.unitaryGroup (Fin 2 × ι → F2) ℂ,
      V *ᵥ bellState S = cliffordAncState S Ubar := by
  set E := F.encoderMatrix z
  have hP : S.projector = E * Eᴴ := by
    rw [S.projector_eq_projMatrix, (F.toLogicalFrame.encoder z).projMatrix_eq]
    rfl
  have hE : Eᴴ * E = 1 := F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z
  have hU' : U_Lᴴ * U_L = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hgram : (Ubar * S.projector)ᴴ * (Ubar * S.projector) = S.projectorᴴ * S.projector := by
    have h1 : Ubar * (E * Eᴴ) = E * U_L * Eᴴ := by rw [← Matrix.mul_assoc, hUL]
    rw [hP, h1]
    calc (E * U_L * Eᴴ)ᴴ * (E * U_L * Eᴴ) = E * (U_Lᴴ * (Eᴴ * E) * U_L) * Eᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = E * Eᴴ := by rw [hE, Matrix.mul_one, hU', Matrix.mul_one]
      _ = (E * Eᴴ)ᴴ * (E * Eᴴ) := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
            ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul]
  let B : Matrix (Fin 2 × ι → F2) Unit ℂ := Matrix.of fun x _ => cliffordAncState S Ubar x
  let A : Matrix (Fin 2 × ι → F2) Unit ℂ := Matrix.of fun x _ => bellState S x
  have hBA : Bᴴ * B = Aᴴ * A := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, B, A, Matrix.of_apply, cliffordAncState,
      bellState, sum_star_vecState_mul, hgram]
  obtain ⟨U, hUB⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq B A hBA
  refine ⟨U, U.property, funext fun x => ?_⟩
  have h := congrFun (congrFun hUB x) ()
  simp only [B, A, Matrix.mul_apply, Matrix.of_apply] at h
  rw [h]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The readout of the spare pair evaluates the state at the configuration whose blocks are the
pair teleported through and the readout. -/
theorem takePair_apply (b : Fin 2 × ι → F2) (Ξ : (Fin 2 × (Fin 2 × ι) → F2) → ℂ)
    (u : Fin 2 × ι → F2) : takePair b Ξ u = Ξ ((splitEquiv _).symm (u, b)) := by
  simp only [takePair, LinearMap.funLeft_apply]
  congr 1
  funext p
  rw [splitEquiv_symm_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- The two pairs side by side, at the configuration with the given blocks. -/
theorem pairVec_splitEquiv_symm (Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ) (x y : Fin 2 × ι → F2) :
    pairVec Γ₀ Γ₁ ((splitEquiv _).symm (x, y)) = Γ₀ x * Γ₁ y := by
  simp only [pairVec, splitEquiv_symm_apply]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Reading the spare pair of two pairs side by side gives a multiple of the first pair. -/
theorem takePair_pairVec (b : Fin 2 × ι → F2) (Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ) :
    takePair b (pairVec Γ₀ Γ₁) = Γ₁ b • Γ₀ := by
  funext u
  rw [takePair_apply, pairVec_splitEquiv_symm, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The ordered product of the operators at the locations, as the product of a list. -/
theorem prodML_eq_list_prod {L A : Type*} [Fintype L] [Ring A] [Algebra ℂ A] (N : L → A) :
    prodML L A N = ((List.ofFn (Fintype.equivFin L).symm).map N).prod := by
  rw [prodML_apply, List.map_ofFn]
  rfl

/-- The configuration `u` with the two pairs exchanged at the qubits of `T`. -/
def exch (T : Finset (Fin 2 × ι)) (u : Fin 2 × (Fin 2 × ι) → F2) : Fin 2 × (Fin 2 × ι) → F2 :=
  fun p => if p.2 ∈ T then u (p.1 + 1, p.2) else u p

/-- A product of swaps at distinct qubits exchanges the pairs at those qubits. -/
theorem list_prod_swapPairs_mulVec (T : Finset (Fin 2 × ι)) {l : List (Fin 2 × ι)}
    (hl : l.Nodup) (Ξ : (Fin 2 × (Fin 2 × ι) → F2) → ℂ) :
    (l.map fun q => if q ∈ T then swapPairs q else 1).prod *ᵥ Ξ =
      fun u => Ξ (exch (l.toFinset ∩ T) u) := by
  induction l with
  | nil =>
    funext u
    rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]
    congr 1
  | cons q l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih hl.2]
    split_ifs with hq
    · rw [swapPairs_mulVec]
      funext u
      congr 1
      funext ⟨k, r⟩
      by_cases hr : r = q
      · subst hr
        fin_cases k <;> simp [exch, hl.1, hq]
      · have hfix : ∀ k' : Fin 2, Equiv.swap ((0 : Fin 2), q) (1, q) (k', r) = (k', r) :=
          fun k' => Equiv.swap_apply_of_ne_of_ne (by simp [hr]) (by simp [hr])
        simp [exch, hr, hfix]
    · rw [Matrix.one_mulVec]
      funext u
      congr 1
      funext ⟨k, r⟩
      by_cases hr : r = q
      · subst hr
        simp [exch, hl.1, hq]
      · simp [exch, hr]

/-- The product of the swaps at the qubits of `T` exchanges the two pairs there. -/
theorem prodML_swapPairs_mulVec (T : Finset (Fin 2 × ι)) (Ξ : (Fin 2 × (Fin 2 × ι) → F2) → ℂ) :
    prodML (Fin 2 × ι) (Op4 ι) (fun q => if q ∈ T then swapPairs q else 1) *ᵥ Ξ =
      fun u => Ξ (exch T u) := by
  rw [prodML_eq_list_prod,
    list_prod_swapPairs_mulVec _ (List.nodup_ofFn.2 (Fintype.equivFin _).symm.injective)]
  have hT : (List.ofFn (Fintype.equivFin (Fin 2 × ι)).symm).toFinset ∩ T = T := by
    ext q
    simp only [mem_inter, List.mem_toFinset, List.mem_ofFn, and_iff_right_iff_imp]
    exact fun _ => (Fintype.equivFin _).symm.surjective q
  rw [hT]

/-- An operator on the spare pair acts on the second pair. -/
theorem spareOp_mulVec_pairVec (V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ)
    (Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ) :
    spareOp V *ᵥ pairVec Γ₀ Γ₁ = pairVec Γ₀ (V *ᵥ Γ₁) := by
  funext x
  rw [Matrix.mulVec, dotProduct, ← (splitEquiv _).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single (fun q => x (0, q))]
  · simp only [spareOp, Matrix.of_apply, splitEquiv_symm_apply_zero, splitEquiv_symm_apply_one,
      ite_true, pairVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  · intro y _ hy
    refine Finset.sum_eq_zero fun y' _ => ?_
    simp [spareOp, splitEquiv_symm_apply_zero, Ne.symm hy]
  · simp

/-- An operator supported on `T` moves a state within `s` Pauli errors of `ζ` to a state within
`s + #T` Pauli errors of `ζ`. -/
theorem mulVec_mem_nearSpace_of_isSupportedOn {Q : Type*} [Fintype Q] [DecidableEq Q]
    {K : Matrix (Q → F2) (Q → F2) ℂ} {T : Finset Q} (hK : K.IsSupportedOn T)
    {ζ Γ : (Q → F2) → ℂ} {s : ℕ} (hΓ : Γ ∈ nearSpace ζ s) :
    K *ᵥ Γ ∈ nearSpace ζ (s + T.card) := by
  have hK' := LocGadget.isSupportedOn_mem_span_pauli hK
  clear hK
  induction hΓ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨E, hE, rfl⟩ := hφ
    induction hK' using Submodule.span_induction with
    | mem K hP =>
      obtain ⟨P, hP, rfl⟩ := hP
      rw [Matrix.mulVec_mulVec, ← map_mul]
      refine toMatrix_mulVec_mem_nearSpace ((GenPauli.weight_mul_le P E).trans ?_) ζ
      rw [add_comm, GenPauli.weight_eq_card_support P]
      exact Nat.add_le_add hE (card_le_card hP)
    | zero => rw [Matrix.zero_mulVec]; exact zero_mem _
    | add K K' _ _ h h' => rw [Matrix.add_mulVec]; exact add_mem h h'
    | smul c K _ h => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ c h
  | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
  | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx

/-- The block of an operator on the two pairs between the readouts `y` and `v` of the spare
pair, as an operator on the pair teleported through. -/
def sliceOp (K : Op4 ι) (y v : Fin 2 × ι → F2) : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ :=
  Matrix.of fun u w => K ((splitEquiv _).symm (u, y)) ((splitEquiv _).symm (w, v))

/-- Reading the spare pair after an operator `K` sums the blocks of `K` applied to the readouts
of the state before. -/
theorem takePair_mulVec (K : Op4 ι) (Ξ : (Fin 2 × (Fin 2 × ι) → F2) → ℂ)
    (y : Fin 2 × ι → F2) : takePair y (K *ᵥ Ξ) = ∑ v, sliceOp K y v *ᵥ takePair v Ξ := by
  funext u
  rw [takePair_apply, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, sliceOp, Matrix.of_apply, takePair_apply]
  rw [← (splitEquiv _).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]

/-- The blocks of an operator supported on `D` are supported on the qubits of the pair teleported
through that lie in `D`. -/
theorem isSupportedOn_sliceOp {K : Op4 ι} {D : Finset (Fin 2 × (Fin 2 × ι))}
    (hK : K.IsSupportedOn D) (y v : Fin 2 × ι → F2) :
    (sliceOp K y v).IsSupportedOn (univ.filter fun q => ((0 : Fin 2), q) ∈ D) := by
  refine ⟨fun σ τ ⟨q, hq, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · refine hK.1 _ _ ⟨(0, q), by simpa using hq, ?_⟩
    rwa [splitEquiv_symm_apply_zero, splitEquiv_symm_apply_zero]
  · simp only [sliceOp, Matrix.of_apply]
    refine hK.apply_eq (fun ⟨k, q⟩ hp => ?_) (fun ⟨k, q⟩ hp => ?_) (fun ⟨k, q⟩ hp => ?_)
    · fin_cases k
      · simp only [Fin.zero_eta, splitEquiv_symm_apply_zero]
        exact h1 q (by simpa using hp)
      · simp only [Fin.mk_one, splitEquiv_symm_apply_one]
    · fin_cases k
      · simp only [Fin.zero_eta, splitEquiv_symm_apply_zero]
        exact h2 q (by simpa using hp)
      · simp only [Fin.mk_one, splitEquiv_symm_apply_one]
    · fin_cases k
      · simp only [Fin.zero_eta, splitEquiv_symm_apply_zero]
        have hq : q ∉ univ.filter fun q => ((0 : Fin 2), q) ∈ D := by simpa using hp
        exact iff_of_true (h3 q hq) (h4 q hq)
      · simp only [Fin.mk_one, splitEquiv_symm_apply_one]

/-- After an operator supported on `D`, every readout of the spare pair gains at most one Pauli
error for each qubit of the pair teleported through that lies in `D`. -/
theorem takePair_mulVec_mem_nearSpace {K : Op4 ι} {D : Finset (Fin 2 × (Fin 2 × ι))}
    (hK : K.IsSupportedOn D) {Ξ : (Fin 2 × (Fin 2 × ι) → F2) → ℂ} {ζ : (Fin 2 × ι → F2) → ℂ}
    {s : ℕ} (hΞ : ∀ v, takePair v Ξ ∈ nearSpace ζ s) (y : Fin 2 × ι → F2) :
    takePair y (K *ᵥ Ξ) ∈
      nearSpace ζ (s + (univ.filter fun q => ((0 : Fin 2), q) ∈ D).card) := by
  rw [takePair_mulVec]
  exact Submodule.sum_mem _ fun v _ =>
    mulVec_mem_nearSpace_of_isSupportedOn (isSupportedOn_sliceOp hK y v) (hΞ v)

/-- A product of factors `f i * g i` splits into the product of the `f i` and the product of the
`g i` when every `g i` commutes with every `f j`. -/
theorem list_prod_map_mul_of_commute {α M : Type*} [Monoid M] (l : List α) {f g : α → M}
    (h : ∀ i j, Commute (g i) (f j)) :
    (l.map fun i => f i * g i).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have hc : Commute (g i) (l.map f).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
        exact h i j
    rw [mul_assoc, ← mul_assoc (g i), hc.eq]
    simp only [mul_assoc]

/-- The product of operators supported on `D` is supported on `D`. -/
theorem isSupportedOn_prodML {D : Finset (Fin 2 × (Fin 2 × ι))} {N : Fin 2 × ι → Op4 ι}
    (hN : ∀ q, (N q).IsSupportedOn D) : (prodML (Fin 2 × ι) (Op4 ι) N).IsSupportedOn D := by
  rw [prodML_eq_list_prod]
  exact list_prod_mem (S := supportedOperators (fun _ : Fin 2 × (Fin 2 × ι) => F2) D)
    fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
      exact hN q

omit [Fintype ι] in
/-- The two copies of distinct qubits are disjoint. -/
theorem disjoint_pair {i j : Fin 2 × ι} (hij : i ≠ j) :
    Disjoint ({((0 : Fin 2), i), (1, i)} : Finset (Fin 2 × (Fin 2 × ι))) {(0, j), (1, j)} := by
  simp [Finset.disjoint_left, hij]

/-- Two operators supported on disjoint sets of qubits commute. -/
theorem commute_of_isSupportedOn_of_disjoint {M N : Op4 ι} {D D' : Finset (Fin 2 × (Fin 2 × ι))}
    (hM : M.IsSupportedOn D) (hN : N.IsSupportedOn D') (h : Disjoint D D') : Commute M N :=
  ManyBody.commute_of_mem_supportedOperators_of_disjoint hM hN h

end Magic133Det
