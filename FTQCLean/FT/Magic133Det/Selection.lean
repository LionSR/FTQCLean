/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Ancilla.VectorAncilla

/-!
# Selecting one of two prepared ancillas by a cat state (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §13.3 (Lemma 13.5 for a code
without transversal Clifford gates) and §13.1.3 (teleportation through an ancilla). The
controlled logical Clifford gate `Ū^a` is obtained by teleporting through an ancilla chosen by
the cat value `a`: two ancilla pairs are prepared, the encoded Bell pair `|Φ̄⟩` (pair `0`, the
one teleported through) and `(I ⊗ Ū)|Φ̄⟩` (pair `1`, the spare). For `a = 1` the two pairs are
exchanged by transversal swaps, one location per ancilla qubit, and the spare is reset by a
unitary `V` with `V|Φ̄⟩ = (I ⊗ Ū)|Φ̄⟩`, so that the spare is left in the same state for both
values of `a` and carries no information on the cat value. The spare is then read out.

**Scope restriction (reset as one location):** in the locations `selLoc` and their product
`selML`, with `mem_selLoc_iff`, `selGate_mem_selLoc`, `selML_apply`, `selLin_selGate` and
`selLin_mem_nearSpace`, the reset of the spare pair is one location acting on the whole spare
pair. The other declarations of this file carry no such restriction; the selection of
`FTQCLean.FT.Magic133Det.TieSelect` has one-qubit locations on the spare pair, and Theorem 13.3
(`StabProtocol.Multi.Magic133.Det.exists_protocol_only_gate`) is proved with that selection.

Unit `g13.td_select`.
-/

open Finset Matrix

namespace Magic133Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The operators on the two ancilla pairs: pair `0` is teleported through, pair `1` is spare. -/
abbrev Op4 (ι : Type) [Fintype ι] [DecidableEq ι] : Type :=
  Matrix (Fin 2 × (Fin 2 × ι) → F2) (Fin 2 × (Fin 2 × ι) → F2) ℂ

/-- The locations of the selection: one swap for each ancilla qubit, then the reset. -/
abbrev SelLoc (ι : Type) : Type := (Fin 2 × ι) ⊕ Unit

/-- The two ancilla pairs side by side. -/
def pairVec (Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ) : (Fin 2 × (Fin 2 × ι) → F2) → ℂ :=
  fun u => Γ₀ (fun q => u (0, q)) * Γ₁ (fun q => u (1, q))

/-- The swap of the qubit `q` of the two ancilla pairs. -/
def swapPairs (q : Fin 2 × ι) : Op4 ι :=
  Matrix.of fun x y => if x = y ∘ Equiv.swap ((0 : Fin 2), q) (1, q) then 1 else 0

/-- The operator `V` on the spare pair. -/
def spareOp (V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ) : Op4 ι :=
  Matrix.of fun x y => if (fun q => x (0, q)) = fun q => y (0, q) then
    V (fun q => x (1, q)) (fun q => y (1, q)) else 0

/-- The readout `b` of the spare pair: the amplitude of the pair teleported through. -/
def takePair (b : Fin 2 × ι → F2) :
    ((Fin 2 × (Fin 2 × ι) → F2) → ℂ) →ₗ[ℂ] ((Fin 2 × ι → F2) → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun u p => if p.1 = 0 then u p.2 else b p.2

/-- The selection as a function of the operators of its locations: the swaps, then the reset. -/
noncomputable def selML (ι : Type) [Fintype ι] [DecidableEq ι] :
    MultilinearMap (RingHom.id ℂ) (fun _ : SelLoc ι => Op4 ι) (Op4 ι) :=
  mlSumElim (LinearMap.mul ℂ (Op4 ι)).flip (prodML (Fin 2 × ι) (Op4 ι))
    (prodML Unit (Op4 ι))

/-- The gate of a location selected by the cat value `a`: nothing for `a = 0`; the swap, or the
reset `V` of the spare pair, for `a = 1`. -/
def selGate (V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ) (p : SelLoc ι) (a : ZMod 2) :
    Op4 ι :=
  if a = 0 then 1 else Sum.elim swapPairs (fun _ => spareOp V) p

/-- The operators allowed at a faulty location: any operator on the two swapped qubits, or any
operator on the spare pair. -/
def selLoc (p : SelLoc ι) : Submodule ℂ (Op4 ι) :=
  Subalgebra.toSubmodule (supportedOperators (fun _ : Fin 2 × (Fin 2 × ι) => F2)
    (Sum.elim (fun q => {((0 : Fin 2), q), (1, q)}) (fun _ => univ.filter fun x => x.1 = 1)
      p)).toSubalgebra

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

/-- The membership in the operators of a location is support on its qubits. -/
theorem mem_selLoc_iff {p : SelLoc ι} {N : Op4 ι} :
    N ∈ selLoc p ↔ N.IsSupportedOn (Sum.elim (fun q => {((0 : Fin 2), q), (1, q)})
      (fun _ => univ.filter fun x => x.1 = 1) p) :=
  Iff.rfl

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

/-- The operator `V` on the spare pair acts on the spare pair only. -/
theorem isSupportedOn_spareOp (V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ) :
    (spareOp V).IsSupportedOn (univ.filter fun x : Fin 2 × (Fin 2 × ι) => x.1 = 1) := by
  have h0 : ∀ q : Fin 2 × ι, ((0 : Fin 2), q) ∉ univ.filter fun x : Fin 2 × (Fin 2 × ι) =>
      x.1 = 1 := fun q => by simp
  have h1 : ∀ q : Fin 2 × ι, ((1 : Fin 2), q) ∈ univ.filter fun x : Fin 2 × (Fin 2 × ι) =>
      x.1 = 1 := fun q => by simp
  refine ⟨fun x y ⟨⟨k, q⟩, hv, hne⟩ => ?_, fun x y x' y' e1 e2 e3 e4 => ?_⟩
  · have hk : k = 0 := by
      fin_cases k
      · rfl
      · exact absurd (h1 q) hv
    subst hk
    exact ite_eq_right fun h => hne (congrFun h q)
  · simp only [spareOp, Matrix.of_apply]
    rw [ite_eq_left (funext fun q => e3 _ (h0 q)), ite_eq_left (funext fun q => e4 _ (h0 q))]
    congr 1
    · exact funext fun q => e1 _ (h1 q)
    · exact funext fun q => e2 _ (h1 q)

/-- Every selected gate is an operator of its location. -/
theorem selGate_mem_selLoc (V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ) (p : SelLoc ι)
    (a : ZMod 2) : selGate V p a ∈ selLoc p := by
  unfold selGate
  split_ifs
  · exact (Subalgebra.mem_toSubmodule _).2 (one_mem _)
  · rcases p with q | u
    · exact isSupportedOn_swapPairs q
    · exact isSupportedOn_spareOp V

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

/-- **The reset gate exists**: when `Ū` acts on the code space as a unitary logical gate `U_L`,
some unitary of the pair maps the encoded Bell pair to the ancilla of `Ū`. -/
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
      ← vecState_projector, sum_star_vecState_mul, hgram]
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

/-- The product over one location is the operator there. -/
theorem prodML_unit {A : Type*} [Ring A] [Algebra ℂ A] (N : Unit → A) :
    prodML Unit A N = N () := by
  rw [prodML_apply]
  have h : (fun k => N ((Fintype.equivFin Unit).symm k)) = fun _ => N () :=
    funext fun _ => rfl
  rw [h, List.ofFn_const, List.prod_replicate, Fintype.card_unit, pow_one]

/-- The selection is the product of the swaps, followed by the reset. -/
theorem selML_apply (R : SelLoc ι → Op4 ι) :
    selML ι R = R (Sum.inr ()) * prodML (Fin 2 × ι) (Op4 ι) fun q => R (Sum.inl q) := by
  rw [selML, mlSumElim_apply, LinearMap.flip_apply, LinearMap.mul_apply', prodML_unit]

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

/-- Without faults, the swaps exchange the two pairs for `a = 1` and do nothing for `a = 0`. -/
theorem prodML_selGate_mulVec_pairVec (V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ)
    (a : ZMod 2) (Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ) :
    prodML (Fin 2 × ι) (Op4 ι) (fun q => selGate V (Sum.inl q) a) *ᵥ pairVec Γ₀ Γ₁ =
      if a = 0 then pairVec Γ₀ Γ₁ else pairVec Γ₁ Γ₀ := by
  split_ifs with ha
  · have h : (fun q => selGate V (Sum.inl q) a) = fun _ => (1 : Op4 ι) :=
      funext fun q => by simp [selGate, ha]
    rw [h, prodML_eq_list_prod, List.map_const', List.prod_replicate, one_pow,
      Matrix.one_mulVec]
  · have h : (fun q => selGate V (Sum.inl q) a) =
        fun q => if q ∈ (univ : Finset (Fin 2 × ι)) then swapPairs q else 1 := by
      funext q
      simp [selGate, ha]
    rw [h, prodML_swapPairs_mulVec]
    funext u
    simp only [pairVec, exch, mem_univ, ite_true]
    rw [mul_comm]
    rfl

/-- The reset acts on the spare pair. -/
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

/-- **The fault-free selection**: for both cat values the spare is left in the ancilla of `Ū`,
so the selected ancilla is the required one with the same amplitude `⟨b|(I ⊗ Ū)|Φ̄⟩`. -/
theorem selLin_selGate {S : StabCode ι} {Ubar : Matrix (ι → F2) (ι → F2) ℂ}
    {V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ}
    (hV : V *ᵥ bellState S = cliffordAncState S Ubar) (b : Fin 2 × ι → F2) (a : ZMod 2) :
    selLin (bellState S) (cliffordAncState S Ubar) b (selML ι fun p => selGate V p a) =
      cliffordAncState S Ubar b • selAnc S Ubar a := by
  change takePair b (selML ι (fun p => selGate V p a) *ᵥ _) = _
  rw [selML_apply, ← Matrix.mulVec_mulVec, prodML_selGate_mulVec_pairVec]
  by_cases ha : a = 0
  · simp only [ha, ite_true, selGate, Matrix.one_mulVec, takePair_pairVec, selAnc,
      cliffordAncState_one]
  · simp only [ha, ite_false, selGate, Sum.elim_inr, spareOp_mulVec_pairVec, hV,
      takePair_pairVec, selAnc]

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

/-- **The selection with faults**: with the two pairs within `s₀` and `s₁` Pauli errors of the
Bell pair and of the ancilla of `Ū`, and arbitrary operators of the locations `A` in place of
their gates, the selected ancilla is within `s₀ + s₁ + #A` Pauli errors of the required one. -/
theorem selLin_mem_nearSpace {S : StabCode ι} {Ubar : Matrix (ι → F2) (ι → F2) ℂ}
    (V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ) {Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ}
    {s₀ s₁ : ℕ} (hΓ₀ : Γ₀ ∈ nearSpace (bellState S) s₀)
    (hΓ₁ : Γ₁ ∈ nearSpace (cliffordAncState S Ubar) s₁) (b : Fin 2 × ι → F2) (a : ZMod 2)
    {A : Finset (SelLoc ι)} {R : SelLoc ι → Op4 ι} (hR : ∀ p ∉ A, R p = selGate V p a)
    (hRA : ∀ p ∈ A, R p ∈ selLoc p) :
    selLin Γ₀ Γ₁ b (selML ι R) ∈ nearSpace (selAnc S Ubar a) (s₀ + s₁ + A.card) := by
  have hRp : ∀ p, R p ∈ selLoc p := fun p => by
    by_cases hp : p ∈ A
    · exact hRA p hp
    · rw [hR p hp]
      exact selGate_mem_selLoc V p a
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
  let g : Fin 2 × ι → Op4 ι := fun q => if q ∈ T then 1 else selGate V (Sum.inl q) a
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
      exact commute_of_isSupportedOn_of_disjoint (selGate_mem_selLoc V (Sum.inl i) a)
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
    · have hg : g = fun _ => 1 := funext fun q => by simp [g, selGate]
      refine ⟨1, Γ₀, Γ₁, s₀, one_mem (supportedOperators (fun _ => F2) D), ?_, ?_,
        Nat.le_add_right _ _⟩
      · rw [hg, prodML_eq_list_prod, List.map_const', List.prod_replicate, one_pow]
      · simpa [selAnc, cliffordAncState_one] using hΓ₀
    · have hg : g = fun q => if q ∈ Tᶜ then swapPairs q else 1 := funext fun q => by
        by_cases hq : q ∈ T <;> simp [g, selGate, hq]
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
  have hR1 : (R (Sum.inr ())).IsSupportedOn
      (univ.filter fun x : Fin 2 × (Fin 2 × ι) => x.1 = 1) := hRp (Sum.inr ())
  have h0 : (univ.filter fun q : Fin 2 × ι => ((0 : Fin 2), q) ∈
      univ.filter fun x : Fin 2 × (Fin 2 × ι) => x.1 = 1) = ∅ := by
    ext q
    simp
  have h := takePair_mulVec_mem_nearSpace hR1 key b
  rw [h0, card_empty, add_zero, Matrix.mulVec_mulVec, ← selML_apply] at h
  exact h

end Magic133Det
