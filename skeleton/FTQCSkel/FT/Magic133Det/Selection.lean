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

**Scope restriction (reset as one location):** the reset of the spare pair is one location
acting on the whole spare pair; a fault there never reaches the pair teleported through.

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

-- SKEL unit=g13.td_select size=M route=swaps are a permutation of coordinates; funLeft
/-- **The fault-free selection**: for both cat values the spare is left in the ancilla of `Ū`,
so the selected ancilla is the required one with the same amplitude `⟨b|(I ⊗ Ū)|Φ̄⟩`. -/
theorem selLin_selGate {S : StabCode ι} {Ubar : Matrix (ι → F2) (ι → F2) ℂ}
    {V : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ}
    (hV : V *ᵥ bellState S = cliffordAncState S Ubar) (b : Fin 2 × ι → F2) (a : ZMod 2) :
    selLin (bellState S) (cliffordAncState S Ubar) b (selML ι fun p => selGate V p a) =
      cliffordAncState S Ubar b • selAnc S Ubar a := by
  sorry

-- SKEL unit=g13.td_select size=L route=span induction on both ancillas; faulty swaps into Paulis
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
  sorry

end Magic133Det
