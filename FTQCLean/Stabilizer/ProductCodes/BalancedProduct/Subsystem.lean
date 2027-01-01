/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.BalancedProduct.Parameters
import FTQCLean.Stabilizer.ProductCodes.Homological.HorizontalSplit

/-!
# The horizontal subsystem balanced product code

Breuckmann and Eberhardt (*Balanced product quantum codes*, arXiv:2012.09271v3,
`sec_balancedproducts.tex`, §`sec:subsystemofourthing`, lines 381–394) split the homology of
the balanced product `C(X, L) ⊗_{ℤ_ℓ} C(C_ℓ)` of a Tanner code with a cycle (`ℓ` odd) into
horizontal classes, with a representative `(u, 0)`, and vertical classes, with a representative
`(0, v)`, and declare the vertical classes gauge qubits: the *horizontal subsystem balanced
product code*. Corollary `cor:distanceboundssybsystemcode` (lines 435–457) gives it
`K = dim H₁(C(X/ℤ_ℓ, L))` logical qubits and `D_Z ≥ |X₁| min(α/2, αβ/4)`, linear in the number
of edges, with no hypothesis on the checks of the quotient Tanner code. The review
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585) quotes the resulting exponents.

This file formalizes that subsystem code.

* **A horizontal split of a CSS code** (`CSSCode.IsHorizontalSplit`): gauge subspaces `V_X ≤ C_Z^⊥`
  and `V_Z ≤ C_X^⊥` and a set `P` of horizontal qubits, such that the `X`-gauge vectors vanish
  on `P` and every `Z`-logical candidate is, modulo `C_Z + V_Z`, supported on `P`. Its subsystem
  code (`IsHorizontalSplit.subsystem`) is `SubsystemCode.ofCSS (C_X + V_X) (C_Z + V_Z)`; its
  `X`-stabilizers are those of the original code (`IsHorizontalSplit.stabX_eq`), so
  `K + dim (C_Z + V_Z) + dim C_X = n` (`numLogical_add`); dressed distances reduce to
  statements about the CSS code (`dressedZ`, `dressedX`, `dressedDistGE`).
* **The lifted product `LP(A, 1 + s)` with `|G|` odd** (`BalancedProductCodes.liftedSplit`):
  vertical vectors are those vanishing on the left block; a `Z`-logical candidate `(u, v)` lies
  in `C_Z + V_Z` exactly when its horizontal part `u(1)` (the sums of `u` along `G`) vanishes
  (`mem_sup_vertZ_iff`); for `|G|` odd every candidate differs from one in `C_Z + V_Z` by the
  constant lift `(j_ℓ u(1), 0)` (BE's maps `ι`, `π`, lines 341–365, with `π ∘ ι = ℓ = 1`). The
  number of logical qubits of the subsystem code is `dim ker A(1)` (`numLogical_liftedSplit`,
  BE's Theorem `thm:encodingratecircle`, lines 367–373).
* **The Breuckmann–Eberhardt code** (`BalancedProductCodes.beSplit`, `beSubsystem`): for `|H|`
  odd, `K = dim ker T(X/H)` (`numLogical_beSubsystem`), so `(|J| − r)|G| ≤ K |H|`; the dressed
  `Z`-distance is at least `⌈min(α/2, αβ/4) |J| |G|⌉` (`dressedZ_beSubsystem`: Theorem
  `thm:distho`, case 1, needs no hypothesis on the quotient checks) and the dressed `X`-distance
  at least `⌈γ |H|⌉` (`dressedX_beSubsystem`).

Distance balancing of the subsystem code is in
`Stabilizer/ProductCodes/BalancedProduct/SubsystemBalancing.lean`.

As in the source (lines 329–330, "with `ℓ` odd"), the order `|H|` of the lift is odd for the
logical count; the distance statements need no parity
hypothesis.
-/

open Finset Matrix Module

namespace BalancedProductCodes

open LiftedExpander LiftedExpanderBound

/-! ### The lifted product `LP(A, 1 + s)` -/

section LiftedSplit

/-- The vectors on `α ⊕ β` vanishing on `α`: on the qubits of `LP(A, 1 + s)`, the vectors with
zero horizontal part. -/
def leftZero (α β : Type*) : LinearCode F2 (α ⊕ β) where
  carrier := {z | ∀ q, z (Sum.inl q) = 0}
  add_mem' hx hy q := by simp [hx q, hy q]
  zero_mem' _ := rfl
  smul_mem' c x hx q := by simp [hx q]

theorem mem_leftZero {α β : Type*} {z : α ⊕ β → F2} :
    z ∈ leftZero α β ↔ ∀ q, z (Sum.inl q) = 0 :=
  Iff.rfl

variable (nA mA G : Type*) [Fintype G]

/-- The horizontal part `u(1)` of a qubit vector `(u, v)` of `LP(A, 1 + s)`: the sums of `u`
along `G` (arXiv:2012.09271v3, line 365: `π ∘ p^h [(u, v)] = [Σ_e a_e eH]`). -/
def rowSum : ((nA × Unit × G) ⊕ (mA × Unit × G) → F2) →ₗ[F2] (nA → F2) where
  toFun z j := ∑ g, z (Sum.inl (j, (), g))
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' c z := funext fun j => by simp [Finset.mul_sum]

/-- The constant lift `(j_ℓ c, 0)` of a vector on the edges of the base (arXiv:2012.09271v3,
line 349: the map `ι`). -/
def constLeft : (nA → F2) →ₗ[F2] ((nA × Unit × G) ⊕ (mA × Unit × G) → F2) where
  toFun c := Sum.elim (fun q => c q.1) 0
  map_add' c c' := funext fun q => by cases q <;> simp
  map_smul' a c := funext fun q => by cases q <;> simp

variable {nA mA G}

@[simp] theorem rowSum_apply (z : (nA × Unit × G) ⊕ (mA × Unit × G) → F2) (j : nA) :
    rowSum nA mA G z j = ∑ g, z (Sum.inl (j, (), g)) :=
  rfl

/-- `π ∘ ι` is multiplication by `|G|` (arXiv:2012.09271v3, line 363). -/
theorem rowSum_constLeft (c : nA → F2) :
    rowSum nA mA G (constLeft nA mA G c) = (Fintype.card G : F2) • c := by
  funext j
  simp [constLeft, Finset.sum_const, nsmul_eq_mul]

/-- For `|G|` odd, `π ∘ ι` is the identity (arXiv:2012.09271v3, line 363: "multiplication with
`|ℤ_ℓ| = 1 mod 2`"). -/
theorem rowSum_constLeft_of_odd (hodd : Odd (Fintype.card G)) (c : nA → F2) :
    rowSum nA mA G (constLeft nA mA G c) = c := by
  rw [rowSum_constLeft, ZMod.natCast_eq_one_iff_odd.2 hodd, one_smul]

omit [Fintype G] in
theorem constLeft_injective [Nonempty G] : Function.Injective (constLeft nA mA G) := by
  intro c c' h
  funext j
  have := congrFun h (Sum.inl (j, (), Classical.arbitrary G))
  simpa [constLeft] using this

variable [Group G] [DecidableEq G] [Fintype mA] [Fintype nA] [DecidableEq mA] [DecidableEq nA]

/-- The lifted product `LP(A, 1 + s)` (Panteleev–Kalachev, arXiv:2012.04068v2, §III;
arXiv:2012.09271v3, proof of Theorem `thm:distho`). -/
abbrev lp (A : mA → nA → (G → F2)) (s : G) :=
  CSSCode.groupLiftedProduct A (fun (_ : Unit) (_ : Unit) => onePlus s)

/-- The vertical `Z`-classes: `Z`-logical candidates with zero horizontal part. -/
abbrev vertZ (A : mA → nA → (G → F2)) (s : G) :=
  (lp A s).C_X.dual ⊓ leftZero (nA × Unit × G) (mA × Unit × G)

/-- The vertical `X`-classes: `X`-logical candidates with zero horizontal part. -/
abbrev vertX (A : mA → nA → (G → F2)) (s : G) :=
  (lp A s).C_Z.dual ⊓ leftZero (nA × Unit × G) (mA × Unit × G)

/-- The horizontal part of a `Z`-logical candidate lies in the base Tanner code:
`A(1) u(1) = 0` (arXiv:2012.09271v3, line 357: `π` takes values in `H₁(C(X/H, L))`). -/
theorem augMatrix_mulVec_rowSum (A : mA → nA → (G → F2)) (s : G)
    {z : (nA × Unit × G) ⊕ (mA × Unit × G) → F2} (hz : z ∈ (lp A s).C_X.dual) :
    augMatrix A *ᵥ rowSum nA mA G z = 0 := by
  have hb := blockMatrix_mulVec_of_mem_dual A s hz
  funext i
  have h1 : ∑ g, (LiftedExpanderBound.blockMatrix A *ᵥ
      fun p => z (Sum.inl (p.1, (), p.2))) (i, g) = 0 := by
    rw [hb]
    simp only [Pi.add_apply, rt_apply, Finset.sum_add_distrib]
    rw [show ∑ x, z (Sum.inr (i, (), x * s)) = ∑ x, z (Sum.inr (i, (), x)) from
      Equiv.sum_comp (Equiv.mulRight s) (fun g => z (Sum.inr (i, (), g)))]
    exact CharTwo.add_self_eq_zero _
  rw [Pi.zero_apply, ← h1]
  have hj : ∀ j, ∑ g, ∑ h, A i j (g * h⁻¹) * z (Sum.inl (j, (), h)) =
      F2.parity (A i j) * ∑ h, z (Sum.inl (j, (), h)) := fun j => by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_mul, sum_mul_inv_eq_augmentation]
  simp only [Matrix.mulVec, dotProduct, LiftedExpanderBound.blockMatrix, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hj]
  rfl

/-- The constant lift of a codeword of the base Tanner code is a `Z`-logical candidate
(arXiv:2012.09271v3, line 349: `ι` takes values in the horizontal homology). -/
theorem constLeft_mem_dual (A : mA → nA → (G → F2)) (s : G) {c : nA → F2}
    (hc : augMatrix A *ᵥ c = 0) : constLeft nA mA G c ∈ (lp A s).C_X.dual := by
  change _ ∈ (LinearCode.ofGenerator (hX A s)).dual
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext ⟨i, ⟨⟩, g⟩
  rw [hX_mulVec_apply]
  have h1 := blockMatrix_mulVec_const A c i g
  simp only [constLeft, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, add_zero, Pi.zero_apply]
  rw [h1, hc, Pi.zero_apply]

/-- The horizontal part vanishes on `Z`-stabilizers. -/
theorem rowSum_eq_zero_of_mem_C_Z (A : mA → nA → (G → F2)) (s : G)
    {z : (nA × Unit × G) ⊕ (mA × Unit × G) → F2} (hz : z ∈ (lp A s).C_Z) :
    rowSum nA mA G z = 0 := by
  change z ∈ LinearCode.ofGenerator (hZ A s) at hz
  obtain ⟨y, rfl⟩ := LinearCode.mem_ofGenerator.1 hz
  funext j
  simp only [rowSum_apply, vecMul_hZ_inl, Finset.sum_add_distrib, Pi.zero_apply]
  rw [show ∑ x, y (j, (), x * s) = ∑ x, y (j, (), x) from
    Equiv.sum_comp (Equiv.mulRight s) (fun g => y (j, (), g))]
  exact CharTwo.add_self_eq_zero _

/-- **A `Z`-logical candidate is a stabilizer plus a vertical class exactly when its horizontal
part vanishes** (arXiv:2012.09271v3, line 365 with Panteleev–Kalachev, arXiv:2012.04068v2, §V,
Lemma 4: `u(1) = 0` gives `u = (1 + s) h`, and `(u, v) + ((1 + s) h, B(A) h)` vanishes on the left
block). -/
theorem mem_sup_vertZ_iff (A : mA → nA → (G → F2)) {s : G}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) {z : (nA × Unit × G) ⊕ (mA × Unit × G) → F2}
    (hz : z ∈ (lp A s).C_X.dual) :
    z ∈ (lp A s).C_Z ⊔ vertZ A s ↔ rowSum nA mA G z = 0 := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    rw [map_add, rowSum_eq_zero_of_mem_C_Z A s ha, zero_add]
    funext j
    simp [(mem_leftZero.1 hb.2)]
  · intro hrow
    obtain ⟨h, hh⟩ := exists_eq_add_rt hs (fun p => z (Sum.inl (p.1, (), p.2)))
      (fun j => congrFun hrow j)
    set w : (nA × Unit × G) ⊕ (mA × Unit × G) → F2 :=
      Sum.elim (fun q => (h + rt s h) (q.1, q.2.2))
        (fun q => (LiftedExpanderBound.blockMatrix A *ᵥ h) (q.1, q.2.2))
      with hw
    have hwZ : w ∈ (lp A s).C_Z := mem_C_Z_of_eq A s h rfl rfl
    have hzw : z + w ∈ vertZ A s := by
      refine ⟨Submodule.add_mem _ hz ((lp A s).C_Z_le_C_X_dual hwZ), fun q => ?_⟩
      obtain ⟨j, ⟨⟩, g⟩ := q
      have := congrFun hh (j, g)
      simp only at this
      simp only [Pi.add_apply, hw, Sum.elim_inl]
      rw [this]
      exact CharTwo.add_self_eq_zero _
    refine Submodule.mem_sup.2 ⟨w, hwZ, z + w, hzw, ?_⟩
    rw [add_comm z, ← add_assoc, F2.vec_add_self, zero_add]

/-- **The horizontal split of `LP(A, 1 + s)` for `|G|` odd** (arXiv:2012.09271v3,
§`sec:subsystemofourthing`, lines 381–394, with the decomposition of lines 341–365): gauge
vectors are the candidates vanishing on the left block, horizontal qubits are those of the left
block, and a `Z`-candidate `z` differs from an element of `C_Z + V_Z` by the constant lift of its
horizontal part, since `π ∘ ι = |G| = 1`. -/
theorem liftedSplit (A : mA → nA → (G → F2)) {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s)
    (hodd : Odd (Fintype.card G)) :
    (lp A s).IsHorizontalSplit (vertX A s) (vertZ A s) fun q => q.isLeft = true := by
  refine ⟨inf_le_left, inf_le_left, fun w hw q hq => ?_, fun z hz => ?_⟩
  · cases q with
    | inl a => exact hw.2 a
    | inr _ => simp at hq
  · refine ⟨constLeft nA mA G (rowSum nA mA G z), fun q hq => ?_, ?_⟩
    · cases q with
      | inl _ => simp at hq
      | inr _ => rfl
    · have hc := constLeft_mem_dual A s (augMatrix_mulVec_rowSum A s hz)
      refine (mem_sup_vertZ_iff A hs (Submodule.add_mem _ hz hc)).2 ?_
      rw [map_add, rowSum_constLeft_of_odd hodd]
      exact F2.vec_add_self _

/-- **Logical qubits of the horizontal subsystem code** (arXiv:2012.09271v3, Theorem
`thm:encodingratecircle`, lines 367–373): for `s` generating `G` and `|G|` odd it encodes exactly
`dim ker A(1)` qubits, the dimension of the base code. -/
theorem numLogical_liftedSplit (A : mA → nA → (G → F2)) {s : G}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card G)) :
    (liftedSplit A hs hodd).subsystem.numLogical =
      finrank F2 (LinearMap.ker (augMatrix A).mulVecLin) := by
  have S := liftedSplit A hs hodd
  set K := LinearMap.ker (augMatrix A).mulVecLin
  refine le_antisymm ?_ ?_
  · refine (S.numLogical_le_finrank_map (rowSum nA mA G)
      fun z hz h0 => (mem_sup_vertZ_iff A hs hz).2 h0).trans (Submodule.finrank_mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact augMatrix_mulVec_rowSum A s hz
  · have hfr : finrank F2 K = finrank F2 (K.map (constLeft nA mA G)) :=
      (Submodule.equivMapOfInjective _ constLeft_injective K).finrank_eq
    rw [hfr]
    refine S.finrank_le_numLogical ?_ ?_
    · rintro _ ⟨c, hc, rfl⟩
      exact constLeft_mem_dual A s hc
    · refine eq_bot_iff.2 fun t ht => ?_
      obtain ⟨⟨c, -, rfl⟩, h2⟩ := ht
      have h3 := (mem_sup_vertZ_iff A hs (S.gaugeZ_le h2)).1 h2
      rw [rowSum_constLeft_of_odd hodd] at h3
      rw [h3, map_zero]
      exact Submodule.zero_mem _

end LiftedSplit

/-! ### The Breuckmann–Eberhardt code -/

section BE

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {J : Type} [Fintype J] [DecidableEq J]
variable (H : Subgroup G) [DecidablePred (· ∈ H)]

/-- The horizontal split of the Breuckmann–Eberhardt code `C(X, L) ⊗_H C(C_ℓ)` for `|H|` odd
(arXiv:2012.09271v3, §`sec:subsystemofourthing`; `liftedSplit`). -/
theorem beSplit {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) {s : H}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card H)) :
    (beCode H t h s).IsHorizontalSplit
      (vertX (tannerLift (quotEdge H t) (quotVoltage H t) h) s)
      (vertZ (tannerLift (quotEdge H t) (quotVoltage H t) h) s) fun q => q.isLeft = true :=
  liftedSplit (tannerLift (quotEdge H t) (quotVoltage H t) h) hs hodd

/-- **The horizontal subsystem balanced product code** of Breuckmann–Eberhardt
(arXiv:2012.09271v3, §`sec:subsystemofourthing`, lines 381–394): the vertical classes of `beCode`
are gauge qubits. -/
noncomputable def beSubsystem {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) {s : H}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card H)) :
    SubsystemCode ((((G ⧸ H) × J) × Unit × H) ⊕ (((G ⧸ H) × Fin r) × Unit × H)) :=
  (beSplit H t h hs hodd).subsystem

/-- **`K = dim H₁(C(X/H, L))`** (arXiv:2012.09271v3, Theorem `thm:encodingratecircle`, lines
367–373, and Corollary `cor:distanceboundssybsystemcode`, line 441): the horizontal subsystem code
encodes exactly as many qubits as the Tanner code of the quotient graph `X/H`. -/
theorem numLogical_beSubsystem {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) {s : H}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card H)) :
    (beSubsystem H t h hs hodd).numLogical =
      finrank F2 (LinearMap.ker (tannerMatrix (quotEdge H t) h).mulVecLin) := by
  have := numLogical_liftedSplit (tannerLift (quotEdge H t) (quotVoltage H t) h) hs hodd
  rw [augMatrix_tannerLift] at this
  exact this

/-- **Rate of the horizontal subsystem code** (arXiv:2012.09271v3, Corollary
`cor:distanceboundssybsystemcode`, line 441: `K ≥ (2k_L/s − 1)|X₁|/ℓ`, here with `r` checks per
vertex): `(|J| − r) |G| ≤ K |H|`. -/
theorem card_sub_mul_card_le_numLogical_beSubsystem {r : ℕ} (t : J → G)
    (h : Matrix (Fin r) (J ⊕ J) F2) {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s)
    (hodd : Odd (Fintype.card H)) :
    (Fintype.card J - r) * Fintype.card G ≤
      (beSubsystem H t h hs hodd).numLogical * Fintype.card H := by
  rw [numLogical_beSubsystem]
  set T := tannerMatrix (quotEdge H t) h
  have h1 := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
  have h2 := Matrix.rank_le_card_height T
  have h3 : T.rank = finrank F2 (LinearMap.range T.mulVecLin) := T.finrank_range_mulVecLin.symm
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at h1
  rw [Fintype.card_prod, Fintype.card_fin] at h2
  rw [← card_quotient_mul_card H]
  have h4 : Fintype.card (G ⧸ H) * (Fintype.card J - r) ≤
      finrank F2 (LinearMap.ker T.mulVecLin) := by
    rw [Nat.mul_sub]; omega
  calc (Fintype.card J - r) * (Fintype.card (G ⧸ H) * Fintype.card H)
      = Fintype.card (G ⧸ H) * (Fintype.card J - r) * Fintype.card H := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h4

/-- The horizontal subsystem code encodes at most as many qubits as `beCode`. -/
theorem numLogical_beSubsystem_le {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) {s : H}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card H)) :
    (beSubsystem H t h hs hodd).numLogical ≤ (beCode H t h s).toStabCode.numLogical :=
  (beSplit H t h hs hodd).numLogical_le

/-- **A light `Z`-candidate of `beCode` is a stabilizer plus a vertical class**
(arXiv:2012.09271v3, Theorem `thm:distho`, case 1, lines 396–414): if `s` generates `H` and the
Cayley Tanner matrix is `(α, β)`-expanding with `β > 0`, a `Z`-logical candidate of weight below
`min(α/2, αβ/4) |J| |G|` has zero horizontal part, so lies in `C_Z + V_Z`. No hypothesis on the
checks of the quotient Tanner code and none on the parity of `|H|`. -/
theorem mem_sup_vertZ_beCode_of_lt {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} (hβ : 0 < β)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    {z : (((G ⧸ H) × J) × Unit × H) ⊕ (((G ⧸ H) × Fin r) × Unit × H) → F2}
    (hz : z ∈ (beCode H t h s).C_X.dual)
    (hw : hammingNorm z < ⌈min (α / 2) (α * β / 4) * (Fintype.card J * Fintype.card G)⌉₊) :
    z ∈ (beCode H t h s).C_Z ⊔ vertZ (tannerLift (quotEdge H t) (quotVoltage H t) h) s := by
  by_contra hn
  have hrow : rowSum _ _ _ z ≠ 0 := fun h0 =>
    hn ((mem_sup_vertZ_iff (tannerLift (quotEdge H t) (quotVoltage H t) h) hs hz).2 h0)
  obtain ⟨e, he⟩ := Function.ne_iff.1 hrow
  have h1 := le_hammingNorm_of_horizontal H t h hs hβ hexp hz ⟨e, he⟩
  have h2 := Nat.lt_ceil.1 hw
  linarith

/-- **Dressed `Z`-distance of the horizontal subsystem code** (arXiv:2012.09271v3, Corollary
`cor:distanceboundssybsystemcode`, lines 435–457, bound on `D_Z`): every dressed `Z`-logical of
weight below `⌈min(α/2, αβ/4) |J| |G|⌉` is a gauge operator. Linear in the number `|J| |G|` of
edges of the Cayley graph; the checks of the quotient Tanner code may be dependent. -/
theorem dressedZ_beSubsystem {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card H)) {α β : ℝ}
    (hβ : 0 < β) (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β) :
    ∀ z ∈ (((beCode H t h s).C_X ⊔ vertX (tannerLift (quotEdge H t) (quotVoltage H t) h) s) ⊓
        ((beCode H t h s).C_Z ⊔ vertZ (tannerLift (quotEdge H t) (quotVoltage H t) h) s).dual).dual,
      hammingNorm z < ⌈min (α / 2) (α * β / 4) * (Fintype.card J * Fintype.card G)⌉₊ →
        z ∈ (beCode H t h s).C_Z ⊔ vertZ (tannerLift (quotEdge H t) (quotVoltage H t) h) s :=
  (beSplit H t h hs hodd).dressedZ fun _ hz hw => mem_sup_vertZ_beCode_of_lt H t h hs hβ hexp hz hw

/-- `X`-distance of `beCode` from the Panteleev–Kalachev bound (`le_distance_beCode`). -/
theorem xDistGE_beCode {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} {w : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hrow : (tannerMatrix (cayleyEdge t) h).RowWeightLe w)
    (hcol : (tannerMatrix (cayleyEdge t) h).ColWeightLe w)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    (hexpT : IsExpanding (tannerMatrix (cayleyEdge t) h)ᵀ α β) :
    (beCode H t h s).XDistGE
      ⌈min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w)) * Fintype.card H⌉₊ := by
  refine CSSCode.le_xDistance_iff.1 ((le_distance_beCode H t h hs hα hβ hrow hcol hexp
    hexpT).trans ?_)
  rw [CSSCode.distance_toStabCode]
  exact min_le_left _ _

/-- **Dressed `X`-distance of the horizontal subsystem code** (arXiv:2012.09271v3, Corollary
`cor:distanceboundssybsystemcode`, bound on `D_X`, from Theorem `thm:distco`): every dressed
`X`-logical of weight below `⌈γ |H|⌉`, `γ = min(α/2, αβ/4, α min(β, 1)/(4w))`, is a gauge
operator. -/
theorem dressedX_beSubsystem {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card H)) {α β : ℝ} {w : ℕ}
    (hα : 0 < α) (hβ : 0 < β)
    (hrow : (tannerMatrix (cayleyEdge t) h).RowWeightLe w)
    (hcol : (tannerMatrix (cayleyEdge t) h).ColWeightLe w)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    (hexpT : IsExpanding (tannerMatrix (cayleyEdge t) h)ᵀ α β) :
    ∀ x ∈ (((beCode H t h s).C_Z ⊔ vertZ (tannerLift (quotEdge H t) (quotVoltage H t) h) s) ⊓
        ((beCode H t h s).C_X ⊔ vertX (tannerLift (quotEdge H t) (quotVoltage H t) h) s).dual).dual,
      hammingNorm x < ⌈min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w)) * Fintype.card H⌉₊ →
        x ∈ (beCode H t h s).C_X ⊔ vertX (tannerLift (quotEdge H t) (quotVoltage H t) h) s :=
  (beSplit H t h hs hodd).dressedX_of_xDistGE
    (xDistGE_beCode H t h hs hα hβ hrow hcol hexp hexpT)

/-- **Parameters of the horizontal subsystem balanced product code** (arXiv:2012.09271v3,
Corollary `cor:distanceboundssybsystemcode`, lines 435–457; review §4.4, L584–585). For `s`
generating `H` with `|H|` odd, a Cayley Tanner matrix with row and column weights at most `w`,
`(α, β)`-expanding together with its transpose (`α, β > 0`): the subsystem code has
`(|J| + r)|G|` qubits, `K = dim ker T(X/H)` with `(|J| − r)|G| ≤ K |H| ≤ (|J| + r)|G|`, and dressed
distance at least `min(⌈γ |H|⌉, ⌈min(α/2, αβ/4) |J| |G|⌉)`. No hypothesis on the checks of the
quotient Tanner code. -/
theorem parameters_beSubsystem {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card H)) {α β : ℝ} {w : ℕ}
    (hα : 0 < α) (hβ : 0 < β)
    (hrow : (tannerMatrix (cayleyEdge t) h).RowWeightLe w)
    (hcol : (tannerMatrix (cayleyEdge t) h).ColWeightLe w)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    (hexpT : IsExpanding (tannerMatrix (cayleyEdge t) h)ᵀ α β) :
    Fintype.card ((((G ⧸ H) × J) × Unit × H) ⊕ (((G ⧸ H) × Fin r) × Unit × H)) =
        (Fintype.card J + r) * Fintype.card G ∧
      (beSubsystem H t h hs hodd).numLogical =
        finrank F2 (LinearMap.ker (tannerMatrix (quotEdge H t) h).mulVecLin) ∧
      (Fintype.card J - r) * Fintype.card G ≤
        (beSubsystem H t h hs hodd).numLogical * Fintype.card H ∧
      (beSubsystem H t h hs hodd).numLogical * Fintype.card H ≤
        (Fintype.card J + r) * Fintype.card G ∧
      ((min ⌈min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w)) * Fintype.card H⌉₊
          ⌈min (α / 2) (α * β / 4) * (Fintype.card J * Fintype.card G)⌉₊ : ℕ) : ℕ∞) ≤
        (beSubsystem H t h hs hodd).dressedDistance := by
  refine ⟨card_qubits_beCode H, numLogical_beSubsystem H t h hs hodd,
    card_sub_mul_card_le_numLogical_beSubsystem H t h hs hodd,
    (Nat.mul_le_mul_right _ (numLogical_beSubsystem_le H t h hs hodd)).trans
      (numLogical_beCode_mul_card_le H t h hs), ?_⟩
  refine SubsystemCode.le_dressedDistance_iff.2 ((beSplit H t h hs hodd).dressedDistGE ?_ ?_)
  · exact fun x hx hw => Submodule.mem_sup_left
      (xDistGE_beCode H t h hs hα hβ hrow hcol hexp hexpT x hx hw)
  · exact fun z hz hw => mem_sup_vertZ_beCode_of_lt H t h hs hβ hexp hz hw

end BE

end BalancedProductCodes
