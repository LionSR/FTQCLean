/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.StabilizerCapacity
import FTQCLean.Stabilizer.SideInfoHashing

/-!
# The DiVincenzo–Shor–Smolin rate for the quantum capacity of the depolarizing channel

`FTQCLean.Stabilizer.SideInfoHashing` proves that the concatenation of the three-qubit repetition
code with random outer stabilizer codes, decoded with the inner syndromes as side information,
recovers independent depolarizing errors at every rate below the DiVincenzo–Shor–Smolin rate
`dssRate p = (1 - H₂(L | S))/3` (`StabCode.dss_rate_achievable`), stated for the physical success
probability `StabCode.physSuccProb`. Its scope note leaves open that the side-information decoder
is a decoder of a single stabilizer code. This file closes that gap and turns the result into a
lower bound on the quantum capacity `Capacity.quantumCapacity` (Gottesman, Chapter 19,
degenerate codes beat the hashing bound).

**The concatenated code** (`catHat`, `catCode`). On `n` blocks of three qubits and `j` padding
qubits, the classes of the concatenated stabilizer are those with no inner syndrome
(`catSyn`, the parities measured by `Z₁Z₂`, `Z₂Z₃`), no bit flip on the padding (`catPadX`, the
padding qubits are stabilized by `Z`), and an outer logical class (`catLog`, through
`X̄ = XXX`, `Z̄ = Z₁`) in the outer stabilizer. This subspace is isotropic
(`isIsotropic_catHat`), every class commuting with it has no inner syndrome, no padding bit
flip, and an outer logical class commuting with the outer stabilizer (`of_mem_dual_catHat`), and
its dimension is at most `r + 2n + j` (`finrank_catHat_le`), so the concatenated code encodes at
least as many qubits as the outer code (`numLogical_le_numLogical_catCode`).

**The decoder** (`catCorr`, `exists_physSuccProb_le_succProb_catHat`). The concatenated syndrome
determines the inner syndromes, the padding bit flips and the outer syndrome of the logical
class, so the side-information decoder `D` is a correction table of the concatenated code:
undo the inner syndromes and the padding bit flips, and apply the outer correction lifted to the
blocks. It succeeds whenever `D` does, so its Pauli-frame success probability is at least
`physSuccProb`; with `succProb_le_fidelity_frameCode` this is a lower bound on the entanglement
fidelity of a capacity code.

## Main results

* `exists_physSuccProb_le_succProb_catHat`: the physical DSS model is a decoder of the
  concatenated stabilizer code.
* `isAchievableQRate_depolarizingChannel_of_lt_dssRate`: every rate `0 ≤ R < dssRate p` is
  achievable on the depolarizing channel.
* `dssRate_le_quantumCapacity_depolarizingChannel`: **`Q(D_p) ≥ dssRate p`**.
* `hashingRate_neg_and_quantumCapacity_pos`: at `p = 0.19` the hashing rate is negative but
  `Q(D_p) > 0`.

## Restrictions

The inner code is the three-qubit repetition code of `FTQCLean.Stabilizer.DegenerateHashing`,
the channel is the depolarizing channel. The non-additivity of the coherent information
(`Q⁽¹⁾(D_p) < Q(D_p)` for some `p`) would also need an upper bound on the single-letter coherent
information of `D_p`, which is not formalized.
-/

open Finset

namespace Capacity

open Pauli StabCode CosetDecoding

/-! ### The concatenation of an outer code with the three-qubit repetition code -/

section Concatenation

variable {B P : Type}

/-- In `F2`, `a + b = 0` means `b = a`. -/
theorem f2_eq_of_add_eq_zero {a b : F2} (h : a + b = 0) : b = a := by
  have key : ∀ a b : F2, a + b = 0 → b = a := by decide
  exact key a b h

/-- The `x` part of a qubit of block `i` of the concatenated register. -/
abbrev bx (u : Symp (B × Fin 3 ⊕ P) F2) (i : B) (k : Fin 3) : F2 :=
  u (Sum.inl (Sum.inl (i, k)))

/-- The `z` part of a qubit of block `i` of the concatenated register. -/
abbrev bz (u : Symp (B × Fin 3 ⊕ P) F2) (i : B) (k : Fin 3) : F2 :=
  u (Sum.inr (Sum.inl (i, k)))

/-- The inner syndromes of the blocks: the parities `x₁ + x₂`, `x₂ + x₃` measured by the
stabilizers `Z₁Z₂`, `Z₂Z₃` of the repetition code. -/
def catSyn : Symp (B × Fin 3 ⊕ P) F2 →ₗ[F2] (B → F2 × F2) where
  toFun u i := (bx u i 0 + bx u i 1, bx u i 1 + bx u i 2)
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, Prod.mk_add_mk]
    congr 1 <;> ring
  map_smul' c u := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk]
    congr 1 <;> ring

/-- The bit flips of the padding qubits, detected by their stabilizers `Z`. -/
def catPadX : Symp (B × Fin 3 ⊕ P) F2 →ₗ[F2] (P → F2) where
  toFun u t := u (Sum.inl (Sum.inr t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The logical classes of the blocks, as an outer Pauli class: the bit flip `x₁` of the first
qubit and the phase flip parity `z₁ + z₂ + z₃` (the logical operators `X̄ = XXX`, `Z̄ = Z₁`). -/
def catLog : Symp (B × Fin 3 ⊕ P) F2 →ₗ[F2] Symp B F2 where
  toFun u := Symp.mk (fun i ↦ bx u i 0) (fun i ↦ bz u i 0 + bz u i 1 + bz u i 2)
  map_add' u v := by
    funext j
    cases j
    · simp only [Symp.mk_inl, Pi.add_apply]
    · simp only [Symp.mk_inr, Pi.add_apply]
      ring
  map_smul' c u := by
    funext j
    cases j
    · simp only [Symp.mk_inl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · simp only [Symp.mk_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring

/-- The classes of the **concatenated stabilizer**: inner stabilizers `Z Z` of the blocks, `Z` on
the padding qubits, and the outer stabilizers lifted through `X̄ = XXX`, `Z̄ = Z₁`. A class
belongs to it exactly when it has no inner syndrome, no bit flip on the padding, and an outer
logical class in the outer stabilizer. -/
def catHat [Fintype B] (S : StabCode B) : Submodule F2 (Symp (B × Fin 3 ⊕ P) F2) where
  carrier := {u | catSyn u = 0 ∧ catPadX u = 0 ∧ catLog u ∈ S.hat}
  add_mem' {u v} hu hv := ⟨by rw [map_add, hu.1, hv.1, add_zero],
    by rw [map_add, hu.2.1, hv.2.1, add_zero], by rw [map_add]; exact add_mem hu.2.2 hv.2.2⟩
  zero_mem' := ⟨map_zero _, map_zero _, by rw [map_zero]; exact zero_mem _⟩
  smul_mem' c u hu := ⟨by rw [map_smul, hu.1, smul_zero], by rw [map_smul, hu.2.1, smul_zero],
    by rw [map_smul]; exact Submodule.smul_mem _ _ hu.2.2⟩

theorem mem_catHat [Fintype B] {S : StabCode B} {u : Symp (B × Fin 3 ⊕ P) F2} :
    u ∈ catHat S ↔ catSyn u = 0 ∧ catPadX u = 0 ∧ catLog u ∈ S.hat :=
  Iff.rfl

/-- Without inner syndrome the three bit flips of a block agree. -/
theorem bx_eq_of_catSyn_eq_zero {u : Symp (B × Fin 3 ⊕ P) F2} (h : catSyn u = 0) (i : B) :
    bx u i 1 = bx u i 0 ∧ bx u i 2 = bx u i 0 := by
  have h1 := congrArg Prod.fst (congrFun h i)
  have h2 := congrArg Prod.snd (congrFun h i)
  simp only [catSyn, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  have e1 : bx u i 1 = bx u i 0 := f2_eq_of_add_eq_zero h1
  exact ⟨e1, (f2_eq_of_add_eq_zero h2).trans e1⟩

variable [Fintype B] [Fintype P]

/-- **The symplectic form of the concatenation** on classes without inner syndrome or padding
bit flip is the form of their outer logical classes. -/
theorem form_eq_form_catLog {u w : Symp (B × Fin 3 ⊕ P) F2} (hu : catSyn u = 0)
    (hu' : catPadX u = 0) (hw : catSyn w = 0) (hw' : catPadX w = 0) :
    Symp.form u w = Symp.form (catLog u) (catLog w) := by
  have pu : ∀ t, u (Sum.inl (Sum.inr t)) = 0 := fun t ↦ congrFun hu' t
  have pw : ∀ t, w (Sum.inl (Sum.inr t)) = 0 := fun t ↦ congrFun hw' t
  simp only [Symp.form_apply, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_three, Symp.x_apply, Symp.z_apply, catLog, LinearMap.coe_mk, AddHom.coe_mk,
    Symp.mk_inl, Symp.mk_inr, pu, pw, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨a1, a2⟩ := bx_eq_of_catSyn_eq_zero hu i
  obtain ⟨b1, b2⟩ := bx_eq_of_catSyn_eq_zero hw i
  simp only [bx] at a1 a2 b1 b2
  rw [a1, a2, b1, b2]
  ring

/-- The concatenated classes form an isotropic subspace. -/
theorem isIsotropic_catHat (S : StabCode B) : Symp.IsIsotropic (catHat (P := P) S) := by
  rw [Symp.isIsotropic_iff]
  intro u hu w hw
  rw [form_eq_form_catLog hu.1 hu.2.1 hw.1 hw.2.1]
  exact Symp.isIsotropic_iff.1 S.isIsotropic_hat _ hu.2.2 _ hw.2.2

/-- The outer class `a` lifted to the concatenated register through `X̄ = XXX`, `Z̄ = Z₁`. -/
def catLift (a : Symp B F2) : Symp (B × Fin 3 ⊕ P) F2 :=
  Symp.mk (Sum.elim (fun ik ↦ Symp.x a ik.1) 0)
    (Sum.elim (fun ik ↦ if ik.2 = 0 then Symp.z a ik.1 else 0) 0)

omit [Fintype P] in
theorem catLift_mem_catHat {S : StabCode B} {a : Symp B F2} (ha : a ∈ S.hat) :
    catLift (P := P) a ∈ catHat S := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simp only [catSyn, catLift, LinearMap.coe_mk, AddHom.coe_mk, Symp.mk_inl, Sum.elim_inl,
      Pi.zero_apply, CharTwo.add_self_eq_zero, Prod.mk_zero_zero]
  · funext t
    simp [catPadX, catLift]
  · convert ha using 1
    apply Symp.ext_xz <;> funext i <;> simp [catLog, catLift]

/-- The form of a lifted outer class with any class is the outer form with its logical class. -/
theorem form_catLift (a : Symp B F2) (u : Symp (B × Fin 3 ⊕ P) F2) :
    Symp.form (catLift a) u = Symp.form a (catLog u) := by
  simp only [Symp.form_apply, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_three, Symp.x_apply, Symp.z_apply, catLog, catLift, LinearMap.coe_mk,
    AddHom.coe_mk, Symp.mk_inl, Symp.mk_inr, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Fin.reduceEq,
    zero_mul, add_zero]
  ring

omit [Fintype P] in
/-- A class without bit flips whose phase flips have even parity in every block is a
concatenated stabilizer (a product of the inner `Z Z` and of the padding `Z`). -/
theorem mk_zero_mem_catHat {S : StabCode B} (c : B × Fin 3 ⊕ P → F2)
    (hc : ∀ i, c (Sum.inl (i, 0)) + c (Sum.inl (i, 1)) + c (Sum.inl (i, 2)) = 0) :
    Symp.mk 0 c ∈ catHat S := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simp [catSyn]
  · funext t
    simp [catPadX]
  · convert S.hat.zero_mem using 1
    apply Symp.ext_xz <;> funext i <;> simp [catLog, hc]

/-- **The concatenated syndromes**: a class commuting with the concatenated stabilizer has no
inner syndrome, no padding bit flip, and an outer logical class commuting with the outer
stabilizer. -/
theorem of_mem_dual_catHat {S : StabCode B}
    {u : Symp (B × Fin 3 ⊕ P) F2} (hu : u ∈ Symp.dual (catHat S)) :
    catSyn u = 0 ∧ catPadX u = 0 ∧ catLog u ∈ Symp.dual S.hat := by
  classical
  rw [Symp.mem_dual] at hu
  have hz : ∀ c : B × Fin 3 ⊕ P → F2, Symp.form (Symp.mk 0 c) u = c ⬝ᵥ Symp.x u := fun c ↦ by
    simp [Symp.form_apply]
  have hpair : ∀ q₁ q₂ : B × Fin 3 ⊕ P, (∀ i, (Pi.single q₁ 1 + Pi.single q₂ 1 :
      B × Fin 3 ⊕ P → F2) (Sum.inl (i, 0)) + (Pi.single q₁ 1 + Pi.single q₂ 1 :
      B × Fin 3 ⊕ P → F2) (Sum.inl (i, 1)) + (Pi.single q₁ 1 + Pi.single q₂ 1 :
      B × Fin 3 ⊕ P → F2) (Sum.inl (i, 2)) = 0) → Symp.x u q₁ + Symp.x u q₂ = 0 := by
    intro q₁ q₂ hc
    have := hu _ (mk_zero_mem_catHat _ hc)
    rwa [hz, add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul] at this
  refine ⟨?_, ?_, ?_⟩
  · funext i
    refine Prod.ext ?_ ?_
    · refine hpair _ _ fun i' ↦ ?_
      by_cases h : i' = i
      · subst h
        simp
        rfl
      · simp [h]
    · refine hpair _ _ fun i' ↦ ?_
      by_cases h : i' = i
      · subst h
        simp
        rfl
      · simp [h]
  · funext t
    have := hu _ (mk_zero_mem_catHat (S := S) (Pi.single (Sum.inr t) 1) fun i ↦ by simp)
    rwa [hz, single_dotProduct, one_mul] at this
  · rw [Symp.mem_dual]
    intro a ha
    rw [← form_catLift]
    exact hu _ (catLift_mem_catHat ha)

/-- The phase flips of the second and third qubits of the blocks and of the padding qubits, which
together with the outer logical class determine a concatenated stabilizer class. -/
def catRest : Symp (B × Fin 3 ⊕ P) F2 →ₗ[F2] (B → F2) × (B → F2) × (P → F2) where
  toFun u := (fun i ↦ bz u i 1, fun i ↦ bz u i 2, fun t ↦ u (Sum.inr (Sum.inr t)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The dimension of the concatenated stabilizer**: at most `r + 2 n + j` for an outer
stabilizer of rank `r` on `n` blocks and `j` padding qubits. -/
theorem finrank_catHat_le (S : StabCode B) :
    Module.finrank F2 (catHat (P := P) S) ≤
      S.rank + (Fintype.card B + Fintype.card B + Fintype.card P) := by
  set φ := catLog.domRestrict (catHat (P := P) S) with hφ
  have hrange : Module.finrank F2 (LinearMap.range φ) ≤ S.rank := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨u, rfl⟩
    exact u.property.2.2
  set ψ := (catRest (B := B) (P := P)).comp ((catHat S).subtype.comp (LinearMap.ker φ).subtype)
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨u, hu⟩, hk⟩ h0
    have hlog : catLog u = 0 := hk
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun w ↦ w.2.1) h0
    have h3 := congrArg (fun w ↦ w.2.2) h0
    simp only [ψ, catRest, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply, Submodule.coe_subtype, Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
    have hx0 : ∀ i, bx u i 0 = 0 := fun i ↦ congrFun hlog (Sum.inl i)
    have hz : ∀ i, bz u i 0 + bz u i 1 + bz u i 2 = 0 := fun i ↦ congrFun hlog (Sum.inr i)
    have hz1 : ∀ i, bz u i 1 = 0 := fun i ↦ congrFun h1 i
    have hz2 : ∀ i, bz u i 2 = 0 := fun i ↦ congrFun h2 i
    have hp : ∀ t, u (Sum.inr (Sum.inr t)) = 0 := fun t ↦ congrFun h3 t
    have hpx : ∀ t, u (Sum.inl (Sum.inr t)) = 0 := fun t ↦ congrFun hu.2.1 t
    refine Subtype.ext (Subtype.ext (?_ : u = 0))
    funext j
    rcases j with (⟨i, k⟩ | t) | (⟨i, k⟩ | t)
    · obtain ⟨a1, a2⟩ := bx_eq_of_catSyn_eq_zero hu.1 i
      fin_cases k
      · exact hx0 i
      · exact a1.trans (hx0 i)
      · exact a2.trans (hx0 i)
    · exact hpx t
    · fin_cases k
      · have := hz i
        rw [hz1, hz2, add_zero, add_zero] at this
        exact this
      · exact hz1 i
      · exact hz2 i
    · exact hp t
  have hker := LinearMap.finrank_le_finrank_of_injective hψ
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at hker
  have := LinearMap.finrank_range_add_finrank_ker φ
  omega

/-- The correction of the concatenated code: undo the inner syndromes `s` by bit flips of the
second and third qubits, undo the padding bit flips `t`, and apply the outer correction `L`
lifted through `X̄ = XXX`, `Z̄ = Z₁`. -/
def catCorr (s : B → F2 × F2) (t : P → F2) (L : Symp B F2) : Symp (B × Fin 3 ⊕ P) F2 :=
  Symp.mk
    (Sum.elim (fun ik ↦ (![Symp.x L ik.1, Symp.x L ik.1 + (s ik.1).1,
      Symp.x L ik.1 + (s ik.1).1 + (s ik.1).2] : Fin 3 → F2) ik.2) t)
    (Sum.elim (fun ik ↦ if ik.2 = 0 then Symp.z L ik.1 else 0) 0)

omit [Fintype B] [Fintype P] in
theorem catSyn_catCorr (s : B → F2 × F2) (t : P → F2) (L : Symp B F2) :
    catSyn (catCorr s t L) = s := by
  have key : ∀ a s₁ s₂ : F2, a + (a + s₁) = s₁ ∧ a + s₁ + (a + s₁ + s₂) = s₂ := by decide
  funext i
  simp only [catSyn, catCorr, LinearMap.coe_mk, AddHom.coe_mk, Symp.mk_inl, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact Prod.ext (key _ _ (s i).2).1 (key _ _ _).2

omit [Fintype B] [Fintype P] in
theorem catPadX_catCorr (s : B → F2 × F2) (t : P → F2) (L : Symp B F2) :
    catPadX (catCorr s t L) = t :=
  rfl

omit [Fintype B] [Fintype P] in
theorem catLog_catCorr (s : B → F2 × F2) (t : P → F2) (L : Symp B F2) :
    catLog (catCorr s t L) = L := by
  apply Symp.ext_xz <;> funext i <;> simp [catLog, catCorr]

omit [Fintype P] in
/-- **The concatenated decoder succeeds when the outer decoder does**: if the outer correction
`L` of the logical class is right up to an outer stabilizer, the correction `catCorr` of the
concatenated code is right up to a concatenated stabilizer. -/
theorem sub_catCorr_mem_catHat {S : StabCode B} {v : Symp (B × Fin 3 ⊕ P) F2}
    {L : Symp B F2} (h : catLog v - L ∈ S.hat) :
    v - catCorr (catSyn v) (catPadX v) L ∈ catHat S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_sub, catSyn_catCorr, sub_self]
  · rw [map_sub, catPadX_catCorr, sub_self]
  · rwa [map_sub, catLog_catCorr]

/-- The qubits of a concatenated register as `n` blocks of three-qubit errors and the padding. -/
def catEquiv : Symp (B × Fin 3 ⊕ P) F2 ≃ (B → Err3) × (P → F2 × F2) where
  toFun v := (fun i ↦ ((bx v i 0, bz v i 0), (bx v i 1, bz v i 1), (bx v i 2, bz v i 2)),
    fun t ↦ (v (Sum.inl (Sum.inr t)), v (Sum.inr (Sum.inr t))))
  invFun Ew := Symp.mk
    (Sum.elim (fun ik ↦ (![(Ew.1 ik.1).1, (Ew.1 ik.1).2.1, (Ew.1 ik.1).2.2] : Fin 3 → F2 × F2)
      ik.2 |>.1) fun t ↦ (Ew.2 t).1)
    (Sum.elim (fun ik ↦ (![(Ew.1 ik.1).1, (Ew.1 ik.1).2.1, (Ew.1 ik.1).2.2] : Fin 3 → F2 × F2)
      ik.2 |>.2) fun t ↦ (Ew.2 t).2)
  left_inv v := by
    funext j
    rcases j with (⟨i, k⟩ | t) | (⟨i, k⟩ | t) <;> try fin_cases k
    all_goals rfl
  right_inv _ := rfl

omit [Fintype B] [Fintype P] in
theorem blockSyndromes_catEquiv (v : Symp (B × Fin 3 ⊕ P) F2) :
    blockSyndromes (catEquiv v).1 = catSyn v :=
  rfl

omit [Fintype B] [Fintype P] in
theorem blockLogical_catEquiv (v : Symp (B × Fin 3 ⊕ P) F2) :
    blockLogical (catEquiv v).1 = catLog v := by
  apply Symp.ext_xz <;> rfl

/-- The independent depolarizing distribution of the concatenated register factors into the
blocks and the padding. -/
theorem iidPauli_catEquiv (p : ℝ) (v : Symp (B × Fin 3 ⊕ P) F2) :
    iidPauli (depolarizingDist p) v =
      (∏ i, errProb3 p ((catEquiv v).1 i)) * ∏ t, depolarizingDist p ((catEquiv v).2 t) := by
  rw [iidPauli_eq, Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_three]
  rfl

/-- **The physical DSS model is a decoder of the concatenated stabilizer code.** For every syndrome
map `σc` of the concatenated code that determines the inner syndromes, the padding bit flips
and the outer syndrome of the logical class, the side-information decoder `D` of
`StabCode.physSuccProb` is a correction table of the concatenated code, and its Pauli-frame
success probability is at least the physical success probability. -/
theorem exists_physSuccProb_le_succProb_catHat [DecidableEq B] [DecidableEq P] {Syn Syn' : Type}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : StabCode B) (σ : Symp B F2 → Syn)
    (D : (B → F2 × F2) → Syn → Symp B F2) (σc : Symp (B × Fin 3 ⊕ P) F2 → Syn')
    (hσc : ∀ u w, σc u = σc w →
      catSyn u = catSyn w ∧ catPadX u = catPadX w ∧ σ (catLog u) = σ (catLog w)) :
    ∃ Q : Syn' → Symp (B × Fin 3 ⊕ P) F2, physSuccProb p S σ D ≤
      succProb (catHat S).toAddSubgroup σc (iidPauli (depolarizingDist p)) Q := by
  classical
  set C : Symp (B × Fin 3 ⊕ P) F2 → Symp (B × Fin 3 ⊕ P) F2 :=
    fun u ↦ catCorr (catSyn u) (catPadX u) (D (catSyn u) (σ (catLog u))) with hC
  refine ⟨fun s ↦ if h : ∃ u, σc u = s then C h.choose else 0, ?_⟩
  have hQ : ∀ v, (if h : ∃ u, σc u = σc v then C h.choose else 0) = C v := by
    intro v
    have h : ∃ u, σc u = σc v := ⟨v, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true h)]
    obtain ⟨e1, e2, e3⟩ := hσc _ _ h.choose_spec
    simp only [hC, e1, e2, e3]
  have hR : ∑ v : Symp (B × Fin 3 ⊕ P) F2,
      (if catLog v - D (catSyn v) (σ (catLog v)) ∈ S.hat then
        iidPauli (depolarizingDist p) v else 0) = physSuccProb p S σ D := by
    rw [← (catEquiv (B := B) (P := P)).symm.sum_comp, Fintype.sum_prod_type, physSuccProb]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    have hw : ∑ w : P → F2 × F2, ∏ t, depolarizingDist p (w t) = 1 := by
      rw [← Fintype.prod_sum]
      simp [sum_depolarizingDist]
    simp only [← blockLogical_catEquiv, ← blockSyndromes_catEquiv, iidPauli_catEquiv,
      Equiv.apply_symm_apply, Submodule.mem_toAddSubgroup]
    split_ifs with h
    · rw [← Finset.mul_sum, hw, mul_one]
    · rw [Finset.sum_const_zero, mul_zero]
  rw [← hR, CosetDecoding.succProb]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [hQ v]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (sub_catCorr_mem_catHat h1) h2
  · exact iidPauli_nonneg (depolarizingDist_nonneg hp0 hp1) v
  · exact le_rfl

end Concatenation

/-! ### Relabelling the qubits -/

section Reindex

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem isIsotropic_map_reindex {W : Submodule F2 (Symp ι F2)} (hW : Symp.IsIsotropic W)
    (e : ι ≃ κ) : Symp.IsIsotropic (W.map (Symp.reindex (K := F2) e).toLinearMap) := by
  rw [Symp.isIsotropic_iff]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [LinearEquiv.coe_toLinearMap, Symp.form_reindex]
  exact Symp.isIsotropic_iff.1 hW u hu w hw

omit [DecidableEq ι] [DecidableEq κ] in
theorem reindex_mem_dual_map_iff {W : Submodule F2 (Symp ι F2)} (e : ι ≃ κ) (d : Symp ι F2) :
    Symp.reindex e d ∈
        Symp.dual (W.map (Symp.reindex (K := F2) e).toLinearMap) ↔ d ∈ Symp.dual W := by
  simp only [Symp.mem_dual]
  constructor
  · intro h v hv
    have := h _ ⟨v, hv, rfl⟩
    rwa [LinearEquiv.coe_toLinearMap, Symp.form_reindex] at this
  · rintro h _ ⟨v, hv, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, Symp.form_reindex]
    exact h v hv

omit [DecidableEq ι] [DecidableEq κ] in
theorem iidPauli_reindex (q : F2 × F2 → ℝ) (e : ι ≃ κ) (v : Symp ι F2) :
    iidPauli q (Symp.reindex e v) = iidPauli q v := by
  rw [iidPauli_eq, iidPauli_eq]
  refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
  change q (v (Sum.inl i), v (Sum.inr i)) =
    q (Symp.reindex e v (Sum.inl (e i)), Symp.reindex e v (Sum.inr (e i)))
  rw [Symp.reindex_apply_inl, Symp.reindex_apply_inr, Equiv.symm_apply_apply]

/-- Relabelling the qubits does not change the success probability of a correction table. -/
theorem succProb_map_reindex {Syn : Type} (W : Submodule F2 (Symp ι F2)) (e : ι ≃ κ)
    (σ : Symp κ F2 → Syn) (q : F2 × F2 → ℝ) (Q : Syn → Symp κ F2) :
    succProb (W.map (Symp.reindex (K := F2) e).toLinearMap).toAddSubgroup σ
        (iidPauli q) Q =
      succProb W.toAddSubgroup (fun v ↦ σ (Symp.reindex e v)) (iidPauli q)
        (fun s ↦ (Symp.reindex e).symm (Q s)) := by
  unfold CosetDecoding.succProb
  rw [← (Symp.reindex e : Symp ι F2 ≃ₗ[F2] Symp κ F2).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [LinearEquiv.coe_toEquiv, Submodule.mem_toAddSubgroup, iidPauli_reindex]
  have : Symp.reindex e v - Q (σ (Symp.reindex e v)) =
      Symp.reindex e (v - (Symp.reindex e).symm (Q (σ (Symp.reindex e v)))) := by
    rw [map_sub, LinearEquiv.apply_symm_apply]
  have key : Symp.reindex e v - Q (σ (Symp.reindex e v)) ∈
      (W.map (Symp.reindex (K := F2) e).toLinearMap).toAddSubgroup ↔
      v - (Symp.reindex e).symm (Q (σ (Symp.reindex e v))) ∈ W.toAddSubgroup := by
    rw [this, Submodule.mem_toAddSubgroup, Submodule.mem_toAddSubgroup, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.1 h1) h2
  · exact absurd (key.2 h2) h1
  · rfl

end Reindex

/-! ### The DSS codes as capacity codes -/

section DSSCode

variable {n j m : ℕ}

/-- **The concatenated stabilizer code** of the outer code `S` on `n` blocks of the three-qubit
repetition code and `j` padding qubits in `|0⟩`, on the `m` qubits `Fin m` relabelled by
`eqv`. -/
noncomputable def catCode (eqv : Fin n × Fin 3 ⊕ Fin j ≃ Fin m) (S : StabCode (Fin n)) :
    StabCode (Fin m) :=
  StabCode.ofSigns (isIsotropic_map_reindex (isIsotropic_catHat S) eqv) fun _ ↦ false

theorem hat_catCode (eqv : Fin n × Fin 3 ⊕ Fin j ≃ Fin m) (S : StabCode (Fin n)) :
    (catCode eqv S).hat = (catHat S).map (Symp.reindex (K := F2) eqv).toLinearMap :=
  StabCode.hat_ofSigns _ _

/-- The concatenated code encodes at least as many qubits as the outer code. -/
theorem numLogical_le_numLogical_catCode (eqv : Fin n × Fin 3 ⊕ Fin j ≃ Fin m)
    (S : StabCode (Fin n)) : S.numLogical ≤ (catCode eqv S).numLogical := by
  have h1 := (catCode eqv S).rank_add_numLogical
  have h2 := S.rank_add_numLogical
  have hr : (catCode eqv S).rank = Module.finrank F2 (catHat (P := Fin j) S) := by
    rw [StabCode.rank, hat_catCode]
    exact LinearEquiv.finrank_map_eq _ _
  have hb := finrank_catHat_le (P := Fin j) S
  have hc := Fintype.card_congr eqv
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc h1 h2 hb
  omega

-- Elaborating arithmetic on `repCondEntropy p` (e.g. in `linarith`) otherwise unfolds the finite
-- sums defining the entropy and exceeds the recursion limit.
attribute [local irreducible] repCondEntropy

/-- **The DSS rate is achievable in the Hilbert-space model**: on the depolarizing channel, every
rate `0 ≤ R < dssRate p = (1 - H₂(L | S))/3` is achievable, by the concatenation of the
three-qubit repetition code with random outer stabilizer codes, decoded with the inner syndromes
as side information (`StabCode.dss_rate_achievable`), turned into capacity codes
(`exists_physSuccProb_le_succProb_catHat`, `succProb_le_fidelity_frameCode`). Channel uses
beyond a multiple of three are padding qubits prepared in `|0⟩`. -/
theorem isAchievableQRate_depolarizingChannel_of_lt_dssRate {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < dssRate p) :
    IsAchievableQRate (depolarizingChannel p) R := by
  have hw : ∀ i, 0 ≤ (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp <;> linarith
  intro ε hε
  obtain ⟨N, hN⟩ := dss_rate_achievable hp0 hp1 hR0 hR hε
  refine ⟨3 * N + 3 * ⌈2 * R / ε⌉₊ + 3, fun m hm ↦ ?_⟩
  have hnm : m / 3 * 3 + m % 3 = m := by omega
  obtain ⟨S, hk, hdec⟩ := hN (m / 3) (by omega)
  obtain ⟨gen, hgen⟩ := S.exists_isBasis
  have hσ := hgen.isGeneratedBy.sympSyndrome_eq_iff
  obtain ⟨D, hD⟩ := hdec (sympSyndrome gen) hσ
  let eqv : Fin (m / 3) × Fin 3 ⊕ Fin (m % 3) ≃ Fin m :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hnm))
  obtain ⟨gen', hgen'⟩ := (catCode eqv S).exists_isBasis
  obtain ⟨L⟩ := (catCode eqv S).exists_logicalFrame
  obtain ⟨F, -, -, -⟩ := exists_frame hgen' L
  obtain ⟨z⟩ := F.toLogicalFrame.nonempty_zeroState
  have hσc : ∀ u w : Symp (Fin (m / 3) × Fin 3 ⊕ Fin (m % 3)) F2,
      sympSyndrome F.gen (Symp.reindex eqv u) = sympSyndrome F.gen (Symp.reindex eqv w) →
      catSyn u = catSyn w ∧ catPadX u = catPadX w ∧
        sympSyndrome gen (catLog u) = sympSyndrome gen (catLog w) := by
    intro u w h
    have h1 := (F.isBasis.isGeneratedBy.sympSyndrome_eq_iff _ _).1 h
    rw [Submodule.mem_toAddSubgroup, ← map_sub, hat_catCode, reindex_mem_dual_map_iff] at h1
    obtain ⟨e1, e2, e3⟩ := of_mem_dual_catHat h1
    rw [map_sub, sub_eq_zero] at e1 e2
    rw [map_sub] at e3
    exact ⟨e1, e2, (hσ _ _).2 e3⟩
  obtain ⟨Q, hQ⟩ := exists_physSuccProb_le_succProb_catHat hp0 hp1 S (sympSyndrome gen) D
    (fun u ↦ sympSyndrome F.gen (Symp.reindex eqv u)) hσc
  let e : Fin (2 ^ (catCode eqv S).numLogical) ≃ (Fin (catCode eqv S).numLogical → F2) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have hfid := succProb_le_fidelity_frameCode F z (fun s ↦ Symp.reindex eqv (Q s)) e hw
  rw [pauliDist_depolarizing, hat_catCode, succProb_map_reindex] at hfid
  simp only [LinearEquiv.symm_apply_apply] at hfid
  refine ⟨2 ^ (catCode eqv S).numLogical, ?_, frameCode F z _ e _, hD.trans (hQ.trans hfid)⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
    le_div_iff₀ hm0]
  have hceil : 2 * R / ε ≤ ⌈2 * R / ε⌉₊ := Nat.le_ceil _
  have hcm : ((⌈2 * R / ε⌉₊ : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈2 * R / ε⌉₊ ≤ m)
  have h2R : 2 * R ≤ ε * m := by
    have := hceil.trans hcm
    rw [div_le_iff₀ hε] at this
    linarith
  have hmn : (m : ℝ) = 3 * (m / 3 : ℕ) + (m % 3 : ℕ) := by exact_mod_cast (by omega)
  have hj2 : ((m % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : m % 3 ≤ 2)
  have hnl : (S.numLogical : ℝ) ≤ (catCode eqv S).numLogical := by
    exact_mod_cast numLogical_le_numLogical_catCode eqv S
  have hRj := mul_le_mul_of_nonneg_left hj2 hR0
  nlinarith

/-- **Degenerate codes beat the hashing bound for the quantum capacity**: the quantum capacity of
the depolarizing channel is at least the DiVincenzo–Shor–Smolin rate,
`Q(D_p) ≥ (1 - H₂(L | S))/3` (DiVincenzo–Shor–Smolin 1998; Gottesman, Chapter 19). -/
theorem dssRate_le_quantumCapacity_depolarizingChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dssRate p ≤ quantumCapacity (depolarizingChannel p) := by
  have hN := isTP_depolarizingChannel hp0 hp1
  refine le_of_forall_lt_imp_le_of_dense fun R hR ↦ ?_
  rcases lt_or_ge R 0 with hR0 | hR0
  · exact hR0.le.trans (quantumCapacity_nonneg hN)
  · exact le_csSup (bddAbove_achievable hN)
      (isAchievableQRate_depolarizingChannel_of_lt_dssRate hp0 hp1 hR0 hR)

/-- **A positive quantum capacity beyond the hashing bound**: at `p = 0.19` the hashing rate
`1 - H₂(p)` of the depolarizing channel is negative, but its quantum capacity is positive
(DiVincenzo–Shor–Smolin). -/
theorem hashingRate_neg_and_quantumCapacity_pos :
    hashingRate (19 / 100) < 0 ∧ 0 < quantumCapacity (depolarizingChannel (19 / 100)) :=
  ⟨hashingRate_neg_lt_dssRate.1, hashingRate_neg_lt_dssRate.2.trans_le
    (dssRate_le_quantumCapacity_depolarizingChannel (by norm_num) (by norm_num))⟩

end DSSCode

end Capacity
