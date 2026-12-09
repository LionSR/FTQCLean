/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.BB84Sifting

/-!
# BB84 with per-position sifting and a random key/test selection

`FTQCLean.Crypto.BB84Sifting` sifts **groups of three** positions. This file formalizes the
textbook sifting rule of BB84 (Gottesman, Ch. 21; Shor-Preskill 2000): **each position is kept
iff Alice's and Bob's bases agree** (probability `1/2`, independently), and then Alice chooses,
uniformly at random among the kept positions, the key and test positions. The protocol is reduced
to `BB84.bb84_prepareMeasure_keyRate_security` through `BB84.siftedState_eq`.

## The protocol

`L` positions are transmitted. Alice and Bob choose the bases `β p = (Alice's, Bob's)` of every
position uniformly at random (`BB84.BasisData`, `4^L` values) and announce them after Bob's
measurement. Position `p` is **kept** iff `(β p).1 = (β p).2` (`BB84.keptPos`). Alice then
chooses, uniformly among all **valid selections** (`BB84.validSel β`), an injective
`ι : Fin N × Fin 3 ↪ Fin L` with `ι (g, 0)` (the key position of triple `g`) and `ι (g, 1)` (its
bit-error test position) kept in the computational basis and `ι (g, 2)` (its phase-error test
position) kept in the Hadamard basis, and announces it. The protocol **aborts** if there is no
valid selection (fewer than `2 N` positions kept in the computational basis or fewer than `N` in
the Hadamard basis). The other positions, kept or not, are discarded. Then prepare-and-measure
BB84 runs on the selected positions (`BB84.perPosState`: the key bits at `ι (g, 0)`, the test
bits at `ι (g, 1)`, `ι (g, 2)`, by `BB84.keptBits_skel_selRoles`).

## The reduction

The roles act on the selections by `ι ↦ ι ∘ (g, k) ↦ (g, ω g k)` (`BB84.roleAct`). Every
selection is `roleAct (selRoles ι) (skel ι)` for a canonical representative `skel ι` of its
orbit (the **unordered** triples of selected positions, `BB84.skel`) and unique roles
(`BB84.selRoles`). For a fixed skeleton the protocol is prepare-and-measure BB84 with the roles
`selRoles ι` and the attack `BB84.reducedAttack` absorbing the discarded positions
(`BB84.perPosState_eq`), and **conditioned on the skeleton the roles are uniformly random**
(`BB84.sum_selWeight_fiber`, `BB84.sum_fiber_eq`): permuting the positions inside the selected
triples (with the bases) maps the data of one role assignment bijectively to those of another
and preserves the weight `1 / #validSel β` of the uniform selection. Averaged over the skeletons
the prepare-and-measure bound applies.

## Main results

* `BB84.bb84_perPosition_keyRate_security`: **BB84 with per-position sifting and a uniformly
  random key/test selection is secure at the key rate `1 - 2 H(δ)`**: for all large `N`, every
  number `L` of transmitted positions and every attack, the distance from an ideal key, weighted
  by the passing probability and averaged over the public bases, selections and codes (abort
  contributing `0`), is at most `ε`.
* `BB84.card_keptPos_eq`: **the kept set is uniformly distributed** over the subsets of the
  positions (`2^L` basis choices for each); `BB84.card_mem_keptPos`: each position is kept with
  probability exactly `1/2`; `BB84.expected_card_keptPos`: **the expected number of kept
  positions is exactly `L / 2`**.
* `BB84.perPos_abort_prob_le`, `BB84.tendsto_perPos_abort_prob`: the abort probability is at
  most `C(L, L + 1 - 2N) (3/4)^{L + 1 - 2N} + C(L, L + 1 - N) (3/4)^{L + 1 - N}` and tends to
  `0` as `L → ∞` for fixed `N`.

## Scope

* The key is taken from positions kept in the computational basis only, and every key position
  is paired with one bit-error and one phase-error test position: this is the triple structure
  of `BB84.bb84_prepareMeasure_keyRate_security`. Kept positions beyond the `3 N` selected ones
  are discarded (the expected `L / 2` kept positions are used at the rate `3 N / (L / 2)`); a
  key drawn from both bases (Hadamard-rotated CSS codes) is not formalized.
* Eve learns all public data: the bound is averaged over the bases, the selection and the code,
  as the bound of `BB84.bb84_prepareMeasure_keyRate_security` is averaged over the roles.

## References

* P. W. Shor and J. Preskill, *Simple proof of security of the BB84 quantum key distribution
  protocol*, Phys. Rev. Lett. 85, 441 (2000).
* D. Gottesman, *Quantum Error Correction and Fault Tolerance*, Ch. 21.
-/

open Matrix Finset BellPair
open scoped Kronecker ComplexOrder

namespace BB84

/-! ### Roles acting on selections -/

section RoleAction

variable {G P : Type}

/-- The permutation `(g, k) ↦ (g, ω g k)` of the positions of the triples. -/
def roleEquiv (ω : Roles G) : G × Fin 3 ≃ G × Fin 3 where
  toFun p := (p.1, ω p.1 p.2)
  invFun p := (p.1, (ω p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- **The roles acting on a selection**: `(roleAct ω ι) (g, k) = ι (g, ω g k)`. -/
def roleAct (ω : Roles G) (ι : G × Fin 3 ↪ P) : G × Fin 3 ↪ P :=
  (roleEquiv ω).toEmbedding.trans ι

@[simp]
theorem roleAct_apply (ω : Roles G) (ι : G × Fin 3 ↪ P) (p : G × Fin 3) :
    roleAct ω ι p = ι (p.1, ω p.1 p.2) :=
  rfl

theorem roleAct_one (ι : G × Fin 3 ↪ P) : roleAct 1 ι = ι := by
  ext p
  simp

theorem roleAct_roleAct (ω ω' : Roles G) (ι : G × Fin 3 ↪ P) :
    roleAct ω' (roleAct ω ι) = roleAct (ω * ω') ι := by
  ext p
  simp

theorem roleAct_inv (ω : Roles G) (ι : G × Fin 3 ↪ P) : roleAct ω⁻¹ (roleAct ω ι) = ι := by
  rw [roleAct_roleAct, mul_inv_cancel, roleAct_one]

/-- The roles of a selection relative to a fixed one are unique. -/
theorem roleAct_left_injective {ω ω' : Roles G} {ι : G × Fin 3 ↪ P}
    (h : roleAct ω ι = roleAct ω' ι) : ω = ω' := by
  funext g
  ext k
  have := congrArg Prod.snd (ι.injective (DFunLike.congr_fun h (g, k)))
  exact congrArg Fin.val this

/-- Two selections are equivalent if they differ by roles: they select the same unordered
triples. -/
def roleSetoid (G P : Type) : Setoid (G × Fin 3 ↪ P) where
  r ι ι' := ∃ ω : Roles G, ι' = roleAct ω ι
  iseqv := by
    refine ⟨fun ι => ⟨1, (roleAct_one ι).symm⟩, fun {ι ι'} ⟨ω, h⟩ => ⟨ω⁻¹, ?_⟩,
      fun {ι ι' ι''} ⟨ω, h⟩ ⟨ω', h'⟩ => ⟨ω * ω', ?_⟩⟩
    · rw [h, roleAct_inv]
    · rw [h', h, roleAct_roleAct]

/-- **The skeleton of a selection**: a canonical representative of its class under the roles,
i.e. of the unordered triples it selects. -/
noncomputable def skel (ι : G × Fin 3 ↪ P) : G × Fin 3 ↪ P :=
  (Quotient.mk (roleSetoid G P) ι).out

theorem exists_eq_roleAct_skel (ι : G × Fin 3 ↪ P) : ∃ ω : Roles G, ι = roleAct ω (skel ι) :=
  Quotient.mk_out (s := roleSetoid G P) ι

/-- **The roles of a selection** relative to its skeleton. -/
noncomputable def selRoles (ι : G × Fin 3 ↪ P) : Roles G :=
  (exists_eq_roleAct_skel ι).choose

theorem roleAct_selRoles_skel (ι : G × Fin 3 ↪ P) : roleAct (selRoles ι) (skel ι) = ι :=
  (exists_eq_roleAct_skel ι).choose_spec.symm

theorem skel_roleAct (ω : Roles G) (ι : G × Fin 3 ↪ P) : skel (roleAct ω ι) = skel ι := by
  rw [skel, skel, Quotient.sound (s := roleSetoid G P) (⟨ω⁻¹, (roleAct_inv ω ι).symm⟩ :
    (roleSetoid G P) (roleAct ω ι) ι)]

theorem skel_skel (ι : G × Fin 3 ↪ P) : skel (skel ι) = skel ι := by
  conv_rhs => rw [← roleAct_selRoles_skel ι, skel_roleAct]

theorem selRoles_roleAct_skel (ω : Roles G) (ι : G × Fin 3 ↪ P) :
    selRoles (roleAct ω (skel ι)) = ω := by
  have h := roleAct_selRoles_skel (roleAct ω (skel ι))
  rw [skel_roleAct, skel_skel] at h
  exact roleAct_left_injective h

theorem skel_apply_selRoles (ι : G × Fin 3 ↪ P) (g : G) (k : Fin 3) :
    skel ι (g, selRoles ι g k) = ι (g, k) := by
  conv_rhs => rw [← roleAct_selRoles_skel ι]
  rfl

end RoleAction

/-! ### The protocol -/

section Protocol

variable {L N : ℕ}

/-- **The public basis data** of `L` transmitted positions: Alice's and Bob's bases at each
position (`false` for the computational basis, `true` for the Hadamard basis). -/
abbrev BasisData (L : ℕ) : Type := Fin L → Bool × Bool

/-- **The kept positions**: those where Alice's and Bob's bases agree. -/
def keptPos (β : BasisData L) : Finset (Fin L) := {p | (β p).1 = (β p).2}

/-- The basis of the role `k` of a triple: the Hadamard basis for the phase-error test `k = 2`. -/
def roleBasis (k : Fin 3) : Bool := decide (k = 2)

/-- **The valid selections** for the bases `β`: the key and bit-error test positions kept in the
computational basis, the phase-error test positions kept in the Hadamard basis. -/
noncomputable def validSel (β : BasisData L) : Finset (Fin N × Fin 3 ↪ Fin L) :=
  {ι | ∀ q, β (ι q) = (roleBasis q.2, roleBasis q.2)}

theorem mem_keptPos_of_mem_validSel {β : BasisData L} {ι : Fin N × Fin 3 ↪ Fin L}
    (h : ι ∈ validSel β) (q : Fin N × Fin 3) : ι q ∈ keptPos β := by
  have := (mem_filter.1 h).2 q
  simp [keptPos, this]

/-- Alice's bases. -/
def aliceB (β : BasisData L) : Fin L → Bool := fun p => (β p).1

/-- Bob's bases. -/
def bobB (β : BasisData L) : Fin L → Bool := fun p => (β p).2

/-- **The splitting of the transmitted positions** into the selected ones (through the skeleton)
and the discarded ones. -/
noncomputable def selSplit (ι : Fin N × Fin 3 ↪ Fin L) :
    Fin L ≃ (Fin N × Fin 3) ⊕ {p // p ∉ univ.map (skel ι)} :=
  splitEquiv (skel ι)

/-- **The selected bits in the order of the roles**: the bit of role `k` of triple `g` is the
bit at `ι (g, k)`. So `keyPart (selRoles ι)` reads the key positions `ι (g, 0)`, and the test
part the test positions `ι (g, 1)`, `ι (g, 2)`. -/
theorem keptBits_skel_selRoles (ι : Fin N × Fin 3 ↪ Fin L) (a : Fin L → F2) (g : Fin N)
    (k : Fin 3) : keptBits (selSplit ι) a (g, selRoles ι g k) = a (ι (g, k)) := by
  simp only [keptBits, selSplit, splitEquiv_symm_inl, skel_apply_selRoles]

theorem keyPart_keptBits_selSplit (ι : Fin N × Fin 3 ↪ Fin L) (a : Fin L → F2) :
    keyPart (selRoles ι) (keptBits (selSplit ι) a) = fun g => a (ι (g, 0)) := by
  funext g
  exact keptBits_skel_selRoles ι a g 0

/-- On a valid selection the bases at the selected positions are those of the roles. -/
theorem keptBases_selSplit {β : BasisData L} {ι : Fin N × Fin 3 ↪ Fin L} (h : ι ∈ validSel β)
    {f : Bool × Bool → Bool} (hf : ∀ b, f (b, b) = b) :
    keptBases (selSplit ι) (fun p => f (β p)) = testBases (selRoles ι) := by
  funext s
  obtain ⟨g, j⟩ := s
  have hj : (g, j) = (g, selRoles ι g ((selRoles ι g).symm j)) := by simp
  simp only [keptBases, selSplit, splitEquiv_symm_inl]
  rw [hj, skel_apply_selRoles, (mem_filter.1 h).2, hf, testBases, roleBasis]
  simp only [Equiv.apply_symm_apply]
  simp only [Equiv.symm_apply_eq]

/-- **The state of the per-position sifted protocol** for the public bases `β` and the
selection `ι`: random bits on all positions, Alice's states in her bases, Eve's attack, Bob's
measurement in his bases, and prepare-and-measure BB84 on the selected positions with the key at
`ι (g, 0)` and the tests at `ι (g, 1)`, `ι (g, 2)` (`BB84.keptBits_skel_selRoles`). -/
noncomputable def perPosState {E : Type} (thr t : ℕ) (M : (Matrix (Fin N) (Fin N) F2)ˣ)
    (RX RZ : Finset (Fin N)) (β : BasisData L) (ι : Fin N × Fin 3 ↪ Fin L)
    (Att : KrausFamily (Fin L → F2) ((Fin L → F2) × E)) :=
  siftedState thr t (selRoles ι) M RX RZ (selSplit ι) (aliceB β) (bobB β) Att

/-- **On a valid selection the per-position sifted protocol is prepare-and-measure BB84** with
the roles of the selection and the attack absorbing the discarded positions. -/
theorem perPosState_eq {E : Type} (thr t : ℕ) (M : (Matrix (Fin N) (Fin N) F2)ˣ)
    (RX RZ : Finset (Fin N)) {β : BasisData L} {ι : Fin N × Fin 3 ↪ Fin L} (h : ι ∈ validSel β)
    (Att : KrausFamily (Fin L → F2) ((Fin L → F2) × E)) :
    perPosState thr t M RX RZ β ι Att =
      pmTranscriptState thr t (selRoles ι) M RX RZ (reducedAttack (selSplit ι) Att) :=
  siftedState_eq thr t M RX RZ _ (keptBases_selSplit h fun _ => rfl)
    (keptBases_selSplit h fun _ => rfl) Att

end Protocol

/-! ### Conditioned on the skeleton, the roles are uniformly random -/

section Uniform

/-- **Equal weights on the fibres.** If for all `y`, `ω`, `ω'` a weight-preserving bijection
of `X` maps the fibre over `(y, ω)` into the fibre over `(y, ω')`, the total weights of the
fibres over `(y, ω)` do not depend on `ω`. -/
theorem sum_fiber_le {X Y Ω : Type} [Fintype X] [DecidableEq Y] [DecidableEq Ω]
    (sk : X → Y) (rl : X → Ω) (w : X → ℝ) (hw0 : ∀ x, 0 ≤ w x) (T : Y → Ω → Ω → X ≃ X)
    (hw : ∀ y ω ω' x, w (T y ω ω' x) = w x)
    (hT : ∀ y ω ω' x, sk x = y → rl x = ω → sk (T y ω ω' x) = y ∧ rl (T y ω ω' x) = ω')
    (y : Y) (ω ω' : Ω) :
    ∑ x with sk x = y ∧ rl x = ω, w x ≤ ∑ x with sk x = y ∧ rl x = ω', w x := by
  classical
  calc ∑ x with sk x = y ∧ rl x = ω, w x
      = ∑ x with sk x = y ∧ rl x = ω, w (T y ω ω' x) :=
        Finset.sum_congr rfl fun x _ => (hw y ω ω' x).symm
    _ = ∑ z ∈ ({x | sk x = y ∧ rl x = ω} : Finset X).image (T y ω ω'), w z :=
        (Finset.sum_image fun x _ x' _ h => (T y ω ω').injective h).symm
    _ ≤ ∑ x with sk x = y ∧ rl x = ω', w x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hw0 z
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        rw [mem_filter] at hx ⊢
        exact ⟨mem_univ _, hT y ω ω' x hx.2.1 hx.2.2⟩

/-- **The fibre decomposition**: with equal fibre weights, a weighted sum of a function of the
skeleton and the roles is a sum over skeletons of the fibre weight times the sum over all
roles. -/
theorem sum_fiber_eq {X Y Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω] [DecidableEq Y]
    [DecidableEq Ω] [One Ω] (sk : X → Y) (rl : X → Ω) (w : X → ℝ)
    (hfib : ∀ y ω, ∑ x with sk x = y ∧ rl x = ω, w x = ∑ x with sk x = y ∧ rl x = 1, w x)
    (F : Y → Ω → ℝ) :
    ∑ x, w x * F (sk x) (rl x) =
      ∑ y, (∑ x with sk x = y ∧ rl x = 1, w x) * ∑ ω, F y ω := by
  rw [← Finset.sum_fiberwise univ (fun x => (sk x, rl x)) (fun x => w x * F (sk x) (rl x)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h : ∑ x with (sk x, rl x) = (y, ω), w x * F (sk x) (rl x) =
      ∑ x with sk x = y ∧ rl x = ω, w x * F y ω := by
    refine Finset.sum_congr (by simp only [Prod.mk.injEq]) fun x hx => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    rw [h1, h2]
  rw [h, ← Finset.sum_mul, hfib]

variable {L N : ℕ}

/-- The permutation of the positions moving the roles `ω` of the skeleton `y` to the roles
`ω'`: `y (g, ω g k) ↦ y (g, ω' g k)`, fixing the positions outside the skeleton. -/
noncomputable def rolePerm (y : Fin N × Fin 3 ↪ Fin L) (ω ω' : Roles (Fin N)) :
    Equiv.Perm (Fin L) :=
  Equiv.Perm.viaFintypeEmbedding ((roleEquiv ω).symm.trans (roleEquiv ω')) y

theorem rolePerm_roleAct (y : Fin N × Fin 3 ↪ Fin L) (ω ω' : Roles (Fin N)) :
    (roleAct ω y).trans (rolePerm y ω ω').toEmbedding = roleAct ω' y := by
  refine DFunLike.ext _ _ fun p => ?_
  simp only [Function.Embedding.trans_apply, roleAct_apply, Equiv.coe_toEmbedding, rolePerm,
    Equiv.Perm.viaFintypeEmbedding_apply_image]
  exact congrArg y (congrArg (roleEquiv ω') ((roleEquiv ω).symm_apply_apply p))

/-- The public data moved by a permutation `ρ` of the positions. -/
def permData (ρ : Equiv.Perm (Fin L)) :
    BasisData L × (Fin N × Fin 3 ↪ Fin L) ≃ BasisData L × (Fin N × Fin 3 ↪ Fin L) where
  toFun x := (x.1 ∘ ρ.symm, x.2.trans ρ.toEmbedding)
  invFun x := (x.1 ∘ ρ, x.2.trans ρ.symm.toEmbedding)
  left_inv x := Prod.ext (funext fun p => congrArg x.1 (ρ.symm_apply_apply p))
    (DFunLike.ext _ _ fun p => ρ.symm_apply_apply (x.2 p))
  right_inv x := Prod.ext (funext fun p => congrArg x.1 (ρ.apply_symm_apply p))
    (DFunLike.ext _ _ fun p => ρ.apply_symm_apply (x.2 p))

theorem mem_validSel_permData {ρ : Equiv.Perm (Fin L)} {β : BasisData L}
    {ι : Fin N × Fin 3 ↪ Fin L} :
    ι.trans ρ.toEmbedding ∈ validSel (β ∘ ρ.symm) ↔ ι ∈ validSel β := by
  simp [validSel]

theorem card_validSel_permData (ρ : Equiv.Perm (Fin L)) (β : BasisData L) :
    #(validSel (N := N) (β ∘ ρ.symm)) = #(validSel (N := N) β) := by
  have h : validSel (N := N) (β ∘ ρ.symm) = (validSel β).map
      ⟨fun ι => ι.trans ρ.toEmbedding, fun ι ι' h =>
        DFunLike.ext _ _ fun p => ρ.injective (DFunLike.congr_fun h p)⟩ := by
    ext κ
    simp only [mem_map]
    refine ⟨fun hκ => ⟨κ.trans ρ.symm.toEmbedding, ?_, ?_⟩, ?_⟩
    · rw [← mem_validSel_permData (ρ := ρ)]
      convert hκ using 1
      exact DFunLike.ext _ _ fun p => ρ.apply_symm_apply (κ p)
    · exact DFunLike.ext _ _ fun p => ρ.apply_symm_apply (κ p)
    · rintro ⟨ι, hι, rfl⟩
      exact mem_validSel_permData.2 hι
  rw [h, card_map]

/-- **The weight of the uniform selection**: `1 / #validSel β` on the valid selections. -/
noncomputable def selWeight (x : BasisData L × (Fin N × Fin 3 ↪ Fin L)) : ℝ :=
  if x.2 ∈ validSel x.1 then (#(validSel (N := N) x.1) : ℝ)⁻¹ else 0

theorem selWeight_nonneg (x : BasisData L × (Fin N × Fin 3 ↪ Fin L)) : 0 ≤ selWeight x := by
  unfold selWeight
  split_ifs <;> positivity

theorem selWeight_permData (ρ : Equiv.Perm (Fin L)) (x : BasisData L × (Fin N × Fin 3 ↪ Fin L)) :
    selWeight (permData ρ x) = selWeight x := by
  simp only [selWeight, permData, Equiv.coe_fn_mk, mem_validSel_permData,
    card_validSel_permData]

theorem permData_snd (ρ : Equiv.Perm (Fin L)) (x : BasisData L × (Fin N × Fin 3 ↪ Fin L)) :
    (permData ρ x).2 = x.2.trans ρ.toEmbedding :=
  rfl

/-- Moving the roles `ω` of the skeleton `y` to `ω'` maps the data with skeleton `y` and roles
`ω` to data with skeleton `y` and roles `ω'`. -/
theorem permData_rolePerm_fiber (y : Fin N × Fin 3 ↪ Fin L) (ω ω' : Roles (Fin N))
    (x : BasisData L × (Fin N × Fin 3 ↪ Fin L)) (hy : skel x.2 = y) (hω : selRoles x.2 = ω) :
    skel (permData (rolePerm y ω ω') x).2 = y ∧ selRoles (permData (rolePerm y ω ω') x).2 = ω' := by
  have hx : x.2 = roleAct ω y := by rw [← hy, ← hω, roleAct_selRoles_skel]
  have h2 : (permData (rolePerm y ω ω') x).2 = roleAct ω' (skel x.2) := by
    rw [permData_snd, hx, rolePerm_roleAct, skel_roleAct, ← hy, skel_skel]
  rw [h2, skel_roleAct, skel_skel, selRoles_roleAct_skel]
  exact ⟨hy, rfl⟩

/-- **Conditioned on the skeleton, the roles of the selection are uniformly random**: the total
weight of the data with skeleton `y` and roles `ω` does not depend on `ω`. -/
theorem sum_selWeight_fiber (y : Fin N × Fin 3 ↪ Fin L) (ω : Roles (Fin N)) :
    ∑ x with skel x.2 = y ∧ selRoles x.2 = ω, selWeight x =
      ∑ x with skel x.2 = y ∧ selRoles x.2 = 1, selWeight (N := N) (L := L) x :=
  le_antisymm
    (sum_fiber_le (X := BasisData L × (Fin N × Fin 3 ↪ Fin L)) (Y := Fin N × Fin 3 ↪ Fin L)
      (Ω := Roles (Fin N)) (fun x => skel x.2) (fun x => selRoles x.2) (selWeight (L := L) (N := N))
      selWeight_nonneg (fun y ω ω' => permData (rolePerm y ω ω'))
      (fun _ _ _ x => selWeight_permData _ x) permData_rolePerm_fiber y ω 1)
    (sum_fiber_le (X := BasisData L × (Fin N × Fin 3 ↪ Fin L)) (Y := Fin N × Fin 3 ↪ Fin L)
      (Ω := Roles (Fin N)) (fun x => skel x.2) (fun x => selRoles x.2) (selWeight (L := L) (N := N))
      selWeight_nonneg (fun y ω ω' => permData (rolePerm y ω ω'))
      (fun _ _ _ x => selWeight_permData _ x) permData_rolePerm_fiber y 1 ω)

theorem card_basisData : Fintype.card (BasisData L) = 4 ^ L := by
  simp [BasisData, Fintype.card_prod, Fintype.card_bool]

/-- The total weight is the number of non-aborting basis data. -/
theorem sum_selWeight :
    ∑ x : BasisData L × (Fin N × Fin 3 ↪ Fin L), selWeight x ≤ 4 ^ L := by
  rw [Fintype.sum_prod_type]
  calc ∑ β : BasisData L, ∑ ι : Fin N × Fin 3 ↪ Fin L, selWeight (β, ι)
      ≤ ∑ _β : BasisData L, (1 : ℝ) := by
        refine Finset.sum_le_sum fun β _ => ?_
        simp only [selWeight]
        rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos #(validSel (N := N) β) with h | h
        · simp [h]
        · rw [mul_inv_cancel₀ (by positivity)]
    _ = 4 ^ L := by
        rw [sum_const, card_univ, card_basisData, nsmul_eq_mul, mul_one]
        norm_cast

end Uniform

/-! ### Security -/

section Security

open Classical in
/-- **BB84 with per-position sifting and a uniformly random key/test selection is secure at the
key rate `1 - 2 H(δ)`** (Shor-Preskill 2000 with the textbook sifting step). Let `δ < 1/2` be
the tolerated error rate, `0 ≤ R < 1 - 2 H₂(δ)` the key rate and `ε > 0`. For all large `N`
there are a decoding threshold `t` and disjoint check sets `R_X`, `R_Z` such that the key has
**at least `R N` bits** and, for **every number `L` of transmitted positions** and **every
attack** `Att` of Eve on the `L` transmitted BB84 states, the following holds. Alice and Bob
choose the bases of every position uniformly at random (`4^L` basis data `β`); the positions
where the bases agree are kept; Alice chooses a selection `ι` uniformly among the valid ones
(`BB84.validSel β`: key and bit-test positions kept in the computational basis, phase-test
positions in the Hadamard basis; abort if there is none) and the protocol runs on the selected
positions (`BB84.perPosState`). Then there are states `τ ι M` of Eve's system and the public
transcript such that the trace distance between the joint state of the keys, `E` and the
transcript and an ideal key independent of Eve, weighted by the passing probability and averaged
over the public bases, selections and codes, with **abort contributing `0`**, is **at most
`ε`**. -/
theorem bb84_perPosition_keyRate_security {δ R : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hR0 : 0 ≤ R) (hR : R * Real.log 2 + 2 * Real.binEntropy δ < Real.log 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (t : ℕ) (RX RZ : Finset (Fin N)), Disjoint RX RZ ∧
      R * N ≤ Fintype.card (KeySite RX RZ) ∧
      ∀ (L : ℕ) (E : Type) [Fintype E] [Nonempty E]
        (Att : KrausFamily (Fin L → F2) ((Fin L → F2) × E)), Att.IsTP →
        ∃ τ : (Fin N × Fin 3 ↪ Fin L) → (Matrix (Fin N) (Fin N) F2)ˣ →
            Matrix (E × Transcript (Fin N) RZ) (E × Transcript (Fin N) RZ) ℂ,
          (∀ ι M, (τ ι M).PosSemidef ∧ (τ ι M).trace = 1) ∧
          ((4 : ℝ) ^ L * Fintype.card (Matrix (Fin N) (Fin N) F2)ˣ)⁻¹ *
            ∑ β : BasisData L, ∑ ι ∈ validSel β, (#(validSel (N := N) β) : ℝ)⁻¹ *
              ∑ M : (Matrix (Fin N) (Fin N) F2)ˣ,
                weightedDist (perPosState ⌊δ * N⌋₊ t M RX RZ β ι Att)
                  (idealKey (KeySite RX RZ → F2) ⊗ₖ τ ι M) ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := bb84_prepareMeasure_keyRate_security hδ0 hδ hR0 hR hε
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨t, RX, RZ, hd, hkey, hsec⟩ := hN₀ N hN
  refine ⟨t, RX, RZ, hd, hkey, fun L E _ _ Att hAtt => ?_⟩
  choose τA hτA hbA using fun y : Fin N × Fin 3 ↪ Fin L =>
    hsec E (reducedAttack (splitEquiv y) Att) (isTP_reducedAttack _ hAtt)
  refine ⟨fun ι M => τA (skel ι) (selRoles ι) M, fun ι M => hτA _ _ _, ?_⟩
  set C : ℝ := (Fintype.card (Matrix (Fin N) (Fin N) F2)ˣ : ℝ) with hC
  have hCpos : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  let F : (Fin N × Fin 3 ↪ Fin L) → Roles (Fin N) → ℝ := fun y ω =>
    ∑ M, weightedDist (pmTranscriptState ⌊δ * N⌋₊ t ω M RX RZ
      (reducedAttack (splitEquiv y) Att)) (idealKey (KeySite RX RZ → F2) ⊗ₖ τA y ω M)
  -- the sum as a weighted sum over all data
  have hrw : ∑ β : BasisData L, ∑ ι ∈ validSel β, (#(validSel (N := N) β) : ℝ)⁻¹ *
      ∑ M : (Matrix (Fin N) (Fin N) F2)ˣ,
        weightedDist (perPosState ⌊δ * N⌋₊ t M RX RZ β ι Att)
          (idealKey (KeySite RX RZ → F2) ⊗ₖ τA (skel ι) (selRoles ι) M) =
      ∑ x : BasisData L × (Fin N × Fin 3 ↪ Fin L), selWeight x * F (skel x.2) (selRoles x.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_subset (subset_univ (validSel β)) fun ι _ hι => by
      simp only [selWeight, hι, ↓reduceIte, zero_mul]]
    refine Finset.sum_congr rfl fun ι h => ?_
    simp only [selWeight, h, ↓reduceIte]
    refine congrArg _ (Finset.sum_congr rfl fun M _ => ?_)
    rw [perPosState_eq _ _ M RX RZ h]
    rfl
  have hdec := sum_fiber_eq (fun x : BasisData L × (Fin N × Fin 3 ↪ Fin L) => skel x.2)
    (fun x => selRoles x.2) selWeight sum_selWeight_fiber
  have hFle : ∀ y, ∑ ω, F y ω ≤ 6 ^ N * C * ε := fun y => by
    have hb := hbA y
    rw [inv_mul_le_iff₀ (by positivity)] at hb
    simpa only [F, weightedDist, Fintype.card_fin, hC] using hb
  have hc0 : ∀ y : Fin N × Fin 3 ↪ Fin L,
      0 ≤ ∑ x with skel x.2 = y ∧ selRoles x.2 = 1, selWeight (N := N) (L := L) x :=
    fun y => Finset.sum_nonneg fun x _ => selWeight_nonneg x
  have h6 : Fintype.card (Roles (Fin N)) = 6 ^ N := by
    rw [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, card_perm_fin_three]
  have htot : ∑ x : BasisData L × (Fin N × Fin 3 ↪ Fin L), selWeight x =
      ∑ y : Fin N × Fin 3 ↪ Fin L,
        (∑ x with skel x.2 = y ∧ selRoles x.2 = 1, selWeight (N := N) (L := L) x) * 6 ^ N := by
    have := hdec fun _ _ => (1 : ℝ)
    simp only [mul_one] at this
    rw [this]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_const, Finset.card_univ, h6, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hsum : ∑ x : BasisData L × (Fin N × Fin 3 ↪ Fin L),
      selWeight x * F (skel x.2) (selRoles x.2) ≤ C * ε * 4 ^ L := by
    rw [hdec F]
    calc _ ≤ ∑ y : Fin N × Fin 3 ↪ Fin L,
          (∑ x with skel x.2 = y ∧ selRoles x.2 = 1, selWeight (N := N) (L := L) x) *
            (6 ^ N * C * ε) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hFle y) (hc0 y)
      _ = C * ε * ∑ x : BasisData L × (Fin N × Fin 3 ↪ Fin L), selWeight x := by
          rw [htot, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
      _ ≤ C * ε * 4 ^ L := mul_le_mul_of_nonneg_left sum_selWeight (by positivity)
  rw [hrw, inv_mul_le_iff₀ (by positivity)]
  linarith

end Security

/-! ### The number of kept positions -/

section Count

variable {L : ℕ}

/-- **The kept set is uniformly distributed**: for every set `A` of positions exactly `2^L` of
the `4^L` basis data keep exactly the positions of `A` (two agreeing pairs of bases at each
position of `A`, two disagreeing ones elsewhere). -/
theorem card_keptPos_eq (A : Finset (Fin L)) :
    #{β : BasisData L | keptPos β = A} = 2 ^ L := by
  have h : ({β : BasisData L | keptPos β = A} : Finset _) = Fintype.piFinset fun p =>
      if p ∈ A then ({b | b.1 = b.2} : Finset (Bool × Bool))
      else ({b | b.1 ≠ b.2} : Finset (Bool × Bool)) := by
    ext β
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl p
      split_ifs with hp <;> simp_all [keptPos]
    · intro hβ
      ext p
      have := hβ p
      split_ifs at this with hp <;> simp_all [keptPos]
  rw [h, Fintype.card_piFinset]
  have h1 : #({b | b.1 = b.2} : Finset (Bool × Bool)) = 2 := by decide
  have h2 : #({b | b.1 ≠ b.2} : Finset (Bool × Bool)) = 2 := by decide
  simp only [apply_ite card, h1, h2, ite_self, prod_const, card_univ, Fintype.card_fin]

/-- Flipping Bob's basis at the position `p`. -/
def flipBob (p : Fin L) : Equiv.Perm (BasisData L) where
  toFun β := Function.update β p ((β p).1, !(β p).2)
  invFun β := Function.update β p ((β p).1, !(β p).2)
  left_inv β := by
    funext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [Function.update_of_ne hq]
  right_inv β := by
    funext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [Function.update_of_ne hq]

/-- **Each position is kept with probability exactly `1/2`.** -/
theorem card_mem_keptPos (p : Fin L) : 2 * #{β : BasisData L | p ∈ keptPos β} = 4 ^ L := by
  have hflip : #{β : BasisData L | p ∈ keptPos β} = #{β : BasisData L | p ∉ keptPos β} := by
    refine card_nbij' (flipBob p) (flipBob p).symm (fun β hβ => ?_) (fun β hβ => ?_)
      (fun β _ => (flipBob p).symm_apply_apply β) (fun β _ => (flipBob p).apply_symm_apply β)
    · simp only [mem_coe, mem_filter, mem_univ, true_and, keptPos] at hβ ⊢
      simp [flipBob, hβ]
    · simp only [mem_coe, mem_filter, mem_univ, true_and, keptPos] at hβ ⊢
      simp only [flipBob, Equiv.coe_fn_symm_mk, Function.update_self]
      cases h1 : (β p).1 <;> cases h2 : (β p).2 <;> simp_all
  have := card_filter_add_card_filter_not (s := (univ : Finset (BasisData L)))
    (fun β => p ∈ keptPos β)
  rw [card_univ, card_basisData] at this
  omega

/-- **The expected number of kept positions is exactly `L / 2`.** -/
theorem expected_card_keptPos :
    (∑ β : BasisData L, (#(keptPos β) : ℝ)) / 4 ^ L = L / 2 := by
  have h : ∑ β : BasisData L, #(keptPos β) = ∑ p : Fin L, #{β : BasisData L | p ∈ keptPos β} := by
    simp only [card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_ite_mem, univ_inter]
  have h2 : (∑ β : BasisData L, (#(keptPos β) : ℝ)) * 2 = L * 4 ^ L := by
    rw [← Nat.cast_sum, h, Nat.cast_sum, Finset.sum_mul]
    simp_rw [mul_comm _ (2 : ℝ)]
    rw [Finset.sum_congr rfl fun p _ =>
      (show (2 : ℝ) * #{β : BasisData L | p ∈ keptPos β} = 4 ^ L by
        exact_mod_cast card_mem_keptPos p)]
    simp
  rw [div_eq_div_iff (by positivity) (by norm_num), h2]

end Count

/-! ### The abort probability -/

section Abort

variable {L : ℕ}

/-- **Few good positions are unlikely** (union bound, for any per-position property): if each
position independently takes one of `|Q|` values, `|Bad|` of them not good, the number of data
with fewer than `N` good positions is at most `C(L, m) |Bad|^m |Q|^{L - m}`, `m = L + 1 - N`. -/
theorem card_few_good_le {Q : Type} [Fintype Q] [DecidableEq Q] (Good : Finset Q) (N : ℕ) :
    #{x : Fin L → Q | #{p | x p ∈ Good} < N} ≤
      L.choose (L + 1 - N) * (#Goodᶜ ^ (L + 1 - N) * Fintype.card Q ^ (L - (L + 1 - N))) := by
  set m := L + 1 - N
  have hon : ∀ T : Finset (Fin L), #{x : Fin L → Q | ∀ p ∈ T, x p ∉ Good} =
      #Goodᶜ ^ #T * Fintype.card Q ^ (L - #T) := fun T => by
    have h : ({x : Fin L → Q | ∀ p ∈ T, x p ∉ Good} : Finset _) =
        Fintype.piFinset fun p => if p ∈ T then Goodᶜ else univ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      refine ⟨fun hx p => ?_, fun hx p hp => ?_⟩
      · split_ifs with hp
        · exact mem_compl.2 (hx p hp)
        · exact mem_univ _
      · simpa [hp] using hx p
    rw [h, Fintype.card_piFinset]
    simp only [apply_ite card, card_univ]
    rw [prod_ite, prod_const, prod_const]
    have h1 : ({p | p ∈ T} : Finset (Fin L)) = T := by ext; simp
    have h2 : ({p | p ∉ T} : Finset (Fin L)) = Tᶜ := by ext; simp
    rw [h1, h2, card_compl T, Fintype.card_fin]
  have hsub : ({x : Fin L → Q | #{p | x p ∈ Good} < N} : Finset _) ⊆
      (powersetCard m (univ : Finset (Fin L))).biUnion
        fun T => {x : Fin L → Q | ∀ p ∈ T, x p ∉ Good} := by
    intro x hx
    rw [mem_filter] at hx
    have hU := card_filter_add_card_filter_not (s := (univ : Finset (Fin L)))
      (fun p => x p ∈ Good)
    rw [card_univ, Fintype.card_fin] at hU
    obtain ⟨T, hTU, hT⟩ := exists_subset_card_eq (s := ({p | x p ∉ Good} : Finset _))
      (n := m) (by omega)
    refine mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨subset_univ _, hT⟩, ?_⟩
    exact mem_filter.2 ⟨mem_univ _, fun p hp => (mem_filter.1 (hTU hp)).2⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl fun T hT => by rw [hon, (mem_powersetCard.1 hT).2],
    sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The probability form of `BB84.card_few_good_le` for one good value among four: at most
`C(L, m) (3/4)^m`, `m = L + 1 - N`. -/
theorem prob_few_good_le (b : Bool × Bool) (N : ℕ) :
    (#{x : BasisData L | #{p | x p ∈ ({b} : Finset (Bool × Bool))} < N} : ℝ) / 4 ^ L ≤
      L.choose (L + 1 - N) * (3 / 4 : ℝ) ^ (L + 1 - N) := by
  set m := L + 1 - N
  have h := card_few_good_le (L := L) ({b} : Finset (Bool × Bool)) N
  have hc : #({b} : Finset (Bool × Bool))ᶜ = 3 := by
    rw [card_compl, card_singleton]; rfl
  have hQ : Fintype.card (Bool × Bool) = 4 := rfl
  rw [hc, hQ] at h
  rw [div_le_iff₀ (by positivity)]
  by_cases hm : m ≤ L
  · calc (#{x : BasisData L | #{p | x p ∈ ({b} : Finset (Bool × Bool))} < N} : ℝ)
        ≤ ((L.choose m * (3 ^ m * 4 ^ (L - m)) : ℕ) : ℝ) := by exact_mod_cast h
      _ = L.choose m * (3 / 4 : ℝ) ^ m * 4 ^ L := by
          have hL : (4 : ℝ) ^ L = 4 ^ m * 4 ^ (L - m) := by
            rw [← pow_add, Nat.add_sub_cancel' hm]
          rw [hL, div_pow]
          push_cast
          field_simp
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 hm), zero_mul] at h
    have h0 : #{x : BasisData L | #{p | x p ∈ ({b} : Finset (Bool × Bool))} < N} = 0 :=
      Nat.le_zero.1 h
    rw [h0, Nat.choose_eq_zero_of_lt (not_le.1 hm)]
    simp

/-- The positions kept in the computational basis (`b = false`) or the Hadamard basis
(`b = true`). -/
def keptIn (b : Bool) (β : BasisData L) : Finset (Fin L) := {p | β p = (b, b)}

theorem mem_keptIn {b : Bool} {β : BasisData L} {p : Fin L} : p ∈ keptIn b β ↔ β p = (b, b) := by
  simp [keptIn]

/-- **A valid selection exists** as soon as at least `2 N` positions are kept in the
computational basis and at least `N` in the Hadamard basis. -/
theorem validSel_nonempty {N : ℕ} {β : BasisData L} (hZ : 2 * N ≤ #(keptIn false β))
    (hX : N ≤ #(keptIn true β)) : (validSel (N := N) β).Nonempty := by
  set z := (keptIn false β).orderEmbOfFin rfl with hzdef
  set x := (keptIn true β).orderEmbOfFin rfl with hxdef
  have hz : ∀ i, β (z i) = (false, false) := fun i =>
    mem_keptIn.1 ((keptIn false β).orderEmbOfFin_mem rfl i)
  have hx : ∀ i, β (x i) = (true, true) := fun i =>
    mem_keptIn.1 ((keptIn true β).orderEmbOfFin_mem rfl i)
  have hlt : ∀ q : Fin N × Fin 3, q.2 ≠ 2 → 2 * (q.1 : ℕ) + q.2 < #(keptIn false β) :=
    fun q hq => by
      have h1 := q.1.isLt
      have h2 := q.2.isLt
      have h3 : (q.2 : ℕ) ≠ 2 := fun h' => hq (Fin.ext h')
      omega
  let f : Fin N × Fin 3 → Fin L := fun q =>
    if hq : q.2 = 2 then x ⟨q.1, by have := q.1.isLt; omega⟩ else z ⟨2 * q.1 + q.2, hlt q hq⟩
  have hf : Function.Injective f := by
    rintro ⟨g, k⟩ ⟨g', k'⟩ h
    simp only [f] at h
    split_ifs at h with h1 h2 h2
    · have := Fin.ext_iff.1 (x.injective h)
      simp only at this
      exact Prod.ext (Fin.ext this) (h1.trans h2.symm)
    · have := congrArg β h
      rw [hx, hz] at this
      simp at this
    · have := congrArg β h
      rw [hx, hz] at this
      simp at this
    · have := Fin.ext_iff.1 (z.injective h)
      simp only at this
      have hk : (k : ℕ) < 2 := by
        have := k.isLt
        have : (k : ℕ) ≠ 2 := fun h' => h1 (Fin.ext h')
        omega
      have hk' : (k' : ℕ) < 2 := by
        have := k'.isLt
        have : (k' : ℕ) ≠ 2 := fun h' => h2 (Fin.ext h')
        omega
      have e1 : g = g' := Fin.ext (by omega)
      have e2 : k = k' := Fin.ext (by omega)
      rw [e1, e2]
  refine ⟨⟨f, hf⟩, mem_filter.2 ⟨mem_univ _, fun q => ?_⟩⟩
  simp only [Function.Embedding.coeFn_mk, f, roleBasis]
  split_ifs with h
  · rw [hx]
    simp [h]
  · rw [hz]
    simp [h]

/-- **The abort probability** of per-position sifting: the probability that there is no valid
selection is at most `C(L, L + 1 - 2N) (3/4)^{L + 1 - 2N} + C(L, L + 1 - N) (3/4)^{L + 1 - N}`
(fewer than `2 N` positions kept in the computational basis or fewer than `N` in the Hadamard
basis; each position is kept in a given basis with probability `1/4`). -/
theorem perPos_abort_prob_le (N : ℕ) :
    (#{β : BasisData L | validSel (N := N) β = ∅} : ℝ) / 4 ^ L ≤
      L.choose (L + 1 - 2 * N) * (3 / 4 : ℝ) ^ (L + 1 - 2 * N) +
        L.choose (L + 1 - N) * (3 / 4 : ℝ) ^ (L + 1 - N) := by
  have hsub : ({β : BasisData L | validSel (N := N) β = ∅} : Finset _) ⊆
      ({x : BasisData L | #{p | x p ∈ ({(false, false)} : Finset (Bool × Bool))} < 2 * N} :
        Finset (BasisData L)) ∪
        ({x : BasisData L | #{p | x p ∈ ({(true, true)} : Finset (Bool × Bool))} < N} :
          Finset (BasisData L)) := by
    intro β hβ
    rw [mem_filter] at hβ
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_contra hc
    push Not at hc
    have h := validSel_nonempty (N := N) (β := β) (by simpa [keptIn] using hc.1)
      (by simpa [keptIn] using hc.2)
    rw [hβ.2] at h
    exact not_nonempty_empty h
  have h1 := prob_few_good_le (L := L) (false, false) (2 * N)
  have h2 := prob_few_good_le (L := L) (true, true) N
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  calc (#{β : BasisData L | validSel (N := N) β = ∅} : ℝ) / 4 ^ L
      ≤ ((#{x : BasisData L | #{p | x p ∈ ({(false, false)} : Finset (Bool × Bool))} < 2 * N} +
          #{x : BasisData L | #{p | x p ∈ ({(true, true)} : Finset (Bool × Bool))} < N} : ℕ) :
            ℝ) / 4 ^ L := by
        gcongr
    _ ≤ _ := by
        rw [Nat.cast_add, add_div]
        exact add_le_add h1 h2

open Filter Topology in
/-- `C(L, L + 1 - N) (3/4)^{L + 1 - N} → 0` as `L → ∞`. -/
theorem tendsto_choose_mul_pow (N : ℕ) :
    Tendsto (fun L : ℕ => (L.choose (L + 1 - N) : ℝ) * (3 / 4 : ℝ) ^ (L + 1 - N)) atTop (𝓝 0) := by
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (N - 1)
    (r := 3 / 4) (by rw [abs_of_pos (by norm_num)]; norm_num)).const_mul ((4 / 3 : ℝ) ^ N)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun L => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop N] with L hL
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.sub_zero, Nat.choose_succ_self, Nat.cast_zero, zero_mul, pow_zero, one_mul]
    positivity
  have hc : (L.choose (L + 1 - N) : ℝ) ≤ (L : ℝ) ^ (N - 1) := by
    rw [Nat.choose_symm_of_eq_add (show L = (L + 1 - N) + (N - 1) by omega)]
    exact_mod_cast Nat.choose_le_pow L (N - 1)
  have hp : (3 / 4 : ℝ) ^ (L + 1 - N) = (4 / 3 : ℝ) ^ (N - 1) * (3 / 4) ^ L := by
    have : L = (L + 1 - N) + (N - 1) := by omega
    conv_rhs => rw [this, pow_add]
    rw [← mul_assoc, mul_comm ((4 / 3 : ℝ) ^ (N - 1)), mul_assoc, ← mul_pow]
    norm_num
  rw [hp]
  calc (L.choose (L + 1 - N) : ℝ) * ((4 / 3) ^ (N - 1) * (3 / 4) ^ L)
      ≤ (L : ℝ) ^ (N - 1) * ((4 / 3) ^ (N - 1) * (3 / 4) ^ L) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (4 / 3 : ℝ) ^ N * ((L : ℝ) ^ (N - 1) * (3 / 4) ^ L) := by
        have : (4 / 3 : ℝ) ^ (N - 1) ≤ (4 / 3) ^ N :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le N 1)
        nlinarith [show (0 : ℝ) ≤ (L : ℝ) ^ (N - 1) * (3 / 4) ^ L by positivity]

open Filter Topology in
/-- **With many transmitted positions per-position sifting does not abort**: for a fixed number
`N` of triples, the abort probability tends to `0` as `L → ∞`. -/
theorem tendsto_perPos_abort_prob (N : ℕ) :
    Tendsto (fun L : ℕ => (#{β : BasisData L | validSel (N := N) β = ∅} : ℝ) / 4 ^ L)
      atTop (𝓝 0) := by
  have h := (tendsto_choose_mul_pow (2 * N)).add (tendsto_choose_mul_pow N)
  rw [add_zero] at h
  exact squeeze_zero (fun L => by positivity) (fun L => perPos_abort_prob_le N) h

end Abort

end BB84
