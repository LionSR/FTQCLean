/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MemoryLayer
import FTQCLean.Stabilizer.HashingBound

/-!
# A full Pauli layer on sites free of stabilizers

For a fixed stage, hold the other errors fixed and vary a Pauli on
a set of sites on which the stabilizer has no nonzero word. At most
one word per syndrome can succeed. A support on which every labeling
succeeds consumes `3^t` syndromes. The converse below incorporates
this factor without imposing a label distribution or access to a
decoder's internal decisions.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count

namespace StabCode

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε : ℝ}
  {block : J → B} {t : ℕ}

/-- There are three choices of Pauli class per nonidentity site. -/
theorem card_support_eq (I : Finset ι) :
    #{v : Symp ι F2 | v.support = I} = 3 ^ I.card := by
  classical
  let e := Equiv.subtypeEquiv (sympEquivPi (ι := ι)) (p := fun v => v.support = I)
    (q := fun y => univ.filter (fun i => (0 : ι → F2 × F2) i ≠ y i) = I) (by
      intro v
      suffices v.support = univ.filter (fun i => (0 : ι → F2 × F2) i ≠ sympEquivPi v i) by
        rw [this]
      ext i
      simp [Symp.mem_support,Prod.ext_iff,ne_comm]
      tauto)
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_subtype,card_filter_ne_eq
    (0 : ι → F2 × F2),Fintype.card_prod,ZMod.card]

namespace Memory

omit [DecidableEq ι] in
/-- Vary one Pauli in an arbitrary background. The result also
applies to joint decoding when stages share a block. -/
theorem success_card_le (hM : S.IsGeneratedBy M) (block : J → B)
    (Q : Recovery ι κ J B) (j : J) (x : Symp ι F2 → J → Symp ι F2)
    (hx : ∀ v w i, x v i - x w i = if i = j then v - w else 0)
    (A : Finset (Symp ι F2)) (ha : ∀ v ∈ A, ¬ Fails S M block Q (x v))
    {I : Set ι} (hI : ∀ v ∈ S.hat, (↑v.support : Set ι) ⊆ I → v = 0)
    (hs : ∀ v ∈ A, (↑v.support : Set ι) ⊆ I) : A.card ≤ 2 ^ S.rank := by
  classical
  obtain ⟨N,hN⟩ := S.exists_isBasis
  have hinj : Set.InjOn (sympSyndrome N) A := by
    intro v hv w hw h
    have hn := (hN.isGeneratedBy.sympSyndrome_eq_iff v w).mp h
    have h₀ : v - w ∈ S.hat := by
      by_contra h
      exact (opposite hM block Q hn h j (hx v w)).elim (ha v hv) (ha w hw)
    apply sub_eq_zero.mp
    refine hI _ h₀ ?_
    rw [sub_eq_add_neg]
    have hu := Symp.support_add_subset v (-w)
    rw [Symp.support_neg] at hu
    exact (coe_subset.mpr hu).trans (by rw [coe_union]; exact Set.union_subset (hs v hv) (hs w hw))
  have hc := card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
  rwa [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hc

/-- A support is bad if at least one allowed assignment produces
a logical error. -/
def CanFail (S : StabCode ι) (M : κ → Pauli ι) (block : J → B)
    (Q : Recovery ι κ J B) (U : Finset (J × ι)) : Prop :=
  ∃ e, (∀ j, Symp.support (e j) ⊆ slice (fun i => (j,i)) U) ∧ Fails S M block Q e

open Classical in
/-- An adversary may choose a different witness on each bad support. -/
theorem reliable_iff_canFail :
    Reliable S M block p ε ↔ ∃ Q : Recovery ι κ J B,
      ∀ w, IsLocalStochastic w (fun _ : J × ι => p) →
        ∑ U with CanFail S M block Q U, w U ≤ ε := by
  constructor
  · rintro ⟨Q,hQ⟩
    refine ⟨Q,fun w hw => ?_⟩
    let E := fun U => if h : CanFail S M block Q U then h.choose else 0
    have he : Supported E := by
      intro U j
      dsimp only [E]
      split_ifs with h
      · exact h.choose_spec.1 _
      · simp
    refine le_trans ?_ (hQ w hw E he)
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw.nonneg i)
    intro U hu
    have h := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [E,dite_eq_left h] using h.choose_spec.2⟩
  rintro ⟨Q,hQ⟩
  refine ⟨Q,fun w hw E hE => le_trans ?_ (hQ w hw)⟩
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw.nonneg i)
  exact fun U hu => mem_filter.mpr ⟨mem_univ _,E U,hE U,(mem_filter.mp hu).2⟩

private theorem good_supports (hM : S.IsGeneratedBy M) (block : J → B)
    (Q : Recovery ι κ J B) (j : J) (f : Fin S.numLogical ↪ ι)
    (hf : ∀ v ∈ S.hat, (↑v.support : Set ι) ⊆ Set.range f → v = 0)
    (A : Finset ↥((univ : Finset (Fin S.numLogical)).powersetCard t))
    (ha : ∀ z ∈ A, ¬ CanFail S M block Q (z.val.image fun i => (j,f i))) :
    A.card * 3 ^ t ≤ 2 ^ S.rank := by
  let T := (univ : Finset (Fin S.numLogical)).powersetCard t
  let D (z : T) := univ.filter fun v : Symp ι F2 => v.support = z.val.image f
  have hu : (A.biUnion D).card = A.card * 3 ^ t := by
    have hd : (↑A : Set ↥T).PairwiseDisjoint D := by
      intro u _ v _ h
      apply disjoint_left.mpr
      intro w hw hw'
      have he := (mem_filter.mp hw).2.symm.trans (mem_filter.mp hw').2
      exact h (Subtype.ext ((image_inj f.injective).mp he))
    rw [card_biUnion hd]
    have hc (z : T) : (D z).card = 3 ^ t := by
      unfold D
      rw [card_support_eq,card_image_of_injective _ f.injective,
        (mem_powersetCard.mp z.property).2]
    simp only [hc,sum_const,smul_eq_mul]
  rw [← hu]
  let x (v : Symp ι F2) (i : J) := if i = j then v else 0
  refine success_card_le hM block Q j x (by
    intro v w i
    unfold x
    split_ifs <;> simp) _ ?_ hf ?_
  · intro v hv h
    obtain ⟨z,hz,hm⟩ := mem_biUnion.mp hv
    refine ha z hz ⟨x v,?_,h⟩
    intro i
    by_cases hi : i = j
    · subst i
      rw [show x v j = v by simp [x],(mem_filter.mp hm).2]
      intro k hk
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
      simp [slice,hl]
    · simp [x,hi]
  intro v hv
  obtain ⟨z,_,hm⟩ := mem_biUnion.mp hv
  rw [(mem_filter.mp hm).2,coe_image]
  exact Set.image_subset_range _ _

/-- **Full Pauli layer converse.** Even with a joint decoder and
arbitrary check redundancy, a layer containing twice as many Pauli
words as syndromes must have small local-stochastic tail. -/
theorem Reliable.pauli_layer [Nonempty J] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2)
    (ht : t ≤ S.numLogical) (hvol : 2 ^ (S.rank + 1) ≤ 3 ^ t * S.numLogical.choose t) :
    Fintype.card J * sharp S.numLogical t p ≤ 2 * ε := by
  classical
  obtain ⟨Q,hQ⟩ := reliable_iff_canFail.mp hr
  obtain ⟨f,hf⟩ := S.exists_free_embedding
  let place (z : J × Fin S.numLogical) := (z.1,f z.2)
  have hi : Function.Injective place :=
    fun _ _ h => Prod.ext (Prod.mk.inj h).1 (f.injective (Prod.mk.inj h).2)
  obtain ⟨w,hw,h⟩ := exists_layer_law (t := t) hp hp' place hi (by simpa)
  rw [Fintype.card_fin] at h
  suffices min 1 (Fintype.card J * sharp S.numLogical t p) / 2 ≤ ε by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2),min_le_iff] at this
    rcases this with h|h <;> linarith
  refine le_trans (h _ ?_) (hQ w hw)
  intro j
  have hd := good_supports (t := t) hM block Q j f hf
    (univ.filter fun z : ↥((univ : Finset (Fin S.numLogical)).powersetCard t) =>
      ¬ CanFail S M block Q (z.val.image fun i => (j,f i))) (fun _ hz => (mem_filter.mp hz).2)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 3 ^ t)
  rw [pow_succ',mul_comm (3 ^ t)] at hvol
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 hd).trans hvol

end Memory

end StabCode
