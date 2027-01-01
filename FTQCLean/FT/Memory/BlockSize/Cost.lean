/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.SharpAlternatives
import FTQCLean.FT.Noise.Risk.BlockAmbiguity
import FTQCLean.Stabilizer.Decoding.MLDecoding

/-!
# Block length and the cost of storing an entire logical register

Each stage is assigned to one code block. A decoder sees the perfect
syndrome of every increment of Pauli error and may postprocess the
entire record jointly. Success only requires the accumulated Pauli on
each block to be corrected modulo the stabilizer. Opposite parts of one
logical operator cannot both be corrected. This gives bounds at the
sharp factorial moment scale under local stochastic noise, and a
separate converse under independent noise.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p : ℝ}

/-- A joint classical decoder acting on all stage syndromes. -/
abbrev Recovery (ι κ J B : Type*) := (J → κ → F2) → B → Symp ι F2

/-- A wrong logical Pauli on at least one block after the last stage. -/
def Fails (S : StabCode ι) (M : κ → Pauli ι) (block : J → B)
    (Q : Recovery ι κ J B) (e : J → Symp ι F2) : Prop :=
  ∃ b, (∑ j with block j = b, e j) - Q (fun j => sympSyndrome M (e j)) b ∉ S.hat

/-- An arbitrary choice of Pauli labels on faulty sites. -/
def Supported (E : Finset (J × ι) → J → Symp ι F2) : Prop :=
  ∀ U j, Symp.support (E U j) ⊆ Fintype.preimage (fun i => (j,i)) U

open Classical in
/-- The memory survives with probability at least `1-ε` for every
local-stochastic law of the given rate and every assignment of labels. -/
def Reliable (S : StabCode ι) (M : κ → Pauli ι) (block : J → B) (p ε : ℝ) : Prop :=
  ∃ Q : Recovery ι κ J B, ∀ (w : Finset (J × ι) → ℝ), IsLocalStochastic w (fun _ => p) →
    ∀ E, Supported E → ∑ U with Fails S M block Q (E U), w U ≤ ε

/-- **Achievability.** Minimum-weight recovery stage by stage and the
best factorial moment bound for a tail at `t` errors. -/
theorem reliable_of_distance (hM : S.IsGeneratedBy M) (block : J → B)
    (hp : 0 ≤ p) (hp' : p ≤ 1) {t : ℕ} (ht : t ≤ Fintype.card ι)
    (hd : S.DistGE (2 * t - 1)) :
    Reliable S M block p (Fintype.card J * sharp (Fintype.card ι) t p) := by
  classical
  obtain ⟨q,hq⟩ := CosetDecoding.exists_isMinWeightDecoder (sympSyndrome M) Symp.weight
  let Q : Recovery ι κ J B := fun σ b => ∑ j with block j = b, q (σ j)
  refine ⟨Q,fun w hw E hE => sum_slices_le hw hp hp' ht
    (fun j i => (j,i)) (fun _ _ _ h => congrArg Prod.snd h) _ ?_⟩
  intro U hf
  by_contra! hall
  obtain ⟨b,hb⟩ := hf
  apply hb
  unfold Q
  rw [← sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 := (hq (E U j)).1
  have h2 := (hq (E U j)).2
  have h3 : Symp.weight (E U j) < t := lt_of_le_of_lt (card_le_card (hE U j)) (hall j)
  refine distGE_iff_symp.mp hd _ ((hM.sympSyndrome_eq_iff _ _).mp h1.symm) ?_
  rw [sub_eq_add_neg]
  refine lt_of_le_of_lt (Symp.weight_add_le _ _) ?_
  rw [Symp.weight_neg]
  dsimp only
  omega

omit [DecidableEq ι] in
/-- Two error histories differing by a logical Pauli at just one stage
give identical records and cannot both be corrected. -/
theorem opposite (hM : S.IsGeneratedBy M) (block : J → B) (Q : Recovery ι κ J B)
    {v : Symp ι F2} (hv : v ∈ Symp.dual S.hat) (hn : v ∉ S.hat)
    (j : J) {x y : J → Symp ι F2} (hd : ∀ i, x i - y i = if i = j then v else 0) :
    Fails S M block Q x ∨ Fails S M block Q y := by
  have he : (fun i => sympSyndrome M (x i)) = fun i => sympSyndrome M (y i) := by
    funext i
    apply (hM.sympSyndrome_eq_iff _ _).mpr
    rw [hd i]
    split_ifs
    · exact hv
    · exact zero_mem _
  by_contra! h
  have h₁ : (∑ i with block i = block j, x i) -
      Q (fun i => sympSyndrome M (x i)) (block j) ∈ S.hat :=
    Classical.byContradiction fun ht => h.1 ⟨block j,ht⟩
  have h₂ : (∑ i with block i = block j, y i) -
      Q (fun i => sympSyndrome M (y i)) (block j) ∈ S.hat :=
    Classical.byContradiction fun ht => h.2 ⟨block j,ht⟩
  rw [he] at h₁
  have hh := Submodule.sub_mem S.hat h₁ h₂
  rw [sub_sub_sub_cancel_right, ← sum_sub_distrib] at hh
  simp only [hd, sum_ite_eq', mem_filter, mem_univ, and_self, ite_true] at hh
  exact hn hh

/-- Restrict a logical operator to part of its support. -/
def part (v : Symp ι F2) (U : Finset (Symp.support v)) : Symp ι F2 :=
  Symp.restrict (↑(U.image Subtype.val) : Set ι) v

theorem part_compl (v : Symp ι F2) (U : Finset (Symp.support v)) :
    part v U - part v Uᶜ = v := by
  have hm (i : ι) (hi : i ∈ Symp.support v) (A : Finset (Symp.support v)) :
      i ∈ A.image Subtype.val ↔ (⟨i,hi⟩ : Symp.support v) ∈ A := by
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := mem_image.mp h
      exact (show x = ⟨i,hi⟩ from Subtype.ext he) ▸ hx
    · exact fun h => mem_image.mpr ⟨_,h,rfl⟩
  funext z
  rcases z with i | i <;> by_cases hi : i ∈ Symp.support v
  · by_cases h : (⟨i,hi⟩ : Symp.support v) ∈ U <;>
      (simp only [part, Pi.sub_apply, Symp.restrict_apply_inl, Finset.mem_coe, hm i hi,
        mem_compl]; simp [h, ZMod.neg_eq_self_mod_two])
  · simp [part, (Symp.notMem_support.mp hi).1]
  · by_cases h : (⟨i,hi⟩ : Symp.support v) ∈ U <;>
      (simp only [part, Pi.sub_apply, Symp.restrict_apply_inr, Finset.mem_coe, hm i hi,
        mem_compl]; simp [h, ZMod.neg_eq_self_mod_two])
  · simp [part, (Symp.notMem_support.mp hi).2]

/-- Local Pauli labels from a fixed logical operator at all stages. -/
def along (v : Symp ι F2) (U : Finset (J × ι)) (j : J) : Symp ι F2 :=
  part v (Fintype.preimage (fun i : Symp.support v => (j,i.val)) U)

omit [Fintype J] in
theorem along_supported (v : Symp ι F2) : Supported (J := J) (along v) := by
  intro U j i hi
  have ht := Symp.mem_supported_iff.mp (Symp.restrict_mem_supported
    (↑((Fintype.preimage (fun k : Symp.support v => (j,k.val)) U).image Subtype.val) : Set ι) v)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (ht hi)
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩

omit [Fintype J] in
theorem slice_image (v : Symp ι F2) (U : Finset (Symp.support v)) (j i : J) :
    Fintype.preimage (fun k : Symp.support v => (i,k.val)) (U.image fun k => (j,k.val)) =
      if i = j then U else ∅ := by
  ext k
  by_cases hj : i = j
  · subst i
    simp [Fintype.preimage]
  simp [Fintype.preimage, hj, Ne.symm hj]

open Classical in
/-- **Local-stochastic converse.** A single fault law and fixed Pauli
labels work against every decoder, including joint processing across
different blocks. No independence assumption is needed. -/
theorem lower [Nonempty J] (hM : S.IsGeneratedBy M) (block : J → B)
    {v : Symp ι F2} (hv : v ∈ Symp.dual S.hat) (hn : v ∉ S.hat)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ w, IsLocalStochastic w (fun _ : J × ι => p) ∧ ∀ Q : Recovery ι κ J B,
      min 1 (Fintype.card J * sharp (Symp.weight v) ((Symp.weight v + 1) / 2) p) / 2 ≤
        ∑ U with Fails S M block Q (along v U), w U := by
  let place (z : J × Symp.support v) := (z.1,z.2.val)
  have hi : Function.Injective place := by
    intro x y h
    change (x.1,x.2.val) = (y.1,y.2.val) at h
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  have he : Fintype.card (Symp.support v) = Symp.weight v := Fintype.card_coe _
  obtain ⟨w,hw,h⟩ := exists_pair_law (t := (Symp.weight v + 1) / 2) hp hp' place hi
    (by omega) (by omega)
  rw [he] at h
  refine ⟨w,hw,fun Q => h _ ?_⟩
  intro j U _
  refine opposite hM block Q hv hn j ?_
  intro i
  simp only [along, place, slice_image]
  split_ifs
  · exact part_compl _ _
  · exact sub_self _

open IndependentAmbiguity in
open Classical in
/-- **Independent faults.** Flip the fixed local Pauli labels of `v`
independently, at every stage. Complementary binary patterns have the
overlap of a repetition block of length `weight v`. -/
theorem independent_lower (hM : S.IsGeneratedBy M) (block : J → B)
    {v : Symp ι F2} (hv : v ∈ Symp.dual S.hat) (hn : v ∉ S.hat)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (Q : Recovery ι κ J B) :
    (1 - (1 - repetition (Symp.weight v) p) ^ Fintype.card J) / 2 ≤
      ∑ U with Fails S M block Q (along v U), faultWeight (fun _ => p) U := by
  let G (z : J × Symp.support v) : Finset (J × ι) := {(z.1,z.2.val)}
  have hd : Pairwise (fun z z' => Disjoint (G z) (G z')) := by
    intro x y h
    rw [show G x = {(x.1,x.2.val)} by rfl, show G y = {(y.1,y.2.val)} by rfl,
      disjoint_singleton]
    intro he
    exact h (Prod.ext (Prod.mk.inj he).1 (Subtype.ext (Prod.mk.inj he).2))
  let P (x : J → Finset (Symp.support v)) :=
    Fails S M block Q (fun j => part v (x j))
  have ho (j : J) (x) : P x ∨ P (Function.update x j (x j)ᶜ) := by
    apply opposite hM block Q hv hn j
    intro i
    by_cases h : i = j
    · subst i
      simp [part_compl]
    simp [h]
  have he (U : Finset (J × ι)) :
      sample G U = fun j => Fintype.preimage (fun k : Symp.support v => (j,k.val)) U := by
    funext j
    ext k
    simp [mem_sample, G, Fintype.preimage]
  have h := opposed_sample (fun _ => p) G hd p (by simp [G]) hp hp' P ho
  simp only [he, Fintype.card_coe] at h
  exact h

variable {block : J → B} {ε : ℝ}

/-- A necessary condition in terms of any logical operator of the code. -/
theorem Reliable.cost [Nonempty J] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2)
    {v : Symp ι F2} (hv : v ∈ Symp.dual S.hat) (hn : v ∉ S.hat) :
    Fintype.card J * sharp (Symp.weight v) ((Symp.weight v + 1) / 2) p ≤ 2 * ε := by
  obtain ⟨Q,hQ⟩ := hr
  obtain ⟨w,hw,h⟩ := lower hM block hv hn hp hp'
  have hu := (h Q).trans (hQ w hw _ (along_supported v))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), min_le_iff] at hu
  rcases hu with h | h <;> linarith

/-- If the budget rules out even one logical error of weight `2t` or
less, the code must correct every `t`-qubit Pauli. -/
theorem Reliable.distance [Nonempty J] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2)
    {t : ℕ} (ht : 2 * ε < Fintype.card J * p ^ t) : S.DistGE (2 * t + 1) := by
  apply distGE_iff_symp.mpr
  intro v hv h
  by_contra hn
  have hu := (pow_le_pow_of_le_one hp hp' (by omega : (Symp.weight v + 1) / 2 ≤ t)).trans
    (pow_le_sharp (by omega : (Symp.weight v + 1) / 2 ≤ Symp.weight v) hp hp')
  exact ht.not_ge ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
    (hr.cost hM hp hp' he hv hn))

/-- **Fixed-code minimax exponent.** The two sides differ only by a
constant at low noise. The number of opportunities can vary with noise. -/
theorem certificate [Nonempty J] (hM : S.IsGeneratedBy M) (block : J → B)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2) {d : ℕ}
    (hk : 0 < S.numLogical) (hd : S.distance = d) :
    let t := (d + 1) / 2
    (Fintype.card J * sharp (Fintype.card ι) t p ≤ ε → Reliable S M block p ε) ∧
    (Reliable S M block p ε → Fintype.card J * sharp d t p ≤ 2 * ε) := by
  obtain ⟨P,hP,hn,hw⟩ := exists_weight_eq_distance hk.ne'
  rw [hd] at hw
  have hv : Symp.weight P.toSymp = d := by
    rw [GenPauli.weight_def] at hw
    exact_mod_cast hw
  have ha := Symp.weight_le_card P.toSymp
  constructor
  · intro he'
    have h := reliable_of_distance hM block hp hp'
      (by omega : (d + 1) / 2 ≤ Fintype.card ι)
      ((le_distance_iff.mp hd.ge).anti (by omega))
    obtain ⟨Q,hQ⟩ := h
    exact ⟨Q, fun w hw E hE => (hQ w hw E hE).trans he'⟩
  · intro hr
    have h := hr.cost hM hp hp' he (mem_normalizer_iff_toSymp.mp hP) hn
    rwa [hv] at h

end StabCode.Memory
