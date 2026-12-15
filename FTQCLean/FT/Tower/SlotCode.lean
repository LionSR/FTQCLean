/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Classical.Dual
import FTQCLean.ForMathlib.Coding.Hamming
import FTQCLean.Stabilizer.LocalStochasticSet

/-!
# Slot codes: classical codes read out by a transversal non-Clifford measurement

Gottesman (`arXiv:1310.2984v3`) takes gates, preparations and measurements from a finite
universal set (l.95) and teleports a logical gate `U` through the ancilla `(1 ⊗ U)|Φ⟩`
(Section 6, l.441–449); for the `π/8` gate this ancilla is not a stabilizer state. In this
library the ancilla is obtained from a CSS state on a pair of blocks and a family of extra
*slot* qubits, each slot measured once by a non-Clifford one-qubit measurement. The slots carry
a classical code, and the outcomes are decoded classically. This file gives the classical data.

A **slot code** on the slots `S` is a binary code `C` with:
* a class vector `λ`, splitting `C` into the words of class `λ · c = 0` and of class `1`;
* a codeword `one` of class `1`;
* a unit `a` of `ZMod 8` with `|c| ≡ a · (λ · c) (mod 8)` for every `c ∈ C`: the weight of a
  codeword modulo `8` is fixed by its class, which is what makes the `π/8` phase of the slots a
  function of the class;
* a decoder `dec` and a family `mal` of bad sets of slots: if `σ` is orthogonal to the codewords
  of class `0` and the support of `e` contains no member of `mal`, then `dec (σ + e) = one · σ`.

The examples are the one-slot code `SlotCode.unit`, the composition `SlotCode.comp A B` (the
outer code `A` over blocks of the inner code `B`), renaming the slots along a bijection
(`SlotCode.reindex`), and the powers `SlotCode.pow A r` on `Fin r → S`. With `A` the 15-bit code
of `FTQCLean.FT.Tower.SlotCodeRM15`, `pow A r` is the concatenated 15-bit code on which the
`π/8` gate is transversal.

For a code `V` on the qubits `R` and a vector `w`, the CSS code `slotChoiCode V w A` on `R ⊕ S`
consists of the words `(u, c)` with `u ∈ V`, `c ∈ A.code` and `w · u = λ · c`; its CSS state is
`∑_{c ∈ A.code} G|λ · c⟩ ⊗ |c⟩` up to normalization, where `G|y⟩` is the uniform superposition
of the words `u ∈ V` with `w · u = y`.

## Main definitions

* `FTQCLean.Tower.SlotCode`: a slot code.
* `FTQCLean.Tower.SlotCode.unit`, `FTQCLean.Tower.SlotCode.comp`,
  `FTQCLean.Tower.SlotCode.reindex`, `FTQCLean.Tower.SlotCode.pow`.
* `FTQCLean.Tower.slotChoiCode`: the CSS code of the pair and the slots.

## Main statements

* `SmallSetFlip.IsLocalStochasticSet.sum_not_avoiding_le`: a random set with a local stochastic
  law of rate `p` contains a member of a bad family `F` with probability at most
  `F.enumerator (fun _ => p)`.
* `FTQCLean.Tower.SlotCode.enumerator_comp_le`, `FTQCLean.Tower.SlotCode.enumerator_pow_le`: the
  weight enumerator of the bad sets of a composition and of a power. For a quadratic bound
  `c y ^ 2` on the base code, the bad sets of `pow A r` have enumerator at most
  `(c x) ^ (2 ^ r) / c` at rate `x`.
* `FTQCLean.Tower.SlotCode.a_pow`: the unit of `pow A r` is `A.a ^ r`.
* `FTQCLean.Tower.mem_slotChoiCode`, `FTQCLean.Tower.mem_dual_slotChoiCode`: the `X` and `Z`
  stabilizers of the CSS state of the pair and the slots.
-/

open Finset Matrix

namespace SmallSetFlip

/-- **A local stochastic random set meets a bad family with probability at most its
enumerator**: if the random set `X` has a local stochastic law of rate `p`, the probability that
`X` contains a member of `F` is at most `∑_{f ∈ F} p ^ |f|`. -/
theorem IsLocalStochasticSet.sum_not_avoiding_le {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {X : Ω → Finset β} {p : ℝ}
    (hX : IsLocalStochasticSet w X p) (F : BadFamily β) :
    ∑ ω with ¬ F.Avoiding (X ω), w ω ≤ F.enumerator fun _ => p := by
  classical
  calc ∑ ω with ¬ F.Avoiding (X ω), w ω
      ≤ ∑ ω ∈ F.biUnion (fun f => univ.filter fun ω => f ⊆ X ω), w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hw0 ω
        obtain ⟨f, hf, hfX⟩ := (BadFamily.not_avoiding_iff F (X ω)).1 (mem_filter.1 hω).2
        exact mem_biUnion.2 ⟨f, hf, mem_filter.2 ⟨mem_univ _, hfX⟩⟩
    _ ≤ ∑ f ∈ F, ∑ ω with f ⊆ X ω, w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ f ∈ F, p ^ #f := sum_le_sum fun f _ => hX f
    _ = F.enumerator fun _ => p := by simp [BadFamily.enumerator, prod_const]

end SmallSetFlip

namespace FTQCLean.Tower

/-- **A slot code** on the slots `S`: a binary code `code` with a class vector `cls`, a codeword
`one` of class `1`, a unit `a` of `ZMod 8` such that the weight of every codeword is
`a · (cls · c)` modulo `8`, and a decoder `dec` that returns `one · σ` from `σ + e` whenever `σ` is
orthogonal to the codewords of class `0` and the support of `e` contains no member of the bad
family `mal`. -/
structure SlotCode (S : Type) [Fintype S] where
  /-- The code of the slots. -/
  code : LinearCode F2 S
  /-- The class vector: the class of a codeword `c` is `cls · c`. -/
  cls : S → F2
  /-- A codeword of class `1`. -/
  one : S → F2
  one_mem : one ∈ code
  cls_one : cls ⬝ᵥ one = 1
  /-- The weight modulo `8` of a codeword of class `1`. -/
  a : ZMod 8
  isUnit_a : IsUnit a
  weight : ∀ c ∈ code, (hammingNorm c : ZMod 8) = a * ((cls ⬝ᵥ c).val : ZMod 8)
  /-- The decoder of the slot outcomes. -/
  dec : (S → F2) → F2
  /-- The bad sets of slots. -/
  mal : BadFamily S
  dec_add : ∀ σ : S → F2, (∀ c ∈ code, cls ⬝ᵥ c = 0 → c ⬝ᵥ σ = 0) → ∀ e : S → F2,
    mal.Avoiding (univ.filter fun i => e i ≠ 0) → dec (σ + e) = one ⬝ᵥ σ

namespace SlotCode

/-! ### One slot -/

/-- **The one-slot code**: every word of `Unit → F2`, of class its value, unit `1`, the decoder
reading the slot, and the slot itself as the one bad set. -/
def unit : SlotCode Unit where
  code := ⊤
  cls := 1
  one := 1
  one_mem := Submodule.mem_top
  cls_one := by simp [dotProduct]
  a := 1
  isUnit_a := isUnit_one
  weight c _ := by
    rcases F2.eq_zero_or_eq_one (c ()) with h | h
    · have hc : c = 0 := funext fun _ => h
      subst hc
      simp
    · have hc : c = 1 := funext fun _ => h
      subst hc
      simp [dotProduct, hammingNorm, ZMod.val_one_eq_one_mod]
  dec v := v ()
  mal := {{()}}
  dec_add σ _ e he := by
    have he0 : e () = 0 := by
      by_contra h
      exact he {()} (mem_singleton_self _) (by simp [h])
    simp [dotProduct, he0]

/-- The bad sets of the one-slot code have enumerator `x` at rate `x`. -/
theorem enumerator_unit (x : ℝ) : unit.mal.enumerator (fun _ => x) = x := by
  simp [unit]

/-! ### Composition -/

section Comp

variable {S T : Type} [Fintype S] [Fintype T]

/-- The dot product on `S × T` as a sum of the dot products of the blocks. -/
private theorem dotProduct_prod (u v : S × T → F2) :
    u ⬝ᵥ v = ∑ s, (fun t => u (s, t)) ⬝ᵥ fun t => v (s, t) := by
  simp only [dotProduct, Fintype.sum_prod_type]

/-- The weight of a word on `S × T` is the sum of the weights of its blocks. -/
private theorem hammingNorm_prod (v : S × T → F2) :
    hammingNorm v = ∑ s, hammingNorm fun t => v (s, t) := by
  simp only [hammingNorm, card_filter, Fintype.sum_prod_type]

/-- The weight of a binary word as the sum of the values of its letters. -/
private theorem sum_val_eq_hammingNorm (u : S → F2) :
    ∑ s, ((u s).val : ZMod 8) = (hammingNorm u : ZMod 8) := by
  classical
  rw [hammingNorm, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  rcases F2.eq_zero_or_eq_one (u s) with h | h <;> simp [h, ZMod.val_one_eq_one_mod]

/-- The vector `(s, t) ↦ f s * g t` paired with a word on `S × T`. -/
private theorem prodVec_dotProduct (f : S → F2) (g : T → F2) (v : S × T → F2) :
    (fun x : S × T => f x.1 * g x.2) ⬝ᵥ v = f ⬝ᵥ fun s => g ⬝ᵥ fun t => v (s, t) := by
  rw [dotProduct_prod]
  simp only [dotProduct, mul_sum, mul_assoc]

/-- **The composite code**: the words of `S × T` whose blocks lie in `B.code` and whose block
classes form a word of `A.code`. -/
def compCode (A : SlotCode S) (B : SlotCode T) : LinearCode F2 (S × T) where
  carrier := {v | (∀ s, (fun t => v (s, t)) ∈ B.code) ∧
    (fun s => B.cls ⬝ᵥ fun t => v (s, t)) ∈ A.code}
  add_mem' {u v} hu hv := by
    refine ⟨fun s => B.code.add_mem (hu.1 s) (hv.1 s), ?_⟩
    convert A.code.add_mem hu.2 hv.2 using 1
    funext s
    simp [dotProduct, mul_add, sum_add_distrib]
  zero_mem' := ⟨fun _ => B.code.zero_mem, by
    convert A.code.zero_mem using 1
    funext s
    simp [dotProduct]⟩
  smul_mem' c v hv := by
    refine ⟨fun s => B.code.smul_mem c (hv.1 s), ?_⟩
    convert A.code.smul_mem c hv.2 using 1
    funext s
    simp [dotProduct, mul_sum, mul_left_comm]

omit [Fintype S] [Fintype T] in
/-- The bad sets of the block `s` placed in `S × T`. -/
private theorem subset_map_sectR_iff (s : S) (f : Finset T)
    (X : Finset (S × T)) :
    f.map (Function.Embedding.sectR s T) ⊆ X ↔ f ⊆ X.preimage (Prod.mk s)
      (fun _ _ _ _ h => (Prod.mk.inj h).2) := by
  constructor
  · intro h t ht
    exact mem_preimage.2 (h (mem_map_of_mem _ ht))
  · intro h y hy
    obtain ⟨t, ht, rfl⟩ := mem_map.1 hy
    exact mem_preimage.1 (h ht)

/-- The bad sets of the slots of block `s`: those of `B`, placed in the block. -/
private def blockMal [DecidableEq S] [DecidableEq T] (B : SlotCode T) (s : S) :
    BadFamily (S × T) :=
  B.mal.image (Finset.map (Function.Embedding.sectR s T))

omit [Fintype S] in
private theorem avoiding_blockMal_iff [DecidableEq S] [DecidableEq T] (B : SlotCode T) (s : S)
    (X : Finset (S × T)) :
    (blockMal B s).Avoiding X ↔ B.mal.Avoiding (X.preimage (Prod.mk s)
      (fun _ _ _ _ h => (Prod.mk.inj h).2)) := by
  simp only [BadFamily.Avoiding, blockMal, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, subset_map_sectR_iff]

omit [Fintype S] in
private theorem enumerator_blockMal [DecidableEq S] [DecidableEq T] (B : SlotCode T) (s : S)
    (x : ℝ) : (blockMal B s).enumerator (fun _ => x) = B.mal.enumerator (fun _ => x) := by
  rw [BadFamily.enumerator, blockMal, sum_image fun _ _ _ _ h => Finset.map_injective _ h]
  simp [BadFamily.enumerator, prod_const]

/-- **The composite code** (membership). -/
theorem mem_compCode {A : SlotCode S} {B : SlotCode T} {v : S × T → F2} :
    v ∈ compCode A B ↔ (∀ s, (fun t => v (s, t)) ∈ B.code) ∧
      (fun s => B.cls ⬝ᵥ fun t => v (s, t)) ∈ A.code :=
  Iff.rfl

/-- The class of `k` times the codeword `one` is `k`. -/
private theorem cls_dotProduct_mul_one (B : SlotCode T) (k : F2) :
    (B.cls ⬝ᵥ fun t => k * B.one t) = k := by
  have : (fun t => k * B.one t) = k • B.one := rfl
  rw [this, dotProduct_smul, B.cls_one, smul_eq_mul, mul_one]

/-- **The composition of two slot codes**: the outer code `A` over blocks of the inner code `B`.
A word of `S × T` is a codeword if its blocks are codewords of `B` and the classes of its blocks
form a codeword of `A`; its class is the class of that word of `A`. The decoder decodes every
block with `B.dec` and the resulting word with `A.dec`; a set of slots is bad if the blocks in
which it contains a bad set of `B` contain a bad set of `A` (`BadFamily.comp`). The unit is
`A.a * B.a`. -/
def comp [DecidableEq S] [DecidableEq T] (A : SlotCode S) (B : SlotCode T) :
    SlotCode (S × T) where
  code := compCode A B
  cls x := A.cls x.1 * B.cls x.2
  one x := A.one x.1 * B.one x.2
  one_mem := mem_compCode.2 ⟨fun s => B.code.smul_mem (A.one s) B.one_mem, by
    simpa only [cls_dotProduct_mul_one] using A.one_mem⟩
  cls_one := by simpa only [prodVec_dotProduct, cls_dotProduct_mul_one] using A.cls_one
  a := A.a * B.a
  isUnit_a := A.isUnit_a.mul B.isUnit_a
  weight c hc := by
    classical
    rw [prodVec_dotProduct, hammingNorm_prod, Nat.cast_sum]
    have hb : ∀ s, ((hammingNorm fun t => c (s, t) : ℕ) : ZMod 8) =
        B.a * (((B.cls ⬝ᵥ fun t => c (s, t)).val : ℕ) : ZMod 8) := fun s => B.weight _ (hc.1 s)
    simp only [hb, ← mul_sum]
    rw [sum_val_eq_hammingNorm (fun s => B.cls ⬝ᵥ fun t => c (s, t)), A.weight _ hc.2]
    ring
  dec v := A.dec fun s => B.dec fun t => v (s, t)
  mal := A.mal.comp (blockMal B)
  dec_add σ hσ e he := by
    classical
    obtain ⟨τ, hτ⟩ : ∃ τ : S → F2, τ = fun s => B.one ⬝ᵥ fun t => σ (s, t) := ⟨_, rfl⟩
    -- every block of `σ` is orthogonal to the codewords of class `0` of `B`
    have hblock : ∀ s, ∀ c ∈ B.code, B.cls ⬝ᵥ c = 0 → c ⬝ᵥ (fun t => σ (s, t)) = 0 := by
      intro s c hc hc0
      obtain ⟨v, hv⟩ : ∃ v : S × T → F2, v = fun x => (Pi.single s c : S → T → F2) x.1 x.2 :=
        ⟨_, rfl⟩
      have hvb : ∀ s', (fun t => v (s', t)) = (Pi.single s c : S → T → F2) s' := fun _ => by
        subst hv
        rfl
      have hcls : (fun s' => B.cls ⬝ᵥ fun t => v (s', t)) = 0 := funext fun s' => by
        rw [hvb]
        by_cases hs : s' = s
        · subst hs
          simpa using hc0
        · simp [Pi.single_eq_of_ne hs]
      have hvmem : v ∈ compCode A B := by
        refine ⟨fun s' => ?_, ?_⟩
        · rw [hvb]
          by_cases hs : s' = s
          · subst hs
            simpa using hc
          · simp [Pi.single_eq_of_ne hs]
        · rw [hcls]
          exact A.code.zero_mem
      have h0 := hσ v hvmem (by rw [prodVec_dotProduct, hcls, dotProduct_zero])
      rw [dotProduct_prod, Fintype.sum_eq_single s fun s' hs => by
        rw [hvb, Pi.single_eq_of_ne hs, zero_dotProduct]] at h0
      simpa [hvb] using h0
    -- the word of block values is orthogonal to the codewords of class `0` of `A`
    have hτ0 : ∀ u ∈ A.code, A.cls ⬝ᵥ u = 0 → u ⬝ᵥ τ = 0 := by
      intro u hu hu0
      have hvmem : (fun x : S × T => u x.1 * B.one x.2) ∈ compCode A B :=
        mem_compCode.2 ⟨fun s => B.code.smul_mem (u s) B.one_mem, by
          simpa only [cls_dotProduct_mul_one] using hu⟩
      have h0 := hσ _ hvmem (by simpa only [prodVec_dotProduct, cls_dotProduct_mul_one] using hu0)
      rw [prodVec_dotProduct] at h0
      rw [hτ]
      exact h0
    -- the blocks in which the error contains a bad set of `B`
    have hA : A.mal.Avoiding (univ.filter fun s => ¬ (blockMal B s).Avoiding
        (univ.filter fun x => e x ≠ 0)) := (BadFamily.avoiding_comp_iff _ _ _).1 he
    obtain ⟨e', he'⟩ : ∃ e' : S → F2, e' = fun s => B.dec (fun t => (σ + e) (s, t)) - τ s :=
      ⟨_, rfl⟩
    have hgood : ∀ s, (blockMal B s).Avoiding (univ.filter fun x => e x ≠ 0) → e' s = 0 := by
      intro s hav
      rw [avoiding_blockMal_iff] at hav
      have hpre : (univ.filter fun x => e x ≠ 0).preimage (Prod.mk s)
          (fun _ _ _ _ h => (Prod.mk.inj h).2) = univ.filter fun t => e (s, t) ≠ 0 := by
        ext t
        simp
      rw [hpre] at hav
      have := B.dec_add (fun t => σ (s, t)) (hblock s) (fun t => e (s, t)) hav
      rw [he', hτ, sub_eq_zero]
      exact this
    have hsupp : (univ.filter fun s => e' s ≠ 0) ⊆ univ.filter fun s => ¬ (blockMal B s).Avoiding
        (univ.filter fun x => e x ≠ 0) := by
      intro s hs
      exact mem_filter.2 ⟨mem_univ _, fun h => (mem_filter.1 hs).2 (hgood s h)⟩
    have hdec : (fun s => B.dec fun t => (σ + e) (s, t)) = τ + e' := by
      funext s
      simp [he']
    change A.dec (fun s => B.dec fun t => (σ + e) (s, t)) =
      (fun x : S × T => A.one x.1 * B.one x.2) ⬝ᵥ σ
    rw [hdec, A.dec_add τ hτ0 e' (hA.mono hsupp), prodVec_dotProduct, hτ]

variable [DecidableEq S] [DecidableEq T]

/-- **The bad sets of a composition**: their enumerator at rate `x` is at most the enumerator of
the bad sets of the outer code at the rate given by the enumerator of the inner code. -/
theorem enumerator_comp_le (A : SlotCode S) (B : SlotCode T) {x : ℝ} (hx : 0 ≤ x) :
    (A.comp B).mal.enumerator (fun _ => x) ≤
      A.mal.enumerator fun _ => B.mal.enumerator fun _ => x := by
  have h := BadFamily.enumerator_comp_le A.mal (blockMal B) (p := fun _ => x) (fun _ => hx)
    (by
      intro s₁ s₂ hs g₁ hg₁ g₂ hg₂
      obtain ⟨f₁, -, rfl⟩ := mem_image.1 hg₁
      obtain ⟨f₂, -, rfl⟩ := mem_image.1 hg₂
      rw [disjoint_left]
      intro y hy₁ hy₂
      obtain ⟨t₁, -, rfl⟩ := mem_map.1 hy₁
      obtain ⟨t₂, -, h⟩ := mem_map.1 hy₂
      exact hs (Prod.mk.inj h).1.symm)
  change (A.mal.comp (blockMal B)).enumerator _ ≤ _
  simpa only [enumerator_blockMal] using h

/-- The unit of a composition is the product of the units. -/
theorem a_comp (A : SlotCode S) (B : SlotCode T) : (A.comp B).a = A.a * B.a := rfl

end Comp

/-! ### Renaming the slots and powers -/

section Reindex

variable {S S' : Type} [Fintype S] [Fintype S']

/-- **Renaming the slots** of a slot code along a bijection `e : S ≃ S'`. -/
def reindex [DecidableEq S'] (A : SlotCode S) (e : S ≃ S') : SlotCode S' where
  code := A.code.comap (LinearMap.funLeft F2 F2 e)
  cls := A.cls ∘ e.symm
  one := A.one ∘ e.symm
  one_mem := by
    change (A.one ∘ e.symm) ∘ e ∈ A.code
    simpa [Function.comp_def] using A.one_mem
  cls_one := by rw [comp_equiv_symm_dotProduct, Function.comp_assoc, e.symm_comp_self,
    Function.comp_id, A.cls_one]
  a := A.a
  isUnit_a := A.isUnit_a
  weight c hc := by
    rw [comp_equiv_symm_dotProduct, ← hammingNorm_comp_equiv e c]
    exact A.weight _ hc
  dec v := A.dec (v ∘ e)
  mal := A.mal.image (Finset.map e.toEmbedding)
  dec_add σ hσ err herr := by
    classical
    have hσ' : ∀ c ∈ A.code, A.cls ⬝ᵥ c = 0 → c ⬝ᵥ (σ ∘ e) = 0 := by
      intro c hc hc0
      have hmem : c ∘ e.symm ∈ A.code.comap (LinearMap.funLeft F2 F2 e) := by
        change (c ∘ e.symm) ∘ e ∈ A.code
        simpa [Function.comp_def] using hc
      have := hσ _ hmem (by rw [comp_equiv_symm_dotProduct, Function.comp_assoc,
        e.symm_comp_self, Function.comp_id, hc0])
      rwa [comp_equiv_symm_dotProduct] at this
    have hav : A.mal.Avoiding (univ.filter fun i => (err ∘ e) i ≠ 0) := by
      intro f hf hfX
      refine herr _ (mem_image_of_mem _ hf) fun y hy => ?_
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hy
      simpa using hfX hi
    change A.dec ((σ + err) ∘ e) = (A.one ∘ e.symm) ⬝ᵥ σ
    rw [comp_equiv_symm_dotProduct]
    exact A.dec_add _ hσ' _ hav

/-- Renaming the slots does not change the enumerator of the bad sets at a constant rate. -/
theorem enumerator_reindex [DecidableEq S'] (A : SlotCode S) (e : S ≃ S')
    (x : ℝ) : (A.reindex e).mal.enumerator (fun _ => x) = A.mal.enumerator fun _ => x := by
  rw [BadFamily.enumerator]
  simp only [reindex]
  rw [sum_image fun _ _ _ _ h => Finset.map_injective _ h]
  simp [BadFamily.enumerator, prod_const]

end Reindex

section Pow

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **The `r`-th power of a slot code** on the slots `Fin r → S`: the one-slot code for `r = 0`,
and `A` composed with `pow A r` for `r + 1`, the slots `S × (Fin r → S)` renamed along
`Fin.consEquiv`. -/
def pow (A : SlotCode S) : (r : ℕ) → SlotCode (Fin r → S)
  | 0 => unit.reindex (Equiv.ofUnique Unit (Fin 0 → S))
  | r + 1 => (A.comp (pow A r)).reindex
      (Fin.consEquiv (fun _ : Fin (r + 1) => S) : S × (Fin r → S) ≃ (Fin (r + 1) → S))

/-- The unit of `pow A r` is `A.a ^ r`. -/
theorem a_pow (A : SlotCode S) (r : ℕ) : (A.pow r).a = A.a ^ r := by
  induction r with
  | zero => exact (pow_zero _).symm
  | succ r ih =>
    change (A.comp (A.pow r)).a = _
    rw [a_comp, ih, pow_succ, mul_comm]

/-- **The bad sets of a power**: if the bad sets of `A` have enumerator at most `c y ^ 2` at
every rate `y ≥ 0`, those of `pow A r` have enumerator at most `(c x) ^ (2 ^ r) / c` at
rate `x`. -/
theorem enumerator_pow_le (A : SlotCode S) {c : ℝ} (hc : 0 < c)
    (hA : ∀ y, 0 ≤ y → A.mal.enumerator (fun _ => y) ≤ c * y ^ 2) (r : ℕ) {x : ℝ}
    (hx : 0 ≤ x) : (A.pow r).mal.enumerator (fun _ => x) ≤ (c * x) ^ (2 ^ r) / c := by
  induction r with
  | zero =>
    change (unit.reindex _).mal.enumerator _ ≤ _
    rw [enumerator_reindex, enumerator_unit, pow_zero, pow_one, mul_div_cancel_left₀ _ hc.ne']
  | succ r ih =>
    change ((A.comp (A.pow r)).reindex _).mal.enumerator _ ≤ _
    rw [enumerator_reindex]
    have h0 : 0 ≤ (A.pow r).mal.enumerator fun _ => x :=
      BadFamily.enumerator_nonneg _ fun _ => hx
    calc (A.comp (A.pow r)).mal.enumerator (fun _ => x)
        ≤ A.mal.enumerator (fun _ => (A.pow r).mal.enumerator fun _ => x) :=
          enumerator_comp_le A (A.pow r) hx
      _ ≤ A.mal.enumerator (fun _ => (c * x) ^ (2 ^ r) / c) :=
          BadFamily.enumerator_mono _ (fun _ => h0) fun _ => ih
      _ ≤ c * ((c * x) ^ (2 ^ r) / c) ^ 2 := hA _ (by positivity)
      _ = (c * x) ^ (2 ^ (r + 1)) / c := by
          rw [pow_succ 2 r, pow_mul]
          field_simp

end Pow

end SlotCode

/-! ### The CSS code of the pair and the slots -/

section SlotChoi

variable {R S : Type} [Fintype R] [Fintype S]

/-- **The CSS code of the pair and the slots**: the words `(u, c)` of `R ⊕ S` with `u ∈ V`,
`c ∈ A.code` and `w · u = cls · c`. Its CSS state is `∑_{c ∈ A.code} G|cls · c⟩ ⊗ |c⟩` up to
normalization, where `G|y⟩` is the uniform superposition of the words `u ∈ V` with `w · u = y`. -/
def slotChoiCode (V : LinearCode F2 R) (w : R → F2) (A : SlotCode S) :
    LinearCode F2 (R ⊕ S) where
  carrier := {v | (fun r => v (Sum.inl r)) ∈ V ∧ (fun s => v (Sum.inr s)) ∈ A.code ∧
    w ⬝ᵥ (fun r => v (Sum.inl r)) = A.cls ⬝ᵥ fun s => v (Sum.inr s)}
  add_mem' {u v} hu hv := by
    refine ⟨V.add_mem hu.1 hv.1, A.code.add_mem hu.2.1 hv.2.1, ?_⟩
    have e1 : (fun r => (u + v) (Sum.inl r)) = (fun r => u (Sum.inl r)) + fun r => v (Sum.inl r) :=
      rfl
    have e2 : (fun s => (u + v) (Sum.inr s)) = (fun s => u (Sum.inr s)) + fun s => v (Sum.inr s) :=
      rfl
    rw [e1, e2, dotProduct_add, dotProduct_add, hu.2.2, hv.2.2]
  zero_mem' := ⟨V.zero_mem, A.code.zero_mem, by simp [dotProduct]⟩
  smul_mem' c v hv := by
    refine ⟨V.smul_mem c hv.1, A.code.smul_mem c hv.2.1, ?_⟩
    have e1 : (fun r => (c • v) (Sum.inl r)) = c • fun r => v (Sum.inl r) := rfl
    have e2 : (fun s => (c • v) (Sum.inr s)) = c • fun s => v (Sum.inr s) := rfl
    rw [e1, e2, dotProduct_smul, dotProduct_smul, hv.2.2]

/-- **The `X` stabilizers of the CSS state of the pair and the slots.** -/
theorem mem_slotChoiCode {V : LinearCode F2 R} {w : R → F2} {A : SlotCode S}
    {v : R ⊕ S → F2} :
    v ∈ slotChoiCode V w A ↔ (fun r => v (Sum.inl r)) ∈ V ∧ (fun s => v (Sum.inr s)) ∈ A.code ∧
      w ⬝ᵥ (fun r => v (Sum.inl r)) = A.cls ⬝ᵥ fun s => v (Sum.inr s) :=
  Iff.rfl

/-- **The `Z` stabilizers of the CSS state of the pair and the slots**: with `y = one · z'`, the
words `(z, z')` with `z + y w ∈ V^⊥` and `z' + y cls ∈ A.code^⊥`. -/
theorem mem_dual_slotChoiCode {V : LinearCode F2 R} {w : R → F2} {A : SlotCode S}
    {v : R ⊕ S → F2} :
    v ∈ (slotChoiCode V w A).dual ↔
      (fun r => v (Sum.inl r)) + (A.one ⬝ᵥ fun s => v (Sum.inr s)) • w ∈ V.dual ∧
        (fun s => v (Sum.inr s)) + (A.one ⬝ᵥ fun s => v (Sum.inr s)) • A.cls ∈ A.code.dual := by
  set z : R → F2 := fun r => v (Sum.inl r)
  set z' : S → F2 := fun s => v (Sum.inr s)
  have hsplit : ∀ (u : R → F2) (c : S → F2), Sum.elim u c ⬝ᵥ v = u ⬝ᵥ z + c ⬝ᵥ z' := by
    intro u c
    simp [dotProduct, Fintype.sum_sum_type, z, z']
  have key : ∀ (u : R → F2) (c : S → F2),
      u ⬝ᵥ (z + (A.one ⬝ᵥ z') • w) + c ⬝ᵥ (z' + (A.one ⬝ᵥ z') • A.cls) =
        Sum.elim u c ⬝ᵥ v + (A.one ⬝ᵥ z') * (w ⬝ᵥ u + A.cls ⬝ᵥ c) := by
    intro u c
    rw [hsplit, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_comm u w, dotProduct_comm c A.cls, smul_eq_mul, smul_eq_mul]
    ring
  have hmem : ∀ (u : R → F2) (c : S → F2), Sum.elim u c ∈ slotChoiCode V w A ↔
      u ∈ V ∧ c ∈ A.code ∧ w ⬝ᵥ u = A.cls ⬝ᵥ c := fun _ _ => Iff.rfl
  rw [LinearCode.mem_dual, LinearCode.mem_dual, LinearCode.mem_dual]
  constructor
  · intro h
    -- every pair `(u, c)` with `u ∈ V`, `c ∈ A.code` pairs with `v` to `y (w · u + cls · c)`
    have hpair : ∀ u ∈ V, ∀ c ∈ A.code,
        u ⬝ᵥ (z + (A.one ⬝ᵥ z') • w) + c ⬝ᵥ (z' + (A.one ⬝ᵥ z') • A.cls) = 0 := by
      intro u hu c hc
      have hK : Sum.elim u (c + (w ⬝ᵥ u + A.cls ⬝ᵥ c) • A.one) ∈ slotChoiCode V w A := by
        refine (hmem _ _).2 ⟨hu, A.code.add_mem hc (A.code.smul_mem _ A.one_mem), ?_⟩
        rw [dotProduct_add, dotProduct_smul, A.cls_one, smul_eq_mul, mul_one,
          add_comm (w ⬝ᵥ u), ← add_assoc, F2.add_self, zero_add]
      have h0 := h _ hK
      rw [hsplit, add_dotProduct, smul_dotProduct, smul_eq_mul] at h0
      rw [key, hsplit]
      linear_combination h0
    exact ⟨fun u hu => by simpa using hpair u hu 0 A.code.zero_mem,
      fun c hc => by simpa using hpair 0 V.zero_mem c hc⟩
  · rintro ⟨h1, h2⟩ x hx
    have hx' : x = Sum.elim (fun r => x (Sum.inl r)) fun s => x (Sum.inr s) := by
      funext j
      cases j <;> rfl
    obtain ⟨hu, hc, hwc⟩ := hx
    have := key (fun r => x (Sum.inl r)) fun s => x (Sum.inr s)
    simp only [h1 _ hu, h2 _ hc, hwc, F2.add_self, mul_zero, add_zero] at this
    rw [hx']
    exact this.symm

end SlotChoi

end FTQCLean.Tower
