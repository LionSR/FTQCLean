/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Base
import FTQCLean.FT.Generic.Kit.Base

/-!
# Environment blocks added to a circuit and to its layout

Gottesman's Definition 14.1 lets the faulty locations interact with one persistent environment.
In the framework of `FTQCLean.FT.ExRec.SharedEnvironment.Base` a shared environment is a set of
environment blocks of the circuit. This file adds environment blocks `X` to a circuit on the
blocks `B`: the circuit on the blocks `B ⊕ X` whose instruments act on the blocks of `B` as
before, and the layout in which the locations of a set `T` also act on every block of `X`, the
blocks of `X` being carried from each location of `T` to the next by a link.

## Main definitions

* `HilbertMB.envBlk`: the blocks of the locations, those of `T` acting on the environment
  blocks as well.
* `CMCircuit.addEnv`: the circuit with idle environment blocks.
* `HilbertMB.EnvLink`, `Layout.addEnv`: the layout with the links of the environment blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 14.1, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

/-- **The blocks of the locations when the locations of `T` reach the environment blocks**:
the blocks `blk j` of `B`, and every block of `X` when `j ∈ T`. -/
def envBlk {n : ℕ} {B : Type} [DecidableEq B] (X : Type) [Fintype X] [DecidableEq X]
    (blk : Fin (n + 2) → Finset B) (T : Finset (Fin (n + 2))) (j : Fin (n + 2)) : Finset (B ⊕ X) :=
  (blk j).map Function.Embedding.inl ∪ if j ∈ T then univ.map Function.Embedding.inr else ∅

section EnvBlk

variable {n : ℕ} {B X : Type} [DecidableEq B] [Fintype X] [DecidableEq X]
  {blk : Fin (n + 2) → Finset B} {T : Finset (Fin (n + 2))} {j : Fin (n + 2)}

theorem inl_mem_envBlk {b : B} : Sum.inl b ∈ envBlk X blk T j ↔ b ∈ blk j := by
  unfold envBlk
  split_ifs <;> simp

theorem inr_mem_envBlk {x : X} : Sum.inr x ∈ envBlk X blk T j ↔ j ∈ T := by
  unfold envBlk
  split_ifs with h <;> simp [h]

/-- Outside the environment blocks the blocks of a location are those of `blk`. -/
theorem envBlk_sdiff :
    envBlk X blk T j \ univ.map Function.Embedding.inr = (blk j).map Function.Embedding.inl := by
  ext (b | x)
  · simp [inl_mem_envBlk]
  · simp

end EnvBlk

end HilbertMB

namespace HilbertStrip

namespace CMCircuit

section EnvInput

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] (X : Type) [Fintype X]
  [DecidableEq X]

/-- The input of a circuit next to a state of the environment blocks. -/
def envInput (ψ : (B → Lb) → ℂ) (φ : (X → Lb) → ℂ) : (B ⊕ X → Lb) → ℂ :=
  fun σ => ψ (σ ∘ Sum.inl) * φ (σ ∘ Sum.inr)

variable {X}

/-- The input next to a normalized state of the environment blocks is normalized. -/
theorem envInput_norm {ψ : (B → Lb) → ℂ} {φ : (X → Lb) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hφ : star φ ⬝ᵥ φ = 1) : star (envInput X ψ φ) ⬝ᵥ envInput X ψ φ = 1 := by
  have h : star (envInput X ψ φ) ⬝ᵥ envInput X ψ φ =
      ∑ p : (B → Lb) × (X → Lb), star (ψ p.1) * ψ p.1 * (star (φ p.2) * φ p.2) := by
    rw [dotProduct]
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow B X Lb) _ _ fun σ => ?_
    change star (ψ (σ ∘ Sum.inl) * φ (σ ∘ Sum.inr)) * (ψ (σ ∘ Sum.inl) * φ (σ ∘ Sum.inr)) =
      star (ψ (σ ∘ Sum.inl)) * ψ (σ ∘ Sum.inl) * (star (φ (σ ∘ Sum.inr)) * φ (σ ∘ Sum.inr))
    rw [star_mul']
    ring
  rw [h, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rw [dotProduct] at hψ hφ
  simp only [Pi.star_apply] at hψ hφ
  rw [hψ, hφ, mul_one]

end EnvInput

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : CMCircuit n (B → Lb) M Out) (X : Type) [Fintype X] [DecidableEq X]

/-- **The circuit with idle environment blocks `X`** (Gottesman, Definition 14.1): the
instruments of `C` on the blocks of `B`, the blocks of `X` starting in the state `φ`, untouched
and not read. -/
noncomputable def addEnv (φ : (X → Lb) → ℂ) (hφ : star φ ⬝ᵥ φ = 1) :
    CMCircuit n (B ⊕ X → Lb) M Out where
  O j := C.O j
  gate j m o := HilbertMB.Kit.lift Function.Embedding.inl (C.gate j m o)
  gate_proj j m :=
    haveI := HilbertMB.Kit.nonempty_of_norm (envInput_norm C.input_norm hφ)
    HilbertMB.Kit.isProj_lift Function.Embedding.inl (C.gate_proj j m)
  upd := C.upd
  input := envInput X C.input φ
  input_norm := envInput_norm C.input_norm hφ
  m0 := C.m0
  read m σ := C.read m (σ ∘ Sum.inl)

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip

/-- **An operator supported on `S` placed along an embedding `ι` is supported on `ι S`.** -/
theorem Kit.isSupportedOn_lift_map {α β L : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [DecidableEq L] (ι : α ↪ β) {N : Matrix (α → L) (α → L) ℂ} {S : Finset α}
    (hN : Matrix.IsSupportedOn (X := fun _ : α => L) N S) :
    Matrix.IsSupportedOn (X := fun _ : β => L) (Kit.lift ι N) (S.map ι) := by
  have hout : ∀ b, (∀ a, ι a ≠ b) → b ∉ S.map ι := fun b hb hbS => by
    obtain ⟨a, -, ha⟩ := mem_map.mp hbS
    exact hb a ha
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [Kit.lift_apply]
    split_ifs with hc
    · by_cases hr : ∃ a, ι a = v
      · obtain ⟨a, rfl⟩ := hr
        exact hN.apply_eq_zero (fun ha => hv (mem_map_of_mem ι ha)) hne
      · exact absurd (hc v fun a ha => hr ⟨a, ha⟩) hne
    · rfl
  · rw [Kit.lift_apply, Kit.lift_apply, ite_eq_left fun b hb => h3 b (hout b hb),
      ite_eq_left fun b hb => h4 b (hout b hb)]
    exact hN.2 _ _ _ _ (fun a ha => h1 _ (mem_map_of_mem ι ha))
      (fun a ha => h2 _ (mem_map_of_mem ι ha)) (fun a ha => h3 _ fun h => ha ((mem_map' ι).mp h))
      (fun a ha => h4 _ fun h => ha ((mem_map' ι).mp h))

section Layout

variable {n : ℕ} {B Lk : Type} [DecidableEq B] {X : Type} [Fintype X] [DecidableEq X]
  {T : Finset (Fin (n + 2))}

/-- **The links of the environment blocks**: a location of `T` and an environment block,
provided a later location of `T` exists. -/
abbrev EnvLink (T : Finset (Fin (n + 2))) (X : Type) : Type :=
  {p : Fin (n + 2) × X // p.1 ∈ T ∧ ∃ u ∈ T, p.1 < u}

/-- The first location of `T` after `j`. -/
def envNext (T : Finset (Fin (n + 2))) (j : Fin (n + 2)) (h : ∃ u ∈ T, j < u) : Fin (n + 2) :=
  (T.filter fun u => j < u).min' (by
    obtain ⟨u, hu, hju⟩ := h
    exact ⟨u, mem_filter.mpr ⟨hu, hju⟩⟩)

theorem envNext_mem {j : Fin (n + 2)} (h : ∃ u ∈ T, j < u) : envNext T j h ∈ T :=
  (mem_filter.mp (min'_mem _ _)).1

theorem lt_envNext {j : Fin (n + 2)} (h : ∃ u ∈ T, j < u) : j < envNext T j h :=
  (mem_filter.mp (min'_mem _ _)).2

theorem notMem_of_lt_envNext {j u : Fin (n + 2)} (h : ∃ u ∈ T, j < u) (hju : j < u)
    (hu : u < envNext T j h) : u ∉ T :=
  fun huT => absurd (min'_le _ u (mem_filter.mpr ⟨huT, hju⟩)) (not_le.mpr hu)

/-- **The layout with environment blocks `X`** (Gottesman, Definition 14.1): the locations of
`T` act on every block of `X` as well; the links of `Λ` are kept, and every block of `X` is
carried from each location of `T` to the next location of `T` by a link. No EC gadget stands
on the new links (`SegLevel.IsEnvLayout`). -/
def Layout.addEnv (Λ : Layout n B Lk) (X : Type) [Fintype X] [DecidableEq X]
    (T : Finset (Fin (n + 2))) : Layout n (B ⊕ X) (Lk ⊕ EnvLink T X) where
  W :=
    { prod := Sum.elim Λ.W.prod fun p => p.val.1
      cons := Sum.elim Λ.W.cons fun p => envNext T p.val.1 p.property.2
      rk := Λ.W.rk
      rk_lt := by
        rintro (k | p)
        · exact Λ.W.rk_lt k
        · simp only [Sum.elim_inr, Λ.rk_eq]
          exact lt_envNext p.property.2
      depth := Λ.W.depth
      rk_lt_depth := Λ.W.rk_lt_depth }
  rk_eq := Λ.rk_eq
  blk := envBlk X Λ.blk T
  lblk := Sum.elim (fun k => Sum.inl (Λ.lblk k)) fun p => Sum.inr p.val.2
  lblk_prod := by
    rintro (k | p)
    · exact inl_mem_envBlk.mpr (Λ.lblk_prod k)
    · exact inr_mem_envBlk.mpr p.property.1
  lblk_cons := by
    rintro (k | p)
    · exact inl_mem_envBlk.mpr (Λ.lblk_cons k)
    · exact inr_mem_envBlk.mpr (envNext_mem p.property.2)
  lblk_between := by
    rintro (k | p) j h1 h2
    · exact fun h => Λ.lblk_between k j h1 h2 (inl_mem_envBlk.mp h)
    · exact fun h => notMem_of_lt_envNext p.property.2 h1 h2 (inr_mem_envBlk.mp h)
  lblk_inj := by
    rintro (k | p) (k' | p') h1 h2
    · exact congrArg Sum.inl (Λ.lblk_inj k k' h1 (Sum.inl_injective h2))
    · exact absurd h2 Sum.inl_ne_inr
    · exact absurd h2 Sum.inr_ne_inl
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext h1 (Sum.inr_injective h2)))

variable (Λ : Layout n B Lk)

@[simp]
theorem Layout.addEnv_blk : (Λ.addEnv X T).blk = envBlk X Λ.blk T := rfl

@[simp]
theorem Layout.addEnv_prod_inl (k : Lk) : (Λ.addEnv X T).W.prod (Sum.inl k) = Λ.W.prod k := rfl

@[simp]
theorem Layout.addEnv_cons_inl (k : Lk) : (Λ.addEnv X T).W.cons (Sum.inl k) = Λ.W.cons k := rfl

@[simp]
theorem Layout.addEnv_lblk_inl (k : Lk) :
    (Λ.addEnv X T).lblk (Sum.inl k) = Sum.inl (Λ.lblk k) := rfl

@[simp]
theorem Layout.addEnv_lblk_inr (p : EnvLink T X) :
    (Λ.addEnv X T).lblk (Sum.inr p) = Sum.inr p.val.2 := rfl

/-- The first location of `T` after the last location of `T` before `j ∈ T` is `j`. -/
theorem envNext_max'_eq {j : Fin (n + 2)} (hj : j ∈ T) (hne : (T.filter (· < j)).Nonempty)
    (h : ∃ v ∈ T, (T.filter (· < j)).max' hne < v) :
    envNext T ((T.filter (· < j)).max' hne) h = j := by
  have hu := mem_filter.mp ((T.filter (· < j)).max'_mem hne)
  refine le_antisymm (min'_le _ j (mem_filter.mpr ⟨hj, hu.2⟩)) (not_lt.mp fun hlt => ?_)
  exact (lt_envNext h).not_ge
    (le_max' _ _ (mem_filter.mpr ⟨envNext_mem h, hlt⟩))

/-- **The layout with environment blocks is fed or fresh**: an environment block at a location
of `T` is entered by the link from the last earlier location of `T`, or no earlier location
acts on it. -/
theorem Layout.addEnv_fedOrFresh (h : Λ.FedOrFresh) : (Λ.addEnv X T).FedOrFresh := by
  rintro j (b | x) hb
  · rw [Layout.addEnv_blk, inl_mem_envBlk] at hb
    rcases h j b hb with ⟨k, hk, hkb⟩ | hf
    · exact Or.inl ⟨Sum.inl k, hk, by rw [Layout.addEnv_lblk_inl, hkb]⟩
    · exact Or.inr fun u hu hbu => hf u hu (inl_mem_envBlk.mp hbu)
  · rw [Layout.addEnv_blk, inr_mem_envBlk] at hb
    by_cases hex : ∃ u ∈ T, u < j
    · obtain ⟨u, huT, huj⟩ := hex
      have hne : (T.filter (· < j)).Nonempty := ⟨u, mem_filter.mpr ⟨huT, huj⟩⟩
      have hu := mem_filter.mp ((T.filter (· < j)).max'_mem hne)
      have hnext : ∃ v ∈ T, (T.filter (· < j)).max' hne < v := ⟨j, hb, hu.2⟩
      exact Or.inl ⟨Sum.inr ⟨((T.filter (· < j)).max' hne, x), hu.1, hnext⟩,
        envNext_max'_eq hb hne hnext, rfl⟩
    · exact Or.inr fun u hu hxu => hex ⟨u, inr_mem_envBlk.mp hxu, hu⟩

end Layout

section Gate

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : CMCircuit n (B → Lb) M Out} {X : Type} [Fintype X] [DecidableEq X]
  {φ : (X → Lb) → ℂ} {hφ : star φ ⬝ᵥ φ = 1}

/-- **The instruments of the circuit with environment blocks act on the blocks of `B`**: if
the instruments of `C` act on the blocks `blk j`, those of `C.addEnv X φ hφ` act on the same
blocks, and not on the environment blocks. -/
theorem gateLocal_addEnv {blk : Fin (n + 2) → Finset B} (h : C.GateLocal blk) :
    (C.addEnv X φ hφ).GateLocal fun j => (blk j).map Function.Embedding.inl :=
  fun j m o => Kit.isSupportedOn_lift_map Function.Embedding.inl (h j m o)

/-- The instruments of the circuit with environment blocks act on the blocks of their
locations in the layout with environment blocks. -/
theorem gateLocal_addEnv_envBlk {blk : Fin (n + 2) → Finset B} (h : C.GateLocal blk)
    (T : Finset (Fin (n + 2))) : (C.addEnv X φ hφ).GateLocal (envBlk X blk T) :=
  fun j m o => (gateLocal_addEnv h j m o).mono subset_union_left

/-- The instruments of the circuit with environment blocks do not act on the environment
blocks. -/
theorem gateLocal_addEnv_sdiff {blk : Fin (n + 2) → Finset B} (h : C.GateLocal blk)
    (T : Finset (Fin (n + 2))) :
    (C.addEnv X φ hφ).GateLocal fun j =>
      envBlk X blk T j \ univ.map Function.Embedding.inr := by
  simp only [envBlk_sdiff]
  exact gateLocal_addEnv h

/-- Two memories select the same instrument in the circuit with environment blocks exactly
when they do in the circuit. -/
theorem addEnv_gate_eq_iff {j : Fin (n + 2)} {m₁ m₂ : M} :
    (C.addEnv X φ hφ).gate j m₁ = (C.addEnv X φ hφ).gate j m₂ ↔ C.gate j m₁ = C.gate j m₂ := by
  have := Kit.nonempty_of_norm (CMCircuit.envInput_norm C.input_norm hφ)
  refine ⟨fun h => funext fun o => ?_, fun h => funext fun o => ?_⟩
  · exact Kit.lift_injective Function.Embedding.inl (congrFun h o)
  · exact congrArg (Kit.lift Function.Embedding.inl) (congrFun h o)

end Gate

section Encode

variable {W Lb Lb' Rb : Type} [Fintype W] [DecidableEq W] [Fintype Lb] [DecidableEq Lb]
  [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb]
  (Q : BlockCode (W → Lb') Lb Rb) (X : Type) [Fintype X] [DecidableEq X]

/-- **The encoded state of the environment blocks**: a state of the blocks of `X` in the code
of every block, with trivial syndromes, as a state of the physical systems `X × W`. -/
noncomputable def encEnv (φ : (X → Lb) → ℂ) : (X × W → Lb') → ℂ :=
  (Compile.gd Q (Equiv.refl (X × W)))ᴴ *ᵥ
    fun x : (X → Lb) × (X → Rb) => φ x.1 * if x.2 = fun _ => Q.zero then 1 else 0

variable {X}

/-- The encoded state of the environment blocks is normalized. -/
theorem encEnv_norm {φ : (X → Lb) → ℂ} (h : star φ ⬝ᵥ φ = 1) :
    star (encEnv Q X φ) ⬝ᵥ encEnv Q X φ = 1 := by
  have hu : Compile.gd Q (Equiv.refl (X × W)) * (Compile.gd Q (Equiv.refl (X × W)))ᴴ = 1 := by
    rw [Compile.gd, conjTranspose_submatrix, submatrix_mul_equiv, BlockCode.gDec_unitary,
      submatrix_id_id]
  rw [encEnv, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
    hu, one_mulVec]
  refine Eq.trans ?_ h
  simp [dotProduct, Fintype.sum_prod_type]

end Encode

end HilbertMB
