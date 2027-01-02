/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Semisimple
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Blocks

/-!
# `d_Z ≤ d_X`, logical dimension and metachecks for tricycle codes

Menon et al., *Magic tricycles*, arXiv:2508.10714v2, Thm. `thm::dzdx`, asserts `d_Z ≤ d_X`. Its
proof uses a distributivity lemma over `𝔽₂[N]` which fails for some `N` of even order
(`Stabilizer/GroupAlgebra/Tricycle/Distributivity.lean`). This file proves the theorem for symbols
`a, b, c` that are von Neumann regular (`a * q * a = a`), hence for every abelian group of odd
order.

## Main statements

* `Tricycle.koszul_ker_hZ_decomp`, `Tricycle.koszul_ker_hMeta_decomp`: decompositions of the
  Koszul complex.
* `Tricycle.exists_two_zLogical_of_xLogical_of_odd`: a nontrivial `X`-logical induces two
  nontrivial `Z`-logicals of no larger weight.
* `Tricycle.zDistance_le_xDistance_of_odd`, `Tricycle.distance_toStabCode_eq_zDistance_of_odd`:
  `d_Z ≤ d_X` and `d = d_Z`.
* `Tricycle.numLogical_groupCode_of_odd`: `k = 3 · dim (ker A ∩ ker B ∩ ker C)`.
* `Tricycle.finrank_ker_hMeta_of_odd`: `dim (ker H_meta) = dim (im H_Z) + k`.
* `Tricycle.Counterexample.nonsemisimple_xLogical_all_zOfX_trivial`: over `𝔽₂[ℤ₂ × ℤ₂]` all
  three induced `Z`-operators of an `X`-logical can be stabilizers.
-/

open Finset Matrix Module

namespace Tricycle

/-! ### Part 1: Von Neumann regularity via Maschke averaging -/

/-- An element `a` of a multiplicative type is von Neumann regular if `a * q * a = a` for some
generalized inverse `q`. -/
def IsVNRegular {R : Type*} [Mul R] (a : R) : Prop :=
  ∃ q : R, a * q * a = a

/-- Von Neumann regularity of semisimple group algebras: for any field `K` and finite abelian
group `G` with `(Fintype.card G : K) ≠ 0`, every element of `K[G]` is von Neumann regular, via
Maschke averaging (`Tricycle.exists_proj_addMonoidAlgebra`). -/
theorem exists_isVNRegular_addMonoidAlgebra {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    (hG : (Fintype.card G : K) ≠ 0) (a : AddMonoidAlgebra K G) : IsVNRegular a := by
  let R := AddMonoidAlgebra K G
  let S : Submodule R (Unit → R) := Submodule.span R {fun _ : Unit => a}
  obtain ⟨π, hmem, hfix⟩ := exists_proj_addMonoidAlgebra hG S
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (hmem (fun _ => (1 : R)))
  refine ⟨q, ?_⟩
  have ha_mem : (fun _ : Unit => a) ∈ S := Submodule.subset_span (Set.mem_singleton _)
  have h1 : π (a • (fun _ : Unit => (1 : R))) = fun _ : Unit => a := by
    have hsm : a • (fun _ : Unit => (1 : R)) = fun _ => a := by funext _; simp
    rw [hsm]
    exact hfix _ ha_mem
  rw [map_smul] at h1
  have h2 := congrFun h1 ()
  have h3 := congrFun hq ()
  simp only [Pi.smul_apply, smul_eq_mul] at h2 h3
  rw [← h3] at h2
  calc
    a * q * a = a * (q * a) := mul_assoc a q a
    _ = a := h2

/-- Every element of `𝔽₂[G]` is von Neumann regular for every finite abelian group `G` of odd
order. -/
theorem exists_isVNRegular_addMonoidAlgebra_of_odd {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : Odd (Fintype.card G)) (a : AddMonoidAlgebra F2 G) : IsVNRegular a := by
  have hne : (Fintype.card G : F2) ≠ 0 := by
    obtain ⟨k, hk⟩ := hG
    rw [hk]
    push_cast
    have h2 : (2 : F2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
    exact one_ne_zero
  exact exists_isVNRegular_addMonoidAlgebra hne a

/-- Every element of `K[G]` is von Neumann regular for every characteristic-`2` field `K`
(including `𝔽_{2^k}`) and every finite abelian group `G` of odd order. -/
theorem exists_isVNRegular_addMonoidAlgebra_charTwo {K G : Type*} [Field K] [CharP K 2]
    [AddCommGroup G] [Fintype G] (hG : Odd (Fintype.card G)) (a : AddMonoidAlgebra K G) :
    IsVNRegular a := by
  have hne : (Fintype.card G : K) ≠ 0 := by
    obtain ⟨k, hk⟩ := hG
    rw [hk]
    push_cast
    have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    rw [h2, zero_mul, zero_add]
    exact one_ne_zero
  exact exists_isVNRegular_addMonoidAlgebra hne a

/-! ### Part 2: Characteristic-2 Koszul complex decompositions for von Neumann regular triples -/

section KoszulAlgebra

variable {R : Type*} [CommRing R]

private theorem mul_one_add_idem (h2 : (2 : R) = 0) {a q : R} (ha : a * q * a = a) :
    a * (1 + q * a) = 0 := by
  grind

private theorem partition_of_unity_charTwo (h2 : (2 : R) = 0) (ea eb ec : R) :
    ea + (1 + ea) * eb + (1 + ea) * (1 + eb) * ec + (1 + ea) * (1 + eb) * (1 + ec) = 1 := by
  have h1 : ec + (1 + ec) = 1 := by
    grind
  have h2' : eb + (1 + eb) = 1 := by
    grind
  have h3 : ea + (1 + ea) = 1 := by
    grind
  grind

/-- The common-annihilator idempotent `p₀ = (1 + q_a a)(1 + q_b b)(1 + q_c c)` annihilates
`a, b, c` and fixes exactly the common annihilator `{r | a r = 0 ∧ b r = 0 ∧ c r = 0}`. -/
theorem commonIdem_spec (h2 : (2 : R) = 0) {a b c qa qb qc : R}
    (ha : a * qa * a = a) (hb : b * qb * b = b) (hc : c * qc * c = c) :
    let p₀ : R := (1 + qa * a) * (1 + qb * b) * (1 + qc * c)
    p₀ * a = 0 ∧ p₀ * b = 0 ∧ p₀ * c = 0 ∧
      ∀ r : R, p₀ * r = r ↔ a * r = 0 ∧ b * r = 0 ∧ c * r = 0 := by
  intro p₀
  have hra : a * (1 + qa * a) = 0 := mul_one_add_idem h2 ha
  have hrb : b * (1 + qb * b) = 0 := mul_one_add_idem h2 hb
  have hrc : c * (1 + qc * c) = 0 := mul_one_add_idem h2 hc
  have hpa : p₀ * a = 0 := by
    grind
  have hpb : p₀ * b = 0 := by
    grind
  have hpc : p₀ * c = 0 := by
    grind
  refine ⟨hpa, hpb, hpc, fun r => ⟨fun hr => ?_, fun ⟨har, hbr, hcr⟩ => ?_⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [← hr, ← mul_assoc, mul_comm a p₀, hpa, zero_mul]
    · rw [← hr, ← mul_assoc, mul_comm b p₀, hpb, zero_mul]
    · rw [← hr, ← mul_assoc, mul_comm c p₀, hpc, zero_mul]
  · calc
      p₀ * r = (1 + qa * a) * ((1 + qb * b) * (r + qc * (c * r))) := by dsimp [p₀]; ring
      _ = (1 + qa * a) * (r + qb * (b * r)) := by rw [hcr, mul_zero, add_zero]; ring
      _ = r + qa * (a * r) := by rw [hbr, mul_zero, add_zero]; ring
      _ = r := by rw [har, mul_zero, add_zero]

/-- Koszul `H₁` decomposition for von Neumann regular triples in characteristic 2:
every `(x₀, x₁, x₂) ∈ ker H_Z` decomposes as `(a u, b u, c u) + (p₀ x₀, p₀ x₁, p₀ x₂)`. -/
theorem koszul_ker_hZ_decomp (h2 : (2 : R) = 0) {a b c qa qb qc x₀ x₁ x₂ : R}
    (ha : a * qa * a = a) (hb : b * qb * b = b)
    (h0 : c * x₀ + a * x₂ = 0) (h1 : c * x₁ + b * x₂ = 0) (h2' : b * x₀ + a * x₁ = 0) :
    let ea := qa * a
    let eb := qb * b
    let ec := qc * c
    let p₀ := (1 + ea) * (1 + eb) * (1 + ec)
    let u := qa * x₀ + (1 + ea) * qb * x₁ + (1 + ea) * (1 + eb) * qc * x₂
    x₀ = a * u + p₀ * x₀ ∧ x₁ = b * u + p₀ * x₁ ∧ x₂ = c * u + p₀ * x₂ := by
  intro ea eb ec p₀ u
  have hra : a * (1 + ea) = 0 := mul_one_add_idem h2 ha
  have hrb : b * (1 + eb) = 0 := mul_one_add_idem h2 hb
  have hcx0 : c * x₀ = a * x₂ := eq_of_add_eq_zero_of_two_eq_zero h2 h0
  have hcx1 : c * x₁ = b * x₂ := eq_of_add_eq_zero_of_two_eq_zero h2 h1
  have hbx0 : b * x₀ = a * x₁ := eq_of_add_eq_zero_of_two_eq_zero h2 h2'
  have hpart := partition_of_unity_charTwo h2 ea eb ec
  have hau : a * u = ea * x₀ := by
    grind
  have hp2_x0 : (1 + ea) * eb * x₀ = 0 := by
    grind
  have hp3_x0 : (1 + ea) * (1 + eb) * ec * x₀ = 0 := by
    grind
  have hbu : b * u = ea * x₁ + (1 + ea) * eb * x₁ := by
    grind
  have hp3_x1 : (1 + ea) * (1 + eb) * ec * x₁ = 0 := by
    grind
  have hcu : c * u = ea * x₂ + (1 + ea) * eb * x₂ + (1 + ea) * (1 + eb) * ec * x₂ := by
    grind
  refine ⟨?_, ?_, ?_⟩
  · calc
      x₀ = (ea + (1 + ea) * eb + (1 + ea) * (1 + eb) * ec + p₀) * x₀ := by rw [hpart, one_mul]
      _ = ea * x₀ + (1 + ea) * eb * x₀ + (1 + ea) * (1 + eb) * ec * x₀ + p₀ * x₀ := by ring
      _ = a * u + p₀ * x₀ := by rw [hp2_x0, hp3_x0, hau, add_zero, add_zero]
  · calc
      x₁ = (ea + (1 + ea) * eb + (1 + ea) * (1 + eb) * ec + p₀) * x₁ := by rw [hpart, one_mul]
      _ = (ea * x₁ + (1 + ea) * eb * x₁) + (1 + ea) * (1 + eb) * ec * x₁ + p₀ * x₁ := by ring
      _ = b * u + p₀ * x₁ := by rw [hp3_x1, hbu, add_zero]
  · calc
      x₂ = (ea + (1 + ea) * eb + (1 + ea) * (1 + eb) * ec + p₀) * x₂ := by rw [hpart, one_mul]
      _ = (ea * x₂ + (1 + ea) * eb * x₂ + (1 + ea) * (1 + eb) * ec * x₂) + p₀ * x₂ := by ring
      _ = c * u + p₀ * x₂ := by rw [hcu]

/-- Koszul `H₂` (metacheck) decomposition for von Neumann regular triples in characteristic 2:
every `(s₀, s₁, s₂) ∈ ker H_meta` (`b s₀ + a s₁ + c s₂ = 0`) decomposes as
`H_Z (e₀, e₁, e₂) + (p₀ s₀, p₀ s₁, p₀ s₂)`. -/
theorem koszul_ker_hMeta_decomp (h2 : (2 : R) = 0) {a b c qa qb qc s₀ s₁ s₂ : R}
    (ha : a * qa * a = a) (hb : b * qb * b = b)
    (hm : b * s₀ + a * s₁ + c * s₂ = 0) :
    let ea := qa * a
    let eb := qb * b
    let ec := qc * c
    let p₀ := (1 + ea) * (1 + eb) * (1 + ec)
    let e₀ := (1 + ea) * qb * s₂ + (1 + ea) * (1 + eb) * qc * s₀
    let e₁ := qa * s₂ + (1 + ea) * (1 + eb) * qc * s₁
    let e₂ := qa * s₀ + (1 + ea) * qb * s₁
    s₀ = c * e₀ + a * e₂ + p₀ * s₀ ∧
    s₁ = c * e₁ + b * e₂ + p₀ * s₁ ∧
    s₂ = b * e₀ + a * e₁ + p₀ * s₂ := by
  intro ea eb ec p₀ e₀ e₁ e₂
  have hra : a * (1 + ea) = 0 := mul_one_add_idem h2 ha
  have hrb : b * (1 + eb) = 0 := mul_one_add_idem h2 hb
  have hpart := partition_of_unity_charTwo h2 ea eb ec
  have hcs2_add : c * s₂ + (b * s₀ + a * s₁) = 0 := by
    grind
  have hcs2 : c * s₂ = b * s₀ + a * s₁ := eq_of_add_eq_zero_of_two_eq_zero h2 hcs2_add
  have hcs2_bs0_add : (c * s₂ + b * s₀) + a * s₁ = 0 := by
    grind
  have hcs2_bs0 : c * s₂ + b * s₀ = a * s₁ := eq_of_add_eq_zero_of_two_eq_zero h2 hcs2_bs0_add
  have h0 : c * e₀ + a * e₂ = ea * s₀ + (1 + ea) * eb * s₀ + (1 + ea) * (1 + eb) * ec * s₀ := by
    grind
  have h1 : c * e₁ + b * e₂ = ea * s₁ + (1 + ea) * eb * s₁ + (1 + ea) * (1 + eb) * ec * s₁ := by
    grind
  have hp3_s2 : (1 + ea) * (1 + eb) * ec * s₂ = 0 := by
    grind
  have h2'' : b * e₀ + a * e₁ = ea * s₂ + (1 + ea) * eb * s₂ := by
    grind
  refine ⟨?_, ?_, ?_⟩
  · calc
      s₀ = (ea + (1 + ea) * eb + (1 + ea) * (1 + eb) * ec + p₀) * s₀ := by rw [hpart, one_mul]
      _ = (ea * s₀ + (1 + ea) * eb * s₀ + (1 + ea) * (1 + eb) * ec * s₀) + p₀ * s₀ := by ring
      _ = c * e₀ + a * e₂ + p₀ * s₀ := by rw [h0]
  · calc
      s₁ = (ea + (1 + ea) * eb + (1 + ea) * (1 + eb) * ec + p₀) * s₁ := by rw [hpart, one_mul]
      _ = (ea * s₁ + (1 + ea) * eb * s₁ + (1 + ea) * (1 + eb) * ec * s₁) + p₀ * s₁ := by ring
      _ = c * e₁ + b * e₂ + p₀ * s₁ := by rw [h1]
  · calc
      s₂ = (ea + (1 + ea) * eb + (1 + ea) * (1 + eb) * ec + p₀) * s₂ := by rw [hpart, one_mul]
      _ = (ea * s₂ + (1 + ea) * eb * s₂) + (1 + ea) * (1 + eb) * ec * s₂ + p₀ * s₂ := by ring
      _ = b * e₀ + a * e₁ + p₀ * s₂ := by rw [hp3_s2, h2'', add_zero]

end KoszulAlgebra

/-! ### Part 3: Induced `Z`-candidates -/

section GroupDictionary

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Hamming weight of each candidate: `wt(zOfX x j) + wt(blk x j) = wt(x)`. -/
theorem hammingNorm_zOfX_add (x : Fin 3 × G → F2) (j : Fin 3) :
    hammingNorm (zOfX x j) + hammingNorm (blk x j) = hammingNorm x := by
  fin_cases j
  · change hammingNorm (zOfX x 0) + hammingNorm (blk x 0) = hammingNorm x
    simp only [zOfX, hammingNorm_eq_sum_blk, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two,
      hammingNorm_zero, hammingNorm_rev]
    omega
  · change hammingNorm (zOfX x 1) + hammingNorm (blk x 1) = hammingNorm x
    simp only [zOfX, hammingNorm_eq_sum_blk, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two,
      hammingNorm_zero, hammingNorm_rev]
    omega
  · change hammingNorm (zOfX x 2) + hammingNorm (blk x 2) = hammingNorm x
    simp only [zOfX, hammingNorm_eq_sum_blk, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two,
      hammingNorm_zero, hammingNorm_rev]
    omega

/-- Weight bound `wt(zOfX x j) ≤ wt(x)`. -/
theorem hammingNorm_zOfX_le (x : Fin 3 × G → F2) (j : Fin 3) :
    hammingNorm (zOfX x j) ≤ hammingNorm x := by
  have h := hammingNorm_zOfX_add x j
  omega

/-- Strict weight drop `wt(zOfX x j) < wt(x)` whenever sector `j` of `x` is nonzero. -/
theorem hammingNorm_zOfX_lt (x : Fin 3 × G → F2) (j : Fin 3) (hj : blk x j ≠ 0) :
    hammingNorm (zOfX x j) < hammingNorm x := by
  have hpos : 0 < hammingNorm (blk x j) := by
    rw [Nat.pos_iff_ne_zero, ne_eq, hammingNorm_eq_zero]
    exact hj
  have h := hammingNorm_zOfX_add x j
  omega

/-- Every `X`-cocycle `x ∈ ker H_Z` produces three `Z`-cocycles `zOfX x j ∈ ker H_X`. -/
theorem hX_mulVec_zOfX (a b c : G → F2) {x : Fin 3 × G → F2}
    (hx : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0) (j : Fin 3) :
    hX (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ zOfX x j = 0 := by
  obtain ⟨h0, h1, h2⟩ := (hZ_mulVec_eq_zero_iff _ _ _ x).1 hx
  rw [hX_mulVec_eq_zero_iff]
  fin_cases j
  · simp only [zOfX, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero, zero_add,
      circMatrix_transpose_mulVec_rev]
    rw [← rev_add, add_comm, h1, rev_zero]
  · simp only [zOfX, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero, add_zero,
      circMatrix_transpose_mulVec_rev]
    rw [← rev_add, add_comm, h0, rev_zero]
  · simp only [zOfX, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero, add_zero,
      circMatrix_transpose_mulVec_rev]
    rw [← rev_add, add_comm, h2, rev_zero]

/-! ### Part 4: Main theorems (`d_Z ≤ d_X`, logical dimension, and metacheck exactness) -/

/-- If `p₀` annihilates `toAlg a, toAlg b, toAlg c` and `zOfX x j ∈ rowSpace H_Z`, then `p₀`
annihilates `toAlg (blk x i)` for every `i ≠ j`. -/
private theorem p0_mul_blk_eq_zero_of_zOfX_mem {a b c : G → F2} {p₀ : AddMonoidAlgebra F2 G}
    (hpa : p₀ * toAlg a = 0) (hpb : p₀ * toAlg b = 0) (hpc : p₀ * toAlg c = 0)
    {x : Fin 3 × G → F2} {i j : Fin 3} (hij : i ≠ j)
    (hz : zOfX x j ∈ LinearCode.ofGenerator (hZ (circMatrix a) (circMatrix b) (circMatrix c))) :
    p₀ * toAlg (blk x i) = 0 := by
  obtain ⟨u, v, w, h0, h1, h2⟩ := (mem_ofGenerator_hZ_iff _ _ _ _).1 hz
  have hkill : ∀ (r₁ r₂ y₁ y₂ : G → F2) (m : G → F2),
      p₀ * toAlg r₁ = 0 → p₀ * toAlg r₂ = 0 →
      rev m = (circMatrix r₁)ᵀ *ᵥ y₁ + (circMatrix r₂)ᵀ *ᵥ y₂ →
      p₀ * toAlg m = 0 := by
    intro r₁ r₂ y₁ y₂ m hr₁ hr₂ hm
    have hm' : m = circMatrix r₁ *ᵥ rev y₁ + circMatrix r₂ *ᵥ rev y₂ := by
      have := congrArg rev hm
      simpa [rev_add, rev_circMatrix_transpose_mulVec] using this
    rw [hm', map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec, mul_add,
      ← mul_assoc, ← mul_assoc, hr₁, hr₂, zero_mul, zero_mul, add_zero]
  fin_cases j <;> fin_cases i
  · exact absurd rfl hij
  · exact hkill a b u v (blk x 1) hpa hpb (by simpa [zOfX] using h2)
  · exact hkill c a v w (blk x 2) hpc hpa (by simpa [zOfX] using h1)
  · exact hkill a b u v (blk x 0) hpa hpb (by simpa [zOfX] using h2)
  · exact absurd rfl hij
  · exact hkill c b u w (blk x 2) hpc hpb (by simpa [zOfX] using h0)
  · exact hkill c a v w (blk x 0) hpc hpa (by simpa [zOfX] using h1)
  · exact hkill c b u w (blk x 1) hpc hpb (by simpa [zOfX] using h0)
  · exact absurd rfl hij

section WithDecidableEq

variable [DecidableEq G]

/-- Two-out-of-three `Z`-logical induction for von Neumann regular abelian tricycle codes:
every nontrivial `X`-logical `x` induces at least two distinct sectors `j₁ ≠ j₂` whose
antipode-reversed two-block vectors `zOfX x j` are nontrivial `Z`-logicals of weight
`wt(x) - wt(blk x j) ≤ wt(x)`. -/
theorem exists_two_zLogical_of_xLogical_of_vnRegular {a b c : G → F2}
    (ha : IsVNRegular (toAlg a)) (hb : IsVNRegular (toAlg b)) (hc : IsVNRegular (toAlg c))
    {x : Fin 3 × G → F2}
    (hx : x ∈ (groupCode a b c).C_Z.dual) (hnot : x ∉ (groupCode a b c).C_X) :
    ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i →
      zOfX x j ∈ (groupCode a b c).C_X.dual ∧
      zOfX x j ∉ (groupCode a b c).C_Z ∧
      hammingNorm (zOfX x j) + hammingNorm (blk x j) = hammingNorm x := by
  obtain ⟨qa, hqa⟩ := ha
  obtain ⟨qb, hqb⟩ := hb
  obtain ⟨qc, hqc⟩ := hc
  have h2 : (2 : AddMonoidAlgebra F2 G) = 0 := two_eq_zero_addMonoidAlgebra
  obtain ⟨hpa, hpb, hpc, -⟩ := commonIdem_spec h2 hqa hqb hqc
  set p₀ : AddMonoidAlgebra F2 G := (1 + qa * toAlg a) * (1 + qb * toAlg b) * (1 + qc * toAlg c)
  have hxZ : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
    simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck] using hx
  obtain ⟨hx0, hx1, hx2⟩ := (hZ_mulVec_eq_zero_iff _ _ _ x).1 hxZ
  have h0' : toAlg c * toAlg (blk x 0) + toAlg a * toAlg (blk x 2) = 0 := by
    rw [← toAlg_circMatrix_mulVec, ← toAlg_circMatrix_mulVec, ← map_add, hx0, map_zero]
  have h1' : toAlg c * toAlg (blk x 1) + toAlg b * toAlg (blk x 2) = 0 := by
    rw [← toAlg_circMatrix_mulVec, ← toAlg_circMatrix_mulVec, ← map_add, hx1, map_zero]
  have h2' : toAlg b * toAlg (blk x 0) + toAlg a * toAlg (blk x 1) = 0 := by
    rw [← toAlg_circMatrix_mulVec, ← toAlg_circMatrix_mulVec, ← map_add, hx2, map_zero]
  obtain ⟨hd0, hd1, hd2⟩ := koszul_ker_hZ_decomp h2 hqa hqb (qc := qc) h0' h1' h2'
  have hex : ∃ i : Fin 3, p₀ * toAlg (blk x i) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0z := hall 0
    have h1z := hall 1
    have h2z := hall 2
    rw [h0z, add_zero] at hd0
    rw [h1z, add_zero] at hd1
    rw [h2z, add_zero] at hd2
    set uAlg := qa * toAlg (blk x 0) + (1 + qa * toAlg a) * qb * toAlg (blk x 1) +
      (1 + qa * toAlg a) * (1 + qb * toAlg b) * qc * toAlg (blk x 2)
    set u : G → F2 := toAlg.symm uAlg
    have hx_mem : x ∈ (groupCode a b c).C_X := by
      rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
      refine ⟨u, ?_, ?_, ?_⟩
      · apply toAlg.injective; simpa [toAlg_circMatrix_mulVec, u] using hd0
      · apply toAlg.injective; simpa [toAlg_circMatrix_mulVec, u] using hd1
      · apply toAlg.injective; simpa [toAlg_circMatrix_mulVec, u] using hd2
    exact hnot hx_mem
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, fun j hji => ⟨?_, ?_, hammingNorm_zOfX_add x j⟩⟩
  · rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hX_mulVec_zOfX a b c hxZ j
  · intro hmem
    rw [groupCode, code, CSSCode.ofCheck_C_Z] at hmem
    exact hi (p0_mul_blk_eq_zero_of_zOfX_mem hpa hpb hpc hji.symm hmem)

/-- Specialization of `exists_two_zLogical_of_xLogical_of_vnRegular` to every finite abelian group
of odd order. -/
theorem exists_two_zLogical_of_xLogical_of_odd (hG : Odd (Fintype.card G)) (a b c : G → F2)
    {x : Fin 3 × G → F2}
    (hx : x ∈ (groupCode a b c).C_Z.dual) (hnot : x ∉ (groupCode a b c).C_X) :
    ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i →
      zOfX x j ∈ (groupCode a b c).C_X.dual ∧
      zOfX x j ∉ (groupCode a b c).C_Z ∧
      hammingNorm (zOfX x j) + hammingNorm (blk x j) = hammingNorm x :=
  exists_two_zLogical_of_xLogical_of_vnRegular
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg a))
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg b))
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg c)) hx hnot

/-- Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for von Neumann regular abelian tricycle
codes (arXiv:2508.10714v2): if `a, b, c ∈ 𝔽₂[G]` are von Neumann regular, then
`d_Z ≤ d_X`. -/
theorem zDistance_le_xDistance_of_vnRegular {a b c : G → F2}
    (ha : IsVNRegular (toAlg a)) (hb : IsVNRegular (toAlg b)) (hc : IsVNRegular (toAlg c)) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  rw [CSSCode.xDistance, le_iInf_iff]
  rintro ⟨x, hx, hnot⟩
  obtain ⟨i, hi⟩ := exists_two_zLogical_of_xLogical_of_vnRegular ha hb hc hx hnot
  let j : Fin 3 := if i = 0 then 1 else 0
  have hji : j ≠ i := by fin_cases i <;> decide
  obtain ⟨hz, hznot, hw⟩ := hi j hji
  have hle : hammingNorm (zOfX x j) ≤ hammingNorm x := by omega
  exact (CSSCode.zDistance_le hz hznot).trans (by exact_mod_cast hle)

/-- Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for every odd-order finite abelian group
(arXiv:2508.10714v2): for any finite abelian group `G` with `Odd (Fintype.card G)` and any
`a, b, c : G → F2`, the tricycle code `Tricycle.groupCode a b c` satisfies `d_Z ≤ d_X`. -/
theorem zDistance_le_xDistance_of_odd (hG : Odd (Fintype.card G)) (a b c : G → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_vnRegular
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg a))
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg b))
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg c))

/-- For any von Neumann regular abelian tricycle code, the overall code distance equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_of_vnRegular {a b c : G → F2}
    (ha : IsVNRegular (toAlg a)) (hb : IsVNRegular (toAlg b)) (hc : IsVNRegular (toAlg c)) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode, min_eq_right (zDistance_le_xDistance_of_vnRegular ha hb hc)]

/-- For every odd-order finite abelian group `G`, the overall code distance of
`Tricycle.groupCode a b c` equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_of_odd (hG : Odd (Fintype.card G)) (a b c : G → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance :=
  distance_toStabCode_eq_zDistance_of_vnRegular
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg a))
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg b))
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg c))

/-- Strict distance drop: for an odd-order abelian tricycle code, any nontrivial `X`-logical `x`
with nonzero support in all three blocks satisfies `d_Z < wt(x)`. In particular, `d_Z = d_X`
forces every minimum-weight `X`-logical to vanish on at least one block. -/
theorem zDistance_lt_hammingNorm_of_fullSupport_of_odd (hG : Odd (Fintype.card G)) (a b c : G → F2)
    {x : Fin 3 × G → F2}
    (hx : x ∈ (groupCode a b c).C_Z.dual) (hnot : x ∉ (groupCode a b c).C_X)
    (hfull : ∀ j : Fin 3, blk x j ≠ 0) :
    (groupCode a b c).zDistance < hammingNorm x := by
  obtain ⟨i, hi⟩ := exists_two_zLogical_of_xLogical_of_odd hG a b c hx hnot
  let j : Fin 3 := if i = 0 then 1 else 0
  have hji : j ≠ i := by fin_cases i <;> decide
  obtain ⟨hz, hznot, _⟩ := hi j hji
  exact lt_of_le_of_lt (CSSCode.zDistance_le hz hznot)
    (by exact_mod_cast hammingNorm_zOfX_lt x j (hfull j))

end WithDecidableEq

/-! ### Part 5: Logical dimension and metacheck homology decomposition -/

/-- The common kernel `ker A ∩ ker B ∩ ker C` of `A = circMatrix a`, `B = circMatrix b`,
`C = circMatrix c`. -/
def commonKer (a b c : G → F2) : Submodule F2 (G → F2) :=
  LinearMap.ker (circMatrix a).mulVecLin ⊓
    LinearMap.ker (circMatrix b).mulVecLin ⊓
    LinearMap.ker (circMatrix c).mulVecLin

/-- The three-block common kernel `(ker A ∩ ker B ∩ ker C)³ ≤ (Fin 3 × G → F2)`. -/
def commonKer3 (a b c : G → F2) : Submodule F2 (Fin 3 × G → F2) where
  carrier := {v | ∀ j : Fin 3, blk v j ∈ commonKer a b c}
  add_mem' hx hy j := (commonKer a b c).add_mem (hx j) (hy j)
  zero_mem' _ := (commonKer a b c).zero_mem
  smul_mem' r _ hx j := (commonKer a b c).smul_mem r (hx j)

/-- `commonKer3 a b c` is linearly equivalent to `Fin 3 → commonKer a b c`. -/
def commonKer3Equiv (a b c : G → F2) :
    commonKer3 a b c ≃ₗ[F2] (Fin 3 → commonKer a b c) where
  toFun v j := ⟨blk v.val j, v.property j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun ⟨j, g⟩ => (f j).val g, fun j => (f j).property⟩
  left_inv _ := Subtype.ext (funext fun ⟨_, _⟩ => rfl)
  right_inv _ := funext fun _ => Subtype.ext rfl

theorem finrank_commonKer3 (a b c : G → F2) :
    Module.finrank F2 (commonKer3 a b c) = 3 * Module.finrank F2 (commonKer a b c) := by
  rw [(commonKer3Equiv a b c).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Direct-sum decomposition `ker H_Z = im H_Xᵀ ⊕ (ker A ∩ ker B ∩ ker C)³` for von Neumann
regular triples. -/
theorem ker_hZ_eq_C_X_sup_commonKer3_of_vnRegular [DecidableEq G] {a b c : G → F2}
    (ha : IsVNRegular (toAlg a)) (hb : IsVNRegular (toAlg b)) (hc : IsVNRegular (toAlg c)) :
    (groupCode a b c).C_Z.dual = (groupCode a b c).C_X ⊔ commonKer3 a b c ∧
    (groupCode a b c).C_X ⊓ commonKer3 a b c = ⊥ := by
  obtain ⟨qa, hqa⟩ := ha
  obtain ⟨qb, hqb⟩ := hb
  obtain ⟨qc, hqc⟩ := hc
  have h2 : (2 : AddMonoidAlgebra F2 G) = 0 := two_eq_zero_addMonoidAlgebra
  obtain ⟨hpa, hpb, hpc, hpiff⟩ := commonIdem_spec h2 hqa hqb hqc
  set p₀ : AddMonoidAlgebra F2 G := (1 + qa * toAlg a) * (1 + qb * toAlg b) * (1 + qc * toAlg c)
  have hmem_commonKer : ∀ v : G → F2, v ∈ commonKer a b c ↔ p₀ * toAlg v = toAlg v := fun v => by
    rw [hpiff]
    simp only [commonKer, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨⟨hva, hvb⟩, hvc⟩
      refine ⟨?_, ?_, ?_⟩ <;>
        (rw [← toAlg_circMatrix_mulVec]; simp [hva, hvb, hvc])
    · rintro ⟨hva, hvb, hvc⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
        (apply toAlg.injective; rwa [toAlg_circMatrix_mulVec, map_zero])
  constructor
  · refine le_antisymm ?_ (sup_le (groupCode a b c).orth ?_)
    · intro x hx
      have hxZ : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
        simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
          LinearCode.mem_ofCheck] using hx
      obtain ⟨hx0, hx1, hx2⟩ := (hZ_mulVec_eq_zero_iff _ _ _ x).1 hxZ
      have h0' : toAlg c * toAlg (blk x 0) + toAlg a * toAlg (blk x 2) = 0 := by
        rw [← toAlg_circMatrix_mulVec, ← toAlg_circMatrix_mulVec, ← map_add, hx0, map_zero]
      have h1' : toAlg c * toAlg (blk x 1) + toAlg b * toAlg (blk x 2) = 0 := by
        rw [← toAlg_circMatrix_mulVec, ← toAlg_circMatrix_mulVec, ← map_add, hx1, map_zero]
      have h2' : toAlg b * toAlg (blk x 0) + toAlg a * toAlg (blk x 1) = 0 := by
        rw [← toAlg_circMatrix_mulVec, ← toAlg_circMatrix_mulVec, ← map_add, hx2, map_zero]
      obtain ⟨hd0, hd1, hd2⟩ := koszul_ker_hZ_decomp h2 hqa hqb (qc := qc) h0' h1' h2'
      set uAlg := qa * toAlg (blk x 0) + (1 + qa * toAlg a) * qb * toAlg (blk x 1) +
        (1 + qa * toAlg a) * (1 + qb * toAlg b) * qc * toAlg (blk x 2)
      let u : G → F2 := toAlg.symm uAlg
      let xC : Fin 3 × G → F2 :=
        ofBlks (circMatrix a *ᵥ u) (circMatrix b *ᵥ u) (circMatrix c *ᵥ u)
      let xK : Fin 3 × G → F2 :=
        ofBlks (toAlg.symm (p₀ * toAlg (blk x 0))) (toAlg.symm (p₀ * toAlg (blk x 1)))
          (toAlg.symm (p₀ * toAlg (blk x 2)))
      have hxC : xC ∈ (groupCode a b c).C_X := by
        rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
        exact ⟨u, rfl, rfl, rfl⟩
      have hxK : xK ∈ commonKer3 a b c := by
        intro j
        have hker : ∀ r : AddMonoidAlgebra F2 G,
            toAlg.symm (p₀ * r) ∈ commonKer a b c := fun r => by
          rw [hmem_commonKer, LinearEquiv.apply_symm_apply, hpiff]
          refine ⟨?_, ?_, ?_⟩
          · rw [← mul_assoc, mul_comm (toAlg a) p₀, hpa, zero_mul]
          · rw [← mul_assoc, mul_comm (toAlg b) p₀, hpb, zero_mul]
          · rw [← mul_assoc, mul_comm (toAlg c) p₀, hpc, zero_mul]
        fin_cases j
        · exact hker (toAlg (blk x 0))
        · exact hker (toAlg (blk x 1))
        · exact hker (toAlg (blk x 2))
      have hsum : x = xC + xK := by
        funext ⟨j, g⟩
        have hblk : ∀ k : Fin 3, blk x k = blk xC k + blk xK k := fun k => by
          apply toAlg.injective
          fin_cases k
          · simpa [xC, xK, toAlg_circMatrix_mulVec, u] using hd0
          · simpa [xC, xK, toAlg_circMatrix_mulVec, u] using hd1
          · simpa [xC, xK, toAlg_circMatrix_mulVec, u] using hd2
        exact congrFun (hblk j) g
      rw [hsum]
      exact Submodule.add_mem_sup hxC hxK
    · intro v hv
      rw [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck, hZ_mulVec_eq_zero_iff]
      have h0 := hv 0
      have h1 := hv 1
      have h2'' := hv 2
      simp only [commonKer, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
        at h0 h1 h2''
      simp [h0.1.2, h0.2, h1.1.1, h1.2, h2''.1.1, h2''.1.2]
  · rw [eq_bot_iff]
    rintro x ⟨hxC, hxK⟩
    rw [Submodule.mem_bot]
    rw [groupCode, code, CSSCode.ofCheck_C_X] at hxC
    obtain ⟨u, h0, h1, h2''⟩ := (mem_ofGenerator_hX_iff _ _ _ x).1 hxC
    funext ⟨j, g⟩
    have hblk0 : blk x j = 0 := by
      apply toAlg.injective
      rw [map_zero, ← (hmem_commonKer (blk x j)).1 (hxK j)]
      fin_cases j
      · change p₀ * toAlg (blk x 0) = 0
        rw [h0, toAlg_circMatrix_mulVec, ← mul_assoc, hpa, zero_mul]
      · change p₀ * toAlg (blk x 1) = 0
        rw [h1, toAlg_circMatrix_mulVec, ← mul_assoc, hpb, zero_mul]
      · change p₀ * toAlg (blk x 2) = 0
        rw [h2'', toAlg_circMatrix_mulVec, ← mul_assoc, hpc, zero_mul]
    exact congrFun hblk0 g

/-- Logical dimension of von Neumann regular abelian tricycle codes (the tricycle
analogue of Bravyi et al. Lemma 1):
`k = 3 · dim(ker A ∩ ker B ∩ ker C)`. -/
theorem numLogical_groupCode_of_vnRegular [DecidableEq G] {a b c : G → F2}
    (ha : IsVNRegular (toAlg a)) (hb : IsVNRegular (toAlg b)) (hc : IsVNRegular (toAlg c)) :
    (groupCode a b c).toStabCode.numLogical =
      3 * Module.finrank F2 (commonKer a b c) := by
  obtain ⟨hsup, hinf⟩ := ker_hZ_eq_C_X_sup_commonKer3_of_vnRegular ha hb hc
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (groupCode a b c).C_X (commonKer3 a b c)
  rw [← hsup, hinf, finrank_bot, add_zero, finrank_commonKer3] at hdim
  have hdual := LinearCode.finrank_dual_add_finrank (groupCode a b c).C_Z
  have hnum := (groupCode a b c).numLogical_toStabCode_add
  omega

/-- Logical dimension of every odd-order abelian tricycle code:
`k = 3 · dim(ker A ∩ ker B ∩ ker C)`. -/
theorem numLogical_groupCode_of_odd [DecidableEq G] (hG : Odd (Fintype.card G)) (a b c : G → F2) :
    (groupCode a b c).toStabCode.numLogical =
      3 * Module.finrank F2 (commonKer a b c) :=
  numLogical_groupCode_of_vnRegular
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg a))
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg b))
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg c))

/-- Metacheck decomposition for von Neumann regular abelian tricycle codes:
`ker H_meta = im H_Z ⊕ (ker A ∩ ker B ∩ ker C)³`. -/
theorem ker_hMeta_eq_range_hZ_sup_commonKer_of_vnRegular {a b c : G → F2}
    (ha : IsVNRegular (toAlg a)) (hb : IsVNRegular (toAlg b)) (hc : IsVNRegular (toAlg c)) :
    let A := circMatrix a
    let B := circMatrix b
    let C := circMatrix c
    LinearMap.ker (hMeta A B C).mulVecLin =
      LinearMap.range (hZ A B C).mulVecLin ⊔ commonKer3 a b c ∧
    LinearMap.range (hZ A B C).mulVecLin ⊓ commonKer3 a b c = ⊥ := by
  intro A B C
  obtain ⟨qa, hqa⟩ := ha
  obtain ⟨qb, hqb⟩ := hb
  obtain ⟨qc, hqc⟩ := hc
  have h2 : (2 : AddMonoidAlgebra F2 G) = 0 := two_eq_zero_addMonoidAlgebra
  obtain ⟨hpa, hpb, hpc, hpiff⟩ := commonIdem_spec h2 hqa hqb hqc
  set p₀ : AddMonoidAlgebra F2 G := (1 + qa * toAlg a) * (1 + qb * toAlg b) * (1 + qc * toAlg c)
  have hmem_commonKer : ∀ v : G → F2, v ∈ commonKer a b c ↔ p₀ * toAlg v = toAlg v := fun v => by
    rw [hpiff]
    simp only [commonKer, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨⟨hva, hvb⟩, hvc⟩
      refine ⟨?_, ?_, ?_⟩ <;>
        (rw [← toAlg_circMatrix_mulVec]; simp [hva, hvb, hvc])
    · rintro ⟨hva, hvb, hvc⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
        (apply toAlg.injective; rwa [toAlg_circMatrix_mulVec, map_zero])
  have hZ_apply : ∀ e : Fin 3 × G → F2,
      blk (hZ A B C *ᵥ e) 0 = C *ᵥ blk e 0 + A *ᵥ blk e 2 ∧
      blk (hZ A B C *ᵥ e) 1 = C *ᵥ blk e 1 + B *ᵥ blk e 2 ∧
      blk (hZ A B C *ᵥ e) 2 = B *ᵥ blk e 0 + A *ᵥ blk e 1 := fun e => by
    refine ⟨funext fun g => ?_, funext fun g => ?_, funext fun g => ?_⟩ <;>
      simp [blk, Matrix.mulVec, dotProduct, hZ, zBlock, Fintype.sum_prod_type, Fin.sum_univ_three]
  constructor
  · refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro s hs
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hMeta_mulVec_eq_zero_iff] at hs
      have hm' : toAlg b * toAlg (blk s 0) + toAlg a * toAlg (blk s 1) +
          toAlg c * toAlg (blk s 2) = 0 := by
        rw [← toAlg_circMatrix_mulVec, ← toAlg_circMatrix_mulVec, ← toAlg_circMatrix_mulVec,
          ← map_add, ← map_add, hs, map_zero]
      obtain ⟨hd0, hd1, hd2⟩ := koszul_ker_hMeta_decomp h2 hqa hqb (qc := qc) hm'
      set ea := qa * toAlg a
      set eb := qb * toAlg b
      let e₀ : G → F2 := toAlg.symm ((1 + ea) * qb * toAlg (blk s 2) +
        (1 + ea) * (1 + eb) * qc * toAlg (blk s 0))
      let e₁ : G → F2 := toAlg.symm (qa * toAlg (blk s 2) +
        (1 + ea) * (1 + eb) * qc * toAlg (blk s 1))
      let e₂ : G → F2 := toAlg.symm (qa * toAlg (blk s 0) + (1 + ea) * qb * toAlg (blk s 1))
      let e : Fin 3 × G → F2 := ofBlks e₀ e₁ e₂
      let sK : Fin 3 × G → F2 :=
        ofBlks (toAlg.symm (p₀ * toAlg (blk s 0))) (toAlg.symm (p₀ * toAlg (blk s 1)))
          (toAlg.symm (p₀ * toAlg (blk s 2)))
      have hsK : sK ∈ commonKer3 a b c := by
        intro j
        have hker : ∀ r : AddMonoidAlgebra F2 G,
            toAlg.symm (p₀ * r) ∈ commonKer a b c := fun r => by
          rw [hmem_commonKer, LinearEquiv.apply_symm_apply, hpiff]
          refine ⟨?_, ?_, ?_⟩
          · rw [← mul_assoc, mul_comm (toAlg a) p₀, hpa, zero_mul]
          · rw [← mul_assoc, mul_comm (toAlg b) p₀, hpb, zero_mul]
          · rw [← mul_assoc, mul_comm (toAlg c) p₀, hpc, zero_mul]
        fin_cases j
        · exact hker (toAlg (blk s 0))
        · exact hker (toAlg (blk s 1))
        · exact hker (toAlg (blk s 2))
      have hsum : s = hZ A B C *ᵥ e + sK := by
        obtain ⟨hz0, hz1, hz2⟩ := hZ_apply e
        funext ⟨j, g⟩
        have hblk : ∀ k : Fin 3, blk s k = blk (hZ A B C *ᵥ e) k + blk sK k := fun k => by
          apply toAlg.injective
          fin_cases k
          · change toAlg (blk s 0) = toAlg (blk (hZ A B C *ᵥ e) 0 + blk sK 0)
            rw [hz0]; simpa [e, e₀, e₂, sK, A, C, toAlg_circMatrix_mulVec] using hd0
          · change toAlg (blk s 1) = toAlg (blk (hZ A B C *ᵥ e) 1 + blk sK 1)
            rw [hz1]; simpa [e, e₁, e₂, sK, B, C, toAlg_circMatrix_mulVec] using hd1
          · change toAlg (blk s 2) = toAlg (blk (hZ A B C *ᵥ e) 2 + blk sK 2)
            rw [hz2]; simpa [e, e₀, e₁, sK, A, B, toAlg_circMatrix_mulVec] using hd2
        exact congrFun (hblk j) g
      rw [hsum]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ e) hsK
    · rintro _ ⟨e, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, meta_mul_hZ (circMatrix_mul_comm a b) (circMatrix_mul_comm a c)
          (circMatrix_mul_comm b c), Matrix.zero_mulVec]
    · intro s hs
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hMeta_mulVec_eq_zero_iff]
      have h0 := hs 0
      have h1 := hs 1
      have h2'' := hs 2
      simp only [commonKer, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
        at h0 h1 h2''
      simp [A, B, C, h0.1.2, h1.1.1, h2''.2]
  · rw [eq_bot_iff]
    rintro s ⟨⟨e, rfl⟩, hsK⟩
    rw [Submodule.mem_bot]
    obtain ⟨hz0, hz1, hz2⟩ := hZ_apply e
    funext ⟨j, g⟩
    have hblk0 : blk (hZ A B C *ᵥ e) j = 0 := by
      apply toAlg.injective
      rw [map_zero, ← (hmem_commonKer (blk (hZ A B C *ᵥ e) j)).1 (hsK j)]
      fin_cases j
      · change p₀ * toAlg (blk (hZ A B C *ᵥ e) 0) = 0
        rw [hz0, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec, mul_add,
          ← mul_assoc, ← mul_assoc, hpc, hpa, zero_mul, zero_mul, add_zero]
      · change p₀ * toAlg (blk (hZ A B C *ᵥ e) 1) = 0
        rw [hz1, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec, mul_add,
          ← mul_assoc, ← mul_assoc, hpc, hpb, zero_mul, zero_mul, add_zero]
      · change p₀ * toAlg (blk (hZ A B C *ᵥ e) 2) = 0
        rw [hz2, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec, mul_add,
          ← mul_assoc, ← mul_assoc, hpb, hpa, zero_mul, zero_mul, add_zero]
    exact congrFun hblk0 g

/-- Metacheck decomposition for every odd-order finite abelian group `G`. -/
theorem ker_hMeta_eq_range_hZ_sup_commonKer_of_odd (hG : Odd (Fintype.card G)) (a b c : G → F2) :
    let A := circMatrix a
    let B := circMatrix b
    let C := circMatrix c
    LinearMap.ker (hMeta A B C).mulVecLin =
      LinearMap.range (hZ A B C).mulVecLin ⊔ commonKer3 a b c ∧
    LinearMap.range (hZ A B C).mulVecLin ⊓ commonKer3 a b c = ⊥ :=
  ker_hMeta_eq_range_hZ_sup_commonKer_of_vnRegular
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg a))
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg b))
    (exists_isVNRegular_addMonoidAlgebra_of_odd hG (toAlg c))

/-- Metacheck homology dimension for every odd-order abelian tricycle code:
`dim(ker H_meta) = dim(im H_Z) + k`. In particular, `ker H_meta = im H_Z` whenever `k = 0`. -/
theorem finrank_ker_hMeta_of_odd [DecidableEq G] (hG : Odd (Fintype.card G)) (a b c : G → F2) :
    Module.finrank F2
        (LinearMap.ker (hMeta (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) =
      Module.finrank F2
          (LinearMap.range (hZ (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) +
        (groupCode a b c).toStabCode.numLogical := by
  obtain ⟨hsup, hinf⟩ := ker_hMeta_eq_range_hZ_sup_commonKer_of_odd hG a b c
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (hZ (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin)
    (commonKer3 a b c)
  rw [← hsup, hinf, finrank_bot, add_zero, finrank_commonKer3,
    ← numLogical_groupCode_of_odd hG a b c] at hdim
  exact hdim

end GroupDictionary

/-! ### Part 6: Non-semisimple obstruction on `G = ℤ₂ × ℤ₂` -/

namespace Counterexample

/-- The Kleinian group `ℤ₂ × ℤ₂` (even order `4`). -/
abbrev V4 := ZMod 2 × ZMod 2

/-- `a = 1 + g` in `𝔽₂[ℤ₂ × ℤ₂]`. -/
def aV4 : V4 → F2 := fun p => if p = (0, 0) ∨ p = (1, 0) then 1 else 0

/-- `b = 1 + h` in `𝔽₂[ℤ₂ × ℤ₂]`. -/
def bV4 : V4 → F2 := fun p => if p = (0, 0) ∨ p = (0, 1) then 1 else 0

/-- `c = a * b = 1 + g + h + gh` (all-ones) in `𝔽₂[ℤ₂ × ℤ₂]`. -/
def cV4 : V4 → F2 := fun _ => 1

/-- The Koszul `H₁` vector `x = (a, b, 0)` on `Fin 3 × (ℤ₂ × ℤ₂)`. -/
def xV4 : Fin 3 × V4 → F2 := ofBlks aV4 bV4 0

/-- Sharpness of semisimplicity: over `G = ℤ₂ × ℤ₂` with `a = 1 + g`, `b = 1 + h`, `c = ab`,
the vector `x = (a, b, 0)` is a nontrivial `X`-logical (`x ∈ C_Z.dual`, `x ∉ C_X`), yet all
THREE induced two-block `Z`-candidates `zOfX x 0, zOfX x 1, zOfX x 2` are trivial `Z`-stabilizers
(`∈ C_Z`). Thus the direct `zOfX` reduction genuinely requires semisimplicity / von Neumann
regularity. -/
theorem nonsemisimple_xLogical_all_zOfX_trivial :
    xV4 ∈ (groupCode aV4 bV4 cV4).C_Z.dual ∧
    xV4 ∉ (groupCode aV4 bV4 cV4).C_X ∧
    ∀ j : Fin 3, zOfX xV4 j ∈ (groupCode aV4 bV4 cV4).C_Z := by
  refine ⟨?_, ?_, ?_⟩
  · rw [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    decide
  · rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    decide
  · intro j
    rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff]
    fin_cases j
    · refine ⟨0, fun p => if p = (0, 0) then 1 else 0, bV4, ?_, ?_, ?_⟩ <;> decide
    · refine ⟨fun p => if p = (0, 0) then 1 else 0, 0, aV4, ?_, ?_, ?_⟩ <;> decide
    · refine ⟨0, 0, fun p => if p = (0, 0) then 1 else 0, ?_, ?_, ?_⟩ <;> decide

end Counterexample

end Tricycle
