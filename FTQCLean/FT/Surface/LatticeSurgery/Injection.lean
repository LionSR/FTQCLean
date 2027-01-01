/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.SeamFrame
import FTQCLean.Codes.Quantum.Surface.Preparation

/-!
# State injection into a planar patch on the physical qubits

Horsman, Fowler, Devitt and Van Meter, *Surface code quantum computing by lattice surgery*
(arXiv:1111.4022, §4.2 "State injection", Fig. 7(a)–(c), lines 262–286 of `Planar.tex`) inject
an arbitrary state `|Ψ⟩ = α|0⟩ + β|1⟩` into a planar patch: every data qubit but one starts in
`|0⟩`, the remaining qubit carries `|Ψ⟩`, controlled-NOT gates copy it onto the other qubits of a
logical `X̄` string, giving `α|0⋯0⟩ + β|1⋯1⟩` on that string, and the patch "is then stabilized,
to give a distance-3 logical qubit in the logical state `α|0⟩_L + β|1⟩_L`".

This file proves the stabilizing step exactly, for every CSS code and every logical `X̄` string,
and instantiates it on the planar code `surfaceCode m` of every distance `m + 1` (the source's
case is `m = 2`) with the injected qubit anywhere on any row.

## Main declarations

* `CSSCode.basisVec v`: the computational basis state `|v⟩`.
* `PlanarInjection.fanout q x`: the controlled-NOT gates from the qubit `q` onto every other
  qubit of the support of `x`; `fanout_mulVec_basisVec_single`: it takes `|e_q⟩` to `|x⟩` when
  `x q = 1`, and it fixes `|0⟩` (`fanout_mulVec_basisVec_zero`).
* `PlanarInjection.sum_comb_eq`, `PlanarInjection.card_kernel_mul_card`: the counting behind the
  normalization: every element of `C_X` is the sum of the same number of combinations of the
  generators.
* `PlanarInjection.synProj_ofX_mulVec_basisVec`: measuring generators of `C_X` on `|v⟩` with the
  outcomes of the `Z` error `f` gives `|C_X|⁻¹ (-1)^{f·v} Z(f) |v + C_X⟩`;
  `PlanarInjection.synProj_ofX_mulVec_eq_zero`: an outcome that is the syndrome of no `Z` error
  annihilates every state, so these are all the outcomes.
* `PlanarInjection.inject`: **the injection.** For any CSS code with generators `h` of `C_X` and
  any `Z` checks in `C_Z`, a logical `X̄ = X(x)`, and a qubit `q` of its support: after the fanout
  from `q`, measuring the `Z` checks with outcome `s_Z` and the `X` checks with outcome the
  syndrome of `f` leaves `0` unless `s_Z = 0`, and otherwise
  `|C_X|^{-1/2} Z(f) (α|0̄⟩ + (-1)^{f·x} β|1̄⟩)`.
* `PlanarInjection.inject_frame`: every outcome has a frame `Z(f')` with `f'·x = 0`, so the
  output is `|C_X|^{-1/2} Z(f') (α|0̄⟩ + β|1̄⟩)`: the logical state `α|0̄⟩ + β|1̄⟩` up to a Pauli
  frame determined by the outcome.
* `PlanarInjection.surfaceInject`, `PlanarInjection.surfaceInject_frame`: the instances for
  `surfaceCode m`, the injected qubit `(r₀, c₀)` and the logical `X̄` along row `r₀`.

The source routes the copies through the syndrome qubits above and below the injected qubit and
then swaps them into the data qubits; on the data qubits this is the fanout of controlled-NOT
gates used here. The source's logical `X̄` is a column of its figure; the library's planar code
is drawn transposed, with `X̄` along a row. Growing the injected patch to a larger distance
(Fig. 7(d)–(e)) is treated in `FTQCLean.FT.Surface.LatticeSurgery.Growth`: as printed, with every
new qubit in `|0⟩`, the growth past the ends of the logical `X` strings measures the logical `Z̄`
(`docs/paper-gaps/hfdv12_injection_growth.tex`); injection at the full distance does not need
it. Faults are not modelled.
-/

open Finset Matrix

namespace PlanarInjection

open LatticeSurgery CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The fanout of controlled-NOT gates -/

/-- A controlled-NOT gate permutes the computational basis: `CNOT_{c→t} |w⟩ = |w + w_c e_t⟩`. -/
theorem cnot_mulVec_basisVec {c t : ι} (h : c ≠ t) (w : ι → F2) :
    Clifford.cnot c t *ᵥ CSSCode.basisVec w = CSSCode.basisVec (w + Pi.single t (w c)) := by
  have hc : ∀ u : ι → F2, ((u + Pi.single t (u c) : ι → F2)) c = u c := fun u => by
    simp [h]
  funext s
  rw [AncillaMeas.cnot_mulVec_apply h]
  simp only [CSSCode.basisVec]
  have hiff : s + Pi.single t (s c) = w ↔ s = w + Pi.single t (w c) := by
    constructor
    · intro e
      have hwc : w c = s c := by rw [← e]; exact hc s
      rw [hwc, ← e, add_assoc, F2.vec_add_self, add_zero]
    · intro e
      have hsc : s c = w c := by rw [e]; exact hc w
      rw [hsc, e, add_assoc, F2.vec_add_self, add_zero]
  simp only [hiff]

omit [Fintype ι] in
/-- The sum of the unit vectors of a list of qubits vanishes at a qubit not in the list. -/
theorem sum_single_apply_of_forall_ne (q : ι) :
    ∀ l : List ι, (∀ t ∈ l, t ≠ q) →
      (l.map fun t => (Pi.single t 1 : ι → F2)).sum q = 0
  | [], _ => by simp
  | t :: l, hl => by
    have ht : t ≠ q := hl t List.mem_cons_self
    rw [List.map_cons, List.sum_cons, Pi.add_apply,
      sum_single_apply_of_forall_ne q l fun s hs => hl s (List.mem_cons_of_mem _ hs),
      Pi.single_eq_of_ne (Ne.symm ht), add_zero]

/-- A product of controlled-NOT gates from `q` onto the qubits of a list not containing `q`
adds `v_q` to every target: `|v⟩ ↦ |v + v_q ∑_t e_t⟩`. -/
theorem prod_cnot_mulVec_basisVec (q : ι) :
    ∀ l : List ι, (∀ t ∈ l, t ≠ q) → ∀ v : ι → F2,
      (l.map (Clifford.cnot q)).prod *ᵥ CSSCode.basisVec v =
        CSSCode.basisVec (v + v q • (l.map fun t => (Pi.single t 1 : ι → F2)).sum)
  | [], _, v => by simp
  | t :: l, hl, v => by
    have hqt : q ≠ t := fun e => hl t List.mem_cons_self e.symm
    have hl' : ∀ s ∈ l, s ≠ q := fun s hs => hl s (List.mem_cons_of_mem _ hs)
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      prod_cnot_mulVec_basisVec q l hl' v, cnot_mulVec_basisVec hqt]
    have hq : (v + v q • (l.map fun t => (Pi.single t 1 : ι → F2)).sum) q = v q := by
      rw [Pi.add_apply, Pi.smul_apply, sum_single_apply_of_forall_ne q l hl', smul_zero,
        add_zero]
    rw [hq]
    congr 1
    funext p
    by_cases hp : p = t
    · subst hp
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, mul_add]
      ring
    · simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_of_ne hp, smul_eq_mul, add_zero, zero_add]

/-- The other qubits of the support of `x`: the targets of the fanout from `q`. -/
def fanoutTargets (q : ι) (x : ι → F2) : Finset ι :=
  univ.filter fun t => x t = 1 ∧ t ≠ q

/-- **The fanout** (Horsman et al., arXiv:1111.4022, §4.2, Fig. 7(b)): controlled-NOT gates from
the qubit `q` onto every other qubit of the support of `x`. -/
noncomputable def fanout (q : ι) (x : ι → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  ((fanoutTargets q x).toList.map (Clifford.cnot q)).prod

theorem fanout_mulVec_basisVec (q : ι) (x v : ι → F2) :
    fanout q x *ᵥ CSSCode.basisVec v =
      CSSCode.basisVec (v + v q • ∑ t ∈ fanoutTargets q x, (Pi.single t 1 : ι → F2)) := by
  rw [fanout, prod_cnot_mulVec_basisVec q _ (fun t ht => by
    rw [Finset.mem_toList, fanoutTargets, Finset.mem_filter] at ht
    exact ht.2.2) v, Finset.sum_map_toList]

/-- The fanout fixes `|0⟩`. -/
theorem fanout_mulVec_basisVec_zero (q : ι) (x : ι → F2) :
    fanout q x *ᵥ CSSCode.basisVec 0 = CSSCode.basisVec 0 := by
  rw [fanout_mulVec_basisVec, Pi.zero_apply, zero_smul, add_zero]

/-- **The fanout copies the injected qubit along the string** (Fig. 7(b)): if `x_q = 1`, then
`|e_q⟩ ↦ |x⟩`, so `α|0⟩ + β|e_q⟩ ↦ α|0⟩ + β|x⟩`. -/
theorem fanout_mulVec_basisVec_single {q : ι} {x : ι → F2} (hq : x q = 1) :
    fanout q x *ᵥ CSSCode.basisVec (Pi.single q 1) = CSSCode.basisVec x := by
  rw [fanout_mulVec_basisVec, Pi.single_eq_same, one_smul]
  congr 1
  funext p
  rw [Pi.add_apply, Finset.sum_apply]
  simp only [Pi.single_apply, fanoutTargets]
  by_cases hp : p = q
  · subst hp
    simp [hq]
  · rcases F2.eq_zero_or_eq_one (x p) with h | h <;> simp [hp, h]

/-! ### Counting combinations of generators -/

section Counting

variable {r : ℕ} (h : Fin r → ι → F2)

/-- The combinations `κ ↦ ∑_j κ_j h_j` of a family of vectors, as an additive map. -/
def combHom : (Fin r → F2) →+ (ι → F2) where
  toFun κ := ∑ j, κ j • h j
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] in
theorem combHom_apply (κ : Fin r → F2) : combHom h κ = ∑ j, κ j • h j := rfl

variable {C : CSSCode ι}

omit [DecidableEq ι] in
theorem mem_C_X_iff (hC : C.C_X = LinearCode.ofGenerator (Matrix.of h)) (y : ι → F2) :
    y ∈ C.C_X ↔ ∃ κ : Fin r → F2, ∑ j, κ j • h j = y := by
  rw [hC, LinearCode.mem_ofGenerator]
  refine exists_congr fun κ => ?_
  have e : κ ᵥ* Matrix.of h = ∑ j, κ j • h j := by
    funext i
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  rw [e]

open Classical in
/-- **Every element of `C_X` is reached by the same number of combinations of the generators**:
`∑_κ F(∑_j κ_j h_j) = N ∑_{y ∈ C_X} F(y)`, with `N` the number of combinations equal to `0`. -/
theorem sum_comb_eq (hC : C.C_X = LinearCode.ofGenerator (Matrix.of h)) {M : Type*}
    [AddCommMonoid M] (F : (ι → F2) → M) :
    ∑ κ : Fin r → F2, F (∑ j, κ j • h j) =
      #{κ : Fin r → F2 | ∑ j, κ j • h j = 0} • ∑ y, if y ∈ C.C_X then F y else 0 := by
  have hf := Finset.sum_fiberwise' univ (fun κ : Fin r → F2 => ∑ j, κ j • h j) F
  rw [← hf, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_const]
  by_cases hy : y ∈ C.C_X
  · simp only [hy, ↓reduceIte]
    congr 1
    have h0 : (0 : ι → F2) ∈ Set.range (combHom h) := ⟨0, map_zero _⟩
    have hy' : y ∈ Set.range (combHom h) := (mem_C_X_iff h hC y).1 hy
    exact AddMonoidHom.card_fiber_eq_of_mem_range (combHom h) hy' h0
  · simp only [hy, ↓reduceIte, smul_zero]
    convert zero_smul ℕ (F y)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun κ _ hκ => hy ((mem_C_X_iff h hC y).2 ⟨κ, hκ⟩)

omit [DecidableEq ι] in
/-- `N · |C_X| = 2^r`. -/
theorem card_kernel_mul_card (hC : C.C_X = LinearCode.ofGenerator (Matrix.of h)) :
    #{κ : Fin r → F2 | ∑ j, κ j • h j = 0} * Nat.card C.C_X = 2 ^ r := by
  classical
  have e := sum_comb_eq h hC (M := ℕ) fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, smul_eq_mul, mul_one, Finset.sum_boole] at e
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa using e.symm

end Counting

/-! ### Measuring the checks on a basis state -/

/-- `Z(b)` is diagonal: `Z(b) |v⟩ = (-1)^{b·v} |v⟩`. -/
theorem toMatrix_ofZ_mulVec_basisVec (b v : ι → F2) :
    Pauli.toMatrix (Pauli.ofZ b) *ᵥ CSSCode.basisVec v = (-1 : ℂ) ^ (b ⬝ᵥ v).val • CSSCode.basisVec
        v := by
  rw [Pauli.toMatrix_ofZ_mulVec]
  funext y
  simp only [CSSCode.basisVec, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = v
  · subst hy; rfl
  · simp [hy]

variable {r : ℕ} (h : Fin r → ι → F2) {C : CSSCode ι}

/-- **Measuring generators of `C_X` on a basis state** (Horsman et al., arXiv:1111.4022, §4.2,
Fig. 7(c)). For the outcomes `h_j · f` of a `Z` error `f`, the measurement leaves
`|C_X|⁻¹ (-1)^{f·v} Z(f) |v + C_X⟩`. -/
theorem synProj_ofX_mulVec_basisVec (hC : C.C_X = LinearCode.ofGenerator (Matrix.of h))
    (f v : ι → F2) :
    AncillaMeas.synProj (fun j => Pauli.ofX (h j)) (fun j => h j ⬝ᵥ f) *ᵥ CSSCode.basisVec v =
      ((Nat.card C.C_X : ℂ)⁻¹ * (-1 : ℂ) ^ (f ⬝ᵥ v).val) •
        (Pauli.toMatrix (Pauli.ofZ f) *ᵥ C.cosetState v) := by
  classical
  have hN : (1 / 2 : ℂ) ^ r * (#{κ : Fin r → F2 | ∑ j, κ j • h j = 0} : ℂ) =
      (Nat.card C.C_X : ℂ)⁻¹ := by
    have hc := card_kernel_mul_card h hC
    have hpos : (Nat.card C.C_X : ℂ) ≠ 0 := CSSPrep.card_C_X_ne_zero C
    apply eq_inv_of_mul_eq_one_left
    rw [mul_assoc, ← Nat.cast_mul, hc, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  funext y
  rw [synProj_ofX_mulVec_apply]
  have hterm : ∀ κ : Fin r → F2, (-1 : ℂ) ^ (∑ j, κ j * (h j ⬝ᵥ f)).val *
      CSSCode.basisVec v (y + ∑ j, κ j • h j) =
      (fun g : ι → F2 => (-1 : ℂ) ^ (g ⬝ᵥ f).val * CSSCode.basisVec v (y + g))
        (∑ j, κ j • h j) := by
    intro κ
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [hterm]
  have hs := sum_comb_eq h hC (fun g : ι → F2 => (-1 : ℂ) ^ (g ⬝ᵥ f).val * CSSCode.basisVec v (y +
      g))
  rw [hs, nsmul_eq_mul, ← mul_assoc, hN]
  rw [Finset.sum_eq_single (y + v)]
  · have hyv : y + (y + v) = v := by
      rw [← add_assoc, F2.vec_add_self, zero_add]
    have hsub : y - v = y + v := by
      funext q
      simp [sub_eq_add_neg]
    simp only [CSSCode.basisVec, hyv, ↓reduceIte, mul_one, Pauli.toMatrix_ofZ_mulVec, Pi.smul_apply,
      smul_eq_mul, CSSCode.cosetState, hsub]
    by_cases hm : y + v ∈ C.C_X
    · simp only [hm, ↓reduceIte]
      rw [dotProduct_comm, dotProduct_add, F2.neg_one_pow_val_add]
      ring
    · simp only [hm, ↓reduceIte]
      ring
  · intro g _ hg
    have hne : y + g ≠ v := fun e => hg (by rw [← e, ← add_assoc, F2.vec_add_self,
      zero_add])
    simp [CSSCode.basisVec, hne]
  · simp

omit [DecidableEq ι] in
/-- An outcome that is not the syndrome of any `Z` error violates a relation `∑_j a_j h_j = 0`
of the generators with `a · s = 1`. -/
theorem exists_relation_of_not_syndrome (s : Fin r → F2)
    (hs : ∀ f : ι → F2, (fun j => h j ⬝ᵥ f) ≠ s) :
    ∃ a : Fin r → F2, ∑ j, a j • h j = 0 ∧ a ⬝ᵥ s = 1 := by
  have hns : s ∉ LinearCode.ofGenerator (Matrix.of h)ᵀ := by
    rw [LinearCode.mem_ofGenerator]
    rintro ⟨c, hc⟩
    refine hs c ?_
    rw [← hc, Matrix.vecMul_transpose]
    rfl
  rw [← LinearCode.dual_dual (LinearCode.ofGenerator _), LinearCode.dual_ofGenerator,
    LinearCode.mem_dual] at hns
  push Not at hns
  obtain ⟨a, ha, has⟩ := hns
  refine ⟨a, ?_, ?_⟩
  · rw [LinearCode.mem_ofCheck] at ha
    funext i
    have := congrFun ha i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using this
  · rcases F2.eq_zero_or_eq_one (a ⬝ᵥ s) with e | e
    · exact absurd e has
    · exact e

/-- **Outcomes that are not syndromes never occur**: if `s` is not the syndrome `(h_j · f)_j`
of any `Z` error `f`, the measurement of the generators `X(h_j)` with outcome `s` annihilates
every state. So the outcomes `h_j · f` of `synProj_ofX_mulVec_basisVec` are all the outcomes. -/
theorem synProj_ofX_mulVec_eq_zero (s : Fin r → F2) (hs : ∀ f : ι → F2, (fun j => h j ⬝ᵥ f) ≠ s)
    (ψ : (ι → F2) → ℂ) :
    AncillaMeas.synProj (fun j => Pauli.ofX (h j)) s *ᵥ ψ = 0 := by
  obtain ⟨a, ha, has⟩ := exists_relation_of_not_syndrome h s hs
  funext y
  rw [synProj_ofX_mulVec_apply, Pi.zero_apply]
  let F : (Fin r → F2) → ℂ := fun κ =>
    (-1 : ℂ) ^ (∑ j, κ j * s j).val * ψ (y + ∑ j, κ j • h j)
  have hS : ∑ κ, F κ = -∑ κ, F κ := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight a) F]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have h1 : ∑ j, (Equiv.addRight a κ) j * s j = ∑ j, κ j * s j + 1 := by
      rw [← has]
      simp [add_mul, Finset.sum_add_distrib, dotProduct]
    have h2 : ∑ j, (Equiv.addRight a κ) j • h j = ∑ j, κ j • h j := by
      simp [add_smul, Finset.sum_add_distrib, ha]
    simp only [F]
    rw [h1, h2, F2.neg_one_pow_val_add]
    simp [show (1 : F2).val = 1 from rfl]
  have hS0 : ∑ κ, F κ = 0 := by linear_combination hS / 2
  simp only [F] at hS0
  rw [hS0, mul_zero]

/-! ### The injection -/

variable (hC : C.C_X = LinearCode.ofGenerator (Matrix.of h)) {r' : ℕ} (hz : Fin r' → ι → F2)
  (hZ : ∀ k, hz k ∈ C.C_Z) (x zl : ι → F2) (hx : x ∈ C.C_Z.dual) (hzl : zl ∈ C.C_X.dual)
  (hdot : x ⬝ᵥ zl = 1)

include hZ hx in
/-- The fanout output `α|0⟩ + β|x⟩` passes the `Z` checks with outcome `0` and no other. -/
theorem synProj_ofZ_mulVec_fanout (sZ : Fin r' → F2) (α β : ℂ) :
    AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) sZ *ᵥ
        (α • CSSCode.basisVec 0 + β • CSSCode.basisVec x) =
      if sZ = 0 then α • CSSCode.basisVec 0 + β • CSSCode.basisVec x else 0 := by
  have hmem : ∀ v, (∀ k, hz k ⬝ᵥ v = 0) →
      CSSCode.basisVec v ∈ Pauli.syndromeSpace (fun k => Pauli.ofZ (hz k)) 0 := by
    intro v hv k
    rw [toMatrix_ofZ_mulVec_basisVec, hv k, Pi.zero_apply]
  have h0 := hmem 0 fun k => dotProduct_zero _
  have hx' := hmem x fun k => LinearCode.mem_dual.1 hx _ (hZ k)
  have hsum : α • CSSCode.basisVec 0 + β • CSSCode.basisVec x ∈
      Pauli.syndromeSpace (fun k => Pauli.ofZ (hz k)) 0 :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ hx')
  exact AncillaMeas.synProj_mulVec_of_mem_syndromeSpace hsum sZ

include hC hZ hx in
/-- **State injection into a CSS patch** (Horsman et al., arXiv:1111.4022, §4.2, Fig. 7(a)–(c),
lines 262–286 of `Planar.tex`: "This surface is then stabilized, to give a … logical qubit in
the logical state `α|0⟩_L + β|1⟩_L`"). Prepare `α|0⟩ + β|1⟩` on a qubit `q` of the support of the
logical `X̄ = X(x)` and `|0⟩` on every other qubit, apply the fanout from `q`, and measure the
`Z` checks `Z(hz_k)` (outcome `s_Z`) and the generators `X(h_j)` of the `X` stabilizers (outcome
`h_j · f`, the syndrome of the `Z` error `f`). The result is `0` unless `s_Z = 0`, and then it is
`|C_X|^{-1/2} Z(f) (α|0̄⟩ + (-1)^{f·x} β|1̄⟩)` in the logical block with `X̄ = X(x)`,
`Z̄ = Z(zl)`. -/
theorem inject {q : ι} (hq : x q = 1) (α β : ℂ) (f : ι → F2) (sZ : Fin r' → F2) :
    AncillaMeas.synProj (fun j => Pauli.ofX (h j)) (fun j => h j ⬝ᵥ f) *ᵥ
        (AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) sZ *ᵥ
          (fanout q x *ᵥ (α • CSSCode.basisVec 0 + β • CSSCode.basisVec (Pi.single q 1)))) =
      if sZ = 0 then
        ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ • (Pauli.toMatrix (Pauli.ofZ f) *ᵥ
          (α • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 0 +
            ((-1 : ℂ) ^ (f ⬝ᵥ x).val * β) • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 1))
      else 0 := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, fanout_mulVec_basisVec_zero,
    fanout_mulVec_basisVec_single hq, synProj_ofZ_mulVec_fanout hz hZ x hx]
  split_ifs with hs
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      synProj_ofX_mulVec_basisVec h hC, synProj_ofX_mulVec_basisVec h hC,
      LogicalBlock.ofCSS_ket_one, LogicalBlock.ket_zero]
    change _ = _ • (Pauli.toMatrix (Pauli.ofZ f) *ᵥ (α • (((Real.sqrt (Nat.card C.C_X) : ℝ) :
      ℂ)⁻¹ • C.cosetState 0) + _))
    have hsq : (Nat.card C.C_X : ℂ)⁻¹ = ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_natCast]
    rw [hsq, dotProduct_zero, dotProduct_comm]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> (try simp only [show (0 : F2).val = 0 from rfl, pow_zero]) <;> ring
  · rw [Matrix.mulVec_zero]

include hC hZ hx hzl hdot in
/-- **State injection with its Pauli frame** (Horsman et al., arXiv:1111.4022, §4.2,
Fig. 7(c)). For every outcome `h_j · f` of the `X` checks and the outcome `0` of the `Z` checks,
there is a `Z` error `f'` with the same `X` syndrome, chosen by the outcome, such that the
injected patch is `|C_X|^{-1/2} Z(f') (α|0̄⟩ + β|1̄⟩)`: the logical state `α|0̄⟩ + β|1̄⟩` up to the
Pauli frame `Z(f')`. -/
theorem inject_frame {q : ι} (hq : x q = 1) (α β : ℂ) (f : ι → F2) :
    ∃ f' : ι → F2, (∀ j, h j ⬝ᵥ f' = h j ⬝ᵥ f) ∧
      AncillaMeas.synProj (fun j => Pauli.ofX (h j)) (fun j => h j ⬝ᵥ f) *ᵥ
          (AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) 0 *ᵥ
            (fanout q x *ᵥ (α • CSSCode.basisVec 0 + β • CSSCode.basisVec (Pi.single q 1)))) =
        ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ • (Pauli.toMatrix (Pauli.ofZ f') *ᵥ
          (α • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 0 +
            β • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 1)) := by
  have hzh : ∀ j, h j ⬝ᵥ zl = 0 := fun j => LinearCode.mem_dual.1 hzl _
    (hC ▸ LinearCode.row_mem_ofGenerator (Matrix.of h) j)
  let f' : ι → F2 := if f ⬝ᵥ x = 0 then f else f + zl
  have hsyn : ∀ j, h j ⬝ᵥ f' = h j ⬝ᵥ f := by
    intro j
    simp only [f']
    split_ifs
    · rfl
    · rw [dotProduct_add, hzh, add_zero]
  have hfx : f' ⬝ᵥ x = 0 := by
    simp only [f']
    split_ifs with hf
    · exact hf
    · rw [add_dotProduct, dotProduct_comm zl, hdot]
      rcases F2.eq_zero_or_eq_one (f ⬝ᵥ x) with e | e
      · exact absurd e hf
      · rw [e]; rfl
  refine ⟨f', hsyn, ?_⟩
  have e : (fun j => h j ⬝ᵥ f) = fun j => h j ⬝ᵥ f' := funext fun j => (hsyn j).symm
  rw [e, inject h hC hz hZ x zl hx hzl hdot hq α β f' 0, hfx]
  simp [show (0 : F2).val = 0 from rfl]

/-! ### The planar code -/

section Surface

variable (m : ℕ)

/-- The `X` checks (vertex operators) of `surfaceCode m`, indexed by `Fin`. -/
noncomputable def surfaceXChecks : Fin (Fintype.card (Fin m × Fin (m + 1))) → SurfaceQubit m → F2 :=
  fun j => hgpHX (openRepCheck m) (openRepCheck m) ((Fintype.equivFin _).symm j)

/-- The `Z` checks (face operators) of `surfaceCode m`, indexed by `Fin`. -/
noncomputable def surfaceZChecks : Fin (Fintype.card (Fin (m + 1) × Fin m)) → SurfaceQubit m → F2 :=
  fun k => hgpHZ (openRepCheck m) (openRepCheck m) ((Fintype.equivFin _).symm k)

theorem surface_C_X_eq :
    (surfaceCode m).C_X = LinearCode.ofGenerator (Matrix.of (surfaceXChecks m)) := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.ofGenerator,
    LinearCode.ofGenerator]
  congr 1
  exact ((Fintype.equivFin _).symm.surjective.range_comp _).symm

theorem surfaceZChecks_mem (k : Fin (Fintype.card (Fin (m + 1) × Fin m))) :
    surfaceZChecks m k ∈ (surfaceCode m).C_Z := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z]
  exact LinearCode.row_mem_ofGenerator _ _

/-- The planar patch with logical `X̄` along row `r₀` and logical `Z̄` along the right column. -/
noncomputable def rowBlock (r₀ : Fin (m + 1)) : LogicalBlock (SurfaceQubit m) :=
  LogicalBlock.ofCSS (surfaceCode m) (Rect.xRow m m r₀) (surfaceZLogRight m) (xRow_logical m r₀).1
    (surfaceZLogRight_mem_dual_C_X m) (xRow_dotProduct_surfaceZLogRight m r₀)

/-- For the top row, `rowBlock` is `surfaceLogicalBlock`. -/
theorem rowBlock_zero : rowBlock m 0 = surfaceLogicalBlock m := rfl

/-- **State injection into a planar patch of distance `m + 1`** (Horsman et al.,
arXiv:1111.4022, §4.2, Fig. 7(a)–(c); the source's case is distance 3, `m = 2`). The qubit
`(r₀, c₀)` carries `α|0⟩ + β|1⟩` and every other data qubit `|0⟩`; controlled-NOT gates copy it
onto the rest of row `r₀`; the face checks are measured with outcome `s_Z` and the vertex checks
with the outcome of a `Z` error `f`. The result is `0` unless `s_Z = 0`, and then
`|C_X|^{-1/2} Z(f) (α|0̄⟩ + (-1)^{f·x̄} β|1̄⟩)`. -/
theorem surfaceInject (r₀ c₀ : Fin (m + 1)) (α β : ℂ) (f : SurfaceQubit m → F2)
    (sZ : Fin (Fintype.card (Fin (m + 1) × Fin m)) → F2) :
    AncillaMeas.synProj (fun j => Pauli.ofX (surfaceXChecks m j))
        (fun j => surfaceXChecks m j ⬝ᵥ f) *ᵥ
        (AncillaMeas.synProj (fun k => Pauli.ofZ (surfaceZChecks m k)) sZ *ᵥ
          (fanout (Sum.inl (r₀, c₀)) (Rect.xRow m m r₀) *ᵥ
            (α • CSSCode.basisVec 0 + β • CSSCode.basisVec (Pi.single (Sum.inl (r₀, c₀)) 1)))) =
      if sZ = 0 then
        ((Real.sqrt (Nat.card (surfaceCode m).C_X) : ℝ) : ℂ)⁻¹ •
          (Pauli.toMatrix (Pauli.ofZ f) *ᵥ (α • (rowBlock m r₀).ket 0 +
            ((-1 : ℂ) ^ (f ⬝ᵥ Rect.xRow m m r₀).val * β) • (rowBlock m r₀).ket 1))
      else 0 :=
  inject (surfaceXChecks m) (surface_C_X_eq m) (surfaceZChecks m) (surfaceZChecks_mem m) _ _ _
    _ _ (by simp [Rect.xRow]) α β f sZ

/-- **State injection into a planar patch, with its frame** (Horsman et al., arXiv:1111.4022,
§4.2, Fig. 7(c)): for every outcome of the vertex checks, with the face checks at `0`, there is
a `Z` frame `Z(f')` with the same vertex syndrome such that the patch is
`|C_X|^{-1/2} Z(f') (α|0̄⟩ + β|1̄⟩)`. -/
theorem surfaceInject_frame (r₀ c₀ : Fin (m + 1)) (α β : ℂ) (f : SurfaceQubit m → F2) :
    ∃ f' : SurfaceQubit m → F2, (∀ j, surfaceXChecks m j ⬝ᵥ f' = surfaceXChecks m j ⬝ᵥ f) ∧
      AncillaMeas.synProj (fun j => Pauli.ofX (surfaceXChecks m j))
          (fun j => surfaceXChecks m j ⬝ᵥ f) *ᵥ
          (AncillaMeas.synProj (fun k => Pauli.ofZ (surfaceZChecks m k)) 0 *ᵥ
            (fanout (Sum.inl (r₀, c₀)) (Rect.xRow m m r₀) *ᵥ
              (α • CSSCode.basisVec 0 + β • CSSCode.basisVec (Pi.single (Sum.inl (r₀, c₀)) 1)))) =
        ((Real.sqrt (Nat.card (surfaceCode m).C_X) : ℝ) : ℂ)⁻¹ •
          (Pauli.toMatrix (Pauli.ofZ f') *ᵥ
            (α • (rowBlock m r₀).ket 0 + β • (rowBlock m r₀).ket 1)) :=
  inject_frame (surfaceXChecks m) (surface_C_X_eq m) (surfaceZChecks m) (surfaceZChecks_mem m)
    _ _ _ _ _ (by simp [Rect.xRow]) α β f

end Surface

end PlanarInjection
