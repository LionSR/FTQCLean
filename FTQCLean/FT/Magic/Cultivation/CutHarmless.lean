/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.Pattern
import FTQCLean.FT.Magic.Cultivation.CutFault
import FTQCLean.FT.Magic.Cultivation.NNCheck

/-!
# Part of the check of `M` alone is harmless

A fault on the cat state of the check of `M = ∏_q U_q X_q U_q†` that flips a set of cat qubits
before the coupling leaves the factors `U_q X_q U_q†` on the data qubits `q` of a set `P`, and none
on the others (`VerifiedCat.Check.tree_cut_state`, `VerifiedCat.comb_cut`). Whatever `P` is, such an
error alone does not spoil the magic state: the projection onto the code of `E_P ψ`,
`E_P = ∏_{q ∈ P} U_q X_q U_q†`, is a multiple of `ψ` (`VerifiedCat.cut_harmless`).

The reason is that `E_P` commutes with `M` (they are products of the same commuting factors), that
`M` is hermitian and preserves the code, and that the `+1` eigenvectors of `M` in the code form the
line of `ψ` (`VerifiedCat.exists_magic`). The general statement is
`VerifiedCat.proj_comm_line`: an operator that commutes with such an `M` maps the line of `ψ` into
itself after the projection onto the code.

Consequences for the checks of `M` by a cat grown along a tree: an attack made of growth faults and
masked parities alone, however cheap (the comb cut with `R + 1` faults, or the rectangles of a cat
on a grid with `O(R √d)` faults), passes the ideal decoder. A harmful attack must combine it with
errors that do not commute with `M`. What is not proved: a bound on the number of faults of such
combinations; the charges of `VerifiedCat.rounds_reach_few` do not see that the cut errors commute
with `M`.

## Main statements

* `VerifiedCat.proj_comm_line`.
* `VerifiedCat.cut_harmless`.
* `VerifiedCat.tree_cut_harmless`: in the circuit model, every run of a check of `M` grown along a
  tree with one cut and the masks of the parities that cross it (`VerifiedCat.Check.tree_cut_state`)
  leaves, for every outcome, a state whose projection onto the code, with the bridges in `|0⟩`, is a
  multiple of `ψ`.
* `VerifiedCat.cut_data_harmless`: a cut `P` with any operators on a set `W` of data qubits before
  and after the coupling is harmless if `|W ∪ P| < d` or `|W ∪ Pᶜ| < d`.
-/

open Matrix
open scoped ComplexOrder

namespace VerifiedCat

variable {β : Type} [Fintype β] [DecidableEq β]

/-- **An operator that commutes with a hermitian involution `M` preserving `V`, whose `+1`
eigenvectors in `V` are the multiples of `ψ`, keeps `ψ` on its line after the projection onto
`V`.** For every `φ ∈ V`, `⟨φ, E ψ⟩ = y ⟨φ, ψ⟩` with `y` independent of `φ`. -/
theorem proj_comm_line {V : Submodule ℂ (β → ℂ)} {M E : Matrix β β ℂ} (hMh : Mᴴ = M)
    (hM2 : M * M = 1) (hMV : ∀ v ∈ V, M *ᵥ v ∈ V)
    {ψ : β → ℂ} (hψM : M *ᵥ ψ = ψ) (hline : ∀ v ∈ V, M *ᵥ v = v → ∃ z : ℂ, v = z • ψ)
    (hEM : E * M = M * E) :
    ∃ y : ℂ, ∀ φ ∈ V, star φ ⬝ᵥ (E *ᵥ ψ) = y * (star φ ⬝ᵥ ψ) := by
  -- the component of `φ` in the `-1` eigenspace is orthogonal to the `+1` eigenvectors
  have hfix : E *ᵥ ψ = M *ᵥ (E *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec, ← hEM, ← Matrix.mulVec_mulVec, hψM]
  have hminus : ∀ φ : β → ℂ, ∀ w : β → ℂ, M *ᵥ w = w →
      star (φ - M *ᵥ φ) ⬝ᵥ w = 0 := by
    intro φ w hw
    have h1 : star (M *ᵥ φ) ⬝ᵥ w = star φ ⬝ᵥ w := by
      rw [Matrix.star_mulVec, hMh, ← Matrix.dotProduct_mulVec, hw]
    rw [star_sub, sub_dotProduct, h1, sub_self]
  -- the component in the `+1` eigenspace is a multiple of `ψ`
  have hplus : ∀ φ ∈ V, ∃ z : ℂ, φ + M *ᵥ φ = z • ψ := by
    intro φ hφ
    refine hline _ (V.add_mem hφ (hMV φ hφ)) ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hM2, Matrix.one_mulVec, add_comm]
  have hsplit : ∀ φ w : β → ℂ, (2 : ℂ) * (star φ ⬝ᵥ w) =
      star (φ + M *ᵥ φ) ⬝ᵥ w + star (φ - M *ᵥ φ) ⬝ᵥ w := by
    intro φ w
    rw [star_add, star_sub, add_dotProduct, sub_dotProduct]
    ring
  by_cases h0 : star ψ ⬝ᵥ ψ = 0
  · have hψ0 : ψ = 0 := by
      rw [dotProduct_star_self_eq_zero] at h0
      exact h0
    exact ⟨0, fun φ _ => by simp [hψ0]⟩
  refine ⟨(star ψ ⬝ᵥ (E *ᵥ ψ)) / (star ψ ⬝ᵥ ψ), fun φ hφ => ?_⟩
  obtain ⟨z, hz⟩ := hplus φ hφ
  have e1 := hsplit φ (E *ᵥ ψ)
  have e2 := hsplit φ ψ
  rw [hz, hminus φ _ hfix.symm, add_zero, star_smul, smul_dotProduct] at e1
  rw [hz, hminus φ _ hψM, add_zero, star_smul, smul_dotProduct] at e2
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have e1' : star φ ⬝ᵥ (E *ᵥ ψ) = star z * (star ψ ⬝ᵥ (E *ᵥ ψ)) / 2 := by
    rw [eq_div_iff h2, mul_comm, e1, smul_eq_mul]
  have e2' : star φ ⬝ᵥ ψ = star z * (star ψ ⬝ᵥ ψ) / 2 := by
    rw [eq_div_iff h2, mul_comm, e2, smul_eq_mul]
  rw [e1', e2']
  field_simp

section Cut

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
/-- `U X U†` is hermitian. -/
theorem patFactor_conjTranspose (D : Finset κ) (q : κ) : (patFactor D q)ᴴ = patFactor D q := by
  rw [patFactor, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_conjTranspose,
    xpow_conjTranspose, Matrix.mul_assoc]

/-- The check `M` is hermitian. -/
theorem patM_conjTranspose (D : Finset κ) : (patM D)ᴴ = patM D := by
  rw [patM, piKron_conjTranspose]
  simp only [patFactor_conjTranspose]

/-- The factors of `M` on a set `P` commute with `M`. -/
theorem prodOn_patFactor_comm (D P : Finset κ) :
    prodOn P (patFactor D) * patM D = patM D * prodOn P (patFactor D) := by
  rw [prodOn, patM, piKron_mul, piKron_mul]
  congr 1
  funext q
  split_ifs <;> simp

variable {Φ : Type} [Fintype Φ] {H : Matrix Φ κ F2} (h : H * Hᵀ = 0)

/-- **Part of the check of `M` alone is harmless.** Let `D` be a pattern of `T` and `T†` on a
self-dual CSS code with one logical qubit and an odd number of qubits. Its magic state `ψ`
(`VerifiedCat.exists_magic`) satisfies: for every set `P` of data qubits, the projection onto the
code of `E_P ψ`, `E_P = ∏_{q ∈ P} U_q X_q U_q†`, is a multiple of `ψ`. No assumption on `P`: this
covers every error left by flips of the cat state of a check of `M` before its coupling. -/
theorem cut_harmless {D : Finset κ} (hD : IsPattern H D) (hodd : Odd (Fintype.card κ))
    (hk : (CSSCode.ofCheck H H h).toStabCode.numLogical = 1) :
    ∃ ψ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace, ψ ≠ 0 ∧ patM D *ᵥ ψ = ψ ∧
      ∀ P : Finset κ, ∃ y : ℂ, ∀ φ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace,
        star φ ⬝ᵥ (prodOn P (patFactor D) *ᵥ ψ) = y * (star φ ⬝ᵥ ψ) := by
  obtain ⟨ψ, hψ, h0, hψM, hline⟩ := exists_magic h hD hodd hk
  exact ⟨ψ, hψ, h0, hψM, fun P => proj_comm_line (patM_conjTranspose D) (patM_mul_self D)
    (fun _ hv => patM_mem h hD hv) hψM hline (prodOn_patFactor_comm D P)⟩

end Cut

section Tree

variable {κ B E : Type} [Fintype κ] [DecidableEq κ] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] {Φ : Type} [Fintype Φ] {H : Matrix Φ κ F2} (h : H * Hᵀ = 0)

/-- On the data next to the bridges in `|0⟩`, the factors `U X^{c q} U†` on a set of data qubits
are the factors `U X U†` on those with `c q = 1`. -/
theorem prodOn_mulVec_ext_cut (D : Finset κ) (supp : Finset (κ ⊕ B))
    (hsupp : ∀ b, Sum.inr b ∉ supp) (c : κ ⊕ B → F2) (v : (κ → F2) → ℂ) :
    prodOn supp (fun q => Sum.elim (patGate D) (fun _ => 1) q * xpow (c q) *
        (Sum.elim (patGate D) (fun _ => 1) q)ᴴ) *ᵥ ext (κ := B) v =
      ext (prodOn (Finset.univ.filter fun q => Sum.inl q ∈ supp ∧ c (Sum.inl q) = 1)
        (patFactor D) *ᵥ v) := by
  rw [prodOn, piKron_mulVec_ext _ (fun b => by simp [hsupp b])]
  congr 1
  congr 1
  rw [prodOn]
  congr 1
  funext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl]
  by_cases hq : Sum.inl q ∈ supp
  · rcases F2.eq_zero_or_eq_one (c (Sum.inl q)) with h0 | h1
    · simp [hq, h0, xpow_zero, patGate_unitary]
    · simp [hq, h1, patFactor]
  · simp [hq]

/-- On the data next to the bridges in `|0⟩`, the inner product is that of the data. -/
theorem star_ext_dotProduct (φ w : (κ → F2) → ℂ) :
    star (ext (κ := B) φ) ⬝ᵥ ext w = star φ ⬝ᵥ w := by
  have h1 : star (ext (κ := B) φ) = ext (star φ) := by
    funext σ
    simp only [ext, Pi.star_apply]
    split_ifs <;> simp
  rw [h1, dotProduct_comm, dotProduct, sum_ext, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h0 : (fun b => (Sum.elim x 0 : κ ⊕ B → F2) (Sum.inr b)) = 0 := rfl
  simp only [ext, h0, ↓reduceIte]
  exact mul_comm _ _

omit [Fintype E] [DecidableEq E] in
/-- Two states whose projections are multiples of `ψ` give a sum with the same property. -/
theorem proj_smul_ext_add {V : Submodule ℂ ((κ → F2) → ℂ)} {ψ u₀ u₁ : (κ → F2) → ℂ}
    {y₀ y₁ : ℂ} (h₀ : ∀ φ ∈ V, star φ ⬝ᵥ u₀ = y₀ * (star φ ⬝ᵥ ψ))
    (h₁ : ∀ φ ∈ V, star φ ⬝ᵥ u₁ = y₁ * (star φ ⬝ᵥ ψ)) (a : ℂ) :
    ∃ y : ℂ, ∀ φ ∈ V, star (ext (κ := B) φ) ⬝ᵥ (a • (ext u₀ + ext u₁)) = y * (star φ ⬝ᵥ ψ) := by
  refine ⟨a * (y₀ + y₁), fun φ hφ => ?_⟩
  rw [dotProduct_smul, dotProduct_add, star_ext_dotProduct, star_ext_dotProduct, h₀ φ hφ,
    h₁ φ hφ, smul_eq_mul]
  ring

/-- **A cut of a check of `M` grown along a tree is harmless.** Let `ψ` be the magic state of a
pattern `D` (`VerifiedCat.exists_magic`). Take any check of `M` whose cat grows along a tree from
`r`, with gates `T` or `T†` on the data and none on the bridges, coupled to data qubits only, and
the run of `VerifiedCat.Check.tree_cut_state`: a fault that flips the subtree `S` at the growth gate
`pq₀`, and faults that hide the parities `X` that cross the cut. For every outcome the state left,
on `ψ` next to the bridges in `|0⟩`, has a projection onto the code, with the bridges in `|0⟩`, that
is a multiple of `ψ`. This holds for every tree, every cut and every number of rounds. -/
theorem tree_cut_harmless {D : Finset κ} (hD : IsPattern H D) {ψ : (κ → F2) → ℂ}
    (hψM : patM D *ᵥ ψ = ψ)
    (hline : ∀ v ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace, patM D *ᵥ v = v →
      ∃ z : ℂ, v = z • ψ)
    (hU : ∀ q, Sum.elim (patGate D) (fun _ : B => 1) q *
      (Sum.elim (patGate D) (fun _ : B => 1) q)ᴴ = 1)
    (ends : E → (κ ⊕ B) × (κ ⊕ B)) (r : κ ⊕ B) (gs : List ((κ ⊕ B) × (κ ⊕ B)))
    (hl : (r :: gs.map Prod.snd).Nodup)
    (supp : Finset (κ ⊕ B)) (hsupp : ∀ q ∈ supp, q ∈ r :: gs.map Prod.snd)
    (hdata : ∀ b, Sum.inr b ∉ supp) (es : List E)
    (hes : es.Nodup) (hall : ∀ e, e ∈ es)
    (hends : ∀ e, (ends e).1 ∈ r :: gs.map Prod.snd ∧ (ends e).2 ∈ r :: gs.map Prod.snd)
    (htree : IsTreeFrom {r} gs) (S : Finset (κ ⊕ B)) (pq₀ : (κ ⊕ B) × (κ ⊕ B))
    (hS : ∀ pq ∈ gs, F2.indicator S pq.2 = F2.indicator S pq.1 + if pq = pq₀ then 1 else 0) (hr
        : r ∉ S)
    (X : Finset E)
    (hX : ∀ e, (if e ∈ X then (1 : F2) else 0) = F2.indicator S (ends e).1 + F2.indicator S
        (ends e).2)
    (m : (κ ⊕ B) ⊕ E → F2) :
    ∃ y : ℂ, ∀ φ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace,
      star (ext (κ := B) φ) ⬝ᵥ slice ((Check.tree _ hU ends 0 r gs hl supp hsupp es hes hall).faulty
        (cutFaults pq₀ X) (Check.tree _ hU ends 0 r gs hl supp hsupp es hes hall).circuit *ᵥ
          input (ext ψ)) m = y * (star φ ⬝ᵥ ψ) := by
  have hcut := fun P => proj_comm_line (patM_conjTranspose D) (patM_mul_self D)
    (fun _ hv => patM_mem h hD hv) hψM hline (prodOn_patFactor_comm D P)
  obtain ⟨y₀, h₀⟩ := hcut (Finset.univ.filter fun q => Sum.inl q ∈ supp ∧
    F2.indicator S (Sum.inl q : κ ⊕ B) = 1)
  obtain ⟨y₁, h₁⟩ := hcut (Finset.univ.filter fun q => Sum.inl q ∈ supp ∧
    1 + F2.indicator S (Sum.inl q : κ ⊕ B) = 1)
  rw [Check.tree_cut_state _ hU ends r gs hl supp hsupp es hes hall hends htree S pq₀ hS hr X hX,
    prodOn_mulVec_ext_cut D supp hdata (fun q => F2.indicator S q),
    prodOn_mulVec_ext_cut D supp hdata (fun q => 1 + F2.indicator S q)]
  exact proj_smul_ext_add h₀ h₁ _

end Tree

section Data

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Products over disjoint sets multiply to the product over the union. -/
theorem prodOn_union {A B : Finset κ} (hAB : Disjoint A B) (g : κ → Matrix F2 F2 ℂ) :
    prodOn A g * prodOn B g = prodOn (A ∪ B) g := by
  rw [prodOn, prodOn, prodOn, piKron_mul]
  congr 1
  funext q
  by_cases hA : q ∈ A
  · have hB : q ∉ B := Finset.disjoint_left.1 hAB hA
    simp [hA, hB]
  · by_cases hB : q ∈ B <;> simp [hA, hB]

/-- A product of involutions squares to `1`. -/
theorem prodOn_mul_self_of {g : κ → Matrix F2 F2 ℂ} (hg : ∀ q, g q * g q = 1) (A : Finset κ) :
    prodOn A g * prodOn A g = 1 := by
  rw [prodOn, piKron_mul, ← piKron_one]
  congr 1
  funext q
  by_cases hA : q ∈ A <;> simp [hA, hg q]

/-- An operator on `W` conjugated by the factors of `M` on any set stays on `W`. -/
theorem prodOn_conj_supported (D P : Finset κ) {W : Finset κ} {O : Matrix (κ → F2) (κ → F2) ℂ}
    (hO : O.IsSupportedOn (X := fun _ : κ => F2) W) :
    (prodOn P (patFactor D) * O * prodOn P (patFactor D)).IsSupportedOn
      (X := fun _ : κ => F2) W := by
  have hsplit : prodOn P (patFactor D) =
      prodOn (P ∩ W) (patFactor D) * prodOn (P \ W) (patFactor D) := by
    rw [prodOn_union (Finset.disjoint_sdiff_inter P W).symm, Finset.union_comm,
      Finset.sdiff_union_inter]
  have hcomm : prodOn (P ∩ W) (patFactor D) * prodOn (P \ W) (patFactor D) =
      prodOn (P \ W) (patFactor D) * prodOn (P ∩ W) (patFactor D) := by
    rw [prodOn_union (Finset.disjoint_sdiff_inter P W).symm,
      prodOn_union (Finset.disjoint_sdiff_inter P W), Finset.union_comm]
  have hO' : O * prodOn (P \ W) (patFactor D) = prodOn (P \ W) (patFactor D) * O :=
    mul_piKron_comm hO fun q hq => by simp [hq]
  have hsq := prodOn_mul_self_of (patFactor_mul_self D) (P \ W)
  have e : prodOn P (patFactor D) * O * prodOn P (patFactor D) =
      prodOn (P ∩ W) (patFactor D) * O * prodOn (P ∩ W) (patFactor D) := by
    rw [hsplit, hcomm]
    calc prodOn (P \ W) (patFactor D) * prodOn (P ∩ W) (patFactor D) * O *
          (prodOn (P \ W) (patFactor D) * prodOn (P ∩ W) (patFactor D))
        = prodOn (P \ W) (patFactor D) * prodOn (P ∩ W) (patFactor D) *
          (O * prodOn (P \ W) (patFactor D)) * prodOn (P ∩ W) (patFactor D) := by
          simp only [Matrix.mul_assoc]
      _ = prodOn (P \ W) (patFactor D) * prodOn (P ∩ W) (patFactor D) *
          (prodOn (P \ W) (patFactor D) * O) * prodOn (P ∩ W) (patFactor D) := by rw [hO']
      _ = prodOn (P \ W) (patFactor D) * (prodOn (P ∩ W) (patFactor D) *
          prodOn (P \ W) (patFactor D)) * O * prodOn (P ∩ W) (patFactor D) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hcomm, ← Matrix.mul_assoc, hsq, Matrix.one_mul]
  rw [e]
  have hA : (prodOn (P ∩ W) (patFactor D)).IsSupportedOn (X := fun _ : κ => F2) W :=
    (isSupportedOn_piKron_ite _ _).mono Finset.inter_subset_right
  exact (hA.mul hO).mul hA

variable {Φ : Type} [Fintype Φ] {H : Matrix Φ κ F2} (h : H * Hᵀ = 0)

/-- An operator on fewer than `d` qubits acts on the code as a multiple of the identity. -/
theorem harmless_of_card_lt {d : ℕ} (hd : (CSSCode.ofCheck H H h).toStabCode.DistGE d)
    {ψ : (κ → F2) → ℂ} (hψ : ψ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace) {T : Finset κ}
    (hT : T.card < d) {O : Matrix (κ → F2) (κ → F2) ℂ}
    (hO : O.IsSupportedOn (X := fun _ : κ => F2) T) :
    ∃ y : ℂ, ∀ φ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace,
      star φ ⬝ᵥ (O *ᵥ ψ) = y * (star φ ⬝ᵥ ψ) := by
  have hCe := StabCode.correctsErasure_of_card_lt hd hT
  have hdet : QCode.Detects (CSSCode.ofCheck H H h).toStabCode.codeSpace
      (supportedOperators (fun _ : κ => F2) T) :=
    StabCode.detects_supportedOperators_codeSpace fun v hv hvD =>
      StabCode.correctsErasure_iff_symp.1 hCe
        ⟨hvD, Symp.mem_supported_iff.2 (Finset.coe_subset.2 hv)⟩
  obtain ⟨y, hy⟩ := hdet hO
  exact ⟨y, fun φ hφ => hy φ hφ ψ hψ⟩

/-- **A cut with errors on few data qubits.** Let `ψ` be a magic state of a code of distance at
least `d`, `E_P = ∏_{q ∈ P} U X U†` the error of a cut, and `O_a`, `O_b` any operators on a set `W`
of data qubits (after and before the coupling). If `|W ∪ P| < d` or `|W ∪ Pᶜ| < d`, the projection
onto the code of `O_a E_P O_b ψ` is a multiple of `ψ`. The second case uses `E_P ψ = E_{Pᶜ} ψ`: a
cut is worth only the smaller of its two sides. -/
theorem cut_data_harmless {D : Finset κ} {d : ℕ}
    (hd : (CSSCode.ofCheck H H h).toStabCode.DistGE d) {ψ : (κ → F2) → ℂ}
    (hψ : ψ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace) (hψM : patM D *ᵥ ψ = ψ)
    {W P : Finset κ} {Oa Ob : Matrix (κ → F2) (κ → F2) ℂ}
    (ha : Oa.IsSupportedOn (X := fun _ : κ => F2) W)
    (hb : Ob.IsSupportedOn (X := fun _ : κ => F2) W)
    (hc : (W ∪ P).card < d ∨ (W ∪ Pᶜ).card < d) :
    ∃ y : ℂ, ∀ φ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace,
      star φ ⬝ᵥ ((Oa * prodOn P (patFactor D) * Ob) *ᵥ ψ) = y * (star φ ⬝ᵥ ψ) := by
  have hE : (prodOn P (patFactor D)).IsSupportedOn (X := fun _ : κ => F2) P :=
    isSupportedOn_piKron_ite _ _
  rcases hc with hc | hc
  · refine harmless_of_card_lt h hd hψ hc ?_
    exact ((ha.mono Finset.subset_union_left).mul (hE.mono Finset.subset_union_right)).mul
      (hb.mono Finset.subset_union_left)
  · -- `E_P ψ = E_{Pᶜ} ψ` and `E_P O_b = (E_P O_b E_P) E_P`
    have hM : prodOn P (patFactor D) * prodOn Pᶜ (patFactor D) = patM D := by
      rw [prodOn_union disjoint_compl_right, Finset.union_compl, patM, prodOn]
      simp
    have hsq := prodOn_mul_self_of (patFactor_mul_self D) P
    have e : (Oa * prodOn P (patFactor D) * Ob) *ᵥ ψ =
        (Oa * (prodOn P (patFactor D) * Ob * prodOn P (patFactor D)) *
          prodOn Pᶜ (patFactor D)) *ᵥ ψ := by
      calc (Oa * prodOn P (patFactor D) * Ob) *ᵥ ψ =
            (Oa * prodOn P (patFactor D) * Ob) *ᵥ (patM D *ᵥ ψ) := by rw [hψM]
        _ = (Oa * prodOn P (patFactor D) * Ob *
            (prodOn P (patFactor D) * prodOn Pᶜ (patFactor D))) *ᵥ ψ := by
          rw [hM, Matrix.mulVec_mulVec]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e]
    refine harmless_of_card_lt h hd hψ hc ?_
    have hE' : (prodOn Pᶜ (patFactor D)).IsSupportedOn (X := fun _ : κ => F2) Pᶜ :=
      isSupportedOn_piKron_ite _ _
    exact ((ha.mono Finset.subset_union_left).mul
      ((prodOn_conj_supported D P hb).mono Finset.subset_union_left)).mul
      (hE'.mono Finset.subset_union_right)

end Data

end VerifiedCat
