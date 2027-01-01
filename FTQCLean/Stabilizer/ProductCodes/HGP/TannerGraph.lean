/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# The hypergraph product as a product of Tanner graphs

The Tanner graph of a parity-check matrix `H : 𝔽₂^{r × n}` is the bipartite graph on the bits
`n` and the checks `r` joining a bit `v` to a check `c` when `H c v = 1`. The hypergraph product
of two codes is read off the box product `T₁ □ T₂` of their Tanner graphs: the qubits are the
vertices of `V₁ × V₂` and `C₁ × C₂`, the `X` checks the vertices of `C₁ × V₂` and the `Z`
checks those of `V₁ × C₂`, and each check acts on the qubits adjacent to it. This file shows that
the check matrices so obtained are `hgpHX H₁ H₂` and `hgpHZ H₁ H₂`, and records the number of
encoded bits of the transpose code.

Source: R. Trivedi, NAT7038: High rate codes (Winter 2026), *Hypergraph product codes*,
Definition 2.1, eqs. (2.1)–(2.3), Lemma 2.2, eq. (2.5).

## Main definitions

* `tannerGraph H`: the Tanner graph of `H` (Definition 2.1).
* `hgpQubit`: the qubits `V₁ × V₂ ∪ C₁ × C₂` as vertices of the product graph.

## Main statements

* `hgpHX_ne_zero_iff_adj`, `hgpHZ_ne_zero_iff_adj`: Lemma 2.2, the check matrices of the codes
  defined by the product of the Tanner graphs.
* `finrank_ofCheck_transpose_add`: eq. (2.5), `kᵀ = r - (n - k)`.
-/

open Matrix Module

variable {r n : Type*}

/-- **The Tanner graph of a parity-check matrix** (Trivedi, NAT7038 (2026), HGP notes,
Definition 2.1). Its vertices are the bits `n` and the checks `r`; a bit `v` and a check `c` are
adjacent when `v` is involved in `c`, that is `H c v ≠ 0`. -/
def tannerGraph (H : Matrix r n F2) : SimpleGraph (n ⊕ r) where
  Adj
    | .inl v, .inr c => H c v ≠ 0
    | .inr c, .inl v => H c v ≠ 0
    | _, _ => False
  symm := ⟨by rintro (v | c) (v' | c') h <;> exact h⟩
  loopless := ⟨by rintro (v | c) h <;> exact h⟩

@[simp] theorem tannerGraph_adj_inl_inr (H : Matrix r n F2) (v : n) (c : r) :
    (tannerGraph H).Adj (.inl v) (.inr c) ↔ H c v ≠ 0 :=
  Iff.rfl

@[simp] theorem tannerGraph_adj_inr_inl (H : Matrix r n F2) (v : n) (c : r) :
    (tannerGraph H).Adj (.inr c) (.inl v) ↔ H c v ≠ 0 :=
  Iff.rfl

@[simp] theorem not_tannerGraph_adj_inl_inl (H : Matrix r n F2) (v v' : n) :
    ¬(tannerGraph H).Adj (.inl v) (.inl v') :=
  id

@[simp] theorem not_tannerGraph_adj_inr_inr (H : Matrix r n F2) (c c' : r) :
    ¬(tannerGraph H).Adj (.inr c) (.inr c') :=
  id

variable {r₁ n₁ r₂ n₂ : Type*}

/-- The qubits of the hypergraph product, `V₁ × V₂` followed by `C₁ × C₂`, as vertices of the
product `T₁ □ T₂` of the Tanner graphs (Trivedi, NAT7038 (2026), HGP notes, eq. (2.3)). -/
def hgpQubit : (n₁ × n₂) ⊕ (r₁ × r₂) → (n₁ ⊕ r₁) × (n₂ ⊕ r₂)
  | .inl (v₁, v₂) => (.inl v₁, .inl v₂)
  | .inr (c₁, c₂) => (.inr c₁, .inr c₂)

/-- **Trivedi, NAT7038 (2026), HGP notes, Lemma 2.2 (the `X` checks).** In the product
`T₁ □ T₂` of the Tanner graphs, the `X` check `(c₁, v₂) ∈ C₁ × V₂` is adjacent to a qubit
exactly when the corresponding entry of `hgpHX H₁ H₂ = [H₁ ⊗ I | I ⊗ H₂ᵀ]` is nonzero. -/
theorem hgpHX_ne_zero_iff_adj [DecidableEq r₁] [DecidableEq n₂] (H₁ : Matrix r₁ n₁ F2)
    (H₂ : Matrix r₂ n₂ F2) (c₁ : r₁) (v₂ : n₂) (q : (n₁ × n₂) ⊕ (r₁ × r₂)) :
    hgpHX H₁ H₂ (c₁, v₂) q ≠ 0 ↔
      (tannerGraph H₁ □ tannerGraph H₂).Adj (.inr c₁, .inl v₂) (hgpQubit q) := by
  rcases q with ⟨v₁, v₂'⟩ | ⟨c₁', c₂⟩
  · simp only [hgpHX_apply_inl, hgpQubit, SimpleGraph.boxProd_adj, tannerGraph_adj_inr_inl,
      Sum.inl.injEq, not_tannerGraph_adj_inl_inl, false_and, or_false]
    by_cases h : v₂ = v₂' <;> simp [h]
  · simp only [hgpHX_apply_inr, hgpQubit, SimpleGraph.boxProd_adj, not_tannerGraph_adj_inr_inr,
      false_and, tannerGraph_adj_inl_inr, Sum.inr.injEq, false_or]
    by_cases h : c₁ = c₁' <;> simp [h]

/-- **Trivedi, NAT7038 (2026), HGP notes, Lemma 2.2 (the `Z` checks).** In the product
`T₁ □ T₂` of the Tanner graphs, the `Z` check `(v₁, c₂) ∈ V₁ × C₂` is adjacent to a qubit
exactly when the corresponding entry of `hgpHZ H₁ H₂ = [I ⊗ H₂ | H₁ᵀ ⊗ I]` is nonzero. -/
theorem hgpHZ_ne_zero_iff_adj [DecidableEq n₁] [DecidableEq r₂] (H₁ : Matrix r₁ n₁ F2)
    (H₂ : Matrix r₂ n₂ F2) (v₁ : n₁) (c₂ : r₂) (q : (n₁ × n₂) ⊕ (r₁ × r₂)) :
    hgpHZ H₁ H₂ (v₁, c₂) q ≠ 0 ↔
      (tannerGraph H₁ □ tannerGraph H₂).Adj (.inl v₁, .inr c₂) (hgpQubit q) := by
  rcases q with ⟨v₁', v₂⟩ | ⟨c₁, c₂'⟩
  · simp only [hgpHZ_apply_inl, hgpQubit, SimpleGraph.boxProd_adj, not_tannerGraph_adj_inl_inl,
      false_and, tannerGraph_adj_inr_inl, Sum.inl.injEq, false_or]
    by_cases h : v₁ = v₁' <;> simp [h]
  · simp only [hgpHZ_apply_inr, hgpQubit, SimpleGraph.boxProd_adj, tannerGraph_adj_inl_inr,
      Sum.inr.injEq, not_tannerGraph_adj_inr_inr, false_and, or_false]
    by_cases h : c₂ = c₂' <;> simp [h]

/-- **Trivedi, NAT7038 (2026), HGP notes, eq. (2.5).** The transpose code, checked by `Hᵀ`,
encodes `kᵀ = r - rank H = r - (n - k)` bits, where `k` is the number of bits encoded by the code
checked by `H`; in subtraction-free form, `kᵀ + n = r + k`. -/
theorem finrank_ofCheck_transpose_add [Fintype r] [Fintype n] (H : Matrix r n F2) :
    finrank F2 (LinearCode.ofCheck Hᵀ) + Fintype.card n =
      Fintype.card r + finrank F2 (LinearCode.ofCheck H) := by
  have h₁ := LinearCode.finrank_ofCheck_add_rank H
  have h₂ := LinearCode.finrank_ofCheck_add_rank Hᵀ
  rw [Matrix.rank_transpose] at h₂
  omega
