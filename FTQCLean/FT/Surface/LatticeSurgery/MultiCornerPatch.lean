/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

/-!
# Boundary operators of a patch with `2N + 2` corners

Litinski, *A Game of Surface Codes*, arXiv:1808.02892, Appendix "Extended rules"
(`parallelproducts.tex` lines 1103–1105 and Fig. `oldpatches`): "A patch with `2N+2` corners
represents `N` qubits. ... Going clockwise, the dashed boundaries correspond to
`X_1, X_1X_2, X_2X_3, …, X_{N-1}X_N` and `X_N`. Starting to the right of `X_1`, the solid edges
correspond to `Z_1, Z_2, …, Z_N` and the product `Z_1Z_2⋯Z_N`."

We record the edge assignment of the tile game. Pauli operators of `X` type and of `Z` type on
`N` qubits are binary vectors `Fin N → ZMod 2`; `X(u)` and `Z(v)` commute exactly when
`u ⬝ᵥ v = 0`. The dashed edges are `xEdge k` and the solid edges `zEdge k` for
`k : Fin (N + 1)`; clockwise, the edges are `xEdge 0, zEdge 0, xEdge 1, zEdge 1, …, xEdge N,
zEdge N`. We prove:

* `xEdge_dotProduct_zEdge`: for `0 < N`, a dashed and a solid edge anticommute exactly when they
  are adjacent on the boundary, that is, when they meet at a corner;
* `sum_xEdge`, `sum_zEdge`: the product of all dashed edges and the product of all solid edges
  are the identity;
* `span_xEdge_castSucc`, `span_zEdge_castSucc`: the first `N` dashed edges generate every
  `X`-type operator and the first `N` solid edges every `Z`-type operator, so the edges carry a
  full logical frame of `N` qubits, `X_i` and `Z_i` among them.

**Scope restriction (tile-game level):** the statements concern the boundary operators assigned to
the edges in the tile game. The surface-code patch with `2N + 2` corners (its checks, and the
identification of each boundary string with the stated logical operator) is not constructed; see
`docs/paper-gaps/litinski19_multicorner_patch.tex`.
-/

namespace MultiCornerPatch

variable {N : ℕ}

/-- The dashed edge `k` of a patch with `2N + 2` corners as an `X`-type operator
(Litinski, arXiv:1808.02892, Fig. `oldpatches`d): `X_1` for `k = 0`, `X_k X_{k+1}`
(one-indexed) for `0 < k < N`, and `X_N` for `k = N`. -/
def xEdge (k : Fin (N + 1)) : Fin N → ZMod 2 :=
  fun i => if i.val = k.val ∨ i.val + 1 = k.val then 1 else 0

/-- The solid edge `k` of a patch with `2N + 2` corners as a `Z`-type operator
(Litinski, arXiv:1808.02892, Fig. `oldpatches`d): `Z_{k+1}` (one-indexed) for `k < N`, and
`Z_1 ⋯ Z_N` for `k = N`. -/
def zEdge (k : Fin (N + 1)) : Fin N → ZMod 2 :=
  fun i => if k.val = N ∨ i.val = k.val then 1 else 0

/-- A dashed edge is the sum of the at most two single-qubit operators on its qubits
(Litinski, arXiv:1808.02892, Fig. `oldpatches`d). -/
theorem xEdge_eq (k : Fin (N + 1)) :
    xEdge k = (if h : k.val < N then Pi.single (⟨k.val, h⟩ : Fin N) (1 : ZMod 2) else 0) +
      (if h : 0 < k.val then Pi.single (⟨k.val - 1, by omega⟩ : Fin N) 1 else 0) := by
  funext i
  by_cases h1 : k.val < N <;> by_cases h2 : 0 < k.val <;>
    simp only [xEdge, Pi.add_apply, h1, h2, ↓reduceDIte, Pi.zero_apply, Pi.single_apply,
      Fin.ext_iff] <;>
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The dot product with a dashed edge reads the at most two qubits of the edge
(Litinski, arXiv:1808.02892, Fig. `oldpatches`d). -/
theorem xEdge_dotProduct (k : Fin (N + 1)) (v : Fin N → ZMod 2) :
    xEdge k ⬝ᵥ v = (if h : k.val < N then v ⟨k.val, h⟩ else 0) +
      (if h : 0 < k.val then v ⟨k.val - 1, by omega⟩ else 0) := by
  rw [xEdge_eq, add_dotProduct]
  congr 1 <;> split_ifs <;> simp [single_dotProduct]

/-- A dashed and a solid edge of a patch with `2N + 2` corners anticommute exactly when they
are adjacent on the boundary: the solid edge `k` lies between the dashed edges `k` and `k + 1`
(cyclically). Litinski, arXiv:1808.02892, Appendix "Extended rules", lines 1104–1105. -/
theorem xEdge_dotProduct_zEdge (hN : 0 < N) (j k : Fin (N + 1)) :
    xEdge j ⬝ᵥ zEdge k = if j = k ∨ j = k + 1 then 1 else 0 := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨k, hk⟩ := k
  have hadd : ((⟨j, hj⟩ : Fin (N + 1)) = ⟨k, hk⟩ + 1) ↔ (j = k + 1 ∨ (k = N ∧ j = 0)) := by
    rw [Fin.ext_iff, Fin.val_add_one]
    split_ifs with h <;> simp only [Fin.ext_iff, Fin.val_last] at h ⊢ <;> omega
  rw [xEdge_dotProduct]
  simp only [hadd, Fin.mk.injEq]
  by_cases hkN : k < N
  · have hz : zEdge (⟨k, hk⟩ : Fin (N + 1)) = Pi.single (⟨k, hkN⟩ : Fin N) 1 := by
      funext i
      simp only [zEdge, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | (exfalso; omega)
    simp only [hz, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  · have hz : zEdge (⟨k, hk⟩ : Fin (N + 1)) = fun _ => 1 := by
      funext i
      simp only [zEdge, show k = N by omega, true_or, ↓reduceIte]
    simp only [hz]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The product of all dashed edges of a patch with `2N + 2` corners is the identity: every
qubit lies on exactly two dashed edges (Litinski, arXiv:1808.02892, Fig. `oldpatches`d). -/
theorem sum_xEdge : ∑ k, xEdge (N := N) k = 0 := by
  funext i
  simp only [Finset.sum_apply, xEdge, Pi.zero_apply]
  rw [Finset.sum_boole]
  have hs : (Finset.univ.filter fun k : Fin (N + 1) => i.val = k.val ∨ i.val + 1 = k.val) =
      {Fin.castSucc i, Fin.succ i} := by
    ext k; simp [Fin.ext_iff]; omega
  rw [hs, Finset.card_pair (by simp [Fin.ext_iff])]
  decide

/-- The product of all solid edges of a patch with `2N + 2` corners is the identity: every
qubit lies on exactly two solid edges (Litinski, arXiv:1808.02892, Fig. `oldpatches`d). -/
theorem sum_zEdge : ∑ k, zEdge (N := N) k = 0 := by
  funext i
  simp only [Finset.sum_apply, zEdge, Pi.zero_apply]
  rw [Finset.sum_boole]
  have hs : (Finset.univ.filter fun k : Fin (N + 1) => k.val = N ∨ i.val = k.val) =
      {Fin.last N, Fin.castSucc i} := by
    ext k; simp [Fin.ext_iff]; omega
  rw [hs, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
  decide

/-- The solid edge `k < N` is the single-qubit operator `Z_{k+1}` (one-indexed)
(Litinski, arXiv:1808.02892, Fig. `oldpatches`d). -/
theorem zEdge_castSucc (m : Fin N) : zEdge (Fin.castSucc m) = Pi.single m 1 := by
  funext i
  have := m.isLt
  simp only [zEdge, Fin.val_castSucc, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The first `N` solid edges generate every `Z`-type operator on `N` qubits
(Litinski, arXiv:1808.02892, Appendix "Extended rules", line 1104). -/
theorem span_zEdge_castSucc :
    Submodule.span (ZMod 2) (Set.range fun m : Fin N => zEdge (Fin.castSucc m)) = ⊤ := by
  simp only [zEdge_castSucc]
  convert (Pi.basisFun (ZMod 2) (Fin N)).span_eq
  funext m
  simp [Pi.basisFun_apply]

/-- The first `N` dashed edges generate every `X`-type operator on `N` qubits: `X_{i+1}`
(one-indexed) is the product of the dashed edges `0, …, i`
(Litinski, arXiv:1808.02892, Appendix "Extended rules", line 1104). -/
theorem span_xEdge_castSucc :
    Submodule.span (ZMod 2) (Set.range fun m : Fin N => xEdge (Fin.castSucc m)) = ⊤ := by
  set S := Submodule.span (ZMod 2) (Set.range fun m : Fin N => xEdge (Fin.castSucc m))
  have hmem : ∀ n (h : n < N), Pi.single (⟨n, h⟩ : Fin N) (1 : ZMod 2) ∈ S := by
    intro n
    induction n with
    | zero =>
      intro h
      have : xEdge (Fin.castSucc (⟨0, h⟩ : Fin N)) = Pi.single (⟨0, h⟩ : Fin N) 1 := by
        funext i; simp [xEdge, Pi.single_apply, Fin.ext_iff]
      rw [← this]
      exact Submodule.subset_span ⟨_, rfl⟩
    | succ n ih =>
      intro h
      have : Pi.single (⟨n + 1, h⟩ : Fin N) (1 : ZMod 2) =
          xEdge (Fin.castSucc (⟨n + 1, h⟩ : Fin N)) - Pi.single (⟨n, by omega⟩ : Fin N) 1 := by
        funext i
        simp only [xEdge, Fin.val_castSucc, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
        split_ifs <;> first | omega | decide
      rw [this]
      exact S.sub_mem (Submodule.subset_span ⟨_, rfl⟩) (ih (by omega))
  refine eq_top_iff.mpr fun v _ => ?_
  rw [pi_eq_sum_univ v]
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  have : (fun j => if i = j then (1 : ZMod 2) else 0) = Pi.single i 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [this]
  exact hmem i.val i.isLt

end MultiCornerPatch
