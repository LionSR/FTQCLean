/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.QuantumClusterLimit

/-!
# Which growth orders the counterexample defeats

`FTQCLean/FT/Counting/QuantumClusterLimit.lean` gives an error of weight `2 (j + 1)` on a quantum
LDPC code of distance `2 (2 ^ (j + 1) + j)` that defeats every cluster decoder in which the clusters
grow layer by layer (union-find of Delfosse–Nickerson and Delfosse–Londe–Beverland, and growth in
the order of the distance). Decoders that grow fault by fault in the order of soft information
(localized statistics decoding, arXiv:2406.18655; ambiguity clustering, arXiv:2406.14527) need not
grow layer by layer. Here the boundary is made exact.

* `not_mem_of_avoids` (in `QuantumClusterLimit`): every correction inside a region that does not
  contain the middle check of the line, in the slice of the error or any other, is a logical error.
* `line_decodes`: for `j ≥ 1`, every correction inside the set of checks of the error is the error
  itself. So a cluster that follows the line from both roots and stops when it is solvable decodes
  the error exactly.

So a growth order defeats this error exactly when its clusters become solvable before they reach
the middle check; whether a decoder does so depends on its soft information, not on the code.

## Numerical test (not formalized)

For fault-by-fault growth (each unsolvable cluster adds its most likely adjacent fault, clusters
merge on contact, the growth stops when all clusters are solvable) on the codes with `j = 1, 2, 3`
(181, 761 and 2813 qubits): with priorities from belief propagation (sum-product, `p = 0.01`, 40
iterations) the error was decoded correctly for all three; with random priorities it was decoded
correctly for `j = 2, 3` and not for `j = 1`. The counterexample is therefore specific to growth
layer by layer. It does not show that localized statistics decoding or ambiguity clustering fail on
codes of bounded weight with a large distance; that question remains open here.
-/

open Finset Matrix UnionFind

namespace ClusterGrowth

namespace QuantumLimit

open Limit

variable {j : ℕ}

/-- A check of a line edge or a root edge, in the slice `v`. -/
def LineCheck (v : Node j) (c : Chk j × Node j) : Prop :=
  c.2 = v ∧ ((∃ i, c.1.val.2 = .inr i) ∨ ∃ b, c.1 = root b)

theorem mem_checks_inr_iff {c : Chk j × Node j} {c₁ c₂ : Chk j} :
    c ∈ checks (HX j) (.inr (c₁, c₂)) ↔ c.1 = c₁ ∧ tree j c₂ c.2 ≠ 0 := by
  obtain ⟨c, g⟩ := c
  rw [mem_checks, HX, hgpHX_apply_inr]
  by_cases h : c = c₁ <;> simp [h]

theorem tree_self (c : Chk j) : tree j c c.val ≠ 0 := by simp [tree, mat]

theorem tree_up (c : Chk j) : tree j c (up c.val) ≠ 0 := by simp [tree, mat]

/-- The checks of the faults of the error are line checks. -/
theorem lineCheck_of_err {v : Node j} {q : Qubit j} (hq : err v q ≠ 0) {c : Chk j × Node j}
    (hc : c ∈ checks (HX j) q) : LineCheck v c := by
  obtain ⟨⟨b, n | i⟩, g⟩ | q := q
  · exact absurd (by simp [err, line]) hq
  · have hg : g = v := by
      by_contra h
      exact hq (by simp [err, h])
    obtain ⟨⟨⟨b', u⟩, hc'⟩, g'⟩ := c
    obtain ⟨h1, h2⟩ := mem_checks_inl.1 hc
    refine ⟨h2.trans hg, ?_⟩
    simp only at h1 ⊢
    rcases h1 with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      exact Or.inl ⟨i, h1.2.symm⟩
    · obtain n | i' := u
      · simp only [up_inl] at h1
        split_ifs at h1 with h0
        · refine Or.inr ⟨b', Subtype.ext ?_⟩
          simp [root, Fin.ext_iff, h0]
        · simp at h1
      · exact Or.inl ⟨i', rfl⟩
  · exact absurd rfl hq

/-- A fault all of whose checks are line checks is a node of the line in the slice `v`, if the
trees have more than one node. -/
theorem eq_line_of_checks (hj : 1 ≤ j) {v : Node j} {q : Qubit j}
    (hq : ∀ c ∈ checks (HX j) q, LineCheck v c) :
    ∃ b i, q = .inl ((b, .inr i), v) := by
  obtain ⟨⟨b, n | i⟩, g⟩ | ⟨c₁, c₂⟩ := q
  · -- a tree node: its own check is a line check only at the root, and a child check is not
    have h1 := hq (⟨(b, .inl n), by simp⟩, g) (mem_checks_inl.2 ⟨Or.inl rfl, rfl⟩)
    obtain ⟨-, ⟨i, hi⟩ | ⟨b', hb'⟩⟩ := h1
    · simp at hi
    · have h0 : n.val = 0 := by
        have := congrArg Subtype.val hb'
        simp only [root, Prod.mk.injEq, Sum.inl.injEq, Fin.ext_iff] at this
        exact this.2
      have hlt : 1 < 2 ^ (j + 1) - 1 := by
        have : 4 ≤ 2 ^ (j + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h2 := hq (leaf b ⟨1, hlt⟩, g) (mem_checks_inl.2 ⟨Or.inr ?_, rfl⟩)
      · obtain ⟨-, ⟨i, hi⟩ | ⟨b', hb'⟩⟩ := h2
        · simp [leaf] at hi
        · have := congrArg Subtype.val hb'
          simp [leaf, root, Fin.ext_iff] at this
      · simp only [leaf, up_inl, show ¬ (1 = 0) from one_ne_zero, ite_false, Prod.mk.injEq,
          Sum.inl.injEq, true_and]
        exact Fin.ext (by simp [h0])
  · refine ⟨b, i, ?_⟩
    -- some check of the node, in the slice `g`
    have hex : ∃ c : Chk j, ((b, .inr i) : Node j) = c.val ∨ ((b, .inr i) : Node j) = up c.val := by
      by_cases hm : ((b, .inr i) : Node j) = (true, .inr (Fin.last j))
      · exact ⟨mid j, Or.inr (by rw [hm]; simp [mid, up_inr])⟩
      · exact ⟨⟨_, hm⟩, Or.inl rfl⟩
    obtain ⟨c, hc⟩ := hex
    have := (hq (c, g) (mem_checks_inl.2 ⟨hc, rfl⟩)).1
    simp only at this
    rw [this]
  · have h1 := (hq (c₁, c₂.val) (mem_checks_inr_iff.2 ⟨rfl, tree_self c₂⟩)).1
    have h2 := (hq (c₁, up c₂.val) (mem_checks_inr_iff.2 ⟨rfl, tree_up c₂⟩)).1
    simp only at h1 h2
    exact absurd (h1.trans h2.symm) (up_ne c₂.val)

/-- **A cluster that follows the line decodes the error.** For `j ≥ 1`, every correction whose
faults have all their checks among the checks of the error (the line and root edges of the slice
`v`) and which has the syndrome of the error is the error itself. -/
theorem line_decodes (hj : 1 ≤ j) (v : Node j) {x : Qubit j → F2}
    (hx : ∀ q, x q ≠ 0 → ∀ c ∈ checks (HX j) q, LineCheck v c)
    (hsyn : HX j *ᵥ x = HX j *ᵥ err v) : x = err v := by
  set y := x + err v with hy
  have hker : HX j *ᵥ y = 0 := by rw [hy, mulVec_add, hsyn, F2.vec_add_self]
  -- the support of `y` lies on the line in the slice `v`
  have hsupp : ∀ q, y q ≠ 0 → ∃ b i, q = .inl ((b, .inr i), v) := by
    intro q hq
    refine eq_line_of_checks hj fun c hc => ?_
    by_cases hxq : x q = 0
    · have : err v q ≠ 0 := by simpa [hy, hxq] using hq
      exact lineCheck_of_err this hc
    · exact hx q hxq c hc
  -- restricted to the slice `v`, `y` is in the kernel of the tree code
  set Y : Node j → F2 := fun f => y (.inl (f, v)) with hY
  have hYker : tree j *ᵥ Y = 0 := by
    funext c
    have h := congrFun hker (c, v)
    rw [hgpHX_mulVec, Pi.zero_apply] at h
    have h0 : ∑ c₂, tree j c₂ v * y (.inr (c, c₂)) = 0 := sum_eq_zero fun c₂ _ => by
      have : y (.inr (c, c₂)) = 0 := by
        by_contra hne
        obtain ⟨b, i, h⟩ := hsupp _ hne
        exact Sum.inr_ne_inl h
      rw [this, mul_zero]
    rw [h0, add_zero] at h
    simpa [mulVec, dotProduct, hY] using h
  have hY0 : Y = 0 := by
    have hroot : Y (true, .inl ⟨0, by have := Nat.one_lt_two_pow (n := j + 1) (by omega); omega⟩)
        = 0 := by
      by_contra hne
      obtain ⟨b, i, h⟩ := hsupp _ hne
      simp at h
    funext f
    rw [tree_kernel hYker f _, hroot, Pi.zero_apply]
  have hy0 : y = 0 := by
    funext q
    by_contra hne
    obtain ⟨b, i, rfl⟩ := hsupp q hne
    exact hne (congrFun hY0 (b, .inr i))
  calc x = y + err v := by rw [hy, add_assoc, F2.vec_add_self, add_zero]
    _ = err v := by rw [hy0, zero_add]

/-- The error itself is a correction inside the checks of the error. -/
theorem err_lineChecks (v : Node j) : ∀ q, err v q ≠ 0 → ∀ c ∈ checks (HX j) q, LineCheck v c :=
  fun _ hq _ hc => lineCheck_of_err hq hc

end QuantumLimit

end ClusterGrowth
