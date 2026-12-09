/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.XYZProduct

/-!
# Logical qubits of XYZ product codes as relations among the generators

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.6, L617–623) state that the Chamon code, the
XYZ product of three cyclic repetition codes (Leverrier–Apers–Vuillot, arXiv:2011.09746;
Bravyi–Leemhuis–Terhal, arXiv:1006.4871), encodes `4 gcd(n₁, n₂, n₃)` logical qubits.

This file proves the first step of that count, for any XYZ product: with one generator per odd
cell, the number of logical qubits is

  `k + #odd cells = #even cells + dim R`,

where `R` is the space of **relations** among the generators, the kernel of
`c ↦ Σ_{odd cells} c_x gen_x` (`XYZProduct.numLogical_code_add_card_check`). The odd cells are
counted (`XYZProduct.card_check`); for the Chamon code there are as many odd as even cells,
`4 L₁ L₂ L₃`, so `k = dim R` (`XYZProduct.numLogical_chamon_eq_finrank_relations`).

**Scope restriction (BE-14, Chamon count):** the computation `dim R = 4 gcd(L₁, L₂, L₃)` for three
cyclic repetition codes is not formalized; only its reduction to the relation space is. Recorded
in `docs/paper-gaps/breuckmann_eberhardt_errata.tex` (BE-14).

## Main definitions

* `XYZProduct.genMap`: the linear map `c ↦ Σ c_x gen_x` from the odd cells to the Paulis.

## Main statements

* `XYZProduct.range_genMap`: its range is the span of the generators.
* `XYZProduct.card_check`: `m₁n₂n₃ + n₁m₂n₃ + n₁n₂m₃ + m₁m₂m₃` odd cells.
* `XYZProduct.numLogical_code_add_card_check`: `k + #checks = #qubits + dim R`.
* `XYZProduct.card_check_chamon`, `XYZProduct.numLogical_chamon_eq_finrank_relations`: for the
  Chamon code, `4 L₁ L₂ L₃` odd cells and `k = dim R`.
-/

open Finset Matrix Module

namespace XYZProduct

variable {m₁ n₁ m₂ n₂ m₃ n₃ : Type*}
  [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [Fintype m₃] [Fintype n₃]
  [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂] [DecidableEq m₃]
  [DecidableEq n₃]

variable (H₁ : Matrix m₁ n₁ F2) (H₂ : Matrix m₂ n₂ F2) (H₃ : Matrix m₃ n₃ F2)

/-- The **generator map** of the XYZ product (Leverrier–Apers–Vuillot, arXiv:2011.09746; review
§4.6, L617–620): a binary vector `c` on the odd cells goes to the product `Σ c_x gen_x` of the
generators it selects. Its kernel is the space of relations among the generators. -/
noncomputable def genMap :
    (Check m₁ n₁ m₂ n₂ m₃ n₃ → F2) →ₗ[F2] Symp (Qubit m₁ n₁ m₂ n₂ m₃ n₃) F2 :=
  Fintype.linearCombination F2 fun c : Check m₁ n₁ m₂ n₂ m₃ n₃ => gen H₁ H₂ H₃ c.1

/-- The range of the generator map is the span of the generators (review §4.6, L617–620). -/
theorem range_genMap :
    LinearMap.range (genMap H₁ H₂ H₃) = span m₁ n₁ m₂ n₂ m₃ n₃ H₁ H₂ H₃ :=
  Fintype.range_linearCombination F2 _

omit [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂] [DecidableEq m₃]
  [DecidableEq n₃] in
variable (m₁ n₁ m₂ n₂ m₃ n₃) in
/-- **The number of generators** of the XYZ product (review §4.6, L617–620): one for every cell
with an odd number of check coordinates, `m₁n₂n₃ + n₁m₂n₃ + n₁n₂m₃ + m₁m₂m₃`. -/
theorem card_check : Fintype.card (Check m₁ n₁ m₂ n₂ m₃ n₃) =
    Fintype.card m₁ * Fintype.card n₂ * Fintype.card n₃ +
      Fintype.card n₁ * Fintype.card m₂ * Fintype.card n₃ +
      Fintype.card n₁ * Fintype.card n₂ * Fintype.card m₃ +
      Fintype.card m₁ * Fintype.card m₂ * Fintype.card m₃ := by
  rw [Fintype.card_subtype, Finset.card_filter]
  have h2 : (1 + 1 : ZMod 2) = 0 := rfl
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, parity, level, h2]
  ring

/-- **Logical qubits and relations** (review §4.6, L617–623; Bravyi–Leemhuis–Terhal,
arXiv:1006.4871, count of the Chamon code): `k + #checks = #qubits + dim R`, where `R` is the
kernel of the generator map, by rank–nullity and `k = #qubits − rank` (`numLogical_code_add`). -/
theorem numLogical_code_add_card_check :
    (code H₁ H₂ H₃).numLogical + Fintype.card (Check m₁ n₁ m₂ n₂ m₃ n₃) =
      Fintype.card (Qubit m₁ n₁ m₂ n₂ m₃ n₃) + finrank F2 (LinearMap.ker (genMap H₁ H₂ H₃)) := by
  have h1 := numLogical_code_add H₁ H₂ H₃
  have h2 := LinearMap.finrank_range_add_finrank_ker (genMap H₁ H₂ H₃)
  rw [range_genMap, Module.finrank_fintype_fun_eq_card] at h2
  omega

/-- The Chamon code has `4 L₁ L₂ L₃` generators, as many as qubits (Bravyi–Leemhuis–Terhal,
arXiv:1006.4871; review §4.6, L623). -/
theorem card_check_chamon (L₁ L₂ L₃ : ℕ) :
    Fintype.card (Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃)) =
      4 * (L₁ * L₂ * L₃) := by
  rw [card_check]
  simp only [Fintype.card_fin]
  ring

/-- **The number of logical qubits of the Chamon code is the dimension of the relations among
its generators** (Bravyi–Leemhuis–Terhal, arXiv:1006.4871; Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.6, L623): there are as many generators as qubits.

**Scope restriction (BE-14, Chamon count):** the value `4 gcd(L₁, L₂, L₃)` of this dimension is
not formalized (`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, BE-14). -/
theorem numLogical_chamon_eq_finrank_relations (L₁ L₂ L₃ : ℕ) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂)
    (h₃ : 2 ≤ L₃) :
    (chamon L₁ L₂ L₃ h₁ h₂ h₃).numLogical =
      finrank F2 (LinearMap.ker
        (genMap (ringRepCheck L₁ h₁) (ringRepCheck L₂ h₂) (ringRepCheck L₃ h₃))) := by
  have h := numLogical_code_add_card_check (ringRepCheck L₁ h₁) (ringRepCheck L₂ h₂)
    (ringRepCheck L₃ h₃)
  rw [card_check_chamon, card_qubit_chamon] at h
  change (chamon L₁ L₂ L₃ h₁ h₂ h₃).numLogical + _ = _ at h
  omega

end XYZProduct
