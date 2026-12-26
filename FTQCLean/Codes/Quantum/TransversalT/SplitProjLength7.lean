/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.SplitProjLength
import FTQCLean.Codes.Quantum.TransversalT.SplitProj50
import FTQCLean.Codes.Quantum.TransversalT.SplitProj57
import FTQCLean.Codes.Quantum.TransversalT.SplitProj64
import FTQCLean.Codes.Quantum.TransversalT.SplitProj71

/-!
# Transversal `T` at distance 7 without Z stabilizers of weight at most 2: 77 qubits

**Theorem** (`seventySeven_le_card`). Let a CSS code with transversal `T` acting as a
non-Clifford gate (`IsTransversalTCode`) have X and Z distances at least 7, and suppose no
nonzero `u ∈ D^⊥` with `x · u = 0` has weight 1 or 2. Then `n ≥ 77`. The Hilbert-space form is
`seventySeven_le_card_of_transversalT`, where the extra hypothesis reads: every nonzero Z
stabilizer has weight at least 3. See `SplitProjLength.lean` for the meaning of that hypothesis.

The split linear program with the extra constraints is infeasible at every length from 50 to 76
(`SplitProj50.lean` to `SplitProj71.lean`); below 50, `fifty_le_card` applies. It is feasible
at length 77, so the method gives nothing more. Whether the bound is tight is not known; no code
was searched for here.

**Limits of the linear program (numerical, exact arithmetic).** With every split MacWilliams
identity (not only the low-degree ones used in the certificates), an exact rational simplex
(GLPK, `--exact`) finds the program feasible at length 77 (lightest logical weight 21,
`|D| = 2^13, …, 2^22`), so 77 is the limit of this program; without the condition on Z
stabilizers of weight 1 or 2 it is feasible at length 50, so `fifty_le_card` is its limit too. The
smallest known code has 95 qubits (Sullivan, arXiv:2307.14425; Jain and Albert, arXiv:2408.12752,
Table II); the gap 77..95 is open. Floating-point solvers report infeasibility far beyond 77 with
all identities, but also at 95, where the `[[95, 1, 7]]` code meets every constraint
(`DoublingExact.seventySeven_le_and_ninetyFive`), so those reports are numerical artifacts.
-/

open Finset

namespace TransversalT

/-- The split linear program with no dual words of weight 1 or 2 in `y^⊥` is infeasible at
distance 7 and every length from 50 to 76. -/
theorem false_proj_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (h50 : 50 ≤ w + N)
    (h76 : w + N ≤ 76) (L : SplitData w N 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  obtain ⟨n, hn⟩ : ∃ n, w + N = n := ⟨_, rfl⟩
  have h1 : 50 ≤ n := hn ▸ h50
  have h2 : n ≤ 76 := hn ▸ h76
  interval_cases n
  · exact false_p50_7 hw hdw hn L hP
  · exact false_p51_7 hw hdw hn L hP
  · exact false_p52_7 hw hdw hn L hP
  · exact false_p53_7 hw hdw hn L hP
  · exact false_p54_7 hw hdw hn L hP
  · exact false_p55_7 hw hdw hn L hP
  · exact false_p56_7 hw hdw hn L hP
  · exact false_p57_7 hw hdw hn L hP
  · exact false_p58_7 hw hdw hn L hP
  · exact false_p59_7 hw hdw hn L hP
  · exact false_p60_7 hw hdw hn L hP
  · exact false_p61_7 hw hdw hn L hP
  · exact false_p62_7 hw hdw hn L hP
  · exact false_p63_7 hw hdw hn L hP
  · exact false_p64_7 hw hdw hn L hP
  · exact false_p65_7 hw hdw hn L hP
  · exact false_p66_7 hw hdw hn L hP
  · exact false_p67_7 hw hdw hn L hP
  · exact false_p68_7 hw hdw hn L hP
  · exact false_p69_7 hw hdw hn L hP
  · exact false_p70_7 hw hdw hn L hP
  · exact false_p71_7 hw hdw hn L hP
  · exact false_p72_7 hw hdw hn L hP
  · exact false_p73_7 hw hdw hn L hP
  · exact false_p74_7 hw hdw hn L hP
  · exact false_p75_7 hw hdw hn L hP
  · exact false_p76_7 hw hdw hn L hP

variable {ι : Type*} [Fintype ι] {D : LinearCode (ZMod 2) ι} {x : ι → ZMod 2} {r d : ℕ}

/-- **A CSS code with transversal `T`, distance 7 and no Z stabilizer of weight 1 or 2 has at
least 77 qubits.** -/
theorem seventySeven_le_card (h : IsTransversalTCode D x r d) (hd : 7 ≤ d)
    (hZS : ∀ u ∈ D.dual, x ⬝ᵥ u = 0 → u ≠ 0 → 3 ≤ hammingNorm u) :
    77 ≤ Fintype.card ι := by
  classical
  by_contra hn
  have h50 := fifty_le_card h hd
  obtain ⟨w, hw, hdw, hwn, L, hL⟩ := exists_splitData' h
  exact false_proj_7 hw (by omega) (show 50 ≤ w + (Fintype.card ι - w) by omega) (by omega)
    (L.ofLE hd) (hL hZS)

/-- **Distance 7 without Z stabilizers of weight 1 or 2: at least 77 qubits**, for a CSS code on
whose code space transversal `T` acts as a non-Clifford gate. -/
theorem seventySeven_le_card_of_transversalT [DecidableEq ι] {C : CSSCode ι}
    (hT : ∀ ψ ∈ C.toStabCode.codeSpace, (Clifford.transversalT ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
      ((Clifford.transversalT ι) ^ 4).mulVec ψ = c • ψ)
    (hX : C.XDistGE 7) (hZ : C.ZDistGE 7) (hZS : ∀ z ∈ C.C_Z, z ≠ 0 → 3 ≤ hammingNorm z) :
    77 ≤ Fintype.card ι := by
  obtain ⟨x, r, h⟩ := isTransversalTCode_of_transversalT hT hNC hX hZ
  refine seventySeven_le_card h le_rfl fun u hu _ hu0 => ?_
  by_cases huZ : u ∈ C.C_Z
  · exact hZS u huZ hu0
  · by_contra hlt
    exact huZ (hZ u hu (by omega))

end TransversalT
