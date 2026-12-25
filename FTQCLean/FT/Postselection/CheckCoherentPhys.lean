/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckCoherent

/-!
# Coherent unitary noise at every location, with over-rotated `T` gates

The instance of `CheckCoherent.coherent_bound` for the `Z`-flagged `d = 3` check (Chan, Strikis,
Sun, Cai, arXiv:2609.17706 v3, Section 6, Figure 8). The locations `physLocs`, at each of the
14 fault positions of `FlaggedCertificate.layout`:
* one per CNOT of the layer before it, with its 15 two-qubit Pauli terms;
* one per other live qubit, with `X`, `Y`, `Z`;
* and on each data qubit, one more at `(true, 0)` (after the first `T` layer) and one at
  `(false, 16)` (before the last), with the single term `Z`: the over-rotation
  `T e^{iεZ}`, `e^{iεZ} = cos ε • 1 + i sin ε • Z`.
In all `M = 926` terms (`M_phys`).

`coherent_phys`: if every location operator `a ℓ • 1 + ∑ b ℓ k • P_k` is unitary and its
non-identity coefficients satisfy `‖b ℓ k‖ ≤ q` (for an over-rotation, `q ≥ |sin ε|`), and
`926 q ≤ 1`, then for every code vector `φ ⊥ m̄`, `|⟨φ, out⟩| ≤ e (926 q)³ ‖φ‖ ‖m̄‖`. The bound
`‖a ℓ‖ ≤ 1` follows from unitarity (`norm_a_le`: `a ℓ` is the normalized trace, and the
diagonal entries of a unitary have modulus at most 1).

Limits: every location operator is taken in the span of the identity and its Pauli terms (true
for any operator on the qubits of the location, by completeness of the Pauli basis, not proved
here); noise after each layer, not inside the measurements; one round; exact magic input;
uniform `T` layers (see `FlaggedCertificate`, "The `T` convention"); normalized against `‖m̄‖`.
-/

open Matrix hiding vec
open Finset Pauli Cultivation ColorCode2D CheckCircuit FlaggedCertificate CheckFlagged
  CheckFlaggedBound CheckCoherent CheckOverRotation

namespace CheckCoherentPhys

/-- The locations: position, qubits, and whether it is an over-rotation (`Z` only). -/
def physLocs : List ((Bool × ℕ) × List ℕ × Bool) :=
  (layout.flatMap fun (p, gs) => gs.map (fun g => (p, [g.1, g.2], false)) ++
    (((List.range 15).filter fun q => (p ≠ (true, 0) ∨ (q ≠ 4 ∧ q ≠ 9)) ∧
      gs.all fun g => g.1 ≠ q ∧ g.2 ≠ q).map fun q => (p, [q], false))) ++
  ([6, 3, 10, 0, 12, 8, 13].map fun q => ((true, 0), [q], true)) ++
  ([6, 3, 10, 0, 12, 8, 13].map fun q => ((false, 16), [q], true))

/-- The number of locations. -/
abbrev Lp : ℕ := physLocs.length

/-- The position of a location. -/
def posP (ℓ : Fin Lp) : Bool × ℕ := (physLocs.get ℓ).1

/-- The terms of a location, from the masks: on its qubits, or `Z` for an over-rotation. -/
def sel (ℓ : Fin Lp) (x z : ℕ) : Bool :=
  let qs := (physLocs.get ℓ).2.1
  if (physLocs.get ℓ).2.2 then x == 0 && qs.any (fun q => z == 1 <<< q)
  else (x ||| z) &&& (32767 ^^^ qs.foldl (fun m q => m ||| (1 <<< q)) 0) == 0

/-- The fault terms of a location. -/
def tmP (ℓ : Fin Lp) : Finset (Fin N) :=
  univ.filter fun k => (raw k).1 = posP ℓ ∧ sel ℓ (raw k).2.1 (raw k).2.2 = true

theorem htm : ∀ ℓ, ∀ k ∈ tmP ℓ, (fault k).1 = posP ℓ := fun _ _ hk => (mem_filter.1 hk).2.1

theorem hpos : ∀ ℓ, (posP ℓ).2 ≤ 16 := by decide +kernel

theorem M_phys : M tmP = 926 := by decide +kernel

theorem symp_ne : ∀ k : Fin N, (fault k).2.toSymp ≠ 0 := by decide +kernel

/-- The diagonal entries of a unitary have modulus at most 1. -/
theorem norm_diag_le {U : CheckFlagged.Op} (hU : U ∈ unitaryGroup _ ℂ) (i : Fin 15 → F2) :
    ‖U i i‖ ≤ 1 := by
  have h := congrFun (congrFun ((mem_unitaryGroup_iff').1 hU) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have e : ∀ j, (star U) i j * U j i = ((‖U j i‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Matrix.star_apply, RCLike.star_def, Complex.conj_mul']; push_cast; rfl
  simp only [e] at h
  have hs : ∑ j, ‖U j i‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [single_le_sum (f := fun j => ‖U j i‖ ^ 2) (fun _ _ => by positivity) (mem_univ i),
    norm_nonneg (U i i)]

/-- **The identity coefficient of a unitary location operator has modulus at most 1.** -/
theorem norm_a_le (a : Fin Lp → ℂ) (b : Fin Lp → Fin N → ℂ) (ℓ : Fin Lp)
    (hU : Uop tmP a b ℓ ∈ unitaryGroup _ ℂ) : ‖a ℓ‖ ≤ 1 := by
  have htr : (Uop tmP a b ℓ).trace = a ℓ * 2 ^ 15 := by
    simp only [Uop, trace_add, trace_smul, trace_one, trace_sum, trace_toMatrix, symp_ne,
      ↓reduceIte, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul]
    simp only [mul_zero, sum_const_zero, add_zero]; push_cast; ring
  have h1 : ‖(Uop tmP a b ℓ).trace‖ ≤ 2 ^ 15 := by
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_diag_le hU i).trans ?_)
    norm_num
  rw [htr, norm_mul] at h1
  norm_num at h1
  linarith

/-- **Coherent unitary noise at every location of the `Z`-flagged `d = 3` check, with
over-rotated `T` gates: wrong magic is `O(q³)`.** Every location operator
`a ℓ • 1 + ∑_{k ∈ tmP ℓ} b ℓ k • P_k` unitary, every non-identity coefficient `‖b ℓ k‖ ≤ q`
(for the 14 over-rotations `e^{iεZ}`: `q ≥ |sin ε|`), and `926 q ≤ 1`: for every code vector
`φ ⊥ m̄`, the accepted output has `|⟨φ, out⟩| ≤ e (926 q)³ ‖φ‖ ‖m̄‖`. -/
theorem coherent_phys (a : Fin Lp → ℂ) (b : Fin Lp → Fin N → ℂ)
    (hU : ∀ ℓ, Uop tmP a b ℓ ∈ unitaryGroup _ ℂ) {q : ℝ} (hb : ∀ ℓ k, ‖b ℓ k‖ ≤ q) (hq0 : 0 ≤ q)
    (hq : 926 * q ≤ 1) {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ tri7.toStabCode.codeSpace)
    (hφm : star φ ⬝ᵥ mag = 0) :
    ‖star φ ⬝ᵥ outL (circ posP (Uop tmP a b))‖ ≤
      Real.exp 1 * (926 * q) ^ 3 * Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag) := by
  have h := coherent_bound a b htm hpos (fun ℓ => norm_a_le a b ℓ (hU ℓ)) hb hq0
    (by rw [M_phys]; norm_num) (by rw [M_phys]; exact_mod_cast hq) hφ hφm
  rwa [M_phys, Nat.cast_ofNat] at h

end CheckCoherentPhys
