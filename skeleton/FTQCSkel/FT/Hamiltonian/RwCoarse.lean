/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.RwSupport

/-!
# Lemma 15.7 in Gram form with operators on the union of the bad leaves

For two fault paths of the scheduled tower with injection whose level-`0` bad sets are leaves,
the decoded Gram form of their fault runs at the logical record `κ` is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`, with `X_i` and `Y_i` on the union `S` of the bad leaves of the
two paths. The form with `X_i` on the bad leaves of the first path and `Y_i` on those of the
second is not claimed: it does not follow from support and covariance.

Let `B κ` be the Gram matrix of the runs (`QHam.gBW`) and `B̂ a = ∑_κ χ_a(κ) B κ`.
* `B̂ a = 0` for a dead character (`QHam.sum_chiR_gBW_dead`).
* For a live `a` with Heisenberg operator `W_a`, the product `Z_a = B̂ a W_a` acts on `S`: the
  frames off `S` multiply `B̂ a` and `W_a` by the same sign.
* The live characters form a group on which `a ↦ W_a` is multiplicative. If `W_c` commutes
  with the Pauli operators on `S`, then `W_c B κ = χ_c(κ) B κ` (support), so `Z_{a + c} = Z_a`.
* Averaging over the Pauli operators `Q` on `S` kills the Pauli operators that are not trivial
  on `S`. Hence the map `E ↦ ∑_{a live} ∑_Q Z_a (W_a Q W_a) E Qᴴ`, suitably normalized, sends
  `W_b` to `Z_b W_b = B̂ b` for every live `b`, and by Fourier inversion `gR κ' κ` to `B κ`.

## Main statements

* `QHam.heisR_add`: the raw Heisenberg operators are multiplicative on the live characters.
* `QHam.isLocalMat_sum_chiR_gBW_mul_heisR`: `B̂ a W_a` acts on the union of the bad leaves.
* `QHam.gram_coarse_rw`: the Gram form with operators on the union of the bad leaves.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

-- SKEL unit=g15.rw_coarse size=S route=sum_chiR_gR three times, with W_a gR κ = χ_a(κ) gR κ
-- from kraus_eq_zero_of_eigen
/-- **The raw Heisenberg operators are multiplicative on the live characters.** -/
theorem heisR_add (κ' a b : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none) :
    heisR A M F κ' (a + b) = heisR A M F κ' a * heisR A M F κ' b := by
  sorry

-- SKEL unit=g15.rw_coarse size=M route=the frames of isLocalMat_sum_gBW give B̂ a the sign
-- χ_a(t); the ideal runs give W_a the same sign; isLocalMat_of_pauli
/-- **The Fourier coefficient of a live character, times its Heisenberg operator, acts on the
union of the bad leaves.** -/
theorem isLocalMat_sum_chiR_gBW_mul_heisR (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') (a : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none) :
    IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ')
      ((∑ κ, (chiR a κ : ℂ) • gBW A M F κ' n N N' κ) * heisR A M F κ' a) := by
  sorry

-- SKEL unit=g15.rw_coarse size=L route=Z_a constant on the classes of the characters off S
-- (heisR_mul_gBW_of_commute), the Pauli average on S, Fourier inversion eq_of_chiR_smul
/-- **Lemma 15.7 in Gram form for leaf-faulty runs** (operators on the union of the bad
leaves). For two fault paths of the level `n` whose level-`0` bad sets are leaves, there are
operators `X_i`, `Y_i` on the raw qubits of the union of their bad leaves such that, for all raw
inputs and logical records, the decoded Gram form of the runs is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. -/
theorem gram_coarse_rw (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    ∃ (m : ℕ) (X Y : Fin m → Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ),
      (∀ i, IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ') (X i)) ∧
      (∀ i, IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ') (Y i)) ∧
      ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ =
          ∑ i, star (X i *ᵥ ψ) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y i *ᵥ φ)) := by
  sorry

end QHam
