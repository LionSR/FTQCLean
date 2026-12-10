/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagShorCircuits

/-!
# The two-ancilla flag circuit on checks of weight at most four tolerates any number of faults

The flagged circuit of Chao and Reichardt (`FlagCircuit`: one syndrome ancilla, one flag ancilla,
flag gates after the first and before the last controlled gate) is a `1`-flag gadget for every
check weight. For checks of weight at most four it is a **`t`-flag gadget for every `t`**: any
`s` faults that leave the flag trivial leave a data error of weight at most `s` up to the measured
Pauli (`FlagCircuit.flagGadget_isTFlag_of_le_four`). For `s ≤ 3` this is a finite statement; for
`s ≥ 4` it is trivial, as the error lies on at most four qubits. The flagged errors are kept exact
(`FlagCircuit.flaggedErrors`: the data errors of the fault configurations with a given number of
faulty locations and a given flag). Combined with the block-restart protocol of
`FTQCLean.FT.FlagShorEC`, every code with checks of weight at most four whose flagged errors are
distinguishable for `t` faults has fault-tolerant flag error correction for `t` faults with two
ancillas per check (`flagCircuitShorEC_isFTEC_weightFour`).

A computer search (not part of the proof) shows that the circuit is not a `2`-flag gadget for
five gates: for an `X`-type check, an `X` fault on the syndrome ancilla together with a `Z` fault
on the data qubit after gate `1`, and an `X` fault on the syndrome ancilla after gate `3`, leave
the flag trivial and a data error of weight three up to the check.

The proof reduces the bound to a finite statement about which gates carry an ancilla `X` fault,
which locations are faulty and the flag-ancilla faults (`FlagCircuit.core_three`), checked by
`decide` for each number of gates up to four.

Source: the flagged circuit of R. Chao, B. W. Reichardt, *Quantum error correction with only two
extra qubits*, Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329; `t`-flag circuits after
C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary distance
codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

namespace FlagCircuit

/-- One or zero, as the number of faulty locations among two components. -/
def nz2 (a b : F2) : ℕ := if a = 0 ∧ b = 0 then 0 else 1

/-- The hook pattern of the ancilla `X` faults `kx` on the controlled gates and `c0`, `c1` after
the two flag gates. -/
def hookPatOf (w : ℕ) (kx : Fin w → F2) (c0 c1 : F2) : Fin w → F2 :=
  ∑ k : Fin w, kx k • tailPat w k + c0 • tailPat w 0 + c1 • tailPat w (w - 2)

/-- The flag of the ancilla `X` faults and the flag-ancilla faults. -/
def flagOf (w : ℕ) (kx : Fin w → F2) (c0 f0 f1 pF fF : F2) : F2 :=
  pF + ∑ k : Fin w, (if 1 ≤ k.val ∧ k.val + 2 ≤ w then kx k else 0) + c0 + f0 + f1 + fF

/-- **Combinatorial core of the fault bound** for at most three faults and at most four
gates. -/
theorem core_three (w : ℕ) (hw : w ≤ 4) : ∀ (S : Finset (Fin w)) (kx : Fin w → F2)
    (c0 c1 f0 f1 pF fF : F2), (∀ k, kx k ≠ 0 → k ∈ S) →
    S.card + nz2 c0 f0 + nz2 c1 f1 + nz2 pF 0 + nz2 fF 0 ≤ 3 →
    flagOf w kx c0 f0 f1 pF fF = 0 →
    ∃ a : F2, ((univ.filter fun k => hookPatOf w kx c0 c1 k + a ≠ 0) \ S).card ≤
      nz2 c0 f0 + nz2 c1 f1 + nz2 pF 0 + nz2 fF 0 := by
  interval_cases w <;> decide +kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} (C : FlagCircuit ι w)

/-- The data errors left by the faults with `v` faulty locations and flag value `c`. -/
def flaggedErrors : F2 → ℕ → Set (Symp ι F2) :=
  fun c v => {h | ∃ φ : FlagFaults w, φ.count = v ∧ φ.flag = c ∧
    h = push C.pos (mask (hookPat φ) C.ctrl + φ.gateData)}

omit [Fintype ι] [DecidableEq ι] in
theorem nz2_le_hammingNorm (a b c d : F2) :
    nz2 b 0 + nz2 d 0 ≤ hammingNorm ![a, b, c, d] := by
  revert a b c d; decide

omit [Fintype ι] [DecidableEq ι] in
theorem support_mask_add_subset (q : Fin w → F2) (v g : Symp (Fin w) F2) :
    Symp.support (mask q v + g) ⊆ (univ.filter fun k => q k ≠ 0) ∪ Symp.support g := by
  intro k hk
  by_contra hn
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    not_not] at hn
  obtain ⟨hq, hg⟩ := hn
  rw [Symp.notMem_support] at hg
  rw [Symp.mem_support] at hk
  apply hk.elim <;> intro h <;> apply h
  · simp only [Pi.add_apply, mask, Symp.mk, hg.1, add_zero]
    simp [hq]
  · simp only [Pi.add_apply, mask, Symp.mk, hg.2, add_zero]
    simp [hq]

/-- The location count of the two flag gates bounds the faults on them. -/
theorem nz2_cnot_le (φ : FlagFaults w) :
    nz2 (Symp.x φ.cnotA 0) (Symp.x φ.cnotF 0) + nz2 (Symp.x φ.cnotA 1) (Symp.x φ.cnotF 1) ≤
      (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := by
  have hsub : (univ.filter fun c : Fin 2 => ¬(Symp.x φ.cnotA c = 0 ∧ Symp.x φ.cnotF c = 0)) ⊆
      Symp.support φ.cnotA ∪ Symp.support φ.cnotF := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hc
    rcases hc with h | h
    · exact Finset.mem_union_left _ (Symp.mem_support.2 (Or.inl h))
    · exact Finset.mem_union_right _ (Symp.mem_support.2 (Or.inl h))
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  rw [Finset.card_filter, Fin.sum_univ_two]
  simp only [nz2]
  split_ifs <;> simp_all

omit [Fintype ι] [DecidableEq ι] in
theorem weight_le_card (v : Symp (Fin w) F2) : Symp.weight v ≤ w := by
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_fin]

/-- **The two-ancilla circuit is a `t`-flag gadget for at most four gates**, for every `t`:
`s` faults that do not raise the flag leave a data error of weight at most `s` up to the
measured Pauli. -/
theorem flagGadget_isTFlag_of_le_four (hw : w ≤ 4) (t : ℕ) :
    C.flagGadget.IsTFlag C.pauli t C.flaggedErrors where
  zero e φ h0 := C.gadget_isFlagStep.zero e φ h0
  unflagged e φ _ hfl := by
    change φ.flag = 0 at hfl
    by_cases h4 : 4 ≤ φ.count
    · refine ⟨0, push C.pos (mask (hookPat φ) C.ctrl + φ.gateData), ?_, ?_⟩
      · change Symp.weight _ ≤ φ.count
        exact (weight_push_le _ _).trans ((weight_le_card _).trans (hw.trans h4))
      · rw [zero_smul, add_zero]
        rfl
    set S := Symp.support φ.gateA ∪ Symp.support φ.gateData with hS
    have hcount : φ.count = hammingNorm ![φ.prepA, φ.prepF, φ.flipA, φ.flipF] + S.card +
        (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := rfl
    have h1 := nz2_le_hammingNorm φ.prepA φ.prepF φ.flipA φ.flipF
    have h3 := nz2_cnot_le φ
    have hkx : ∀ k, Symp.x φ.gateA k ≠ 0 → k ∈ S := fun k hk =>
      Finset.mem_union_left _ (Symp.mem_support.2 (Or.inl hk))
    obtain ⟨a, ha⟩ := core_three w hw S (fun k => Symp.x φ.gateA k) (Symp.x φ.cnotA 0)
      (Symp.x φ.cnotA 1) (Symp.x φ.cnotF 0) (Symp.x φ.cnotF 1) φ.prepF φ.flipF hkx
      (by omega) hfl
    refine ⟨a, push C.pos (mask (hookPat φ + fun _ => a) C.ctrl + φ.gateData), ?_, ?_⟩
    · refine (weight_push_le _ _).trans ?_
      have hsub := support_mask_add_subset (hookPat φ + fun _ => a) C.ctrl φ.gateData
      have hgD : Symp.support φ.gateData ⊆ S := Finset.subset_union_right
      have hsub' : Symp.support (mask (hookPat φ + fun _ => a) C.ctrl + φ.gateData) ⊆
          ((univ.filter fun k => hookPatOf w (fun k => Symp.x φ.gateA k) (Symp.x φ.cnotA 0)
            (Symp.x φ.cnotA 1) k + a ≠ 0) \ S) ∪ S := by
        intro k hk
        rcases Finset.mem_union.1 (hsub hk) with h | h
        · by_cases hkS : k ∈ S
          · exact Finset.mem_union_right _ hkS
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h, hkS⟩)
        · exact Finset.mem_union_right _ (hgD h)
      have := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
      change Symp.weight _ ≤ φ.count
      unfold Symp.weight
      omega
    · change C.dataOut e φ = _
      rw [dataOut, mask_add_left, mask_const, pauli, map_add, map_add, map_add, map_smul]
      f2_abel
  flagged e φ _ hfl := ⟨0, push C.pos (mask (hookPat φ) C.ctrl + φ.gateData),
    ⟨φ, rfl, rfl, rfl⟩, by rw [zero_smul, add_zero]; rfl⟩

/-- In particular, a `2`-flag gadget. -/
theorem flagGadget_isTFlag_two (hw : w ≤ 4) : C.flagGadget.IsTFlag C.pauli 2 C.flaggedErrors :=
  C.flagGadget_isTFlag_of_le_four hw 2

end FlagCircuit

/-! ### The protocol -/

section Faults

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)} {m : ℕ}
  {wd : ℕ → ℕ}

/-- The exact flagged error sets of the two-ancilla circuits of generators `0, …, m - 1`. -/
def circuitFlagged (m : ℕ) (C : (j : ℕ) → FlagCircuit ι (wd j)) :
    ℕ → F2 → ℕ → Set (Symp ι F2) :=
  fun j c v => if j < m then (C j).flaggedErrors c v else ∅

/-- **Flag error correction with two ancillas per check for `t` faults**: for every code whose
generators are measured by two-ancilla circuits on at most four gates and whose flagged errors are
distinguishable for `t` faults, the block-restart flag protocol with `N ≥ (t + 1)²` rounds per
block and `B ≥ t + 1` blocks satisfies ECRP and ECCP for `t` faults. -/
theorem flagCircuitShorEC_isFTEC_weightFour (hV : V ≤ Symp.dual V)
    (C : (j : ℕ) → FlagCircuit ι (wd j))
    (hM : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = V)
    (hw : ∀ j < m, wd j ≤ 4) {t : ℕ} (hH : FlagDistinguishable V (circuitFlagged m C) t)
    {N B : ℕ} (hN : (t + 1) * (t + 1) ≤ N) (hB : t + 1 ≤ B) :
    (flagShorEC (fun j => (C j).flagGadget) m (fun j => (C j).pauli) (circuitFlagged m C)
      t N B).IsFTEC V t := by
  refine flagShorEC_isFTEC hV hM (fun j hj => ?_) hH hN hB
  have : (circuitFlagged m C j : F2 → ℕ → Set (Symp ι F2)) = (C j).flaggedErrors := by
    funext _ _
    simp [circuitFlagged, hj]
  rw [this]
  exact (C j).flagGadget_isTFlag_of_le_four (hw j hj) t

end Faults

end PauliFrame
