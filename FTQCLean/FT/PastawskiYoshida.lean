/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small
import FTQCLean.FT.BravyiKoenigTransversal

/-!
# Pastawski–Yoshida: transversal gates and partitions into correctable sets

A unitary *keeps supports* when conjugation by it and by its adjoint maps every operator
supported on a set `S` to one supported on `S` (`BravyiKoenig.KeepsSupport`). Transversal gates
and Pauli operators keep supports, and so do products and adjoints of such unitaries; in
particular every iterated group commutator of a transversal gate with Pauli operators does.

For such a unitary `V` supported on `T` and a Pauli operator `P` supported off a region `R`,
the commutator `V P V† P†` is supported on `T \ R`: on `supp P` because `V P V†` is, and on `T`
because `P V† P†` is. Iterating, the `D`-fold commutator of a transversal gate with logical
Pauli operators cleaned off regions `R₁, …, R_D` is supported on the complement of
`R₁ ∪ ⋯ ∪ R_D`, and if that complement is correctable it acts on the code as a scalar.

## Main results

* `BravyiKoenig.logicalLevel_of_keepsSupport`: if every logical Pauli operator can be cleaned off
  each of the regions `R₁, …, R_D` and `T \ (R₁ ∪ ⋯ ∪ R_D)` is correctable, every
  support-keeping logical unitary supported on `T` is at level `D` of the logical hierarchy.
* `BravyiKoenig.logicalLevel_transversal_of_correctsErasure`: for a stabilizer code, if
  `R₁, …, R_D` and the complement of their union are correctable, every transversal logical
  gate is at level `D`.
* `BravyiKoenig.logicalLevel_transversal_of_card_le`: **Pastawski–Yoshida** — every transversal
  logical gate of an `[[n, k, d]]` stabilizer code with `n ≤ (D + 1)(d - 1)` lies at level `D`
  of the logical Clifford hierarchy.
* `BravyiKoenig.fiveQubit_transversal_clifford`, `BravyiKoenig.steane_transversal_levelThree`,
  `BravyiKoenig.shor_transversal_levelFour`: every transversal logical gate of the `[[5, 1, 3]]`
  code is a logical Clifford gate, and those of the Steane `[[7, 1, 3]]` and Shor `[[9, 1, 3]]`
  codes lie at levels `3` and `4`.

Source: F. Pastawski and B. Yoshida, *Fault-tolerant logical gates in quantum error-correcting
codes*, Phys. Rev. A 91, 012305 (2015), arXiv:1408.1720, Theorem 2 and Corollary 1;
S. Bravyi and R. König, Phys. Rev. Lett. 110, 170503 (2013).
-/

open Matrix

namespace BravyiKoenig

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `V` keeps supports: conjugation by `V` and by `V†` maps every operator supported on `S` to
one supported on `S`. -/
def KeepsSupport (V : Op ι) : Prop :=
  ∀ (S : Finset ι) (A : Op ι), ManyBody.IsSupportedOn A S →
    ManyBody.IsSupportedOn (V * A * Vᴴ) S ∧ ManyBody.IsSupportedOn (Vᴴ * A * V) S

theorem KeepsSupport.conjTranspose {V : Op ι} (hV : KeepsSupport V) : KeepsSupport Vᴴ :=
  fun S A hA => by
    rw [Matrix.conjTranspose_conjTranspose]
    exact (hV S A hA).symm

theorem KeepsSupport.mul {V W : Op ι} (hV : KeepsSupport V) (hW : KeepsSupport W) :
    KeepsSupport (V * W) := fun S A hA => by
  constructor
  · have h := (hV S _ (hW S A hA).1).1
    rwa [Matrix.conjTranspose_mul, show V * W * A * (Wᴴ * Vᴴ) = V * (W * A * Wᴴ) * Vᴴ by
      simp only [Matrix.mul_assoc]]
  · have h := (hW S _ (hV S A hA).2).2
    rwa [Matrix.conjTranspose_mul, show Wᴴ * Vᴴ * A * (V * W) = Wᴴ * (Vᴴ * A * V) * W by
      simp only [Matrix.mul_assoc]]

/-- Pauli operators keep supports. -/
theorem keepsSupport_toMatrix (P : Pauli ι) : KeepsSupport (Pauli.toMatrix P) := fun S A hA => by
  refine ⟨isSupportedOn_toMatrix_mul_conjTranspose P hA, ?_⟩
  have h := isSupportedOn_toMatrix_mul_conjTranspose P⁻¹ hA
  rwa [← Pauli.conjTranspose_toMatrix, Matrix.conjTranspose_conjTranspose] at h

/-- Transversal gates keep supports. -/
theorem keepsSupport_piKron (u : ι → Matrix F2 F2 ℂ) (hu : ∀ i, u i * (u i)ᴴ = 1)
    (hu' : ∀ i, (u i)ᴴ * u i = 1) : KeepsSupport (piKronecker u) := fun _ _ hA =>
  ⟨(isLocal_piKron u hu hu').conj _ _ hA, (isLocal_piKron u hu hu').conj' _ _ hA⟩

theorem KeepsSupport.gcomm {V W : Op ι} (hV : KeepsSupport V) (hW : KeepsSupport W) :
    KeepsSupport (gcomm V W) :=
  ((hV.mul hW).mul hV.conjTranspose).mul hW.conjTranspose

/-- **The commutator of a support-keeping unitary with a Pauli operator.** If `V` keeps
supports and is supported on `T`, then `V P V† P†` is supported on `T ∩ supp P`. -/
theorem KeepsSupport.isSupportedOn_gcomm {V : Op ι} {T : Finset ι} (hV : KeepsSupport V)
    (hVT : ManyBody.IsSupportedOn V T) (P : Pauli ι) :
    ManyBody.IsSupportedOn (BravyiKoenig.gcomm V (Pauli.toMatrix P)) (T ∩ P.support) := by
  have hP := Pauli.isSupportedOn_toMatrix P
  refine ManyBody.IsSupportedOn.inter ?_ ?_
  · have h : BravyiKoenig.gcomm V (Pauli.toMatrix P) =
        V * (Pauli.toMatrix P * Vᴴ * (Pauli.toMatrix P)ᴴ) := by
      simp only [BravyiKoenig.gcomm, Matrix.mul_assoc]
    rw [h]
    exact hVT.mul (isSupportedOn_toMatrix_mul_conjTranspose P hVT.conjTranspose)
  · exact (hV _ _ hP).1.mul hP.conjTranspose

variable {Q : QCode (ι → F2)} {𝓟 : Set (Op ι)}

/-- The logical hierarchy depends only on the action on the code, for logical unitaries. -/
theorem logicalLevel_congr (h𝓟 : ∀ P ∈ 𝓟, IsLogical Q P) :
    ∀ (k : ℕ) {V V' : Op ι}, IsLogical Q V → IsLogical Q V' → EqOn Q V V' →
      LogicalLevel Q 𝓟 k V' → LogicalLevel Q 𝓟 k V
  | 0, _, _, _, _, h, hV => logicalLevel_zero_congr h hV
  | k + 1, _, _, hV, hV', h, hlev => fun P hP =>
    logicalLevel_congr h𝓟 k (hV.gcomm (h𝓟 P hP)) (hV'.gcomm (h𝓟 P hP))
      (eqOn_gcomm hV hV' (h𝓟 P hP) (h𝓟 P hP) h fun _ _ => rfl) (hlev P hP)

/-- The set `T \ R₁ \ ⋯ \ R_k`. -/
def removeAll (T : Finset ι) (Rs : List (Finset ι)) : Finset ι := Rs.foldl (· \ ·) T

omit [Fintype ι] in
theorem mem_removeAll {T : Finset ι} {Rs : List (Finset ι)} {i : ι} :
    i ∈ removeAll T Rs ↔ i ∈ T ∧ ∀ R ∈ Rs, i ∉ R := by
  induction Rs generalizing T with
  | nil => simp [removeAll]
  | cons R Rs ih =>
    change i ∈ removeAll (T \ R) Rs ↔ _
    rw [ih, Finset.mem_sdiff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- **The iterated commutator argument.** If every logical Pauli operator can be cleaned off each
region in the list `Rs`, and `T \ R₁ \ ⋯ \ R_k` is correctable, then every support-keeping
logical unitary supported on `T` is at level `k` of the logical hierarchy. -/
theorem logicalLevel_of_keepsSupport (h𝓟 : ∀ P ∈ 𝓟, IsLogical Q P) :
    ∀ (Rs : List (Finset ι)) (V : Op ι) (T : Finset ι), IsLogical Q V → KeepsSupport V →
      ManyBody.IsSupportedOn V T →
      (∀ R ∈ Rs, ∀ P ∈ 𝓟, ∃ P' : Pauli ι, Preserves Q (Pauli.toMatrix P') ∧
        EqOn Q P (Pauli.toMatrix P') ∧ Disjoint P'.support R) →
      QCode.Detects Q (ManyBody.supportedOperators (fun _ : ι => F2) (removeAll T Rs)) →
      LogicalLevel Q 𝓟 Rs.length V
  | [], V, T, hVl, _, hVT, _, hdet => exists_smul_of_detectable (hdet hVT) hVl.preserves
  | R :: Rs, V, T, hVl, hV, hVT, hclean, hdet => fun P hP => by
    obtain ⟨P', hP'p, hPP', hdisj⟩ := hclean R List.mem_cons_self P hP
    have hP'l : IsLogical Q (Pauli.toMatrix P') := ⟨Pauli.toMatrix_mem_unitaryGroup _, hP'p⟩
    refine logicalLevel_congr h𝓟 _ (hVl.gcomm (h𝓟 P hP)) (hVl.gcomm hP'l)
      (eqOn_gcomm hVl hVl (h𝓟 P hP) hP'l (fun _ _ => rfl) hPP') ?_
    refine logicalLevel_of_keepsSupport h𝓟 Rs _ (T \ R) (hVl.gcomm hP'l)
      (hV.gcomm (keepsSupport_toMatrix P')) ?_
      (fun R' hR' => hclean R' (List.mem_cons_of_mem R hR')) hdet
    refine (hV.isSupportedOn_gcomm hVT P').mono fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_sdiff.mpr ⟨h1, Finset.disjoint_left.mp hdisj h2⟩

section Stabilizer

variable {S : StabCode ι} {u : ι → Matrix F2 F2 ℂ}

/-- **Transversal gates and correctable regions.** For a stabilizer code, if the regions
`R₁, …, R_D` and the complement of their union are correctable, every transversal logical gate
is at level `D` of the logical hierarchy. -/
theorem logicalLevel_transversal_of_correctsErasure (hu : ∀ i, u i * (u i)ᴴ = 1)
    (hu' : ∀ i, (u i)ᴴ * u i = 1) (hUl : IsLogical S.codeSpace (piKronecker u))
    (Rs : List (Finset ι)) (hRs : ∀ R ∈ Rs, S.CorrectsErasure R)
    (hrest : S.CorrectsErasure (removeAll Finset.univ Rs)) :
    LogicalLevel S.codeSpace (logicalPaulis S) Rs.length (piKronecker u) := by
  refine logicalLevel_of_keepsSupport isLogical_of_mem_logicalPaulis Rs _ Finset.univ hUl
    (keepsSupport_piKron u hu hu') (ManyBody.isSupportedOn_univ _) ?_
    (detects_supportedOperators_iff.2 hrest)
  rintro R hR _ ⟨N, hN, rfl⟩
  obtain ⟨N', hN', heq, hd⟩ := exists_clean (hRs R hR) hN
  exact ⟨N', (isLogical_toMatrix hN').preserves, heq, hd⟩

/-- **Pastawski–Yoshida.** Every transversal logical gate of a stabilizer code of distance at
least `d` on `n ≤ (D + 1)(d - 1)` qubits lies at level `D` of the logical Clifford hierarchy. -/
theorem logicalLevel_transversal_of_card_le (hu : ∀ i, u i * (u i)ᴴ = 1)
    (hu' : ∀ i, (u i)ᴴ * u i = 1) (hUl : IsLogical S.codeSpace (piKronecker u)) {d : ℕ}
    (hd : S.DistGE d) (hd0 : 0 < d) (D : ℕ) (hn : Fintype.card ι ≤ (D + 1) * (d - 1)) :
    LogicalLevel S.codeSpace (logicalPaulis S) D (piKronecker u) := by
  set e := Fintype.equivFin ι
  set Rs := (List.range D).map fun j => block e ((j + 1) * (d - 1)) ((j + 2) * (d - 1))
  have hlen : Rs.length = D := by simp [Rs]
  rw [← hlen]
  refine logicalLevel_transversal_of_correctsErasure hu hu' hUl Rs (fun R hR => ?_) ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hR
    refine StabCode.correctsErasure_of_card_lt hd ((card_block_le e _ _).trans_lt ?_)
    rw [show (j + 2) * (d - 1) = (j + 1) * (d - 1) + (d - 1) by ring, Nat.add_sub_cancel_left]
    omega
  · refine StabCode.correctsErasure_of_card_lt hd
      ((Finset.card_le_card fun i hi => ?_).trans_lt
        ((card_block_le e 0 (d - 1)).trans_lt (by omega)))
    obtain ⟨-, hall⟩ := mem_removeAll.mp hi
    simp only [block, Finset.mem_filter, Finset.mem_univ, true_and, zero_le]
    by_contra hge
    push Not at hge
    have hlt : (e i).val < (D + 1) * (d - 1) := lt_of_lt_of_le (e i).isLt hn
    rcases Nat.eq_zero_or_pos (d - 1) with h0 | hpos
    · rw [h0, mul_zero] at hlt
      omega
    set k := (e i).val / (d - 1) with hk
    have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hkD : k < D + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hlt
    have h1 : k * (d - 1) ≤ (e i).val := Nat.div_mul_le_self _ _
    have h2 : (e i).val < k * (d - 1) + (d - 1) := Nat.lt_div_mul_add hpos
    refine hall (block e ((k - 1 + 1) * (d - 1)) ((k - 1 + 2) * (d - 1)))
      (List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), rfl⟩) ?_
    simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega, add_mul, one_mul]
    exact ⟨h1, h2⟩

end Stabilizer

/-! ### Examples -/

/-- **The `[[5, 1, 3]]` code has no transversal non-Clifford gate**: every transversal logical
gate acts on its code space as a logical Clifford gate (`5 ≤ 3 · 2`). -/
theorem fiveQubit_transversal_clifford {u : Fin 5 → Matrix F2 F2 ℂ}
    (hu : ∀ i, u i * (u i)ᴴ = 1) (hu' : ∀ i, (u i)ᴴ * u i = 1)
    (hUl : IsLogical FiveQubit513.cyclic.codeSpace (piKronecker u)) :
    LogicalLevel FiveQubit513.cyclic.codeSpace (logicalPaulis FiveQubit513.cyclic) 2
      (piKronecker u) :=
  logicalLevel_transversal_of_card_le hu hu' hUl FiveQubit513.distGE_cyclic (by norm_num) 2
    (by simp)

/-- Every transversal logical gate of the Steane `[[7, 1, 3]]` code lies at level `3` of the
logical Clifford hierarchy (`7 ≤ 4 · 2`). -/
theorem steane_transversal_levelThree {u : Fin 7 → Matrix F2 F2 ℂ}
    (hu : ∀ i, u i * (u i)ᴴ = 1) (hu' : ∀ i, (u i)ᴴ * u i = 1)
    (hUl : IsLogical Steane713.code.codeSpace (piKronecker u)) :
    LogicalLevel Steane713.code.codeSpace (logicalPaulis Steane713.code) 3 (piKronecker u) :=
  logicalLevel_transversal_of_card_le hu hu' hUl Steane713.distGE_code (by norm_num) 3
    (by simp)

/-- Every transversal logical gate of the Shor `[[9, 1, 3]]` code lies at level `4` of the
logical Clifford hierarchy (`9 ≤ 5 · 2`). -/
theorem shor_transversal_levelFour {u : Fin 3 × Fin 3 → Matrix F2 F2 ℂ}
    (hu : ∀ i, u i * (u i)ᴴ = 1) (hu' : ∀ i, (u i)ᴴ * u i = 1)
    (hUl : IsLogical Shor913.code.codeSpace (piKronecker u)) :
    LogicalLevel Shor913.code.codeSpace (logicalPaulis Shor913.code) 4 (piKronecker u) :=
  logicalLevel_transversal_of_card_le hu hu' hUl Shor913.distGE_code (by norm_num) 4
    (by simp)

end BravyiKoenig
