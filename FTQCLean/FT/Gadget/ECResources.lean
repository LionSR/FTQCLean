/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Cat.CatPhaseNoise
import FTQCLean.FT.Gadget.Hilbert.ShorEC

/-!
# The number of gates on the data in Shor, Steane and Knill error correction

The three fault-tolerant error-correction gadgets of the library are circuits with explicit
locations: `steaneCircuit`, `knillCircuit` and `shorCircuit`. This file counts, for each of them,
the gates that couple the data block to an ancilla. On a block of `n` qubits these are

* `n` gates for Knill error correction (one transversal controlled-NOT),
* `2 n` gates for Steane error correction (two transversal controlled-NOTs),
* `N m w` gates for Shor error correction with `N` rounds of measurements of `m` generators by
  cat states of `w` qubits; this is at least `2 n N` whenever the measured generators detect every
  one-qubit error, since then at least two of them act on each qubit.

The ancillas are, in the same order: one entangled state of two code blocks; one encoded `|0⟩`
and one encoded `|+⟩`, each prepared by a preparation gadget of the code; and cat states, whose
size is only bounded below by the weight of the generator
(`PauliFrame.CatCircuit.weight_pauli_le`, attained by `PauliFrame.CatCircuit.ofSupport`).

## Main definitions

* `LocGadget.couplings G D`: the number of locations of the circuit `G` that act on qubits
  of `D` and on qubits outside `D`.

## Main statements

* `ECResources.couplings_knillCircuit`, `ECResources.couplings_steaneCircuit`,
  `ECResources.couplings_shorCircuit`: the three counts.
* `ECResources.two_mul_card_le_sum_weight`: generators that detect every one-qubit error have total
  weight at least `2 n`.
* `ECResources.couplings_knill_lt_steane_le_shor`: the order of the three gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 12.5.1 and Figure 12.15, pp. 221-222.
-/

open Finset Matrix PauliFrame

namespace PauliFrame

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A cat-state measurement of a generator of weight `w` needs at least `w` cat qubits. -/
theorem CatCircuit.weight_pauli_le (C : CatCircuit ι κ) :
    Symp.weight C.pauli ≤ Fintype.card κ :=
  (weight_push_le C.pos C.ctrl).trans (card_le_univ _)

end PauliFrame

namespace LocGadget

section Count

variable {Q Loc W : Type*} [Fintype Q] [DecidableEq Q] [Fintype Loc] [AddCommMonoid W]
  [Module ℂ W]

/-- The number of locations of a circuit that act jointly on qubits of `D` (the data block) and
on qubits outside `D` (ancilla qubits). -/
def couplings (G : LocGadget Q Loc W) (D : Finset Q) : ℕ :=
  ∑ l, if ¬ Disjoint (G.supp l) D ∧ ¬ G.supp l ⊆ D then 1 else 0

/-- The number of couplings is the cardinality of the set of coupling locations. -/
theorem couplings_eq_card (G : LocGadget Q Loc W) (D : Finset Q) :
    G.couplings D = #{l | ¬ Disjoint (G.supp l) D ∧ ¬ G.supp l ⊆ D} := by
  rw [couplings, card_filter]

end Count

end LocGadget

namespace ECResources

open PauliFrame.ECCircuit PauliFrame.AncCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The data block of the circuits on `Fin 3 × ι`: block `0`. -/
def dataBlock (ι : Type*) [Fintype ι] : Finset (Fin 3 × ι) := {0} ×ˢ univ

omit [DecidableEq ι] in
theorem mem_dataBlock {p : Fin 3 × ι} : p ∈ dataBlock ι ↔ p.1 = 0 := by
  rw [dataBlock, mem_product, mem_singleton]
  exact and_iff_left (mem_univ _)

omit [DecidableEq ι] in
/-- A location on other blocks does not touch the data. -/
theorem disjoint_dataBlock {T : Finset (Fin 3 × ι)} (h : ∀ p ∈ T, p.1 ≠ 0) :
    Disjoint T (dataBlock ι) :=
  disjoint_left.2 fun p hp hp' ↦ h p hp (mem_dataBlock.1 hp')

/-- A two-qubit gate between the data and an ancilla block is a coupling. -/
theorem coupling_pair {b : Fin 3} (hb : b ≠ 0) (i : ι) :
    ¬ Disjoint ({(0, i), (b, i)} : Finset (Fin 3 × ι)) (dataBlock ι) ∧
      ¬ ({(0, i), (b, i)} : Finset (Fin 3 × ι)) ⊆ dataBlock ι := by
  constructor
  · rw [not_disjoint_iff]
    exact ⟨(0, i), by simp, mem_dataBlock.2 rfl⟩
  · intro h
    exact hb (mem_dataBlock.1 (h (by simp : (b, i) ∈ ({(0, i), (b, i)} : Finset (Fin 3 × ι)))))

/-- **Steane error correction uses `2 n` gates on the data** (Gottesman, Section 12.5.1,
p. 221): the two transversal controlled-NOT gates, whatever the two ancilla preparations are. -/
theorem couplings_steaneCircuit {L0 Lp ρX ρZ : Type*} [Fintype L0] [Fintype Lp]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (δX : (ρX → F2) → ι → F2)
    (δZ : (ρZ → F2) → ι → F2) (P0 : LocGadget ι L0 ((ι → F2) → ℂ))
    (Pp : LocGadget ι Lp ((ι → F2) → ℂ)) (mA mB : ι → F2) :
    (steaneCircuit HX HZ δX δZ P0 Pp mA mB).couplings (dataBlock ι) = 2 * Fintype.card ι := by
  have hs : (steaneCircuit HX HZ δX δZ P0 Pp mA mB).supp = steaneSupp P0 Pp := rfl
  rw [LocGadget.couplings, hs]
  simp only [Fintype.sum_sum_type]
  have h0 : ∀ l, Disjoint (steaneSupp P0 Pp (Sum.inl (Sum.inl l))) (dataBlock ι) := fun l ↦
    disjoint_dataBlock fun p hp ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hp
      exact one_ne_zero
  have hp : ∀ l, Disjoint (steaneSupp P0 Pp (Sum.inl (Sum.inr l))) (dataBlock ι) := fun l ↦
    disjoint_dataBlock fun p hp ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hp
      exact (by decide : (2 : Fin 3) ≠ 0)
  have h1 : ∀ i : ι, Disjoint (steaneSupp P0 Pp (Sum.inr (Sum.inr (Sum.inl i)))) (dataBlock ι) :=
    fun i ↦ disjoint_dataBlock fun p hp ↦ by
      rw [mem_singleton.1 hp]
      exact one_ne_zero
  have h2 : ∀ i : ι, Disjoint (steaneSupp P0 Pp
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) (dataBlock ι) :=
    fun i ↦ disjoint_dataBlock fun p hp ↦ by
      rw [mem_singleton.1 hp]
      exact (by decide : (2 : Fin 3) ≠ 0)
  have h3 : ∀ i : ι, steaneSupp P0 Pp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) ⊆
      dataBlock ι := fun i ↦ singleton_subset_iff.2 (mem_dataBlock.2 rfl)
  have g1 : ∀ i : ι, ¬ Disjoint (steaneSupp P0 Pp (Sum.inr (Sum.inl i))) (dataBlock ι) ∧
      ¬ steaneSupp P0 Pp (Sum.inr (Sum.inl i)) ⊆ dataBlock ι := coupling_pair one_ne_zero
  have g2 : ∀ i : ι, ¬ Disjoint (steaneSupp P0 Pp (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
      (dataBlock ι) ∧ ¬ steaneSupp P0 Pp (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) ⊆
        dataBlock ι := coupling_pair (by decide : (2 : Fin 3) ≠ 0)
  simp only [h0, hp, h1, h2, h3, g1, g2, not_true_eq_false, false_and, and_false, not_false_eq_true,
    and_self, ↓reduceIte, sum_const_zero, sum_const, card_univ, smul_eq_mul]
  omega

/-- **Knill error correction uses `n` gates on the data** (Gottesman, Section 12.5.1, p. 221):
the transversal controlled-NOT gate of the Bell measurement, whatever the preparation of the
entangled ancilla is. -/
theorem couplings_knillCircuit {Lb κ' : Type*} [Fintype Lb]
    (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)) (mx mz : ι → F2) :
    (knillCircuit M δ Pb mx mz).couplings (dataBlock ι) = Fintype.card ι := by
  have hs : (knillCircuit M δ Pb mx mz).supp = knillSupp Pb := rfl
  rw [LocGadget.couplings, hs]
  simp only [Fintype.sum_sum_type]
  have hb : ∀ l, Disjoint (knillSupp Pb (Sum.inl l)) (dataBlock ι) := fun l ↦
    disjoint_dataBlock fun p hp ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hp
      exact Fin.succ_ne_zero _
  have g1 : ∀ i : ι, ¬ Disjoint (knillSupp Pb (Sum.inr (Sum.inl i))) (dataBlock ι) ∧
      ¬ knillSupp Pb (Sum.inr (Sum.inl i)) ⊆ dataBlock ι := coupling_pair one_ne_zero
  have h1 : ∀ i : ι, knillSupp Pb (Sum.inr (Sum.inr (Sum.inl i))) ⊆ dataBlock ι := fun i ↦
    singleton_subset_iff.2 (mem_dataBlock.2 rfl)
  have h2 : ∀ i : ι, Disjoint (knillSupp Pb (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
      (dataBlock ι) := fun i ↦ disjoint_dataBlock fun p hp ↦ by
    rw [mem_singleton.1 hp]
    exact one_ne_zero
  have h3 : ∀ i : ι, Disjoint (knillSupp Pb (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
      (dataBlock ι) := fun i ↦ disjoint_dataBlock fun p hp ↦ by
    rw [mem_singleton.1 hp]
    exact (by decide : (2 : Fin 3) ≠ 0)
  simp only [hb, g1, h1, h2, h3, not_true_eq_false, false_and, and_false, not_false_eq_true,
    and_self, ↓reduceIte, sum_const_zero, sum_const, card_univ, smul_eq_mul]
  omega

section Shor

variable {κ Lc : Type*} [Fintype κ] [DecidableEq κ] [Fintype Lc]

/-- The data block of a circuit on `ι ⊕ κ`, with `κ` the ancilla qubits. -/
def dataSum (ι κ : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq κ] : Finset (ι ⊕ κ) :=
  univ.image Sum.inl

/-- The couplings of circuits in a row add up. -/
theorem couplings_seqGadget {Q L : Type*} [Fintype Q] [DecidableEq Q] [Fintype L]
    (G : ℕ → LocGadget Q L (Matrix (ι → F2) (ι → F2) ℂ)) (D : Finset Q) :
    ∀ n, (seqGadget G n).couplings D = ∑ j ∈ range n, (G j).couplings D
  | 0 => by
    rw [range_zero, sum_empty]
    exact Fintype.sum_empty (ι := PEmpty) _
  | n + 1 => by
    rw [sum_range_succ, ← couplings_seqGadget G D n]
    exact Fintype.sum_sum_type (α₁ := SeqLoc L n) (α₂ := L) _

/-- One cat-state measurement uses one gate on the data for each cat qubit. -/
theorem couplings_stepGadget (L : CtrlLayer ι κ) (pos : κ → ι)
    (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (r : κ → F2) :
    (stepGadget L pos Pc r).couplings (dataSum ι κ) = Fintype.card κ := by
  have hs : (stepGadget L pos Pc r).supp = stepSupp Pc pos := rfl
  rw [LocGadget.couplings, hs]
  simp only [Fintype.sum_sum_type]
  have hc : ∀ l, Disjoint (stepSupp Pc pos (Sum.inl l)) (dataSum ι κ) := fun l ↦
    disjoint_left.2 fun p hp hp' ↦ by
      obtain ⟨k, -, rfl⟩ := mem_image.1 hp
      obtain ⟨i, -, hi⟩ := mem_image.1 hp'
      exact Sum.inl_ne_inr hi
  have hm : ∀ k, Disjoint (stepSupp Pc pos (Sum.inr (Sum.inr k))) (dataSum ι κ) := fun k ↦
    disjoint_left.2 fun p hp hp' ↦ by
      rw [mem_singleton.1 hp] at hp'
      obtain ⟨i, -, hi⟩ := mem_image.1 hp'
      exact Sum.inl_ne_inr hi
  have hg : ∀ k, ¬ Disjoint (stepSupp Pc pos (Sum.inr (Sum.inl k))) (dataSum ι κ) ∧
      ¬ stepSupp Pc pos (Sum.inr (Sum.inl k)) ⊆ dataSum ι κ := by
    intro k
    constructor
    · rw [not_disjoint_iff]
      exact ⟨Sum.inl (pos k), mem_insert_self _ _, mem_image_of_mem _ (mem_univ _)⟩
    · intro h
      obtain ⟨i, -, hi⟩ := mem_image.1 (h (mem_insert_of_mem (mem_singleton_self (Sum.inr k))))
      exact Sum.inl_ne_inr hi
  simp only [hc, hm, hg, not_true_eq_false, false_and, not_false_eq_true, and_self, ↓reduceIte,
    sum_const_zero, sum_const, card_univ, smul_eq_mul]
  omega

/-- **The number of gates on the data in Shor error correction** (Gottesman, Section 12.5.1,
p. 221): `N` rounds of cat-state measurements of `m` generators with cat states of `w` qubits
use `N m w` gates between the data and the cat states. -/
theorem couplings_shorCircuit (L : ℕ → CtrlLayer ι κ) (C : ℕ → CatCircuit ι κ)
    (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (m : ℕ) (δ : (Fin m → F2) → Symp ι F2) (t N : ℕ)
    (ρ : ℕ → ℕ → κ → F2) :
    (shorCircuit L C Pc m δ t N ρ).couplings (dataSum ι κ) = N * (m * Fintype.card κ) := by
  have h1 : (shorCircuit L C Pc m δ t N ρ).couplings (dataSum ι κ) =
      (seqGadget (fun i ↦ roundGadget L C Pc m (ρ i)) N).couplings (dataSum ι κ) +
        (corrGadget (κ := κ) (δ (agreed N t (recSynd m ρ)))).couplings (dataSum ι κ) :=
    Fintype.sum_sum_type _
  have h2 : (corrGadget (κ := κ) (δ (agreed N t (recSynd m ρ)))).couplings (dataSum ι κ) = 0 := by
    refine sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ h.2 ?_
    exact singleton_subset_iff.2 (mem_image_of_mem _ (mem_univ _))
  have h3 : ∀ i, (roundGadget L C Pc m (ρ i)).couplings (dataSum ι κ) = m * Fintype.card κ := by
    intro i
    rw [roundGadget, couplings_seqGadget, sum_congr rfl fun j _ ↦ couplings_stepGadget _ _ _ _,
      sum_const, card_range, smul_eq_mul]
  rw [h1, h2, add_zero, couplings_seqGadget, sum_congr rfl fun i _ ↦ h3 i, sum_const, card_range,
    smul_eq_mul]

end Shor

omit [DecidableEq ι] in
/-- **Generators that detect every one-qubit error have total weight at least `2 n`**: at least
two of them act on each qubit, since a single generator commutes with its own restriction to the
qubit. -/
theorem two_mul_card_le_sum_weight {m : ℕ} {g : ℕ → Symp ι F2}
    (hg : ∀ v : Symp ι F2, Symp.weight v = 1 → ∃ j < m, Symp.form (g j) v ≠ 0) :
    2 * Fintype.card ι ≤ ∑ j ∈ range m, Symp.weight (g j) := by
  classical
  have hloc : ∀ (a b : F2) (i : ι) (w : Symp ι F2),
      Symp.form w (Symp.mk (Pi.single i a) (Pi.single i b)) =
        Symp.z w i * a + Symp.x w i * b := by
    intro a b i w
    rw [Symp.form_apply, f2_sub]
    simp only [dotProduct, Symp.x_mk, Symp.z_mk, Pi.single_apply, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte]
  have hw : ∀ (a b : F2) (i : ι), (a, b) ≠ (0, 0) →
      Symp.weight (Symp.mk (Pi.single i a) (Pi.single i b) : Symp ι F2) = 1 := by
    intro a b i hab
    have : Symp.support (Symp.mk (Pi.single i a) (Pi.single i b) : Symp ι F2) = {i} := by
      ext k
      rw [mem_singleton, ← not_iff_not, Symp.notMem_support]
      constructor
      · rintro ⟨h1, h2⟩ rfl
        refine hab ?_
        have h1' : a = 0 := by simpa using h1
        have h2' : b = 0 := by simpa using h2
        rw [h1', h2']
      · intro hk
        exact ⟨by simp [hk], by simp [hk]⟩
    rw [Symp.weight, this, card_singleton]
  -- two generators act on every qubit
  have htwo : ∀ i : ι, 2 ≤ #{j ∈ range m | i ∈ Symp.support (g j)} := by
    intro i
    obtain ⟨j₁, hj₁, h₁⟩ := hg _ (hw 1 0 i (by decide))
    rw [hloc] at h₁
    have hs₁ : i ∈ Symp.support (g j₁) := by
      by_contra hn
      have := Symp.notMem_support.1 hn
      refine h₁ ?_
      rw [show Symp.z (g j₁) i = 0 from this.2]
      simp
    have hne : (Symp.x (g j₁) i, Symp.z (g j₁) i) ≠ (0, 0) := by
      intro h
      exact Symp.notMem_support.2 ⟨(Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2⟩ hs₁
    obtain ⟨j₂, hj₂, h₂⟩ := hg _ (hw _ _ i hne)
    rw [hloc] at h₂
    have hs₂ : i ∈ Symp.support (g j₂) := by
      by_contra hn
      have := Symp.notMem_support.1 hn
      refine h₂ ?_
      rw [show Symp.z (g j₂) i = 0 from this.2, show Symp.x (g j₂) i = 0 from this.1]
      simp
    have h12 : j₁ ≠ j₂ := by
      rintro rfl
      refine h₂ ?_
      rw [mul_comm]
      exact F2.add_self _
    refine (card_pair h12).symm.le.trans (card_le_card ?_)
    intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · exact mem_filter.2 ⟨mem_range.2 hj₁, hs₁⟩
    · rw [mem_singleton.1 hj]
      exact mem_filter.2 ⟨mem_range.2 hj₂, hs₂⟩
  calc 2 * Fintype.card ι = ∑ _i : ι, 2 := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ i : ι, #{j ∈ range m | i ∈ Symp.support (g j)} := sum_le_sum fun i _ ↦ htwo i
    _ = ∑ j ∈ range m, Symp.weight (g j) := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
      rfl

/-- **From many gates on the data to few** (Gottesman, Section 12.5.1 and Figure 12.15, p. 221):
on a nonempty block, Knill error correction uses fewer gates between the data and the ancillas
than Steane error correction, and Steane error correction uses at most as many as one round of
Shor error correction; `N` rounds of Shor error correction use at least `N` times as many as
Steane error correction. The measured generators `(C j).pauli` are assumed to detect every
one-qubit error, as they do for a nondegenerate code of distance at least two. -/
theorem couplings_knill_lt_steane_le_shor [Nonempty ι] {L0 Lp ρX ρZ Lb κ' κ Lc : Type*}
    [Fintype L0] [Fintype Lp] [Fintype Lb] [Fintype κ] [DecidableEq κ] [Fintype Lc]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (δX : (ρX → F2) → ι → F2)
    (δZ : (ρZ → F2) → ι → F2) (P0 : LocGadget ι L0 ((ι → F2) → ℂ))
    (Pp : LocGadget ι Lp ((ι → F2) → ℂ)) (mA mB : ι → F2) (M : κ' → Symp ι F2)
    (δ' : (κ' → F2) → Symp ι F2) (Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ))
    (mx mz : ι → F2) (L : ℕ → CtrlLayer ι κ) (C : ℕ → CatCircuit ι κ)
    (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (m : ℕ) (δ : (Fin m → F2) → Symp ι F2) (t N : ℕ)
    (ρ : ℕ → ℕ → κ → F2)
    (hC : ∀ v : Symp ι F2, Symp.weight v = 1 → ∃ j < m, Symp.form (C j).pauli v ≠ 0) :
    (knillCircuit M δ' Pb mx mz).couplings (dataBlock ι) <
        (steaneCircuit HX HZ δX δZ P0 Pp mA mB).couplings (dataBlock ι) ∧
      N * (steaneCircuit HX HZ δX δZ P0 Pp mA mB).couplings (dataBlock ι) ≤
        (shorCircuit L C Pc m δ t N ρ).couplings (dataSum ι κ) := by
  rw [couplings_knillCircuit, couplings_steaneCircuit, couplings_shorCircuit]
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  refine ⟨by omega, Nat.mul_le_mul_left N ((two_mul_card_le_sum_weight hC).trans ?_)⟩
  refine (sum_le_sum fun j _ ↦ (C j).weight_pauli_le).trans_eq ?_
  rw [sum_const, card_range, smul_eq_mul]

end ECResources
