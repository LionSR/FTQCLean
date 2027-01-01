/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.CliffordPower
import FTQCLean.Stabilizer.Frame
/-!
# Weights of Pauli operators counted in columns

The qubits `ι` of a code are often held by registers of several qubits: `Λ` blocks of a code on
the qubits `P` are held by `P` registers, one for each qubit of the code, and an error on one
register is an error on one qubit of every block. The weight that counts is then the number of
registers. A map `π : ι → P` gives the register of each qubit, and the weight of an operator in
columns is the number of registers on which it acts. For `π = id` it is the usual weight.

## Main definitions and statements

* `Finset.colCard q S`: the number of registers that hold the qubits `S`.
* `Pauli.colWt π E`: the number of registers that hold the support of `E`;
  `Pauli.colWt_id`, `Pauli.colWt_mul_le`, `Pauli.colWt_blocks`.
* `StabCode.ColDistGE π S d`: the distance of `S` counted in columns is at least `d`;
  `StabCode.colDistGE_id`, `StabCode.colDistGE_blockPower`.
* `StabCode.Frame.IsMinCol π F`: the operators of the table of `F` have the least weight in columns;
  `StabCode.exists_frame_col`, `StabCode.Frame.logicalAction_toSymp_eq_zero_of_col`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.4 and 11.1.
-/

open Finset

namespace Finset

variable {D Q : Type*} [DecidableEq Q]

/-- **The number of registers that hold the qubits `S`**, where `q` gives the register of each
qubit. -/
def colCard (q : D → Q) (S : Finset D) : ℕ :=
  (S.image q).card

/-- With one qubit in each register this is the number of qubits. -/
theorem colCard_id [DecidableEq D] (S : Finset D) : colCard id S = S.card := by
  rw [colCard, image_id]

/-- More qubits are held by more registers. -/
theorem colCard_mono (q : D → Q) {S T : Finset D} (h : S ⊆ T) : colCard q S ≤ colCard q T :=
  card_le_card (image_subset_image h)

/-- No register holds no qubit. -/
theorem colCard_eq_zero (q : D → Q) {S : Finset D} (h : ∀ x, x ∉ S) : colCard q S = 0 := by
  rw [colCard, eq_empty_of_forall_notMem h, image_empty, card_empty]

/-- Qubits of one register. -/
theorem colCard_le_one {q : D → Q} {S : Finset D} (c : Q) (h : ∀ x ∈ S, q x = c) :
    colCard q S ≤ 1 :=
  card_le_one.2 fun a ha b hb => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    rw [h x hx, h y hy]

/-- The registers of a set covered by two sets. -/
theorem colCard_le_add (q : D → Q) {S T U : Finset D} (h : ∀ x ∈ S, x ∈ T ∨ x ∈ U) :
    colCard q S ≤ colCard q T + colCard q U := by
  refine le_trans (card_le_card (image_subset_iff.2 fun x hx => ?_)) (card_union_le _ _)
  exact mem_union.2 ((h x hx).imp (mem_image_of_mem q) (mem_image_of_mem q))

end Finset

namespace Pauli

variable {D Q : Type*} [Fintype D] [DecidableEq Q]

/-- **The weight in columns** of a Pauli operator: the number of registers on which it acts,
where `q` gives the register of each qubit. -/
def colWt (q : D → Q) (E : Pauli D) : ℕ :=
  colCard q E.support

/-- The operators `±1, ±i` act on no register. -/
@[simp] theorem colWt_one (q : D → Q) : colWt q (1 : Pauli D) = 0 := by
  have h : (1 : Pauli D).support = ∅ := Finset.card_eq_zero.1 GenPauli.weight_one
  rw [colWt, h, colCard, image_empty, card_empty]

/-- With one qubit in each register, the weight in columns is the weight. -/
theorem colWt_id [DecidableEq D] (E : Pauli D) : colWt id E = E.weight := by
  rw [colWt, colCard_id, GenPauli.weight_eq_card_support]

/-- A bound of the weight in columns by a set of registers. -/
theorem colWt_le_card {q : D → Q} {E : Pauli D} {X : Finset Q}
    (h : ∀ x, E.x x ≠ 0 ∨ E.z x ≠ 0 → q x ∈ X) : colWt q E ≤ X.card :=
  card_le_card (image_subset_iff.2 fun x hx => h x (GenPauli.mem_support.1 hx))

/-- The weight in columns of a product is at most the sum of the weights. -/
theorem colWt_mul_le (q : D → Q) (E F : Pauli D) : colWt q (E * F) ≤ colWt q E + colWt q F := by
  refine colCard_le_add q fun x hx => ?_
  by_cases h : x ∈ E.support
  · exact .inl h
  · refine .inr (GenPauli.mem_support.2 ?_)
    rw [GenPauli.mem_support] at h hx
    push Not at h
    simpa [h.1, h.2] using hx

/-- Operators with the same symplectic vector have the same weight in columns. -/
theorem colWt_congr (q : D → Q) {E F : Pauli D} (h : E.toSymp = F.toSymp) :
    colWt q E = colWt q F := by
  rw [colWt, colWt, GenPauli.support_def, GenPauli.support_def, h]

/-- The inverse has the same weight in columns. -/
@[simp] theorem colWt_inv (q : D → Q) (E : Pauli D) : colWt q E⁻¹ = colWt q E := by
  rw [colWt, colWt, GenPauli.support_def, GenPauli.support_def, GenPauli.toSymp_inv]
  congr 2
  ext x
  simp

/-- An operator that acts on no register is a phase. -/
theorem colWt_eq_zero {q : D → Q} {E : Pauli D} : colWt q E = 0 ↔ E = GenPauli.scalar E.phase := by
  rw [← GenPauli.weight_eq_zero, GenPauli.weight_eq_card_support, colWt, colCard, card_eq_zero,
    image_eq_empty, card_eq_zero]

/-- **The weight in columns of an operator on several blocks** is the sum of the weights in
columns of its slices, when different blocks are in different registers. -/
theorem colWt_blocks {B ι P : Type*} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq P]
    (π : ι → P) (E : Pauli (B × ι)) :
    colWt (Prod.map id π) E = ∑ b, colWt π (blockSlice E b) := by
  classical
  have h : E.support.image (Prod.map id π) =
      univ.biUnion fun b => ((blockSlice E b).support.image π).image (Prod.mk b) := by
    ext ⟨b, c⟩
    simp only [mem_image, mem_biUnion, mem_univ, true_and, GenPauli.mem_support, Prod.exists,
      Prod.map_apply, id_eq, Prod.mk.injEq, blockSlice_x, blockSlice_z]
    constructor
    · rintro ⟨b', i, h, rfl, rfl⟩
      exact ⟨b', _, ⟨i, h, rfl⟩, rfl, rfl⟩
    · rintro ⟨b', _, ⟨i, h, rfl⟩, rfl, rfl⟩
      exact ⟨b', i, h, rfl, rfl⟩
  rw [colWt, colCard, h, card_biUnion]
  · exact sum_congr rfl fun b _ => card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  · intro b _ b' _ hb
    change Disjoint (image _ _) (image _ _)
    rw [disjoint_left]
    simp only [mem_image, not_exists, not_and]
    rintro _ ⟨_, _, rfl⟩ _ _ h
    exact hb (Prod.mk.inj h).1.symm

end Pauli

namespace StabCode

open Pauli

variable {ι P lam κ : Type*} [Fintype ι] [Fintype lam] [DecidableEq P]

/-- **The distance of a stabilizer counted in columns** is at least `d`: an operator of the
normalizer that acts on fewer than `d` registers is in the stabilizer up to a phase. -/
def ColDistGE (π : ι → P) (S : StabCode ι) (d : ℕ) : Prop :=
  ∀ E ∈ S.normalizer, colWt π E < d → E.toSymp ∈ S.hat

/-- With one qubit in each register this is the distance. -/
theorem colDistGE_id [DecidableEq ι] {S : StabCode ι} {d : ℕ} : S.ColDistGE id d ↔ S.DistGE d := by
  simp only [ColDistGE, DistGE, colWt_id]

/-- **Several blocks of a code of distance at least `d`**, with the qubits of the same number in
the same register, have distance at least `d` in columns. -/
theorem colDistGE_blockPower {Λ : Type*} [Fintype Λ] [DecidableEq ι]
    {S : StabCode ι} {d : ℕ} (hd : S.DistGE d) :
    (S.blockPower Λ).ColDistGE (Prod.snd : Λ × ι → ι) d := by
  classical
  intro E hE hw
  rw [mem_hat_blockPower_iff]
  intro b
  refine hd (blockSlice E b) (fun N hN => ?_) (lt_of_le_of_lt ?_ hw)
  · have h := hE (embedBlock b N) (mem_blockPower.2 ⟨Pi.mulSingle b N,
      fun b' => ?_, blockProd_mulSingle b N⟩)
    · exact (commute_embedBlock_iff b N E).1 h
    · by_cases hb : b' = b
      · subst hb
        rwa [Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne hb]
        exact one_mem _
  · rw [GenPauli.weight_eq_card_support, colWt, colCard]
    refine card_le_card fun i hi => mem_image.2 ⟨(b, i), ?_, rfl⟩
    simpa using hi

/-- **A table of least weight in columns.** -/
def Frame.IsMinCol {S : StabCode ι} (π : ι → P) (F : S.Frame lam κ) : Prop :=
  ∀ E : Pauli ι, colWt π (F.dec (F.syndrome E)) ≤ colWt π E

/-- With one qubit in each register this is a table of least weight. -/
theorem Frame.isMinCol_id [DecidableEq ι] {S : StabCode ι} {F : S.Frame lam κ} :
    F.IsMinCol id ↔ F.IsMinWeight := by
  simp only [Frame.IsMinCol, Frame.IsMinWeight, colWt_id]

/-- **A basis of a stabilizer and a logical frame extend to a frame whose table has the least
weight in columns** (Gottesman, Section 3.4.2, p. 54). -/
theorem exists_frame_col {S : StabCode ι} {M : κ → Pauli ι} (hM : S.IsBasis M)
    (L : S.LogicalFrame lam) (π : ι → P) :
    ∃ F : S.Frame lam κ, F.toLogicalFrame = L ∧ F.gen = M ∧ F.IsMinCol π := by
  classical
  have hmin : ∀ s : κ → F2, ∃ E : Pauli ι, Pauli.syndrome M E = s ∧
      ∀ E' : Pauli ι, Pauli.syndrome M E' = s → colWt π E ≤ colWt π E' := by
    intro s
    have : Nonempty {E : Pauli ι // Pauli.syndrome M E = s} :=
      let ⟨E, hE⟩ := hM.exists_syndrome_eq s
      ⟨⟨E, hE⟩⟩
    obtain ⟨⟨E, hE⟩, hle⟩ :=
      Finite.exists_min (fun P : {E : Pauli ι // Pauli.syndrome M E = s} => colWt π P.val)
    exact ⟨E, hE, fun E' hE' => hle ⟨E', hE'⟩⟩
  choose dec0 hsyn hle using hmin
  refine ⟨{
    toLogicalFrame := L
    gen := M
    isBasis := hM
    dec := fun s => if s = 0 then 1 else dec0 s
    syndrome_dec := fun s => ?_
    dec_zero := ite_eq_left rfl }, rfl, rfl, fun E => ?_⟩
  · split_ifs with hs
    · rw [hs, Pauli.syndrome_one]
    · exact hsyn s
  · dsimp only [Frame.syndrome]
    split_ifs with hs
    · rw [colWt_one]
      exact Nat.zero_le _
    · exact hle (Pauli.syndrome M E) E rfl

variable [DecidableEq lam]

/-- **The recovery corrects errors on at most `t` registers** when the distance in columns is at
least `2 t + 1` and the table has the least weight in columns (Gottesman, Theorem 3.5, p. 51). -/
theorem Frame.logicalAction_toSymp_eq_zero_of_col {S : StabCode ι} (F : S.Frame lam κ) {π : ι → P}
    (h : F.IsMinCol π) {t : ℕ} (hd : S.ColDistGE π (2 * t + 1)) {E : Pauli ι}
    (hE : colWt π E ≤ t) : (F.logicalAction E 0).toSymp = 0 := by
  have hval : (F.transition E 0 : Pauli ι) = (F.dec (F.syndrome E))⁻¹ * E := by
    simp [transition, F.dec_zero]
  have hw : colWt π (F.transition E 0 : Pauli ι) < 2 * t + 1 := by
    rw [hval]
    have h1 := colWt_mul_le π (F.dec (F.syndrome E))⁻¹ E
    rw [colWt_inv] at h1
    have h2 := h E
    omega
  have hNhat : (F.transition E 0 : Pauli ι).toSymp ∈ S.hat :=
    hd _ (F.transition E 0).property hw
  have hS := toSymp_mem_hat (F.toHom_logicalHom_inv_mul_mem (F.transition E 0))
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv] at hS
  have hmem : (F.toHom (F.logicalAction E 0)).toSymp ∈ S.hat := by
    have heq : (F.toHom (F.logicalAction E 0)).toSymp =
        (F.transition E 0 : Pauli ι).toSymp -
          (-(F.toHom (F.logicalAction E 0)).toSymp + (F.transition E 0 : Pauli ι).toSymp) := by
      abel
    rw [heq]
    exact sub_mem hNhat hS
  exact F.toSymp_toHom_mem_hat_iff.1 hmem

end StabCode
