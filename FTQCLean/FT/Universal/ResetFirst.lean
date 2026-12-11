/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program

/-!
# Circuits that reset every qubit before using it

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (a circuit
starts with preparations) and Section 13.5.

A circuit of the memory model is `QSpec.ResetFirst` if the first location on every qubit is a
preparation of `|0⟩` or of `|A⟩`. The programs of `FProg.prog` are of this kind, and the
compilation into the Steane code with EC gadgets keeps the property: every gadget prepares its
data, ancilla and verification qubits before using them. Hence every level of the tower of a
program starts from physical preparations.

## Main statements

* `QSpec.resetFirst_ofList_resetKs`, `FProg.resetFirst_prog`: programs reset first.
* `segOp_supp_fst`, `segOp_first_reset`: the segments of the compiler.
* `QSpec.ResetFirst.compile`, `resetFirst_towerSpec`: closure under compilation.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **A circuit that resets every qubit before using it**: for every qubit there is a location
preparing it in `|0⟩` or in `|A⟩` before which no location acts on it. -/
def QSpec.ResetFirst (A : QSpec Q n Out) : Prop :=
  ∀ q, ∃ j, (A.kind j = .prep q ∨ A.kind j = .inj q) ∧ ∀ i < j, q ∉ (A.kind i).supp

/-- The circuit of a list beginning with a reset of every qubit resets first. -/
theorem QSpec.resetFirst_ofList_resetKs (q₀ : Q) (J : Finset Q) (body : List (QK Q))
    (hv : ∀ a ∈ resetKs J ++ body, a.Valid) (read : (Q → F2) → (Q → F2) → Out) :
    (QSpec.ofList q₀ (resetKs J ++ body) hv read).ResetFirst := by
  intro q
  have hL : (Finset.univ : Finset Q).toList.length = Fintype.card Q := by simp
  have hq : resetLoc q < (Finset.univ : Finset Q).toList.length := hL ▸ resetLoc_lt q
  have hkind : ∀ i (hi : i < (Finset.univ : Finset Q).toList.length),
      kindOfList q₀ (resetKs J ++ body) i = resetK J (Finset.univ : Finset Q).toList[i] := by
    intro i hi
    have hi' : i < (resetKs J).length := by simpa [resetKs] using hi
    unfold kindOfList
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi']
    simp [resetKs]
  have hself : (Finset.univ : Finset Q).toList[resetLoc q] = q := List.getElem_idxOf hq
  refine ⟨⟨resetLoc q, by simp; omega⟩, ?_, fun i hi hm => ?_⟩
  · change kindOfList q₀ _ (resetLoc q) = _ ∨ kindOfList q₀ _ (resetLoc q) = _
    rw [hkind _ hq, hself, resetK]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have hi' : i.val < (Finset.univ : Finset Q).toList.length := lt_trans hi hq
    change q ∈ (kindOfList q₀ _ i.val).supp at hm
    rw [hkind _ hi'] at hm
    have he : (Finset.univ : Finset Q).toList[i.val] = q := by
      unfold resetK at hm
      split_ifs at hm <;> simpa [QK.supp, QK.op, QOp.supp, eq_comm] using hm
    have h1 := (Finset.nodup_toList _).idxOf_getElem i.val hi'
    rw [he] at h1
    exact absurd hi (by change ¬ i.val < resetLoc q; rw [resetLoc, h1]; exact lt_irrefl _)

/-- **The program of a circuit with feed-forward resets every qubit before using it.** -/
theorem FProg.resetFirst_prog (A : MTower.FCircuit Out) (J : Finset A.C.Q) :
    (FProg.prog A J).ResetFirst :=
  QSpec.resetFirst_ofList_resetKs _ _ _ _ _

omit [Fintype Q] in
/-- A segment of the compiler acts on the blocks of its location only. -/
theorem segOp_supp_fst (a : QK Q) (t : ℕ) {y : Q × MQ} (hy : y ∈ (segOp a t).supp) :
    y.1 ∈ a.supp :=
  segOp_supp a t y hy

/-- A qubit of a location of the encoder is at most its time. -/
theorem le_of_mem_supp_encOp {R : Type} {t : ℕ} {i : Fin 7}
    (h : i ∈ (encOp t : QOp (Fin 7) R).supp) : i.val ≤ t := by
  by_cases ht : t < 7
  · have hs : (encOp t : QOp (Fin 7) R).supp = {⟨t, ht⟩} := by interval_cases t <;> rfl
    rw [hs, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  · omega

/-- A qubit of a location of the encoder of an injected state is at most its time. -/
theorem le_of_mem_supp_injOp {R : Type} {t : ℕ} {i : Fin 7}
    (h : i ∈ (injOp t : QOp (Fin 7) R).supp) : i.val ≤ t := by
  by_cases ht : t < 7
  · have hs : (injOp t : QOp (Fin 7) R).supp = {⟨t, ht⟩} := by interval_cases t <;> rfl
    rw [hs, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  · omega

/-- The first seven locations of the encoder of an injected state are resets. -/
theorem injOp_val {R : Type} (i : Fin 7) :
    (injOp i.val : QOp (Fin 7) R) = .prep i ∨ (injOp i.val : QOp (Fin 7) R) = .inj i := by
  fin_cases i <;> simp [injOp]

/-- The first seven locations of the encoder are resets. -/
theorem encOp_val {R : Type} (i : Fin 7) : (encOp i.val : QOp (Fin 7) R) = .prep i := by
  fin_cases i <;> rfl

/-- The location of the verified preparation resetting the qubit `p`. -/
theorem vOp_first (p : Fin 3 × Fin 7) : vOp (19 * p.1.val + p.2.val) = .prep p := by
  have h1 : (19 * p.1.val + p.2.val) / 19 % 3 = p.1.val := by omega
  have h2 : (19 * p.1.val + p.2.val) % 19 = p.2.val := by omega
  simp only [vOp, show 19 * p.1.val + p.2.val < 57 by omega, ↓reduceIte, h2, encOp_val,
    QOp.map, blkQ]
  congr 2
  exact Fin.ext h1

/-- A qubit of a location of the verified preparation is reset no later than it. -/
theorem le_of_mem_supp_vOp {s : ℕ} {p : Fin 3 × Fin 7} (h : p ∈ (vOp s).supp) :
    19 * p.1.val + p.2.val ≤ s := by
  unfold vOp at h
  split_ifs at h with hs
  · rw [QOp.map_supp (blkQ_injective _)] at h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 h
    have := le_of_mem_supp_encOp hi
    simp only [Function.Embedding.coeFn_mk, blkQ]
    omega
  · omega


/-- The two verifications of the EC gadget act on distinct qubits. -/
theorem jV_zero_ne_one (p p' : Fin 3 × Fin 7) : jV 0 p ≠ jV 1 p' := by
  unfold jV
  split_ifs <;> simp

/-- The location of the EC gadget resetting the qubit `p` of the verification `κ`. -/
theorem ecOp_first (κ : Fin 2) (p : Fin 3 × Fin 7) :
    ecOp (92 * κ.val + (19 * p.1.val + p.2.val)) = .prep (jV κ p) := by
  have hp : 19 * p.1.val + p.2.val < 92 := by omega
  fin_cases κ
  · simp only [ecOp, Fin.zero_eta, mul_zero, zero_add, hp, ↓reduceIte,
      vOp_first, QOp.map, QOp.mapMem]
  · simp only [ecOp, Fin.mk_one, mul_one, show 92 + (19 * p.1.val + p.2.val) < 184
      by omega, show ¬ 92 + (19 * p.1.val + p.2.val) < 92 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, vOp_first, QOp.map, QOp.mapMem]

/-- A qubit of a verification of a location of the EC gadget is reset no later than it. -/
theorem le_of_mem_supp_ecOp {s : ℕ} {κ : Fin 2} {p : Fin 3 × Fin 7}
    (h : jV κ p ∈ (ecOp s).supp) : 92 * κ.val + (19 * p.1.val + p.2.val) ≤ s := by
  unfold ecOp at h
  split_ifs at h with h1 h2
  · rw [QOp.mapMem_supp, QOp.map_supp (jV_injective _)] at h
    obtain ⟨p', hp', he⟩ := Finset.mem_map.1 h
    fin_cases κ
    · have := le_of_mem_supp_vOp (jV_injective 0 he ▸ hp')
      simpa using this
    · exact absurd he (jV_zero_ne_one _ _)
  · rw [QOp.mapMem_supp, QOp.map_supp (jV_injective _)] at h
    obtain ⟨p', hp', he⟩ := Finset.mem_map.1 h
    fin_cases κ
    · simp
      omega
    · have := le_of_mem_supp_vOp (jV_injective 1 he ▸ hp')
      simp
      omega
  · omega

/-- A qubit `ι y` of a converted location is a qubit `y` of the location. -/
theorem mem_supp_conv_iff {α R Q' : Type} [DecidableEq α] [DecidableEq Q'] {ι : α → Q'}
    (hι : Function.Injective ι) (rd : (Q' → F2) → R) (a : QOp α R) (y : α) :
    ι y ∈ (conv ι rd a).supp ↔ y ∈ a.supp := by
  rw [conv_supp rd hι]
  exact Finset.mem_map' ⟨ι, hι⟩

/-- The qubits of a converted location are in the range of the placement. -/
theorem exists_of_mem_supp_conv {α R Q' : Type} [DecidableEq Q'] {ι : α → Q'}
    (hι : Function.Injective ι) (rd : (Q' → F2) → R) (a : QOp α R) {x : Q'}
    (h : x ∈ (conv ι rd a).supp) : ∃ y, ι y = x := by
  classical
  rw [conv_supp rd hι] at h
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 h
  exact ⟨y, rfl⟩

/-- Every qubit of a block outside the data is a qubit of a verification of the EC gadget. -/
theorem eq_dq_or_eq_jV (x : MQ) : (∃ i, x = dq i) ∨ ∃ κ p, x = jV κ p := by
  rcases x with ⟨c, i⟩ | ⟨κ, c, i⟩
  · by_cases hc : c = 0
    · exact Or.inl ⟨i, by simp [dq, hc]⟩
    · refine Or.inr ⟨c.pred hc, (0, i), ?_⟩
      simp [jV]
  · refine Or.inr ⟨κ, (c.succ, i), ?_⟩
    simp [jV]

omit [Fintype Q] in
/-- **The segment of a reset prepares every qubit of its block before using it**: the data
qubits in the encoder (the preparation of `|A⟩` on one of them for an injection), the ancilla
blocks and the verification copies in the verified preparations of the gadgets. -/
theorem segOp_first_reset {a : QK Q} {q : Q} (ha : a = .prep q ∨ a = .inj q) (x : MQ) :
    ∃ t < a.len, (segOp a t = .prep (q, x) ∨ segOp a t = .inj (q, x)) ∧
      ∀ s < t, (q, x) ∉ (segOp a s).supp := by
  rcases ha with rfl | rfl
  · rw [segOp_prep]
    rcases x with p | ⟨κ, c, i⟩
    · refine ⟨19 * p.1.val + p.2.val, by simp only [QK.len]; omega, Or.inl ?_,
        fun s hs hm => ?_⟩
      · simp only [segPrep, show 19 * p.1.val + p.2.val < 92 by omega, ↓reduceIte, vK,
          vOp_first]
        rfl
      · simp only [segPrep, show s < 92 by omega, ↓reduceIte, vK] at hm
        have := le_of_mem_supp_vOp ((mem_supp_conv_iff (ιP_injective q) _ _ p).1 hm)
        omega
    · obtain ⟨p, hx⟩ : ∃ p, (Sum.inr (κ, c, i) : MQ) = jV κ p :=
        ⟨(c.succ, i), by simp [jV]⟩
      refine ⟨92 + (92 * κ.val + (19 * p.1.val + p.2.val)), by simp only [QK.len]; omega,
        Or.inl ?_, fun s hs hm => ?_⟩
      · simp only [segPrep, show ¬ 92 + (92 * κ.val + (19 * p.1.val + p.2.val)) < 92
          by omega, ↓reduceIte, Nat.add_sub_cancel_left, ecK, ecOp_first, hx]
        rfl
      · by_cases hs' : s < 92
        · simp only [segPrep, hs', ↓reduceIte, vK] at hm
          obtain ⟨y, hy⟩ := exists_of_mem_supp_conv (ιP_injective q) _ _ hm
          simp [ιP] at hy
        · rw [hx] at hm
          simp only [segPrep, hs', ↓reduceIte, ecK] at hm
          have := le_of_mem_supp_ecOp ((mem_supp_conv_iff (ιB_injective q) _ _ _).1 hm)
          omega
  · rw [segOp_inj]
    rcases eq_dq_or_eq_jV x with ⟨i, rfl⟩ | ⟨κ, p, rfl⟩
    · refine ⟨i.val, by simp only [QK.len]; omega, ?_, fun s hs hm => ?_⟩
      · simp only [segInj, show i.val < 21 by omega, ↓reduceIte, iK]
        rcases injOp_val (R := Unit) i with h | h <;> rw [h]
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp only [segInj, show s < 21 by omega, ↓reduceIte, iK] at hm
        have := le_of_mem_supp_injOp ((mem_supp_conv_iff (ιD_injective q) _ _ i).1 hm)
        omega
    · refine ⟨21 + (92 * κ.val + (19 * p.1.val + p.2.val)), by simp only [QK.len]; omega,
        Or.inl ?_, fun s hs hm => ?_⟩
      · simp only [segInj, show ¬ 21 + (92 * κ.val + (19 * p.1.val + p.2.val)) < 21
          by omega, ↓reduceIte, Nat.add_sub_cancel_left, ecK, ecOp_first]
        rfl
      · by_cases hs' : s < 21
        · simp only [segInj, hs', ↓reduceIte, iK] at hm
          obtain ⟨y, hy⟩ := exists_of_mem_supp_conv (ιD_injective q) _ _ hm
          simp only [ιD, dq, jV, Prod.mk.injEq, true_and] at hy
          split_ifs at hy
          exact Fin.succ_ne_zero κ (congrArg Prod.fst (Sum.inl_injective hy)).symm
        · simp only [segInj, hs', ↓reduceIte, ecK] at hm
          have := le_of_mem_supp_ecOp ((mem_supp_conv_iff (ιB_injective q) _ _ _).1 hm)
          omega

/-- **Compilation keeps the resets first** (the level-`1` circuit of a circuit starting from
physical preparations starts from physical preparations). -/
theorem QSpec.ResetFirst.compile {A : QSpec Q n Out} (h : A.ResetFirst) :
    A.compile.ResetFirst := by
  rintro ⟨q, x⟩
  obtain ⟨j, hj, hb⟩ := h q
  obtain ⟨t, ht, hk, hs⟩ := segOp_first_reset hj x
  refine ⟨A.locEq ⟨j, ⟨t, ht⟩⟩, by rw [QSpec.compile_kind]; exact hk, fun i hi hm => ?_⟩
  obtain ⟨⟨i', s⟩, rfl⟩ := A.locEq.surjective i
  rw [QSpec.compile_kind] at hm
  obtain ⟨hle, hlt⟩ := A.locEq_lt hi
  rcases lt_or_eq_of_le hle with h' | h'
  · exact hb i' h' (segOp_supp_fst _ _ hm)
  · subst h'
    exact hs s (hlt rfl) hm

/-- **Every level of the tower of a circuit that resets first resets first.** -/
theorem resetFirst_towerSpec {A : QSpec Q n Out} (h : A.ResetFirst) :
    ∀ l, (towerSpec A l).2.ResetFirst
  | 0 => h
  | l + 1 => (resetFirst_towerSpec h l).compile

end MemTower

end HilbertMB
