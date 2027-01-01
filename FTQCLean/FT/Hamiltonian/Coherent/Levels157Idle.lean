/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.Levels157Decoder

/-!
# Lemma 15.7 iterated: the simulated circuit has waits on unprepared qubits

`QHam.exists_uniformDecoder` asks that every location of the simulated circuit, waits included,
acts on a prepared qubit (`CSSTower.PrepFirstS`). This file proves that the simulation of a circuit
never has this property once the circuit has a preparation (`QHam.not_prepFirstS_ftW`): the gadget
of a preparation has the ninety labels of every gadget, and the unused ones are waits on a qubit
which no location prepares (`CSSTower.idle`). Hence the theorem for one level cannot be applied to
the second level of concatenation, and the iteration needs `QHam.exists_levelDecoder`, whose
hypothesis (`HTower.PrepFirstH`: gates and measurements act on prepared qubits) holds at every
level (`QHam.prepFirstH_towerW`).

## Main statements

* `QHam.ne_idle_of_prep_mem_ftProg`: the idle qubit of the gadget of a preparation is never
  prepared.
* `QHam.not_prepFirstS_ftW`: the simulation of a circuit with a preparation has waits on
  unprepared qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312) and its iteration, eqs. (15.91)-(15.96).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

section Prog

variable {L Q : Type}

/-- In a program whose locations act on prepared qubits a wait acts on a qubit prepared at the
beginning or by the program. -/
theorem prep_of_wait_mem {S : Set Q} {P : List (L × Op Q)} (hP : PrepFirstS S P) {l : L} {q : Q}
    (h : (l, Op.wait q) ∈ P) : q ∈ S ∨ ∃ l', (l', Op.prep q) ∈ P := by
  induction P generalizing S with
  | nil => exact absurd h List.not_mem_nil
  | cons x P ih =>
    obtain ⟨l₁, op⟩ := x
    rcases List.mem_cons.mp h with h | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inl hP.1
    · clear h
      have key : ∀ {S' : Set Q}, PrepFirstS S' P →
          q ∈ S' ∨ ∃ l', (l', Op.prep q) ∈ (l₁, op) :: P := fun h' =>
        (ih h' hm).imp_right fun ⟨l', h⟩ => ⟨l', List.mem_cons_of_mem _ h⟩
      cases op with
      | prep q₁ =>
        rcases key hP with h' | h'
        · rcases h' with rfl | h'
          · exact Or.inr ⟨l₁, List.mem_cons_self⟩
          · exact Or.inl h'
        · exact Or.inr h'
      | cnot a b hab => exact key hP.2.2
      | meas q₁ => exact key hP.2
      | wait q₁ => exact key hP.2

/-- The preparation gadget prepares qubits of its three blocks only. -/
theorem exists_of_pOp_eq_prep {B : Type} {blk : Fin 3 → B} (hblk : Function.Injective blk)
    {p : PLoc} {y : B × Fin 7} (h : pOp blk hblk p = .prep y) : ∃ c, y.1 = blk c := by
  rcases p with ⟨c, i | j⟩ | ⟨j, _ | _, i⟩
  · obtain rfl := Op.prep.inj h
    exact ⟨c, rfl⟩
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h

/-- The coupling gadget prepares qubits of the three blocks of its ancilla only. -/
theorem exists_of_hOp_eq_prep {B : Type} {d : B} {blk : Fin 3 → B}
    (hblk : Function.Injective blk) (hd : ∀ c, d ≠ blk c) {g : HLoc} {y : B × Fin 7}
    (h : hOp d blk hblk hd g = .prep y) : ∃ c, y.1 = blk c := by
  rcases g with p | ⟨_ | _, i⟩
  · exact exists_of_pOp_eq_prep hblk h
  · exact nomatch h
  · exact nomatch h

variable [DecidableEq Q] [DecidableEq L]

/-- **The idle qubit of the gadget of a preparation is never prepared** in the simulation. -/
theorem ne_idle_of_prep_mem_ftProg {P : List (L × Op Q)} (hnd : (P.map Prod.fst).Nodup) {l : L}
    {q : Q} (hl : (l, Op.prep q) ∈ P) {s : Site P} {y : FQ P} (h : (s, Op.prep y) ∈ ftProg P) :
    y ≠ idle l := by
  rintro rfl
  obtain ⟨⟨l₁, op⟩, hx, h⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨g, -, hg⟩ := List.mem_map.mp h
    have hg' : gadOp l₁ op g = .prep (idle l) := (Prod.mk.inj hg).2
    have hgb : ∀ c, (idle l : FQ P).1 = gb l₁ c → l₁ = l := fun c hc => by
      have := Sum.inl_injective (Sum.inr_injective hc)
      exact (congrArg Prod.fst this).symm
    cases op with
    | prep q₁ =>
      rcases g with p | g
      · obtain ⟨c, hc⟩ := exists_of_pOp_eq_prep (prepBlk_injective q₁ l₁) hg'
        fin_cases c
        · exact Sum.inr_ne_inl hc
        · have := congrArg Prod.snd (Sum.inl_injective (Sum.inr_injective hc))
          exact absurd (congrArg Fin.val this) (by simp)
        · have := congrArg Prod.snd (Sum.inl_injective (Sum.inr_injective hc))
          exact absurd (congrArg Fin.val this) (by simp)
      · exact nomatch hg'
    | cnot a b hab => rcases g with p | ⟨_ | _, i⟩ <;> exact nomatch hg'
    | meas q₁ =>
      obtain ⟨c, hc⟩ := exists_of_hOp_eq_prep (gb_injective l₁) (fun c h => by simp [gb] at h) hg'
      obtain rfl := hgb c hc
      exact nomatch (Prod.mk.inj (List.inj_on_of_nodup_map hnd hx hl rfl)).2
    | wait q₁ => rcases g with p | ⟨_ | _, i⟩ <;> exact nomatch hg'
  · obtain ⟨q₁, -, h⟩ := List.mem_flatMap.mp h
    split_ifs at h with hk
    · have key : ∀ b : Bool, (s, Op.prep (idle l)) ∉
          gProg (es P ⟨(l₁, q₁), hk⟩ b) (ecOp q₁ (⟨(l₁, q₁), hk⟩ : Lnk P) b) := fun b hb => by
        obtain ⟨g, -, hg⟩ := List.mem_map.mp hb
        obtain ⟨c, hc⟩ := exists_of_hOp_eq_prep (eb_injective _ b)
          (fun c h => by simp [eb] at h) (Prod.mk.inj hg).2
        exact Sum.inl_ne_inr (Sum.inr_injective hc)
      rcases List.mem_append.mp h with h | h
      · exact key false h
      · exact key true h
    · exact absurd h List.not_mem_nil

end Prog

/-- **The simulation of a circuit with a preparation has waits on unprepared qubits**, so that the
hypothesis of `QHam.exists_uniformDecoder` does not hold for the circuit of the next level. -/
theorem not_prepFirstS_ftW {Out : Type} (E : STower.Circuit Out) (σ : E.L → ℕ) {l : E.L} {q : E.Q}
    (hl : (l, Op.prep q) ∈ E.fixC.prog) : ¬ PrepFirstS ∅ (ftW E σ).prog := by
  intro h
  have hg : (gs E.fixC.prog l (Sum.inr (false, 0)), Op.wait (idle l)) ∈ ftProg E.fixC.prog :=
    mem_ftProg_gad E.fixC.prog hl (Sum.inr (false, 0))
  have hw : (Sum.inl (gs E.fixC.prog l (Sum.inr (false, 0))), Op.wait (idle l)) ∈
      (ftW E σ).prog := mem_wprog.mpr (Or.inl ⟨_, hg, rfl⟩)
  rcases prep_of_wait_mem h hw with h' | ⟨s, h'⟩
  · exact h'
  · rcases mem_wprog.mp h' with ⟨⟨s', op⟩, hy, he⟩ | ⟨c, he⟩
    · obtain ⟨-, rfl⟩ := Prod.mk.inj he
      exact ne_idle_of_prep_mem_ftProg E.fixC.nodup hl hy rfl
    · exact nomatch (Prod.mk.inj he).2

end QHam
