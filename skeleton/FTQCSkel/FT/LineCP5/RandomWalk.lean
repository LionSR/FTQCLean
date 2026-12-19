/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.RandomEC
import FTQCSkel.FT.LineCP5.RandomChoice
import FTQCSkel.FT.LineCP5.RandomConv
import FTQCSkel.FT.LineCP5.RandomRecord

/-!
# The lift of a spacetime stabilizer to the compact `FT(C)` of the `[[25, 1, 5]]` code

Gottesman, Section 15.8.3 (Lemma 15.7), in the Gram form needed for random outcomes, for the
distance-5 Bacon–Shor code of Section 15.2.2. A binary symplectic path of a CSS circuit `C`
avoiding a set `Ψ` of locations is lifted to a path of the compact `FT(C)` (`BS5Line.ftC`)
avoiding two fault paths whose bad locations lie in `Ψ`. Each block carries the bare logical
operator of the bits of its qubit, on the column and the row chosen for the next location
acting on it (`BS5Line.LineOK`); the gadgets act transversally, the EC gadgets change the
column and the row in a round without faults, and the blocks of the qubits of a location of
`Ψ` carry the trivial frame. The record flip of the lifted path has bare shape over the record
flip of the path of `C` (`BS5Line.BareFlip`), so that the decoder shifts by the latter.

The lifted path is trivial on every ancilla site before every location of a transversal
gadget: this is the condition under which it passes through the SWAP conversion of the line
(`CSSLine.spath_conv`).

## Main definitions

* `BS5Line.ancZ C`: the ancilla sites, before the locations of the transversal gadgets.

## Main statements

* `BS5Line.spath_zero_init`: for qubits prepared first the initial `Z` bits are irrelevant.
* `BS5Line.spath_ftC_zero`, `BS5Line.spath_ftC` (**the lift**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Section 14.1, Section 15.2.2 (p. 284).
-/

open Finset QCoh BS5Tower BS5Inj CSSLine
open CSSTower (Op Lnk Circuit wir)

namespace BS5Line

section Init

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

omit [DecidableEq Q] in
/-- **The record reads only the measurements**: flips that agree at the labels of the
measurements of a program give the same record. -/
theorem regRec_congr_meas (P : List (L × Op Q)) {s s' : L → Bool}
    (h : ∀ l q, (l, Op.meas q) ∈ P → s l = s' l) : regRec P s = regRec P s' := by
  unfold regRec
  refine List.foldl_ext _ _ _ fun r y hy => ?_
  obtain ⟨l, op⟩ := y
  cases op with
  | meas q => dsimp only; rw [h l q hy]
  | _ => rfl

/-- **The bits of untouched qubits are irrelevant.** Let `v` and `v'` agree off a set `U` of
qubits on which `v'` vanishes, and let every qubit of `U` be prepared first along a program
without repeated labels. A path from `v` gives a path from `v'` with the same flips at the
measurements. -/
theorem spath_untouched (β h p : L → Bool) (A : Finset L) :
    ∀ (P : List (L × Op Q)), (P.map Prod.fst).Nodup → ∀ (U : Set Q) (v v' w : Fr Q)
      (F : L → Bool), (∀ q ∈ U, FirstPrep P q) → (∀ q ∉ U, v.1 q = v'.1 q ∧ v.2 q = v'.2 q) →
      (∀ q ∈ U, v'.1 q = 0 ∧ v'.2 q = 0) → SPath β h p A P v w F →
      ∃ (w' : Fr Q) (F' : L → Bool), SPath β h p A P v' w' F' ∧
        ∀ l q, (l, Op.meas q) ∈ P → F' l = F l
  | [], _, _, _, v', _, F, _, _, _, _ => ⟨v', F, rfl, fun _ _ h => absurd h List.not_mem_nil⟩
  | (l, op) :: P, hnd, U, v, v', w, F, hU, hagr, h0, hp => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : ∀ z ∈ P, z.1 ≠ l := fun z hz e => hnd.1 (List.mem_map.mpr ⟨z, hz, e⟩)
    have hmeas : ∀ (b : Bool) (F' : L → Bool), (∀ l' q, (l', Op.meas q) ∈ P → F' l' = F l') →
        (∀ q, op = Op.meas q → b = F l) →
        ∀ l' q, (l', Op.meas q) ∈ (l, op) :: P → Function.update F' l b l' = F l' := by
      intro b F' hF' hb l' q hm
      rcases List.mem_cons.mp hm with e | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        rw [Function.update_self]
        exact hb q rfl
      · rw [Function.update_of_ne (hne _ hm), hF' l' q hm]
    unfold SPath at hp ⊢
    by_cases hy : l ∈ A
    · simp only [hy, ↓reduceIte] at hp ⊢
      obtain ⟨hF, hz, hp⟩ := hp
      obtain ⟨w', F', hp', hF'⟩ := spath_untouched β h p A P hnd.2 {q | q ∈ U ∧ q ∉ opSupp op}
        v v' w F (fun q hq => (firstPrep_cons_of_notMem fun h' =>
          hq.2 ((mem_opSupp_iff _ _).mpr h')).mp (hU q hq.1))
        (fun q hq => by
          by_cases hqU : q ∈ U
          · have hq' : q ∈ opSupp op := by_contra fun h' => hq ⟨hqU, h'⟩
            rw [(hz q hq').1, (hz q hq').2, (h0 q hqU).1, (h0 q hqU).2]
            exact ⟨rfl, rfl⟩
          · exact hagr q hqU)
        (fun q hq => h0 q hq.1) hp
      refine ⟨w', Function.update F' l false, ⟨Function.update_self _ _ _, fun q hq => ?_,
        spath_congr β h p A P v' w' F' _ hp' fun z hz =>
          (Function.update_of_ne (hne z hz) _ _).symm⟩,
        hmeas false F' hF' fun q _ => hF.symm⟩
      by_cases hqU : q ∈ U
      · exact h0 q hqU
      · rw [← (hagr q hqU).1, ← (hagr q hqU).2]
        exact hz q hq
    · simp only [hy, ↓reduceIte] at hp ⊢
      obtain ⟨v₁, hs, hp⟩ := hp
      by_cases hpr : ∃ q ∈ U, op = Op.prep q
      · obtain ⟨q, hqU, rfl⟩ := hpr
        obtain ⟨-, hoff, hq⟩ := hs
        let v₁' : Fr Q := (Function.update v'.1 q (v₁.1 q), Function.update v'.2 q (v₁.2 q))
        obtain ⟨w', F', hp', hF'⟩ := spath_untouched β h p A P hnd.2 {j | j ∈ U ∧ j ≠ q}
          v₁ v₁' w F (fun j hj => (firstPrep_cons_of_notMem (by simp [Op.supp, hj.2])).mp
            (hU j hj.1))
          (fun j hj => by
            by_cases hjq : j = q
            · subst hjq
              simp [v₁']
            · have hjU : j ∉ U := fun h' => hj ⟨h', hjq⟩
              rw [(hoff j hjq).1, (hoff j hjq).2]
              simpa [v₁', hjq] using hagr j hjU)
          (fun j hj => by simpa [v₁', hj.2] using h0 j hj.1) hp
        refine ⟨w', Function.update F' l (boolOf (if β l then v'.2 q else v'.1 q)),
          ⟨v₁', ⟨Function.update_self _ _ _, fun j hj => by simp [v₁', hj],
            by simpa [v₁'] using hq⟩,
            spath_congr β h p A P v₁' w' F' _ hp' fun z hz =>
              (Function.update_of_ne (hne z hz) _ _).symm⟩,
          hmeas _ F' hF' fun q' e => absurd e (by simp)⟩
      · have hnU : ∀ j ∈ opSupp op, j ∉ U := fun j hj hjU => hpr ⟨j, hjU, by
          have := hU j hjU
          simp only [FirstPrep, (mem_opSupp_iff _ _).mp hj, ↓reduceIte] at this
          exact this⟩
        let v₁' : Fr Q := patch (opSupp op) v₁ v'
        obtain ⟨w', F', hp', hF'⟩ := spath_untouched β h p A P hnd.2 U v₁ v₁' w F
          (fun j hj => (firstPrep_cons_of_notMem fun h' =>
            hnU j ((mem_opSupp_iff _ _).mpr h') hj).mp (hU j hj))
          (fun j hj => by
            by_cases hjo : j ∈ opSupp op
            · simp [v₁', patch, hjo]
            · rw [(sstep_frame hs j hjo).1, (sstep_frame hs j hjo).2]
              simpa [v₁', patch, hjo] using hagr j hj)
          (fun j hj => by
            have hjo : j ∉ opSupp op := fun h' => hnU j h' hj
            simpa [v₁', patch, hjo] using h0 j hj) hp
        refine ⟨w', Function.update F' l (F l), ⟨v₁', ?_,
            spath_congr β h p A P v₁' w' F' _ hp' fun z hz =>
              (Function.update_of_ne (hne z hz) _ _).symm⟩,
          hmeas _ F' hF' fun _ _ => rfl⟩
        rw [Function.update_self]
        refine sstep_local hs (fun j hj => ?_) (fun j hj => by simp [v₁', patch, hj])
          fun j hj => by simp [v₁', patch, hj]
        exact ⟨((hagr j (hnU j hj)).1).symm, ((hagr j (hnU j hj)).2).symm⟩

-- SKEL unit=g15.lr_walk size=M route=induction on P generalizing the set of untouched qubits
/-- **For qubits prepared first the initial `Z` bits are irrelevant**: a binary symplectic path
from bits without `X` part, along a program whose qubits are prepared first, gives a path from
the trivial bits with the same flips of the measurement records. -/
theorem spath_zero_init (β : L → Bool) (A : Finset L) (P : List (L × Op Q))
    (hP : ∀ q, FirstPrep P q) {z₀ : Q → F2} {w : Fr Q} {F : L → Bool}
    (h : SPath β (fun _ => false) (fun _ => false) A P (0, z₀) w F) :
    ∃ (w' : Fr Q) (F' : L → Bool),
      SPath β (fun _ => false) (fun _ => false) A P (0, 0) w' F' ∧ regRec P F' = regRec P F := by
  sorry

/-- **For qubits prepared first the initial `Z` bits are irrelevant**, along a program without
repeated labels. -/
theorem spath_zero_init_of_nodup (β : L → Bool) (A : Finset L) (P : List (L × Op Q))
    (hnd : (P.map Prod.fst).Nodup) (hP : ∀ q, FirstPrep P q) {z₀ : Q → F2} {w : Fr Q}
    {F : L → Bool} (h : SPath β (fun _ => false) (fun _ => false) A P (0, z₀) w F) :
    ∃ (w' : Fr Q) (F' : L → Bool),
      SPath β (fun _ => false) (fun _ => false) A P (0, 0) w' F' ∧ regRec P F' = regRec P F := by
  obtain ⟨w', F', hp, hF⟩ := spath_untouched β _ _ A P hnd Set.univ (0, z₀) (0, 0) w F
    (fun q _ => hP q) (fun q hq => absurd (Set.mem_univ q) hq) (fun _ _ => ⟨rfl, rfl⟩) h
  exact ⟨w', F', hp, regRec_congr_meas P hF⟩

end Init

variable {Out : Type}

/-- **The ancilla sites before the transversal gadgets**: for a location of the gadget of a
location of `C`, the ancilla sites of all blocks; for a location of an EC gadget, no site. -/
def ancZ (C : Circuit Out) (y : Site C.prog × Op (C.Q × Fin 26)) : Finset (C.Q × Fin 26) :=
  match y.1 with
  | Sum.inl _ => ∅
  | Sum.inr _ => univ.image fun q => (q, (0 : Fin 26))

-- SKEL unit=g15.lr_walk size=L route=exists_lineOK; induction on C.prog with EncAt on each block
/-- **The lift of a path to the compact `FT(C)`, from the trivial bits.** Let `C` be a CSS
circuit whose qubits are prepared first, `Ψ` a set of its locations, and `A`, `A'` two fault
paths of `FT(C)` whose bad locations (Procedure 14.1 with `t = 2`) lie in `Ψ`. A binary
symplectic path of `C` from the trivial bits avoiding `Ψ` lifts to a path of the compact
`FT(C)` from the trivial bits avoiding `A ∪ A'`, trivial on the ancilla sites before every
location of a transversal gadget, whose record flip has bare shape over that of the path of
`C`. -/
theorem spath_ftC_zero (C : Circuit Out) (hC : ∀ q, FirstPrep C.prog q) (Ψ : Finset C.L)
    (A A' : Finset (ftC false C).L)
    (hΨ : (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A ∪
      (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A' ⊆ Ψ)
    {w : Fr C.Q} {F : C.L → Bool}
    (h : SPath C.basis (fun _ => false) (fun _ => false) Ψ C.prog (0, 0) w F) :
    ∃ (w' : Fr (C.Q × Fin 26)) (F' : (ftC false C).L → Bool),
      SPathZ (ftC false C).basis (fun _ => false) (fun _ => false)
        (A ∪ A' : Finset (ftC false C).L) (ancZ C) (ftC false C).prog (0, 0) w' F' ∧
        BareFlip C (regRec (L := (ftC false C).L) (ftC false C).prog F') (regRec C.prog F) := by
  sorry

/-- **The lift of a path to the compact `FT(C)`** (Lemma 15.7 in Gram form for the
`[[25, 1, 5]]` code): as `BS5Line.spath_ftC_zero`, for a path of `C` from bits without `X`
part. -/
theorem spath_ftC (C : Circuit Out) (hC : ∀ q, FirstPrep C.prog q) (Ψ : Finset C.L)
    (A A' : Finset (ftC false C).L)
    (hΨ : (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A ∪
      (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A' ⊆ Ψ)
    {z₀ : C.Q → F2} {w : Fr C.Q} {F : C.L → Bool}
    (h : SPath C.basis (fun _ => false) (fun _ => false) Ψ C.prog (0, z₀) w F) :
    ∃ (w' : Fr (C.Q × Fin 26)) (F' : (ftC false C).L → Bool),
      SPathZ (ftC false C).basis (fun _ => false) (fun _ => false)
        (A ∪ A' : Finset (ftC false C).L) (ancZ C) (ftC false C).prog (0, 0) w' F' ∧
        BareFlip C (regRec (L := (ftC false C).L) (ftC false C).prog F') (regRec C.prog F) := by
  obtain ⟨w₁, F₁, h₁, hr⟩ := spath_zero_init_of_nodup C.basis Ψ C.prog C.nodup hC h
  obtain ⟨w', F', hs, hb⟩ := spath_ftC_zero C hC Ψ A A' hΨ h₁
  exact ⟨w', F', hs, hr ▸ hb⟩

end BS5Line
