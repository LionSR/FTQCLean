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

section Blocks

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **Paths with further trivial qubits depend only on the flips of their own locations.** -/
theorem spathZ_congr {β h p : L → Bool} {A : Finset L} {Z : L × Op Q → Finset Q} :
    ∀ {P : List (L × Op Q)} {w w' : Fr Q} {F G : L → Bool},
      SPathZ β h p A Z P w w' F → (∀ y ∈ P, F y.1 = G y.1) → SPathZ β h p A Z P w w' G
  | [], _, _, _, _, h1, _ => h1
  | y :: P, w, w', F, G, h1, hFG => by
    unfold SPathZ at h1 ⊢
    have hP : ∀ z ∈ P, F z.1 = G z.1 := fun z hz => hFG z (List.mem_cons_of_mem _ hz)
    have hy := hFG y List.mem_cons_self
    refine ⟨h1.1, ?_⟩
    by_cases hA : y.1 ∈ A
    · simp only [hA, ↓reduceIte] at h1 ⊢
      exact ⟨hy ▸ h1.2.1, h1.2.2.1, spathZ_congr h1.2.2.2 hP⟩
    · simp only [hA, ↓reduceIte] at h1 ⊢
      obtain ⟨-, w₁, hs, hr⟩ := h1
      exact ⟨w₁, hy ▸ hs, spathZ_congr hr hP⟩

omit [DecidableEq Q] [DecidableEq L] in
/-- A bare logical operator is read off the block alone. -/
theorem EncAt.congr {W W' : Fr (Q × Fin 26)} {q : Q} {c r : Fin 5} {u : F2 × F2}
    (hW : EncAt W q c r u) (h : ∀ i, W'.1 (q, i) = W.1 (q, i) ∧ W'.2 (q, i) = W.2 (q, i)) :
    EncAt W' q c r u := fun i => by
  rw [(h i).1, (h i).2]
  exact hW i

omit [DecidableEq Q] [DecidableEq L] in
/-- The trivial bare logical operator is the trivial block. -/
theorem EncAt.eq_zero {W : Fr (Q × Fin 26)} {q : Q} {c r : Fin 5} (hW : EncAt W q c r (0, 0))
    (i : Fin 26) : W.1 (q, i) = 0 ∧ W.2 (q, i) = 0 := by
  rw [(hW i).1, (hW i).2, zero_mul, zero_mul]
  exact ⟨rfl, rfl⟩

omit [DecidableEq Q] [DecidableEq L] in
/-- The trivial block carries the trivial bare logical operator on every column and row. -/
theorem encAt_zero {W : Fr (Q × Fin 26)} {q : Q} (c r : Fin 5)
    (hW : ∀ i, W.1 (q, i) = 0 ∧ W.2 (q, i) = 0) : EncAt W q c r (0, 0) := fun i => by
  rw [(hW i).1, (hW i).2, zero_mul, zero_mul]
  exact ⟨rfl, rfl⟩

variable (P : List (L × Op Q)) (β : L → Bool) [DecidableEq (Site P)]

/-- **The gadget of a location on encoded frames.** A step of `C` at `l` from `w` to `w₁` with
the flip `a` (an avoided step if `l ∈ Ψ`) lifts to a path through the transversal gadget of `l`
avoiding `S`, from a frame whose blocks of the qubits of `l` carry the bare logical operators of
`w` on the column and the row `cr` to one whose blocks carry those of `w₁`; the other blocks are
unchanged, and at a measurement every line parity of the gadget moves by `a`. -/
theorem gad_walk (S : Finset (Site P)) (Ψ : Finset L) (l : L) (op : Op Q) (cr : Fin 5 × Fin 5)
    (hS : l ∉ Ψ → ∀ p, gs P l p ∈ S → Off p cr) {w w₁ : Fr Q} {a : Bool}
    (hst : l ∉ Ψ → SStep (β l) false false op w w₁ a)
    (hΨ : l ∈ Ψ → ZeroOn w op ∧ w₁ = w ∧ a = false) (W : Fr (Q × Fin 26))
    (hW : ∀ q ∈ opSupp op, EncAt W q cr.1 cr.2 (w.1 q, w.2 q)) :
    ∃ (W₁ : Fr (Q × Fin 26)) (G : Site P → Bool),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
        ((gadProg P l op).map (gC P)) W W₁ G ∧
      (∀ q ∈ opSupp op, EncAt W₁ q cr.1 cr.2 (w₁.1 q, w₁.2 q)) ∧
      (∀ s : Q × Fin 26, s.1 ∉ opSupp op → W₁.1 s = W.1 s ∧ W₁.2 s = W.2 s) ∧
      ∀ q, op = .meas q → lp (β l) (fun p => G (gs P l p)) = fun _ => a := by
  by_cases hl : l ∈ Ψ
  · obtain ⟨hz, rfl, rfl⟩ := hΨ hl
    refine ⟨W, fun _ => false, gad_spath_zero P β l op S W fun q hq i => ?_, hW,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ => lp_zero _⟩
    rw [(hW q hq i).1, (hW q hq i).2, (hz q hq).1, (hz q hq).2, zero_mul, zero_mul]
    exact ⟨rfl, rfl⟩
  have hS' := hS hl
  have hs := hst hl
  cases op with
  | prep q =>
    obtain ⟨W₁, G, hp, he, hf⟩ :=
      gad_spath_prep P β l q S cr.1 cr.2 hS' hs W _ (hW q (by simp [opSupp]))
    refine ⟨W₁, G, hp, fun q' hq' => ?_, fun s hs => hf s ?_, fun _ e => absurd e (by simp)⟩
    · rw [show q' = q by simpa [opSupp] using hq']
      exact he
    · simpa [opSupp] using hs
  | meas q =>
    obtain ⟨W₁, G, hp, he, hf, hlp⟩ :=
      gad_spath_meas P β l q S cr.1 cr.2 hS' hs W (hW q (by simp [opSupp]))
    refine ⟨W₁, G, hp, fun q' hq' => ?_, fun s hs => hf s ?_, fun _ _ => hlp⟩
    · rw [show q' = q by simpa [opSupp] using hq']
      exact he
    · simpa [opSupp] using hs
  | cnot a b hab =>
    obtain ⟨W₁, hp, ha, hb, hf⟩ := gad_spath_cnot P β l a b hab S cr.1 cr.2 hS' hs W
      (hW a (by simp [opSupp])) (hW b (by simp [opSupp]))
    refine ⟨W₁, fun _ => false, hp, fun q' hq' => ?_, fun s hs => ?_,
      fun _ e => absurd e (by simp)⟩
    · simp only [opSupp, mem_insert, mem_singleton] at hq'
      rcases hq' with rfl | rfl
      · exact ha
      · exact hb
    · simp only [opSupp, mem_insert, mem_singleton, not_or] at hs
      exact hf s hs.1 hs.2
  | wait q =>
    obtain ⟨-, hw⟩ := hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hw
    subst hw
    exact ⟨W, fun _ => false, gad_spath_wait P β l q S cr.1 cr.2 hS' W _ (hW q (by simp [opSupp])),
      hW, fun _ _ => ⟨rfl, rfl⟩, fun _ e => absurd e (by simp)⟩

/-- **The EC gadgets of the outgoing links of a location on encoded frames.** Let the blocks of
the qubits `qs` carry bare logical operators `u` on the column and the row `cr`, and let every
link of `l` either carry the trivial operator or have its EC gadget free of `S` in the round
`sw k`, off `cr` before it and off `tgt k` after it. Then the frames pass through the EC gadgets
of the links of `l` on `qs`, without flips, to frames whose block of each qubit of a link `k`
carries its operator on `tgt k`; the other blocks are unchanged. -/
theorem ecs_walk (S : Finset (Site P)) (l : L) (cr : Fin 5 × Fin 5)
    (tgt : Lnk P → Fin 5 × Fin 5) (sw : Lnk P → Fin 9) (u : Q → F2 × F2)
    (hk : ∀ k : Lnk P, k.val.1 = l → u k.val.2 = (0, 0) ∨
      ((∀ e : ELab, e.1.1 = sw k → es P k e ∉ S) ∧
        (∀ ch : Chk, ch.1 < sw k →
          (es P k (ch, 1) ∈ S → Off (p1 ch) cr) ∧ (es P k (ch, 2) ∈ S → Off (p2 ch) cr)) ∧
        ∀ ch : Chk, sw k < ch.1 →
          (es P k (ch, 1) ∈ S → Off (p1 ch) (tgt k)) ∧
            (es P k (ch, 2) ∈ S → Off (p2 ch) (tgt k)))) :
    ∀ (qs : List Q), qs.Nodup → ∀ W : Fr (Q × Fin 26), (∀ q ∈ qs, EncAt W q cr.1 cr.2 (u q)) →
      ∃ W' : Fr (Q × Fin 26),
        SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
          ((ecsOf P l qs).map (gC P)) W W' (fun _ => false) ∧
        (∀ q ∈ qs, ∃ cr' : Fin 5 × Fin 5, EncAt W' q cr'.1 cr'.2 (u q) ∧
          ∀ k : Lnk P, k.val = (l, q) → cr' = tgt k) ∧
        ∀ s : Q × Fin 26, s.1 ∉ qs → W'.1 s = W.1 s ∧ W'.2 s = W.2 s
  | [], _, W, _ => ⟨W, rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => ⟨rfl, rfl⟩⟩
  | q :: qs, hnd, W, hW => by
    rw [List.nodup_cons] at hnd
    have hq := hW q List.mem_cons_self
    obtain ⟨W₁, hp₁, he₁, hf₁⟩ : ∃ W₁ : Fr (Q × Fin 26),
        SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
          ((if h : BitTower.IsLink (CSSTower.skel P) (l, q) then ecProg P ⟨(l, q), h⟩
            else []).map (gC P)) W W₁ (fun _ => false) ∧
        (∃ cr' : Fin 5 × Fin 5, EncAt W₁ q cr'.1 cr'.2 (u q) ∧
          ∀ k : Lnk P, k.val = (l, q) → cr' = tgt k) ∧
        ∀ s : Q × Fin 26, s.1 ≠ q → W₁.1 s = W.1 s ∧ W₁.2 s = W.2 s := by
      by_cases hL : BitTower.IsLink (CSSTower.skel P) (l, q)
      · rw [dite_eq_left hL]
        have hkk : ∀ k' : Lnk P, k'.val = (l, q) → tgt k' = tgt ⟨(l, q), hL⟩ := fun k' e => by
          rw [show k' = ⟨(l, q), hL⟩ from Subtype.ext e]
        rcases hk ⟨(l, q), hL⟩ rfl with h0 | ⟨hρ, hlt, hgt⟩
        · change u q = (0, 0) at h0
          rw [h0] at hq ⊢
          exact ⟨W, ec_spath_zero P β _ S W hq.eq_zero,
            ⟨tgt ⟨(l, q), hL⟩, encAt_zero _ _ hq.eq_zero, fun k' e => (hkk k' e).symm⟩,
            fun _ _ => ⟨rfl, rfl⟩⟩
        · obtain ⟨W₁, hp, he, hf⟩ := ec_spath P β ⟨(l, q), hL⟩ S _ cr _ hρ hlt hgt W (u q) hq
          exact ⟨W₁, hp, ⟨_, he, fun k' e => (hkk k' e).symm⟩, hf⟩
      · rw [dite_eq_right hL]
        exact ⟨W, rfl, ⟨cr, hq, fun k' e => absurd (e ▸ k'.property) hL⟩,
          fun _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨W₂, hp₂, he₂, hf₂⟩ := ecs_walk S l cr tgt sw u hk qs hnd.2 W₁ fun q' hq' =>
      (hW q' (List.mem_cons_of_mem _ hq')).congr fun i =>
        hf₁ (q', i) fun e => hnd.1 (e ▸ hq')
    refine ⟨W₂, ?_, fun q' hq' => ?_, fun s hs => ?_⟩
    · rw [ecsOf, List.flatMap_cons, List.map_append]
      exact spath_append _ _ _ S _ _ _ W W₁ W₂ hp₁ hp₂
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · obtain ⟨cr', he, ht⟩ := he₁
        exact ⟨cr', he.congr fun i => hf₂ (q', i) hnd.1, ht⟩
      · exact he₂ q' hq'
    · rw [List.mem_cons, not_or] at hs
      obtain ⟨a1, a2⟩ := hf₂ s hs.2
      obtain ⟨b1, b2⟩ := hf₁ s hs.1
      exact ⟨a1.trans b1, a2.trans b2⟩

end Blocks

variable {Out : Type}

/-- **The ancilla sites before the transversal gadgets**: for a location of the gadget of a
location of `C`, the ancilla sites of all blocks; for a location of an EC gadget, no site. -/
def ancZ (C : Circuit Out) (y : Site C.prog × Op (C.Q × Fin 26)) : Finset (C.Q × Fin 26) :=
  match y.1 with
  | Sum.inl _ => ∅
  | Sum.inr _ => univ.image fun q => (q, (0 : Fin 26))

/-- **Every block carries the bare logical operator of its qubit**: the block of `q` in `W`
carries the bits of `q` in `w`, on the column and the row of the next location of `R` acting on
`q` if there is one. -/
def BlockEnc (C : Circuit Out) (cl : C.L → Fin 5 × Fin 5) (R : List (C.L × Op C.Q))
    (w : Fr C.Q) (W : Fr (C.Q × Fin 26)) : Prop :=
  ∀ q, ∃ cr : Fin 5 × Fin 5, EncAt W q cr.1 cr.2 (w.1 q, w.2 q) ∧
    ∀ l', BitTower.firstUse (CSSTower.skel R) q = some l' → cr = cl l'

/-- **The walk**: along a suffix `R` of the program of `C`, a path of `C` avoiding `Ψ` lifts,
from a frame whose blocks carry the bare logical operators of the bits of `C`
(`BS5Line.BlockEnc`), to a path of the blocks of `R` in the compact `FT(C)` avoiding `S`,
trivial on the ancilla sites before every transversal location, without flips in the EC
gadgets, and moving every line parity of the gadget of a measurement by its flip in `C`. -/
theorem walk (C : Circuit Out) [DecidableEq (Site C.prog)] (Ψ : Finset C.L)
    (S : Finset (Site C.prog)) (cl : C.L → Fin 5 × Fin 5) (sw : Lnk C.prog → Fin 9)
    (hok : LineOK C Ψ S cl sw) :
    ∀ (R : List (C.L × Op C.Q)) (w wf : Fr C.Q) (F : C.L → Bool) (W : Fr (C.Q × Fin 26)),
      (∃ pre, C.prog = pre ++ R) →
      SPath C.basis (fun _ => false) (fun _ => false) Ψ R w wf F → BlockEnc C cl R w W →
      ∃ (W' : Fr (C.Q × Fin 26)) (F' : Site C.prog → Bool),
        SPathZ (ftBasis C.prog C.basis false) (fun _ => false) (fun _ => false) S (ancZ C)
          ((R.flatMap (blockProg C.prog)).map (gC C.prog)) W W' F' ∧
        (∀ k e, F' (es C.prog k e) = false) ∧
        ∀ l q, (l, Op.meas q) ∈ R → lp (C.basis l) (fun p => F' (gs C.prog l p)) = fun _ => F l
  | [], _, _, _, W, _, _, _ =>
    ⟨W, fun _ => false, rfl, fun _ _ => rfl, fun _ _ h => absurd h List.not_mem_nil⟩
  | (l, op) :: R, w, wf, F, W, ⟨pre, hpre⟩, hpath, henc => by
    -- the step of `C`
    obtain ⟨w₁, hst, hΨ, hrest⟩ : ∃ w₁ : Fr C.Q,
        (l ∉ Ψ → SStep (C.basis l) false false op w w₁ (F l)) ∧
        (l ∈ Ψ → ZeroOn w op ∧ w₁ = w ∧ F l = false) ∧
        SPath C.basis (fun _ => false) (fun _ => false) Ψ R w₁ wf F := by
      unfold SPath at hpath
      by_cases hl : l ∈ Ψ
      · simp only [hl, ↓reduceIte] at hpath
        exact ⟨w, fun h => absurd hl h, fun _ => ⟨hpath.2.1, rfl, hpath.1⟩, hpath.2.2⟩
      · simp only [hl, ↓reduceIte] at hpath
        obtain ⟨w₁, h1, h2⟩ := hpath
        exact ⟨w₁, fun _ => h1, fun h => absurd h hl, h2⟩
    have hframe : ∀ q ∉ opSupp op, w₁.1 q = w.1 q ∧ w₁.2 q = w.2 q := fun q hq => by
      by_cases hl : l ∈ Ψ
      · rw [(hΨ hl).2.1]
        exact ⟨rfl, rfl⟩
      · exact sstep_frame (hst hl) q hq
    -- the labels
    have hnd := C.nodup
    rw [hpre, List.map_append, List.map_cons, List.nodup_append] at hnd
    have hlR : l ∉ R.map Prod.fst := (List.nodup_cons.mp hnd.2.1).1
    have hlpre : l ∉ pre.map Prod.fst := fun h => hnd.2.2 l h l List.mem_cons_self rfl
    have hlpre' : l ∉ (CSSTower.skel pre).map Prod.fst := by rwa [CSSTower.map_fst_skel]
    have hnext : ∀ q, BitTower.nextUse (CSSTower.skel C.prog) l q =
        BitTower.firstUse (CSSTower.skel R) q := fun q => by
      rw [hpre, CSSTower.skel_append, CSSTower.skel_cons, BitTower.nextUse_append _ hlpre']
    have houts : BitTower.outs (CSSTower.skel C.prog) l = op.supp := by
      rw [hpre, CSSTower.skel_append, CSSTower.skel_cons, BitTower.outs_append _ hlpre',
        CSSTower.Op.supp_toBit]
    have hcons : ∀ k : Lnk C.prog, k.val.1 = l →
        BitTower.firstUse (CSSTower.skel R) k.val.2 = some k.cons := fun k hk => by
      rw [← hnext, ← hk]
      exact k.nextUse_eq
    have hksupp : ∀ k : Lnk C.prog, k.val.1 = l → k.val.2 ∈ opSupp op := fun k hk => by
      rw [mem_opSupp_iff, ← houts, ← hk]
      exact k.property.1
    -- the gadget of `l`
    have hW : ∀ q ∈ opSupp op, EncAt W q (cl l).1 (cl l).2 (w.1 q, w.2 q) := fun q hq => by
      obtain ⟨cr, he, hcr⟩ := henc q
      rw [← hcr l (by rw [CSSTower.skel_cons, BitTower.firstUse_cons, CSSTower.Op.supp_toBit,
        ite_eq_left ((mem_opSupp_iff _ _).mp hq)])]
      exact he
    obtain ⟨W₁, G, hg, he₁, hf₁, hm₁⟩ :=
      gad_walk C.prog C.basis S Ψ l op (cl l) (hok.gad l) hst hΨ W hW
    -- the EC gadgets of its outgoing links
    have hkok : ∀ k : Lnk C.prog, k.val.1 = l → (w₁.1 k.val.2, w₁.2 k.val.2) = (0, 0) ∨
        ((∀ e : ELab, e.1.1 = sw k → es C.prog k e ∉ S) ∧
          (∀ ch : Chk, ch.1 < sw k → (es C.prog k (ch, 1) ∈ S → Off (p1 ch) (cl l)) ∧
            (es C.prog k (ch, 2) ∈ S → Off (p2 ch) (cl l))) ∧
          ∀ ch : Chk, sw k < ch.1 → (es C.prog k (ch, 1) ∈ S → Off (p1 ch) (cl k.cons)) ∧
            (es C.prog k (ch, 2) ∈ S → Off (p2 ch) (cl k.cons))) := fun k hk => by
      by_cases hl : l ∈ Ψ
      · obtain ⟨hz, e, -⟩ := hΨ hl
        rw [e]
        exact Or.inl (Prod.ext (hz _ (hksupp k hk)).1 (hz _ (hksupp k hk)).2)
      by_cases hc : k.cons ∈ Ψ
      · obtain ⟨h1, h2⟩ :=
          spath_zero_of_firstUse R w₁ wf F k.val.2 k.cons hrest (hcons k hk) hc
        exact Or.inl (Prod.ext h1 h2)
      · have hl' : (wir C.nodup).prod k ∉ Ψ := by
          change k.val.1 ∉ Ψ
          rwa [hk]
        have hb := hok.before k hl' hc
        change ∀ ch : Chk, ch.1 < sw k →
          (es C.prog k (ch, 1) ∈ S → Off (p1 ch) (cl k.val.1)) ∧
            (es C.prog k (ch, 2) ∈ S → Off (p2 ch) (cl k.val.1)) at hb
        rw [hk] at hb
        exact Or.inr ⟨hok.free k hl' hc, hb, hok.after k hl' hc⟩
    obtain ⟨W₂, hec, he₂, hf₂⟩ := ecs_walk C.prog C.basis S l (cl l) (fun k => cl k.cons) sw
      (fun q => (w₁.1 q, w₁.2 q)) hkok op.supp op.supp_nodup W₁
      fun q hq => he₁ q ((mem_opSupp_iff _ _).mpr hq)
    -- the rest of the walk
    have henc' : BlockEnc C cl R w₁ W₂ := fun q => by
      by_cases hq : q ∈ op.supp
      · obtain ⟨cr', he, ht⟩ := he₂ q hq
        refine ⟨cr', he, fun l' hl' => ?_⟩
        have hL : BitTower.IsLink (CSSTower.skel C.prog) (l, q) :=
          ⟨by rw [houts]; exact hq, by rw [hnext, hl']; rfl⟩
        have e := BitTower.Link.nextUse_eq (⟨(l, q), hL⟩ : Lnk C.prog)
        change BitTower.nextUse (CSSTower.skel C.prog) l q = _ at e
        rw [hnext, hl', Option.some_inj] at e
        rw [ht ⟨(l, q), hL⟩ rfl, ← e]
      · have hqo : q ∉ opSupp op := fun h => hq ((mem_opSupp_iff _ _).mp h)
        obtain ⟨cr, he, hcr⟩ := henc q
        refine ⟨cr, ?_, fun l' hl' => hcr l' ?_⟩
        · rw [(hframe q hqo).1, (hframe q hqo).2]
          refine he.congr fun i => ?_
          obtain ⟨a1, a2⟩ := hf₂ (q, i) hq
          obtain ⟨b1, b2⟩ := hf₁ (q, i) hqo
          exact ⟨a1.trans b1, a2.trans b2⟩
        · rw [CSSTower.skel_cons, BitTower.firstUse_cons, CSSTower.Op.supp_toBit, ite_eq_right hq]
          exact hl'
    obtain ⟨W₃, F₃, hz₃, hec₃, hm₃⟩ :=
      walk C Ψ S cl sw hok R w₁ wf F W₂ ⟨pre ++ [(l, op)], by rw [hpre]; simp⟩ hrest henc'
    -- the flips: none in the EC gadgets, those of the gadget of `l`, then those of the rest
    let F' : Site C.prog → Bool := Sum.elim (fun _ => false) fun g =>
      if g.1 = l then G (Sum.inr g) else F₃ (Sum.inr g)
    have hfst : ∀ {X : List (Site C.prog × Op (BQ C.prog))} {y}, y ∈ X.map (gC C.prog) →
        y.1 ∈ X.map Prod.fst := fun hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact List.mem_map_of_mem hx
    have htail : ∀ y ∈ (R.flatMap (blockProg C.prog)).map (gC C.prog), F₃ y.1 = F' y.1 :=
      fun y hy => by
        have ho := hfst hy
        rw [List.map_flatMap, List.mem_flatMap] at ho
        obtain ⟨x, hx, hs⟩ := ho
        have hne : owner C.prog y.1 ≠ l := fun e => hlR (by
          rw [← e, owner_of_mem_block hs]
          exact List.mem_map_of_mem hx)
        rcases hy1 : y.1 with ⟨k, e⟩ | g
        · exact hec₃ k e
        · rw [hy1] at hne
          exact (ite_eq_right (c := g.1 = l) hne).symm
    refine ⟨W₃, F', ?_, fun k e => rfl, fun l' q hm => ?_⟩
    · rw [List.flatMap_cons, List.map_append, blockProg, List.map_append, List.append_assoc]
      refine spathZ_append _ _ _ S (ancZ C) F' _ _ W W₁ W₃ ?_
        (spathZ_append _ _ _ S (ancZ C) F' _ _ W₁ W₂ W₃ ?_ (spathZ_congr hz₃ htail))
      · refine spathZ_congr (spathZ_of_frame _ _ _ S (ancZ C) G _ W W₁ hg fun y hy q hq => ?_)
          fun y hy => ?_
        · rw [gadProg_map_gC] at hy
          obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
          obtain ⟨q', -, rfl⟩ := mem_image.mp hq
          refine ⟨(henc q').choose_spec.1.anc, fun z hz hmem => ?_⟩
          rw [gadProg_map_gC] at hz
          obtain ⟨p', -, rfl⟩ := List.mem_map.mp hz
          rw [opSupp_map] at hmem
          obtain ⟨q'', -, h⟩ := mem_image.mp hmem
          exact Fin.succ_ne_zero _ (congrArg Prod.snd h)
        · rw [gadProg_map_gC] at hy
          obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
          simp [F', DagExRec.Site.gad]
      · refine spathZ_congr (spathZ_of_frame _ _ _ S (ancZ C) (fun _ => false) _ W₁ W₂ hec
          fun y hy q hq => ?_) fun y hy => ?_
        · obtain ⟨k, e, -, -, h⟩ := mem_ecsOf (hfst hy)
          rw [ancZ, h] at hq
          exact absurd hq (notMem_empty q)
        · obtain ⟨k, e, -, -, h⟩ := mem_ecsOf (hfst hy)
          rw [h]
          rfl
    · rcases List.mem_cons.mp hm with e | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        simpa [F', DagExRec.Site.gad] using hm₁ q rfl
      · have hne : l' ≠ l := fun e => hlR (e ▸ List.mem_map_of_mem hm)
        simpa [F', DagExRec.Site.gad, hne] using hm₃ l' q hm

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
  have _ := hC
  let _ : DecidableEq (Site C.prog) := (ftC false C).decEqL
  obtain ⟨cl, sw, hok⟩ := exists_lineOK C Ψ A A' hΨ
  obtain ⟨W', F', hz, hec, hm⟩ := walk C Ψ (A ∪ A') cl sw hok C.prog (0, 0) w F 0 ⟨[], rfl⟩ h
    fun q => ⟨(BitTower.firstUse (CSSTower.skel C.prog) q).elim (0, 0) cl,
      fun i => ⟨by simp, by simp⟩, fun l' hl' => by rw [hl']; rfl⟩
  have hrec : ∀ (s : Site C.prog) (op : Op (C.Q × Fin 26)), (s, op) ∈ (ftC false C).prog →
      regRec (L := (ftC false C).L) (ftC false C).prog F' s = (HTower.isMeas op && F' s) :=
    fun s op hm => regRec_of_mem (ftC false C).nodup F' hm
  refine ⟨W', F', hz, fun k e => ?_, fun l => ?_⟩
  · obtain ⟨⟨s, op⟩, hm, hs⟩ := List.mem_map.mp ((ftC false C).complete (es C.prog k e))
    change s = es C.prog k e at hs
    subst hs
    rw [hrec _ op hm, hec k e, Bool.and_false]
  · obtain ⟨⟨l', op⟩, hm', rfl⟩ := List.mem_map.mp (C.complete l)
    rw [regRec_of_mem C.nodup F hm']
    have hg : ∀ p, (gs C.prog l' p, cmap (σB C.prog) (gadOp C.prog op p)) ∈
        (ftC false C).prog := fun p =>
      List.mem_map.mpr ⟨(gs C.prog l' p, gadOp C.prog op p), List.mem_flatMap.mpr ⟨(l', op), hm',
        List.mem_append_left _ (List.mem_map.mpr ⟨p, mem_posList p, rfl⟩)⟩, rfl⟩
    have hcm : ∀ p, HTower.isMeas (cmap (σB C.prog) (gadOp C.prog op p)) = HTower.isMeas op :=
      fun p => by
        cases op with
        | cnot a b hab =>
          simp only [gadOp, cmap]
          split <;> rfl
        | _ => rfl
    simp only [hrec _ _ (hg _), hcm]
    cases op with
    | meas q => simpa [HTower.isMeas] using hm l' q hm'
    | _ => exact lp_zero _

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
