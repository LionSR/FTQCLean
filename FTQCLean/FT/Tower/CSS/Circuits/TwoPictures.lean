/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.PauliLocality

/-!
# Lemma 14.5 for CSS circuits: the part that does not depend on the code

A level of a tower of CSS circuits is proved in four steps: a step lemma keeps an invariant between
the run of the circuit `C`, the run of its simulation `FT(C)` and a classical decoder; the
induction along the circuit gives the decoded record of one picture; the linearity of the runs
separates the faults from the random tape; and the X and Z pictures together give the outcome. Only
what the gadgets do to the blocks depends on the code. This file proves the rest.

## Main statements

* `CSSTower.exists_run_gen`: the induction along the circuit, for any invariant.
* `CSSTower.WireInv.step`: one step of Lemma 14.5, for any code: a good location is ideal in `C`, a
  bad one gets the decoded outputs as its fault.
* `CSSTower.decoded_r_eq`: the frame decomposition of the decoded record in one picture.
* `CSSTower.Circuit.sim_of_pictures`, `CSSTower.Circuit.exists_sim_of_pictures`: the outcome of
  the simulation from its two pictures.
* `CSSTower.Circuit.readout_pictures`: a decoder that reads one picture sees the run of that
  picture.
* `CSSTower.Circuit.exists_real_of_sim`, `LevelReduction.ideal_eq`: the outcome distributions.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Lemma 14.5 with Section 14.2 (Procedure 14.1, Definition 14.4).
-/

open Finset

/-- **A level reduction keeps the ideal outcome distribution**: without faults there is no bad
location, and a realization of either circuit without faults is the ideal one. -/
theorem LevelReduction.ideal_eq {Loc₁ Loc₀ Out : Type*} [Fintype Out] {N₁ : NoisyCircuit Loc₁ Out}
    {N₀ : NoisyCircuit Loc₀ Out} (R : LevelReduction N₁ N₀) (h : R.bad ∅ = ∅) (r : N₁.Real ∅) :
    N₁.ideal = N₀.ideal := by
  obtain ⟨r', hr'⟩ := R.sim r
  rw [← N₁.out_empty r, ← hr', N₀.out_eq_ideal r' h]

namespace CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-! ### The induction along the circuit -/

/-- `V` holds at every location of the list, with the state of the decoder there. -/
def AllV {T X : Type} (V : T → X → Prop) (trS : T → X → T) : List X → T → Prop
  | [], _ => True
  | x :: xs, t => V t x ∧ AllV V trS xs (trS t x)

theorem AllV.forall_mem {T X : Type} {V : X → Prop} {trS : T → X → T} :
    ∀ {xs : List X} {t : T}, AllV (fun _ x => V x) trS xs t → ∀ x ∈ xs, V x
  | [], _, _, _, h => by simp at h
  | _ :: _, _, hv, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact hv.1
    · exact hv.2.forall_mem x h

/-- **Lemma 14.5 along the circuit, for any invariant**: if every location keeps the invariant
`Inv` between the run of `C` (basis `β`), the run of the simulation (blocks `blk`) and the decoder
(steps `trS`), with a fault of `C` only at the bad locations `B`, then from any state satisfying
the invariant the run of `C` with faults at bad locations only (and the tape `τ`) is related by
`Rel` to the decoder; when `I` holds the tape is `pT` and the validity `V` (which may depend on the
state of the decoder) holds along the run. The records `r'` read by the decoder are those of the
run at the sites `M`. -/
theorem exists_run_gen {Qf Lf T : Type} [DecidableEq Qf] [DecidableEq Lf]
    {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) (β : L → Bool)
    (blk : L × Op Q → List (Lf × Op Qf)) (βf : Lf → Bool) (Ff : Lf → PF) (ωf : Lf → Bool)
    (M : Lf → Prop) (r' : Lf → Bool)
    (Inv : List (L × Op Q) → PSt Q L → PSt Qf Lf → T → Prop) (trS : T → L × Op Q → T)
    (B : Finset L) (pT : L → Bool) (V : T → L × Op Q → Prop) (I : Prop)
    (Rel : PSt Q L → T → Prop)
    (hstep : ∀ {pre rest : List (L × Op Q)} {l : L} {op : Op Q} {sC : PSt Q L}
      {sF : PSt Qf Lf} {tr : T}, pre ++ (l, op) :: rest = P → Inv ((l, op) :: rest) sC sF tr →
      (∀ s ∈ (blk (l, op)).map Prod.fst, M s → r' s = (run βf (blk (l, op)) Ff ωf sF).r s) →
      ∃ (f : PF) (w : Bool), (l ∉ B → f = 0) ∧ (I → w = pT l ∧ V tr (l, op)) ∧
        Inv rest (step (β l) l op f w sC) (run βf (blk (l, op)) Ff ωf sF) (trS tr (l, op)))
    (hend : ∀ sC sF tr, Inv [] sC sF tr → Rel sC tr)
    (hblk : ∀ x y, x ∈ P → y ∈ P → x.1 ≠ y.1 → ∀ s ∈ (blk x).map Prod.fst,
      s ∉ (blk y).map Prod.fst) :
    ∀ (rest pre : List (L × Op Q)), pre ++ rest = P → ∀ (sC : PSt Q L) (sF : PSt Qf Lf) (tr : T),
      Inv rest sC sF tr → (∀ s, M s → r' s = (run βf (rest.flatMap blk) Ff ωf sF).r s) →
      ∃ (G : L → PF) (τ : L → Bool), (∀ l, l ∉ B → G l = 0) ∧
        Rel (run β rest G τ sC) (rest.foldl trS tr) ∧
        (I → (∀ x ∈ rest, τ x.1 = pT x.1) ∧ AllV V trS rest tr) := by
  intro rest
  induction rest with
  | nil =>
    intro _ _ sC sF tr hinv _
    exact ⟨0, 0, fun _ _ => rfl, hend _ _ _ hinv, fun _ => ⟨by simp, trivial⟩⟩
  | cons x rest ih =>
    intro pre hpre sC sF tr hinv hr'
    obtain ⟨l, op⟩ := x
    have hlrest : l ∉ rest.map Prod.fst := by
      have h := hpre ▸ hP
      rw [List.map_append, List.nodup_append] at h
      exact (List.nodup_cons.mp h.2.1).1
    have hrB : ∀ s ∈ (blk (l, op)).map Prod.fst, M s →
        r' s = (run βf (blk (l, op)) Ff ωf sF).r s := by
      intro s hs hM
      rw [hr' s hM, List.flatMap_cons, run_append,
        run_r_of_notMem (block_notMem_rest hP hpre hblk s hs)]
    obtain ⟨f, w, hf, hw, hinv'⟩ := hstep hpre hinv hrB
    obtain ⟨G, τ, hG, hrun, hid⟩ := ih (pre ++ [(l, op)]) (by simpa using hpre) _ _ _ hinv'
      (fun s hM => by rw [hr' s hM, List.flatMap_cons, run_append])
    have hne : ∀ y ∈ rest, y.1 ≠ l := fun y hy he =>
      hlrest (he ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
    refine ⟨Function.update G l f, Function.update τ l w, fun l' hl' => ?_, ?_,
      fun hI => ⟨fun y hy => ?_, ⟨(hw hI).2, (hid hI).2⟩⟩⟩
    · by_cases h : l' = l
      · subst h
        simp [hf hl']
      · simp [h, hG l' hl']
    · rw [run_cons, List.foldl_cons]
      simp only [Function.update_self]
      rw [run_congr (β' := β) (F' := G) (ω' := τ) fun y hy => ⟨rfl, ?_, ?_⟩]
      · exact hrun
      · simp [hne y hy]
      · simp [hne y hy]
    · rcases List.mem_cons.mp hy with rfl | hy
      · simp [(hw hI).1]
      · simp only [Function.update_of_ne (hne y hy)]
        exact (hid hI).1 y hy

/-! ### One step of Lemma 14.5 -/

section Step

variable {P : List (L × Op Q)}

theorem link_facts (hP : (P.map Prod.fst).Nodup) {pre rest : List (L × Op Q)} {l : L}
    {op : Op Q} (hpre : pre ++ (l, op) :: rest = P) :
    (∀ q, BitTower.nextUse (skel P) l q = BitTower.firstUse (skel rest) q) ∧
      BitTower.outs (skel P) l = op.supp ∧ l ∉ rest.map Prod.fst := by
  have hnd : ((pre ++ (l, op) :: rest).map Prod.fst).Nodup := hpre ▸ hP
  rw [List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hnd
  have hlpre : l ∉ (skel pre).map Prod.fst := by
    rw [map_fst_skel]
    exact fun h => hnd.2.2 l h l (by simp) rfl
  refine ⟨fun q => ?_, ?_, hnd.2.1.1⟩
  · rw [← hpre, skel_append, skel_cons]
    exact BitTower.nextUse_append _ hlpre q
  · rw [← hpre, skel_append, skel_cons, BitTower.outs_append _ hlpre, Op.supp_toBit]

theorem link_of (hP : (P.map Prod.fst).Nodup) {pre rest : List (L × Op Q)} {l : L} {op : Op Q}
    (hpre : pre ++ (l, op) :: rest = P) {q : Q} {j : L} (hq : q ∈ op.supp)
    (hj : BitTower.firstUse (skel rest) q = some j) :
    ∃ hk : BitTower.IsLink (skel P) (l, q),
      BitTower.Link.cons (⟨(l, q), hk⟩ : BitTower.Link (skel P)) = j := by
  obtain ⟨hn, ho, -⟩ := link_facts hP hpre
  have hk : BitTower.IsLink (skel P) (l, q) := ⟨by rw [ho]; exact hq, by simp [hn, hj]⟩
  refine ⟨hk, Option.some_inj.mp ?_⟩
  rw [← BitTower.Link.nextUse_eq ⟨(l, q), hk⟩]
  exact (hn q).trans hj

/-- A bad location of `C` can be given any outputs by a fault. -/
theorem exists_fault (b : Bool) (l : L) (op : Op Q) (w : Bool) (s : PSt Q L) (dv : Q → Bool)
    (dr : Bool) : ∃ f : PF, (∀ q ∈ op.supp, (step b l op f w s).v q = dv q) ∧
      ∀ q, op = .meas q → b = false → (step b l op f w s).r l = dr := by
  cases op with
  | prep q =>
    refine ⟨((dv q + (if b then w else 0), 0), 0), fun q' hq => ?_, fun _ h => by cases h⟩
    simp only [Op.supp, List.mem_singleton] at hq
    subst hq
    simp only [step, Function.update_self]
    grind
  | cnot a c h =>
    cases b
    · refine ⟨((dv a + s.v a, dv c + s.v c + s.v a), 0), fun q' hq => ?_, fun _ h => by cases h⟩
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne h,
          Function.update_self]
        grind
      · simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_self]
        grind
    · refine ⟨((dv a + s.v a + s.v c, dv c + s.v c), 0), fun q' hq => ?_, fun _ h => by cases h⟩
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [step, ↓reduceIte, Function.update_of_ne h, Function.update_self]
        grind
      · simp only [step, ↓reduceIte, Function.update_self]
        grind
  | meas q =>
    cases b
    · refine ⟨((dv q + s.v q, 0), dr + s.v q), fun q' hq => ?_, fun _ _ _ => ?_⟩
      · simp only [Op.supp, List.mem_singleton] at hq
        subst hq
        simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_self]
        grind
      · simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_self]
        grind
    · refine ⟨((dv q + s.v q + w, 0), 0), fun q' hq => ?_, fun _ _ h => by cases h⟩
      simp only [Op.supp, List.mem_singleton] at hq
      subst hq
      simp only [step, ↓reduceIte, Function.update_self]
      grind
  | wait q =>
    refine ⟨((dv q + s.v q, 0), 0), fun q' hq => ?_, fun _ h => by cases h⟩
    simp only [Op.supp, List.mem_singleton] at hq
    subst hq
    simp only [step, Function.update_self]
    grind

theorem step_r_self (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) (s : PSt Q L)
    (h : ∀ q, op = .meas q → b = true) : (step b l op f w s).r l = s.r l := by
  cases op with
  | meas q =>
    rw [h q rfl]
    rfl
  | _ => cases b <;> rfl

omit [DecidableEq L] in
/-- The first use of a qubit from a location on: that location if it acts on the qubit. -/
theorem firstUse_skel_cons (l : L) (op : Op Q) (P' : List (L × Op Q)) (q : Q) :
    BitTower.firstUse (skel ((l, op) :: P')) q =
      if q ∈ op.supp then some l else BitTower.firstUse (skel P') q := by
  rw [skel_cons, BitTower.firstUse_cons, Op.supp_toBit]

/-- **The invariant of Lemma 14.5 on the record and on the wires**, before the locations `rest`,
in the picture where the locations of basis `false` are the `Z` measurements: the decoded record
`reg` is the record of `C`, and on every qubit `q` whose next location `j` is not in `B` the block
of `q` has the bit of `C` in the sense `R j q`. -/
def WireInv (β : L → Bool) (B : Finset L) (R : L → Q → Bool → Prop) (reg : L → Bool)
    (rest : List (L × Op Q)) (sC : PSt Q L) : Prop :=
  (∀ l, β l = false → sC.r l = reg l) ∧
    ∀ q j, BitTower.firstUse (skel rest) q = some j → j ∉ B → R j q (sC.v q)

variable {β : L → Bool} {B : Finset L} {R R' : L → Q → Bool → Prop} {reg reg' : L → Bool}
  {pre rest : List (L × Op Q)} {l : L} {op : Op Q} {sC sC' : PSt Q L}

/-- **The records after a location**: if the records agree before it, and the new decoded record is
the old one except at a measurement in the basis `false`, where it is the record of `C`, then they
agree after it. -/
theorem step_reg {f : PF} {w : Bool} (h0 : ∀ l', β l' = false → sC.r l' = reg l')
    (hreg : ∀ l', l' ≠ l → reg' l' = reg l')
    (hself : (∀ q, op = .meas q → β l = true) → reg' l = reg l)
    (hm : ∀ q, op = .meas q → β l = false → (step (β l) l op f w sC).r l = reg' l) :
    ∀ l', β l' = false → (step (β l) l op f w sC).r l' = reg' l' := by
  intro l' hl'
  by_cases hll : l' = l
  · subst hll
    by_cases h : ∃ q, op = .meas q
    · obtain ⟨q, hq⟩ := h
      exact hm q hq hl'
    · have h' : ∀ q, op = .meas q → β l' = true := fun q hq => absurd ⟨q, hq⟩ h
      rw [step_r_self _ _ _ _ _ _ h', hself h', h0 l' hl']
  · rw [step_r_of_ne hll, hreg l' hll, h0 l' hl']

/-- **The end of one step of Lemma 14.5**: the invariant is kept if the blocks on which the
location does not act keep their meaning, the records agree, and the blocks of the outgoing links
into the locations outside `B` have the new bits of `C`. -/
theorem WireInv.finish (hinv : WireInv β B R reg ((l, op) :: rest) sC)
    (hP : (P.map Prod.fst).Nodup) (hpre : pre ++ (l, op) :: rest = P)
    (hloc : ∀ q, q ∉ op.supp → sC'.v q = sC.v q ∧ ∀ j x, R j q x → R' j q x)
    (hreg : ∀ l', β l' = false → sC'.r l' = reg' l')
    (hout : ∀ q ∈ op.supp, ∀ hk : BitTower.IsLink (skel P) (l, q),
      BitTower.Link.cons (⟨(l, q), hk⟩ : BitTower.Link (skel P)) ∉ B →
        R' (BitTower.Link.cons (⟨(l, q), hk⟩ : BitTower.Link (skel P))) q (sC'.v q)) :
    WireInv β B R' reg' rest sC' := by
  refine ⟨hreg, fun q j hj hjB => ?_⟩
  by_cases hq : q ∈ op.supp
  · obtain ⟨hk, rfl⟩ := link_of hP hpre hq hj
    exact hout q hq hk hjB
  · obtain ⟨h1, h2⟩ := hloc q hq
    rw [h1]
    exact h2 j _ (hinv.2 q j (by rw [firstUse_skel_cons, ite_eq_right hq, hj]) hjB)

/-- **One step of Lemma 14.5, for any code**: let the simulation of the location `l` keep the
meaning of the other blocks and the decoded records of the other locations. If `l` is outside `B`
and, from blocks with the bits of `C`, its simulation gives the outgoing blocks the bits that `l`
gives to `C` without fault and with a fresh bit `w`, then `C` is given no fault there; if `l` is in
`B` and the outgoing blocks have some bits, then `C` is given a fault that produces them. In both
cases the invariant is kept. The predicate `X` records what is known of the fresh bit. -/
theorem WireInv.step (hinv : WireInv β B R reg ((l, op) :: rest) sC)
    (hP : (P.map Prod.fst).Nodup) (hpre : pre ++ (l, op) :: rest = P)
    (hloc : ∀ q, q ∉ op.supp → ∀ j x, R j q x → R' j q x)
    (hreg : ∀ l', l' ≠ l → reg' l' = reg l')
    (hself : (∀ q, op = .meas q → β l = true) → reg' l = reg l) {X : Bool → Prop}
    (hbad : l ∈ B → (∃ w, X w) ∧ ∃ d : Q → Bool, ∀ q ∈ op.supp,
      ∀ hk : BitTower.IsLink (skel P) (l, q),
        BitTower.Link.cons (⟨(l, q), hk⟩ : BitTower.Link (skel P)) ∉ B →
          R' (BitTower.Link.cons (⟨(l, q), hk⟩ : BitTower.Link (skel P))) q (d q))
    (hgood : l ∉ B → (∀ q ∈ op.supp, R l q (sC.v q)) → ∃ w, X w ∧
      (∀ q, op = .meas q → β l = false → reg' l = sC.v q) ∧ ∀ q ∈ op.supp,
      ∀ hk : BitTower.IsLink (skel P) (l, q),
        BitTower.Link.cons (⟨(l, q), hk⟩ : BitTower.Link (skel P)) ∉ B →
          R' (BitTower.Link.cons (⟨(l, q), hk⟩ : BitTower.Link (skel P))) q
            ((step (β l) l op 0 w sC).v q)) :
    ∃ (f : PF) (w : Bool), (l ∉ B → f = 0) ∧ X w ∧
      WireInv β B R' reg' rest (step (β l) l op f w sC) := by
  have hv : ∀ f w q, q ∉ op.supp → (CSSTower.step (β l) l op f w sC).v q = sC.v q ∧
      ∀ j x, R j q x → R' j q x := fun f w q hq => ⟨step_v_of_notMem hq, hloc q hq⟩
  by_cases hl : l ∈ B
  · obtain ⟨⟨w, hw⟩, d, hd⟩ := hbad hl
    obtain ⟨f, hf1, hf2⟩ := exists_fault (β l) l op w sC d (reg' l)
    exact ⟨f, w, fun h => absurd hl h, hw,
      hinv.finish hP hpre (hv f w) (step_reg hinv.1 hreg hself hf2)
      fun q hq hk hc => by
        rw [hf1 q hq]
        exact hd q hq hk hc⟩
  · obtain ⟨w, hw, hm, ho⟩ := hgood hl fun q hq =>
      hinv.2 q l (by rw [firstUse_skel_cons, ite_eq_left hq]) hl
    refine ⟨0, w, fun _ => rfl, hw, hinv.finish hP hpre (hv 0 w)
      (step_reg hinv.1 hreg hself fun q hq hb => ?_) ho⟩
    rw [hm q hq hb, hq, hb]
    simp [CSSTower.step]

end Step

/-! ### The decoders of a sum of records -/

/-- **A relation between three decoders kept by every step** at the locations where the records of
the third are valid is kept along the circuit. -/
theorem AllV.foldl_rel {T X : Type} {V : T → X → Prop} {R : T → T → T → Prop}
    {sA sB sC : T → X → T} (h : ∀ x A B C, R A B C → V C x → R (sA A x) (sB B x) (sC C x)) :
    ∀ {xs : List X} {A B C : T}, R A B C → AllV V sC xs C →
      R (xs.foldl sA A) (xs.foldl sB B) (xs.foldl sC C)
  | [], _, _, _, hr, _ => hr
  | x :: xs, _, _, _, hr, hv => AllV.foldl_rel (xs := xs) h (h x _ _ _ hr hv.1) hv.2

/-- A property of all locations holds at every location of the list, whatever the decoder. -/
theorem allV_of_forall_mem {T X : Type} {V : X → Prop} {trS : T → X → T} :
    ∀ {xs : List X} (t : T), (∀ x ∈ xs, V x) → AllV (fun _ x => V x) trS xs t
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h _ List.mem_cons_self,
      allV_of_forall_mem _ fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-! ### The faults and the tape separated in one picture -/

/-- **The frame decomposition of the decoded record in one picture.** The run of the simulation
with the faults `F` and the tape `ω` is the sum of its run with `F` and the zero tape from the
zero state and of its faultless run with `ω`. If the decoder `d` is additive on these two records,
and they decode to the runs of the circuit with the faults `G` and the tape `τ₀`, and without
faults and with the tape `π`, then the record decodes to the run with `G` and the tape `π + τ₀`. -/
theorem decoded_r_eq {Qf Lf : Type} [DecidableEq Qf] [DecidableEq Lf] {P : List (L × Op Q)}
    {β : L → Bool} {Pf : List (Lf × Op Qf)} {βf : Lf → Bool} (d : (Lf → Bool) → L → Bool)
    {F : Lf → PF} {ω : Lf → Bool} {S : Qf → Bool} {G G₀ : L → PF} {τ₀ τ₁ π : L → Bool}
    {s : Q → Bool} {l : L}
    (hF : (run β P G τ₀ 0).r l = d (run βf Pf F 0 0).r l)
    (hω : (run β P G₀ τ₁ ⟨s, 0⟩).r l = d (run βf Pf 0 ω ⟨S, 0⟩).r l)
    (hG₀ : ∀ l, G₀ l = 0) (hτ : ∀ x ∈ P, τ₁ x.1 = π x.1)
    (hd : d ((run βf Pf F 0 0).r + (run βf Pf 0 ω ⟨S, 0⟩).r) =
      d (run βf Pf F 0 0).r + d (run βf Pf 0 ω ⟨S, 0⟩).r) :
    d (run βf Pf F ω ⟨S, 0⟩).r l = (run β P G (π + τ₀) ⟨s, 0⟩).r l := by
  have hz : ∀ {A B : Type} (x : A → Bool), (0 : PSt A B) + ⟨x, 0⟩ = ⟨x, 0⟩ := fun x => by
    ext <;> simp
  have e := run_add βf Pf F 0 0 ω (0 : PSt Qf Lf) ⟨S, 0⟩
  rw [add_zero, zero_add, hz] at e
  have e' := run_add β P G 0 τ₀ π (0 : PSt Q L) ⟨s, 0⟩
  rw [add_zero, hz] at e'
  have e₁ : run β P G₀ τ₁ ⟨s, 0⟩ = run β P 0 π ⟨s, 0⟩ :=
    run_congr (fun x hx => ⟨rfl, hG₀ x.1, hτ x hx⟩) _
  rw [e₁] at hω
  rw [e, add_comm π, e', PSt.add_r, hd, Pi.add_apply, ← hF, ← hω]
  rfl

/-! ### The two pictures together -/

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **Lemma 14.5 from the two pictures**: if the decoded record `rX` of the `Z` measurements is that
of the X picture of `C` with the tape `πX + hX`, and the decoded record `rZ` of the `X` measurements
that of its Z picture with the tape `πZ + hZ`, then the outcome read from them is the outcome of
`C` with one tape, which is `πX + hX` at the locations of basis `X` and `πZ + hZ` at the others. -/
theorem sim_of_pictures {Gx Gz : C.L → PF} {x z : C.Q → Bool} {πx πz π hx hz rX rZ : C.L → Bool}
    (hπx : ∀ l, C.basis l = true → π l = πx l) (hπz : ∀ l, C.basis l = false → π l = πz l)
    (ex : ∀ l, C.basis l = false → rX l = (run C.basis C.prog Gx (πx + hx) ⟨x, 0⟩).r l)
    (ez : ∀ l, (!C.basis l) = false →
      rZ l = (run (fun l => !C.basis l) C.prog Gz (πz + hz) ⟨z, 0⟩).r l) :
    (C.readout fun l => if C.basis l then rZ l else rX l) = C.readout fun l =>
      if C.basis l then (run (fun l => !C.basis l) C.prog Gz
        (π + fun l => if C.basis l then hx l else hz l) ⟨z, 0⟩).r l
      else (run C.basis C.prog Gx (π + fun l => if C.basis l then hx l else hz l) ⟨x, 0⟩).r l := by
  congr 1
  funext l
  split_ifs with hb
  · rw [ez l (by simp [hb])]
    congr 1
    refine run_congr_w (fun y _ hy => ?_) _
    have hy' : C.basis y.1 = false := by simpa using hy
    simp [hy', hπz _ hy']
  · rw [ex l (by simpa using hb)]
    congr 1
    refine run_congr_w (fun y _ hy => ?_) _
    simp [hy, hπx _ hy]

/-- **Lemma 14.5 from the two pictures**, for all tapes at once: if the decoded records of both
pictures of a simulation are, for faults of `C` at the locations of `B` and tape shifts that do not
depend on the tape, the records of the pictures of `C`, then the outcome of the simulation is that
of `C` with faults at the locations of `B` and a shifted tape. -/
theorem exists_sim_of_pictures {T : Type} {B : Finset C.L} {πx πz π rX rZ : T → C.L → Bool}
    (hπx : ∀ t l, C.basis l = true → π t l = πx t l)
    (hπz : ∀ t l, C.basis l = false → π t l = πz t l)
    (hX : ∃ (G : C.L → PF) (h : C.L → Bool), (∀ l, l ∉ B → G l = 0) ∧ ∀ t l, C.basis l = false →
      rX t l = (run C.basis C.prog G (πx t + h) 0).r l)
    (hZ : ∃ (G : C.L → PF) (h : C.L → Bool), (∀ l, l ∉ B → G l = 0) ∧ ∀ t l,
      (!C.basis l) = false → rZ t l = (run (fun l => !C.basis l) C.prog G (πz t + h) 0).r l) :
    ∃ G : C.L → Fault, (∀ l, l ∉ B → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ t, (C.readout fun l => if C.basis l then rZ t l else rX t l) = C.outcome G (π t + h) := by
  obtain ⟨Gx, hx, cx, ex⟩ := hX
  obtain ⟨Gz, hz, cz, ez⟩ := hZ
  exact ⟨fun l => (Gx l, Gz l), fun l hl => by simp only [cx l hl, cz l hl]; rfl,
    fun l => if C.basis l then hx l else hz l, fun t =>
      C.sim_of_pictures (hπx t) (hπz t) (ex t) (ez t)⟩

/-- **A decoder that reads one picture sees the run of that picture**: `dX` reads the records of
the sites of basis `Z`, `dZ` those of the sites of basis `X`, and the record is `rZ` at the sites of
basis `X` and `rX` at the others. -/
theorem readout_pictures {Lf : Type} {b : Lf → Bool} {dX dZ : (Lf → Bool) → C.L → Bool}
    (hX : ∀ r r' : Lf → Bool, (∀ s, b s = false → r s = r' s) → dX r = dX r')
    (hZ : ∀ r r' : Lf → Bool, (∀ s, (!b s) = false → r s = r' s) → dZ r = dZ r')
    (rX rZ : Lf → Bool) :
    (C.readout fun l => if C.basis l then dZ (fun s => if b s then rZ s else rX s) l
      else dX (fun s => if b s then rZ s else rX s) l) =
      C.readout fun l => if C.basis l then dZ rZ l else dX rX l := by
  rw [hX (fun s => if b s then rZ s else rX s) rX fun s hs => by simp [hs],
    hZ (fun s => if b s then rZ s else rX s) rZ fun s hs => by
      simp [show b s = true by simpa using hs]]

/-! ### The outcome distributions -/

variable {C} {α : Type} [Fintype α] [DecidableEq α] [Fintype Out] [DecidableEq Out]
  {π : (α → Bool) →+ (C.L → Bool)} {B : Finset C.L} {g : (α → Bool) → Out}

/-- **Lemma 14.5 for the outcome distributions**: if the outcome `g` of a simulation is that of `C`
with faults at the locations of `B` and a shifted tape, then its law is that of a realization of the
noisy circuit `C` confined to `B`. -/
theorem exists_real_of_sim (hπ : Function.Surjective π)
    (hs : ∃ G : C.L → Fault, (∀ l, l ∉ B → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ ω, g ω = C.outcome G (π ω + h)) :
    ∃ r : (noisy C).Real B, (noisy C).out r = lawOf g := by
  obtain ⟨G, hG, h, hout⟩ := hs
  refine ⟨⟨G, hG⟩, ?_⟩
  rw [show g = fun ω => C.outcome G (π ω + h) from funext hout]
  exact (lawOf_comp_add π hπ h (C.outcome G)).symm

end Circuit

end CSSTower
