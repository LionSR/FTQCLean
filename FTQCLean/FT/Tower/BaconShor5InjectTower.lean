/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5Inject
import FTQCLean.FT.Tower.BaconShor5Universal

/-!
# The universal `[[25, 1, 5]]` tower with magic states injected at every level

`FTQCLean.FT.Tower.BaconShor5Universal` proves the universal threshold theorem for the
`[[25, 1, 5]]` Bacon–Shor tower (`t = 2`, Gottesman Section 15.2.2) with the magic states `|A⟩`,
`|Y⟩` as a **noiseless input encoded once per level**. `FTQCLean.FT.Tower.BaconShor5Inject`
proves the level reduction for **one** level with the raw states encoded by a noisy,
non-fault-tolerant encoder of 50 locations (`BS5Inj.encL`, Section 13.4). This file iterates it
into a tower: the raw states enter as physical qubits at the top level and are encoded by noisy
encoders at every level, the encoders of the lower levels being simulated by the higher ones.
It is the `t = 2` analogue of `MInj.jlevel` / `MInj.inj_statDist_le` (Steane code), for the
adaptive circuits `BS5Tower.UCirc` (CSS circuits whose bases are chosen by causal classical
feed-forward, on an input density matrix).

## The tower

* `BS5Inj.JLevel`: a level of the universal tower (`BS5Tower.ULevel`: circuit, bases and decoder
  on a logical record, owners, input) with its register `R` and first locations `wl`.
* `BS5Inj.JLevel.next`: `B_{k+1}` is the injected circuit `injC (B_k) R` (the encoders of the
  register, owned by the first location of their register qubit, then `FT(B_k)`), its slices
  `injC (slice κ) R` (`JLevel.slice_next`), its input `liftM` of the input of `B_k` (the input
  placed at the encoder inputs, `|0⟩` elsewhere). The next register is the set of encoder inputs
  (`regN`), their first locations the encoder input waits (`wlN`).
* `BS5Inj.JGood`: the invariants — those of `BS5Tower.UGood`, the hypotheses of injection
  (`InjOK`), and the first locations on the register of minimal rank. `BS5Inj.MagicU`: the magic
  register of a universal circuit; `jlevel`, `jgood_level`.

## Main statements

* `injOK_next` (**injection propagates**): in the injected circuit, the first location on every
  encoder input is its input wait and every other qubit is fresh. The other positions of a
  register block are prepared by its encoder (`firstPrepB_encL`, kernel `decide`), the blocks of
  fresh qubits by their transversal preparations (`BS5Inj.firstPrep_ft`), and every EC ancilla by
  its own check (`firstPrep_ecOpsL`, `firstPrep_ft_anc`).
* `jReduction` (**level reduction with injection, adaptive**): a `LevelReduction` between the
  noisy levels with record-dependent faults (`BS5Tower.unoisy`); on every logical record
  `BS5Inj.bornLawI_inj` applies to the slice (`bornLawI_inj_reb`, `liftM_reb`).
* `sum_malInj_le`: with non-uniform rates, a location has the rate at most `C(5785, 3) c³`, plus
  `49 c + ω` at the first location of a register qubit (its encoder).
* `cR_eq`, `ωR_le`, `rate_redTo`: after `n` reductions the ordinary rates are
  `p_th (c / p_th) ^ (3 ^ n)` and the register rates grow by at most `99 c`.
* `jinj_statDist_le_of_advNoise`, `jinj_statDist_le` (**Theorems 14.7 / 10.4 for universal
  circuits with magic states injected inside the `[[25, 1, 5]]` tower**): for `p ≤ p_th / 2`,
  `p_th = C(5785, 3) ^ (-1/2)`, local stochastic Pauli noise of rate `p` on every location of the
  level `n` (encoders of all levels included) gives an outcome distribution within
  `|L| p_th (p / p_th) ^ (3 ^ n) + 100 |R| p` of the ideal adaptive Born law. The Clifford part is
  suppressed doubly exponentially; every injected state carries an error `O(p)`.
* `exU_bornLaw`, `exU_inj_statDist_le` (**instance**): `|A⟩` injected at every level and measured
  in the `X` basis reproduces `((2 + √2) / 4, (2 - √2) / 4)` within
  `2 p_th (p / p_th) ^ (3 ^ n) + 100 p`.

## Restrictions

* The injection error `100 |R| p` is not suppressed: injection is not fault tolerant. Making it
  arbitrarily small needs distillation inside the tower (not done here; the causal level
  reduction it needs is `FTQCLean.FT.Tower.BaconShor5Causal`).
* Not on a line: the encoders' `CNOT`s are not routed by SWAP gates (`BS5Tower.ULevel.lnext`).
* Pauli faults (adversarial local stochastic, possibly depending on the logical record).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 13.2, 13.4 (non-fault-tolerant encoding of magic states), 14.2–14.4 (Lemma 14.5,
Procedure 14.1, Theorem 14.6), 14.7 (Theorem 14.7), 15.2.2 (a distance-5 code), Theorem 10.4.
-/

open Finset Matrix

open scoped ComplexOrder

set_option synthInstance.maxSize 1024

namespace BS5Inj

open CSSTower BS5Tower CSSInput

/-! ### Fresh qubits through concatenation, relabelling and `FT` -/

section FreshMore

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

omit [DecidableEq L] in
theorem firstPrep_of_notMem {P : List (L × Op Q)} {q : Q} (h : ∀ x ∈ P, q ∉ x.2.supp) :
    FirstPrep P q := by
  simpa using firstPrep_append_of_notMem (B := []) h trivial

omit [DecidableEq L] in
/-- A qubit fresh in both halves is fresh in their concatenation. -/
theorem firstPrep_append {A B : List (L × Op Q)} {q : Q} (hA : FirstPrep A q)
    (hB : FirstPrep B q ∨ ∃ x ∈ A, q ∈ x.2.supp) : FirstPrep (A ++ B) q := by
  by_cases h : ∃ x ∈ A, q ∈ x.2.supp
  · exact firstPrep_append_of_first hA h
  · push Not at h
    exact firstPrep_append_of_notMem h (hB.resolve_right fun ⟨x, hx, hq⟩ => h x hx hq)

omit [DecidableEq L] in
theorem firstPrep_flatMap {α : Type} (f : α → List (L × Op Q)) (xs : List α) {q : Q}
    (h : ∀ a ∈ xs, FirstPrep (f a) q) : FirstPrep (xs.flatMap f) q := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    rw [List.flatMap_cons]
    by_cases ht : ∃ x ∈ f a, q ∈ x.2.supp
    · exact firstPrep_append (h a List.mem_cons_self) (Or.inr ht)
    · exact firstPrep_append (h a List.mem_cons_self)
        (Or.inl (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

omit [DecidableEq L] in
/-- Relabelling the locations keeps the fresh qubits. -/
theorem firstPrep_relab {L' : Type} (f : L → L') (P : List (L × Op Q)) (q : Q) :
    FirstPrep (P.map fun x => (f x.1, x.2)) q ↔ FirstPrep P q := by
  induction P with
  | nil => exact Iff.rfl
  | cons x P ih =>
    simp only [List.map_cons, FirstPrep]
    split_ifs
    · exact Iff.rfl
    · exact ih

omit [DecidableEq L] in
/-- Moving a program along an injective map of qubits keeps the fresh qubits. -/
theorem firstPrep_map {Q' L' : Type} [DecidableEq Q'] (f : L → L') (ι : Q → Q')
    (hι : Function.Injective ι) (P : List (L × Op Q)) (q : Q) (h : FirstPrep P q) :
    FirstPrep (P.map fun x => (f x.1, x.2.map ι hι)) (ι q) := by
  induction P with
  | nil => trivial
  | cons x P ih =>
    simp only [List.map_cons, FirstPrep, supp_map_eq] at h ⊢
    by_cases hq : q ∈ x.2.supp
    · have hq' : ι q ∈ x.2.supp.map ι := List.mem_map_of_mem hq
      rw [ite_eq_left hq] at h
      rw [ite_eq_left hq', h]
      rfl
    · have hq' : ι q ∉ x.2.supp.map ι := fun hm => by
        obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
        exact hq (hι he ▸ ha)
      rw [ite_eq_right hq] at h
      rw [ite_eq_right hq']
      exact ih h

omit [DecidableEq Q] [DecidableEq L] in
/-- A qubit outside the image of the map is never touched. -/
theorem firstPrep_map_notMem {Q' L' : Type} [DecidableEq Q'] (f : L → L') (ι : Q → Q')
    (hι : Function.Injective ι) (P : List (L × Op Q)) {b : Q'} (hb : ∀ q, ι q ≠ b) :
    FirstPrep (P.map fun x => (f x.1, x.2.map ι hι)) b := by
  refine firstPrep_of_notMem fun x hx hm => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  rw [supp_map_eq] at hm
  obtain ⟨a, -, he⟩ := List.mem_map.mp hm
  exact hb a he

/-- A location preparing `q`, as a Boolean. -/
def isPrepOf (q : Q) : Op Q → Bool
  | .prep a => decide (a = q)
  | _ => false

/-- **Freshness as a Boolean**, for kernel `decide`. -/
def firstPrepB : List (L × Op Q) → Q → Bool
  | [], _ => true
  | x :: P, q => if q ∈ x.2.supp then isPrepOf q x.2 else firstPrepB P q

omit [DecidableEq L] in
theorem firstPrep_of_firstPrepB {P : List (L × Op Q)} {q : Q} (h : firstPrepB P q = true) :
    FirstPrep P q := by
  induction P with
  | nil => trivial
  | cons x P ih =>
    simp only [firstPrepB, FirstPrep] at h ⊢
    split_ifs with hq
    · rw [ite_eq_left hq] at h
      obtain ⟨l, op⟩ := x
      cases op with
      | prep a => simp only [isPrepOf, decide_eq_true_eq] at h; simp [h]
      | _ => simp [isPrepOf] at h
    · rw [ite_eq_right hq] at h
      exact ih h

end FreshMore

/-! ### The EC ancillas and the encoder qubits are fresh -/

section FreshFT

theorem firstPrep_chkProg (c c' : Chk) : FirstPrep (chkProg c) (.inr c' : EQ) := by
  by_cases h : c' = c
  · subst h
    rw [BS5Line.chkProg_eq]
    simp [FirstPrep, chkOp, Op.supp]
  · refine firstPrep_of_notMem fun x hx hm => ?_
    simp only [chkProg, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    have : c' = c := by
      fin_cases i <;> simpa [chkOp, Op.supp] using hm
    exact h this

/-- **Every ancilla of the EC gadget is prepared before it is used.** -/
theorem firstPrep_ecOpsL (c : Chk) : FirstPrep ecOpsL (.inr c : EQ) :=
  BS5Line.ecOpsL_ind (fun A => FirstPrep A (.inr c)) trivial
    (fun _ _ hA hB => firstPrep_append hA (Or.inl hB)) fun c' => firstPrep_chkProg c' c

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **The EC ancillas of `FT(C)` are fresh.** -/
theorem firstPrep_ft_anc (a : Lnk P × Chk) : FirstPrep (BS5Tower.ftProg P) (.inr a) := by
  refine firstPrep_flatMap _ _ fun x _ => ?_
  refine firstPrep_append ?_ (Or.inl ?_)
  · refine firstPrep_of_notMem fun y hy hm => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    obtain ⟨l, op⟩ := x
    cases op <;> simp [BS5Tower.gadOp, Op.supp] at hm
  · refine firstPrep_flatMap _ _ fun q _ => ?_
    split_ifs with hl
    · by_cases hk : (⟨(x.1, q), hl⟩ : Lnk P) = a.1
      · have e : (.inr a : BQ P) = ιE P q ⟨(x.1, q), hl⟩ (.inr a.2) := by
          rw [ιE, hk]
        rw [e]
        exact firstPrep_map _ _ _ _ _ (firstPrep_ecOpsL a.2)
      · refine firstPrep_map_notMem _ _ _ _ fun e he => ?_
        rcases e with p | c
        · exact Sum.inl_ne_inr he
        · exact hk (Prod.mk.inj (Sum.inr_injective he)).1
    · trivial

/-- The first location of the encoder is its input wait. -/
theorem encL_eq : encL = (.inl (0, 0), .wait (0, 0)) :: encL.tail := rfl

/-- **The encoder prepares every position but the input.** -/
theorem firstPrepB_encL : ∀ p : Pos, p ≠ (0, 0) → firstPrepB encL p = true := by
  decide

end FreshFT

/-! ### The injected circuit satisfies the hypotheses of injection again -/

section InjNext

variable {Out : Type} (C : Circuit Out) (R : Finset C.Q)

theorem encR_supp (r : RQ C R) :
    ∀ x ∈ encR C R r, ∀ b ∈ x.2.supp, ∃ p, b = .inl (r.val, p) := by
  intro x hx b hb
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  rw [supp_map_eq] at hb
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hb
  exact ⟨p, rfl⟩

theorem encAll_supp :
    ∀ x ∈ encAll C R, ∀ b ∈ x.2.supp, ∃ r : RQ C R, ∃ p, b = .inl (r.val, p) := by
  intro x hx b hb
  obtain ⟨r, -, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨p, hp⟩ := encR_supp C R r x hx b hb
  exact ⟨r, p, hp⟩

/-- The encoder of a register qubit starts with its input wait. -/
theorem encR_cons (r : RQ C R) :
    encR C R r = ((r, .inl (0, 0)), .wait (inp C r.val)) ::
      encL.tail.map fun x => ((r, x.1), x.2.map (blk C r.val) (blk_inj C r.val)) := by
  rw [encR]
  conv_lhs => rw [encL_eq]
  rfl

/-- **The register of the next level**: the encoder inputs. -/
noncomputable def regN : Finset (BQ C.prog) := R.image (inp C)

/-- **The first locations of the next level**: the encoder input wait on the input of the block
of a register qubit (an arbitrary location on the other qubits). -/
def wlN (wl : C.Q → C.L) : BQ C.prog → IL C R
  | .inl (q, _) => if h : q ∈ R then .inl (⟨q, h⟩, .inl (0, 0))
      else .inr (BS5Tower.gs C.prog (wl q) (0, 0))
  | .inr a => .inr (BS5Tower.gs C.prog a.1.val.1 (0, 0))

theorem wlN_inp (wl : C.Q → C.L) {r : C.Q} (hr : r ∈ R) :
    wlN C R wl (inp C r) = .inl (⟨r, hr⟩, .inl (0, 0)) := by
  simp [wlN, inp, hr]

theorem mem_regN {b : BQ C.prog} : b ∈ regN C R ↔ ∃ r ∈ R, inp C r = b :=
  Finset.mem_image

/-- **Injection propagates**: in the injected circuit, the first location on every encoder input
is its input wait, and every other qubit is fresh (the other positions of the register blocks
are prepared by their encoders, the blocks of the fresh qubits by their transversal
preparations, the EC ancillas by their checks). -/
theorem injOK_next {wl : C.Q → C.L} (hok : InjOK C R wl) :
    InjOK (injC C R) (regN C R) (wlN C R wl) where
  wait r' hr' := by
    obtain ⟨r, hr, rfl⟩ := (mem_regN C R).mp hr'
    obtain ⟨L1, L2, hL⟩ := List.append_of_mem
      (Finset.mem_toList.mpr (Finset.mem_attach R ⟨r, hr⟩))
    refine ⟨(L1.flatMap (encR C R)).map (fun x => ((Sum.inl x.1 : IL C R), x.2)),
      ((encL.tail.map fun x : EL × Op Pos =>
        (((⟨r, hr⟩ : RQ C R), x.1), x.2.map (blk C r) (blk_inj C r))) ++
        L2.flatMap (encR C R)).map (fun x => ((Sum.inl x.1 : IL C R), x.2)) ++
        (BS5Tower.ftProg C.prog).map fun x => ((Sum.inr x.1 : IL C R), x.2), ?_, ?_⟩
    · change injProg C R = _
      rw [injProg, encAll, hL, List.flatMap_append, List.flatMap_cons, encR_cons, wlN_inp C R wl hr]
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    · intro x hx hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨r', hr', hy'⟩ := List.mem_flatMap.mp hy
      obtain ⟨p, hp⟩ := encR_supp C R r' y hy' _ hm
      have he : r'.val = r := (Prod.mk.inj (Sum.inl_injective hp)).1.symm
      have hnd : (L1 ++ ⟨r, hr⟩ :: L2).Nodup := hL ▸ Finset.nodup_toList _
      have hn : (⟨r, hr⟩ : RQ C R) ∉ L1 := fun h =>
        (List.nodup_append.mp hnd).2.2 _ h _ List.mem_cons_self rfl
      have : r' = ⟨r, hr⟩ := Subtype.ext he
      exact hn (this ▸ hr')
  fresh q hq := by
    change FirstPrep (injProg C R) q
    rw [injProg]
    have hE : ∀ x ∈ (encAll C R).map (fun x => ((Sum.inl x.1 : IL C R), x.2)), ∀ b ∈ x.2.supp,
        ∃ r : RQ C R, ∃ p, b = .inl (r.val, p) := by
      intro x hx b hb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact encAll_supp C R y hy b hb
    rcases q with ⟨c, p⟩ | a
    · by_cases hc : c ∈ R
      · have hp : p ≠ (0, 0) := fun h =>
          hq ((mem_regN C R).mpr ⟨c, hc, by rw [h]; rfl⟩)
        refine firstPrep_append ?_ (Or.inr ?_)
        · rw [firstPrep_relab]
          refine firstPrep_flatMap _ _ fun r _ => ?_
          by_cases hrc : r.val = c
          · have e : (Sum.inl (c, p) : BQ C.prog) = blk C r.val p := by rw [hrc]; rfl
            rw [e]
            exact firstPrep_map (fun e => (r, e)) (blk C r.val) (blk_inj C r.val) encL p
              (firstPrep_of_firstPrepB (firstPrepB_encL p hp))
          · refine firstPrep_of_notMem fun x hx hm => ?_
            obtain ⟨p', hp'⟩ := encR_supp C R r x hx _ hm
            exact hrc (Prod.mk.inj (Sum.inl_injective hp')).1.symm
        · refine ⟨(Sum.inl (⟨c, hc⟩, .inl p), (st1 p).map (blk C c) (blk_inj C c)),
            List.mem_map.mpr ⟨((⟨c, hc⟩, .inl p), (st1 p).map (blk C c) (blk_inj C c)),
              List.mem_flatMap.mpr ⟨⟨c, hc⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _),
                List.mem_map.mpr ⟨(.inl p, st1 p), List.mem_append_left _
                  (List.mem_map.mpr ⟨p, mem_posList p, rfl⟩), rfl⟩⟩, rfl⟩, ?_⟩
          rw [supp_map_eq]
          unfold st1
          split_ifs <;> simp [Op.supp, blk]
      · refine firstPrep_append_of_notMem (fun x hx hm => ?_) ?_
        · obtain ⟨r, p', hp'⟩ := hE x hx _ hm
          exact hc ((Prod.mk.inj (Sum.inl_injective hp')).1 ▸ r.property)
        · rw [firstPrep_relab]
          exact firstPrep_ft C.prog (hok.fresh c hc) p
    · refine firstPrep_append_of_notMem (fun x hx hm => ?_) ?_
      · obtain ⟨r, p', hp'⟩ := hE x hx _ hm
        exact Sum.inr_ne_inl hp'
      · rw [firstPrep_relab]
        exact firstPrep_ft_anc a

end InjNext

/-! ### The levels of the tower with injection -/

section Levels

variable {Out : Type} {A : UCirc Out}

variable (A) in
/-- **A level of the universal tower with injected magic states**: a level of the universal
tower (`BS5Tower.ULevel`: a circuit, its bases and decoder on a logical record, the owners, the
input), its register `R` (the qubits receiving the raw magic states) and the first location
`wl r` on every register qubit. -/
structure JLevel where
  /-- The level of the universal tower. -/
  lv : ULevel A
  /-- The register. -/
  R : Finset lv.B.Q
  /-- The first location on every register qubit. -/
  wl : lv.B.Q → lv.B.L

namespace JLevel

variable (X : JLevel A)

/-- **The next level**: the noisy injection encoders of the register (50 physical locations
each, owned by the first location of their register qubit) followed by `FT` of the level, the
transversal bases chosen on the logical record, the decoder of `FT` composed with that of the
level, the input placed at the encoder inputs (`liftM`: `|0⟩` elsewhere). Its register is the
set of encoder inputs, their first locations the encoder input waits. -/
noncomputable def next : JLevel A where
  lv :=
    { B := injC (X.lv.slice 0) X.R
      basK := fun κ => injBasis (X.lv.slice κ) X.R
      roK := fun κ => (injC (X.lv.slice κ) X.R).readout
      own := Sum.elim (fun e => X.lv.own (X.wl e.1.val)) fun s => X.lv.own (owner X.lv.B.prog s)
      inp := liftM X.lv.B X.lv.inp }
  R := regN (X.lv.slice 0) X.R
  wl := wlN (X.lv.slice 0) X.R X.wl

/-- **The slices of the next level are the injected circuits of the slices.** -/
theorem slice_next (κ : A.C.L → Bool) : X.next.lv.slice κ = injC (X.lv.slice κ) X.R := rfl

theorem inp_next : X.next.lv.inp = liftM X.lv.B X.lv.inp := rfl

end JLevel

/-- **The invariants of a level with injection**: those of the universal tower (causal bases, a
sorted program, a causal decoder, a density matrix as input), the hypotheses of injection
(`InjOK`: the first location on a register qubit is a wait, every other qubit is fresh), and the
first locations on the register owned by logical locations of minimal rank. -/
structure JGood (X : JLevel A) : Prop where
  ug : UGood A X.lv
  ok : InjOK X.lv.B X.R X.wl
  minr : ∀ r ∈ X.R, ∀ l, A.rk (X.lv.own (X.wl r)) ≤ A.rk (X.lv.own l)

namespace JGood

variable {X : JLevel A}

theorem ok_slice (hg : JGood X) (κ : A.C.L → Bool) : InjOK (X.lv.slice κ) X.R X.wl :=
  ⟨hg.ok.wait, hg.ok.fresh⟩

/-- The program of the next level is sorted by the ranks of the owners. -/
theorem sorted_next (hg : JGood X) :
    X.next.lv.B.prog.Pairwise fun x y => A.rk (X.next.lv.own x.1) ≤ A.rk (X.next.lv.own y.1) := by
  change (injProg (X.lv.slice 0) X.R).Pairwise _
  rw [injProg]
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
    exact hg.minr _ x.1.1.property _
  · exact List.pairwise_map.mpr
      (pairwise_ftProg (f := fun l => A.rk (X.lv.own l)) hg.ug.sorted)
  · intro a ha b hb
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
    exact hg.minr _ x.1.1.property _

/-- **The invariants pass to the next level.** -/
theorem next (hg : JGood X) : JGood X.next where
  ug :=
    { bas := fun κ κ' s h => by
        rcases s with e | s
        · rfl
        · exact hg.ug.ft_bas κ κ' s h
      sorted := hg.sorted_next
      ro := fun κ κ' ρ ρ' i hκ hρ =>
        hg.ug.ft_ro κ κ' (fun s => ρ (.inr s)) (fun s => ρ' (.inr s)) i hκ
          fun t ht => hρ (.inr t) ht
      inp := isDensity_liftM _ hg.ug.inp }
  ok := injOK_next (X.lv.slice 0) X.R (hg.ok_slice 0)
  minr r hr l := by
    obtain ⟨r0, hr0, rfl⟩ := (mem_regN (X.lv.slice 0) X.R).mp hr
    change A.rk (X.next.lv.own (wlN (X.lv.slice 0) X.R X.wl (inp (X.lv.slice 0) r0))) ≤ _
    rw [wlN_inp (X.lv.slice 0) X.R X.wl hr0]
    rcases l with e | s
    · exact hg.minr _ hr0 _
    · exact hg.minr _ hr0 _

end JGood

variable (A) in
/-- **The magic register of a universal circuit**: register qubits `R` whose first locations
`wl r` are waits of minimal rank, every other qubit being prepared at its first location
(`InjOK`). The input `A.ρ` restricted to `R` holds the raw magic states (`|A⟩`, `|Y⟩`, or any
state); on the other qubits it is irrelevant. -/
structure MagicU where
  /-- The register. -/
  R : Finset A.C.Q
  /-- The first location on every register qubit. -/
  wl : A.C.Q → A.C.L
  ok : InjOK A.C R wl
  minr : ∀ r ∈ R, ∀ l, A.rk (wl r) ≤ A.rk l

/-- The level `0`: the circuit itself, with its magic register. -/
def jlevel0 (M : MagicU A) : JLevel A where
  lv := ulevel0 A
  R := M.R
  wl := M.wl

/-- **The tower with magic states injected at every level**: `B_{k+1}` is the noisy injection
encoders of the register of `B_k` followed by `FT(B_k)`. The raw states enter at the encoder
inputs of the top level; the encoders of every lower level are simulated by the levels above. -/
noncomputable def jlevel (M : MagicU A) : ℕ → JLevel A
  | 0 => jlevel0 M
  | k + 1 => (jlevel M k).next

theorem jgood_level0 (M : MagicU A) : JGood (jlevel0 M) where
  ug := ugood_level0 A
  ok := ⟨M.ok.wait, M.ok.fresh⟩
  minr := M.minr

theorem jgood_level (M : MagicU A) : ∀ k, JGood (jlevel M k)
  | 0 => jgood_level0 M
  | k + 1 => (jgood_level M k).next

end Levels

/-! ### The rates of the level reduction with injection -/

section Rates

variable {Out : Type} (C : Circuit Out) (R : Finset C.Q)

theorem card_EL : Fintype.card EL = 50 := by
  simp [EL, Fintype.card_sum, Fintype.card_prod]

/-- **The rate of a location after the level reduction with injection, with non-uniform rates**:
at most `C(5785, 3) c³` from the triples of its extended rectangle (sites of `FT(C)` at rate at
most `c`), plus, at the first location of a register qubit, the rates of the 50 locations of its
encoder (`ω` at its input wait, `c` elsewhere). -/
theorem sum_malInj_le {wl : C.Q → C.L} (hok : InjOK C R wl) {p : IL C R → ℝ}
    (hp0 : ∀ l, 0 ≤ p l) {c ω : ℝ} (hc0 : 0 ≤ c) (hω0 : 0 ≤ ω) (hc : ∀ s, p (.inr s) ≤ c)
    (he : ∀ r e, e ≠ .inl (0, 0) → p (.inl (r, e)) ≤ c) (hω : ∀ r, p (.inl (r, .inl (0, 0))) ≤ ω)
    (l : C.L) :
    ∑ S ∈ malInj C R wl l, ∏ x ∈ S, p x ≤
      (Nat.choose 5785 3 : ℝ) * c ^ 3 + if ∃ r ∈ R, wl r = l then 49 * c + ω else 0 := by
  classical
  unfold malInj
  set A : Finset (Finset (IL C R)) := (((wir C.nodup).exRec (Le := ELab) (Lg := fun _ => Pos) l
    fun _ => false).powersetCard 3).image (Finset.map ⟨Sum.inr, Sum.inr_injective⟩)
  set B : Finset (Finset (IL C R)) := (univ.filter fun r : RQ C R => wl r.val = l).biUnion
    fun r => univ.image fun e : EL => ({Sum.inl (r, e)} : Finset (IL C R))
  have hnn : ∀ S : Finset (IL C R), 0 ≤ ∏ x ∈ S, p x := fun S => Finset.prod_nonneg fun x _ => hp0 x
  have hsplit : ∑ S ∈ A ∪ B, ∏ x ∈ S, p x ≤ ∑ S ∈ A, ∏ x ∈ S, p x + ∑ S ∈ B, ∏ x ∈ S, p x := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun S _ => hnn S)
  have hA : ∑ S ∈ A, ∏ x ∈ S, p x ≤ (Nat.choose 5785 3 : ℝ) * c ^ 3 := by
    refine (Finset.sum_image_le_of_nonneg fun S _ => hnn S).trans ?_
    have hT : ∀ T ∈ ((wir C.nodup).exRec (Le := ELab) (Lg := fun _ => Pos) l
        fun _ => false).powersetCard 3,
        ∏ x ∈ T.map ⟨Sum.inr, Sum.inr_injective⟩, p x ≤ c ^ 3 := by
      intro T hT
      rw [Finset.prod_map]
      have hcard := (Finset.mem_powersetCard.mp hT).2
      calc ∏ x ∈ T, p (Sum.inr x) ≤ ∏ _x ∈ T, c :=
            Finset.prod_le_prod₀ (fun x _ => hp0 _) fun x _ => hc _
        _ = c ^ 3 := by rw [Finset.prod_const, hcard]
    refine (Finset.sum_le_sum hT).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hc0 3)
    exact Nat.cast_le.mpr (Nat.choose_le_choose 3 (BS5Tower.card_exRec_le C l _))
  have hr : ∀ r : RQ C R,
      ∑ S ∈ univ.image (fun e : EL => ({Sum.inl (r, e)} : Finset (IL C R))), ∏ x ∈ S, p x ≤
        49 * c + ω := by
    intro r
    refine (Finset.sum_image_le_of_nonneg fun S _ => hnn S).trans ?_
    simp only [Finset.prod_singleton]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Sum.inl (0, 0) : EL))]
    have h49 : ∑ e ∈ univ.erase (Sum.inl (0, 0) : EL), p (Sum.inl (r, e)) ≤ 49 * c := by
      calc ∑ e ∈ univ.erase (Sum.inl (0, 0) : EL), p (Sum.inl (r, e))
          ≤ ∑ _e ∈ univ.erase (Sum.inl (0, 0) : EL), c :=
            Finset.sum_le_sum fun e hm => he _ _ (Finset.ne_of_mem_erase hm)
        _ = 49 * c := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, card_EL, nsmul_eq_mul]
            norm_num
    linarith [hω r]
  have hB : ∑ S ∈ B, ∏ x ∈ S, p x ≤ if ∃ r ∈ R, wl r = l then 49 * c + ω else 0 := by
    refine (sum_biUnion_le_of_nonneg _ _ _ fun S => hnn S).trans ?_
    split_ifs with hex
    · refine (Finset.sum_le_sum fun r _ => hr r).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h1 := card_wl_le_one C R hok l
      have h0 : 0 ≤ 49 * c + ω := by positivity
      calc (#(univ.filter fun r : RQ C R => wl r.val = l) : ℝ) * (49 * c + ω) ≤
            1 * (49 * c + ω) := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) h0
        _ = 49 * c + ω := one_mul _
    · have : (univ.filter fun r : RQ C R => wl r.val = l) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun r _ h => hex ⟨r.val, r.property, h⟩
      rw [this, Finset.sum_empty]
  exact hsplit.trans (add_le_add hA hB)

end Rates

/-! ### The level reduction between consecutive levels -/

section Reduction

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out}

omit [Fintype Out] [DecidableEq Out] in
theorem offPart_reb {O : Type} (C : Circuit Out) (b : C.L → Bool) (ro : (C.L → Bool) → O)
    (U : BQ C.prog → F2) : offPart (reb C b ro) U = offPart C U := by
  funext x
  rcases x with ⟨q, p⟩ | a <;> rfl

omit [Fintype Out] [DecidableEq Out] in
/-- The physical input does not depend on the bases and readout. -/
theorem liftM_reb {O : Type} (C : Circuit Out) (b : C.L → Bool) (ro : (C.L → Bool) → O)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) : liftM (reb C b ro) ρ = liftM C ρ := by
  ext U V
  simp only [liftM, Matrix.of_apply, offPart_reb]
  rfl

omit [Fintype Out] [DecidableEq Out] in
/-- **Injection on a circuit with new bases and readout**, its bad locations stated for the
circuit itself (they do not depend on the bases). -/
theorem bornLawI_inj_reb {O : Type} [DecidableEq O] (C : Circuit Out) (R : Finset C.Q)
    {wl : C.Q → C.L} (hok : InjOK C R wl) (b : C.L → Bool) (ro : (C.L → Bool) → O)
    {Φ : Finset (IL C R)} {F : IL C R → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup (phiS C R wl Φ) → G l = 0) ∧
      ∀ ρ, bornLawI (injC (reb C b ro) R) (liftM C ρ) F = bornLawI (reb C b ro) ρ G := by
  obtain ⟨G, hG, h⟩ := bornLawI_inj (reb C b ro) R ⟨hok.wait, hok.fresh⟩ hF
  exact ⟨G, hG, fun ρ => by rw [← liftM_reb C b ro ρ]; exact h ρ⟩

/-- **Level reduction for the universal tower with injected magic states** (Lemma 14.5,
Theorem 14.6, and Gottesman's non-fault-tolerant encoding of magic states, Section 13.4, for
the `[[25, 1, 5]]` code): the next level and a level form a `LevelReduction` between the noisy
circuits with record-dependent faults (`BS5Tower.unoisy`). On every logical record `κ`,
`BS5Inj.bornLawI_inj` applies to the slice on `κ` and the input of the level. The bad locations
are those of `phiS` (the faulty sites of `FT`, plus the first wait of every register qubit whose
encoder is faulty); the malignant sets of a location are the triples of its extended rectangle,
and at the first location of a register qubit also the 50 single locations of its encoder. -/
noncomputable def jReduction (X : JLevel A) (hg : JGood X) :
    LevelReduction (unoisy X.next.lv hg.next.ug) (unoisy X.lv hg.ug) where
  bad Φ := badS X.lv.B.nodup (phiS X.lv.B X.R X.wl Φ)
  malignant := malInj X.lv.B X.R X.wl
  sim {Φ} G := by
    have hS : ∀ κ, ∃ G' : X.lv.B.L → Fault,
        (∀ l, l ∉ badS X.lv.B.nodup (phiS X.lv.B X.R X.wl Φ) → G' l = 0) ∧
        bornLawI (X.lv.slice κ) X.lv.inp G' =
          bornLawI (X.next.lv.slice κ) X.next.lv.inp (G.val κ) := by
      intro κ
      obtain ⟨G', hG', h⟩ := bornLawI_inj_reb X.lv.B X.R hg.ok (X.lv.basK κ) (X.lv.roK κ)
        (G.property.1 κ)
      exact ⟨G', hG', (h X.lv.inp).symm⟩
    choose G' hG' hlaw using hS
    have he : X.lv.lawG G' = X.next.lv.lawG G.val := by
      funext x
      simp only [ULevel.lawG, hlaw]
    exact ⟨⟨G', fun κ => hG' κ, he ▸ G.property.2⟩, he⟩
  exists_disjoint_witness :=
    (injReduction X.lv.B X.R hg.ok hg.ug.inp).exists_disjoint_witness

end Reduction

/-! ### The threshold theorem with injected magic states -/

/-- The constant of the level reduction, `C(5785, 3)`. -/
noncomputable abbrev kC : ℝ := (Nat.choose 5785 3 : ℝ)

theorem kC_pos : 0 < kC := by
  rw [kC, choose_5785]
  norm_num

theorem kC_mul_sq_towerThreshold : kC * BS5Tower.towerThreshold ^ 2 = 1 := by
  rw [BS5Tower.towerThreshold, thresholdRate_pow kC_pos two_ne_zero]
  exact mul_inv_cancel₀ kC_pos.ne'

/-- The rate bound of the ordinary locations after `n` level reductions, from the rate `c`. -/
noncomputable def cR : ℕ → ℝ → ℝ
  | 0, c => c
  | n + 1, c => cR n (kC * c ^ 3)

/-- The rate bound of the first locations on the register after `n` level reductions, from the
rates `c` (ordinary locations) and `ω` (first locations). -/
noncomputable def ωR : ℕ → ℝ → ℝ → ℝ
  | 0, _, ω => ω
  | n + 1, c, ω => ωR n (kC * c ^ 3) (kC * c ^ 3 + 49 * c + ω)

/-- **The ordinary rates are suppressed doubly exponentially**: `cR n c = p_th (c / p_th) ^ 3ⁿ`. -/
theorem cR_eq : ∀ (n : ℕ) (c : ℝ),
    cR n c = BS5Tower.towerThreshold * (c / BS5Tower.towerThreshold) ^ (3 ^ n)
  | 0, c => by
    have := (thresholdRate_pos (t := 2) kC_pos).ne'
    simp only [cR, pow_zero, pow_one]
    field_simp
  | n + 1, c => by
    have hq := (thresholdRate_pos (t := 2) kC_pos).ne'
    rw [cR, cR_eq n, pow_succ' 3 n, pow_mul]
    congr 2
    have h := kC_mul_sq_towerThreshold
    rw [div_pow, div_eq_div_iff hq (pow_ne_zero 3 hq)]
    linear_combination (c ^ 3 * BS5Tower.towerThreshold) * h

/-- **The register locations accumulate the encoder rates**: if `C(5785, 3) c² ≤ 1/2`, the rate
of the first locations grows by at most `99 c` over all the levels. -/
theorem ωR_le : ∀ (n : ℕ) {c : ℝ} (ω : ℝ), 0 ≤ c → kC * c ^ 2 ≤ 1 / 2 → ωR n c ω ≤ ω + 99 * c
  | 0, c, ω, hc, _ => by simp only [ωR]; linarith
  | n + 1, c, ω, hc, hK => by
    have hk := kC_pos
    have h1 : kC * c ^ 3 ≤ c / 2 := by nlinarith
    have h2 : 0 ≤ kC * c ^ 3 := by positivity
    have h3 : kC * (kC * c ^ 3) ^ 2 ≤ 1 / 2 := by
      have : kC * c ^ 3 ≤ c := by linarith
      calc kC * (kC * c ^ 3) ^ 2 ≤ kC * c ^ 2 := by gcongr
        _ ≤ 1 / 2 := hK
    have := ωR_le n (kC * c ^ 3 + 49 * c + ω) h2 h3
    rw [ωR]
    linarith

section Main

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out} (M : MagicU A)

/-- The noisy circuit of the level `k` of the tower with injected magic states (record-dependent
faults). -/
noncomputable abbrev jnoisy (k : ℕ) : NoisyCircuit (jlevel M k).lv.B.L Out :=
  unoisy (jlevel M k).lv (jgood_level M k).ug

/-- The level reductions of the tower with injected magic states. -/
noncomputable abbrev jred (k : ℕ) : LevelReduction (jnoisy M (k + 1)) (jnoisy M k) :=
  jReduction (jlevel M k) (jgood_level M k)

/-- **The ideal outcome distribution of the tower is the adaptive Born law of the circuit.** -/
theorem jnoisy_zero_ideal : (jnoisy M 0).ideal = A.bornLaw :=
  unoisy_level_zero_ideal

variable {I : Type} [Fintype I]

/-- **Level reduction from the level `n` to the level `0`**: the same hidden variable and outcome
distribution. -/
noncomputable def redTo : (n : ℕ) → AdvNoise (jnoisy M n) I → AdvNoise (jnoisy M 0) I
  | 0, ν => ν
  | n + 1, ν => redTo n ((jred M n).reduce ν)

theorem redTo_out : ∀ (n : ℕ) (ν : AdvNoise (jnoisy M n) I), (redTo M n ν).out = ν.out
  | 0, _ => rfl
  | n + 1, ν => (redTo_out n _).trans ((jred M n).reduce_out ν)

/-- **The rates after one level reduction**, from the rates `c` of the ordinary locations and `ω`
of the first locations on the register. -/
theorem jred_rate_le (n : ℕ) {ν : (jlevel M (n + 1)).lv.B.L → ℝ} (hν : ∀ l, 0 ≤ ν l) {c ω : ℝ}
    (hc0 : 0 ≤ c) (hω0 : 0 ≤ ω)
    (hc : ∀ l, (∀ r ∈ (jlevel M (n + 1)).R, l ≠ (jlevel M (n + 1)).wl r) → ν l ≤ c)
    (hω : ∀ r ∈ (jlevel M (n + 1)).R, ν ((jlevel M (n + 1)).wl r) ≤ ω) :
    (∀ l, (∀ r ∈ (jlevel M n).R, l ≠ (jlevel M n).wl r) →
      (jred M n).rate ν l ≤ kC * c ^ 3) ∧
    ∀ r ∈ (jlevel M n).R,
      (jred M n).rate ν ((jlevel M n).wl r) ≤ kC * c ^ 3 + 49 * c + ω := by
  have hg := jgood_level M n
  set X := jlevel M n with hX
  have hwl : ∀ r ∈ (jlevel M (n + 1)).R, ∃ r0 : RQ X.lv.B X.R,
      (jlevel M (n + 1)).wl r = Sum.inl (r0, Sum.inl (0, 0)) := by
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := (mem_regN (X.lv.slice 0) X.R).mp hr
    exact ⟨⟨r0, hr0⟩, wlN_inp (X.lv.slice 0) X.R X.wl hr0⟩
  have hle : ∀ l, (jred M n).rate ν l ≤
      kC * c ^ 3 + if ∃ r ∈ X.R, X.wl r = l then 49 * c + ω else 0 := by
    intro l
    refine sum_malInj_le X.lv.B X.R hg.ok hν hc0 hω0 (fun s => hc _ ?_)
      (fun r e he => hc _ ?_) (fun r => ?_) l
    · intro r hr h
      obtain ⟨r0, h0⟩ := hwl r hr
      rw [h0] at h
      exact Sum.inr_ne_inl h
    · intro r' hr' h
      obtain ⟨r0, h0⟩ := hwl r' hr'
      rw [h0] at h
      exact he (Prod.mk.inj (Sum.inl_injective h)).2
    · have hm : inp (X.lv.slice 0) r.val ∈ (jlevel M (n + 1)).R :=
        (mem_regN (X.lv.slice 0) X.R).mpr ⟨r.val, r.property, rfl⟩
      have := hω _ hm
      have e : (jlevel M (n + 1)).wl (inp (X.lv.slice 0) r.val) = Sum.inl (r, Sum.inl (0, 0)) :=
        wlN_inp (X.lv.slice 0) X.R X.wl r.property
      rwa [e] at this
  refine ⟨fun l hl => (hle l).trans ?_, fun r hr => (hle _).trans ?_⟩
  · rw [ite_eq_right fun ⟨r, hr, he⟩ => hl r hr he.symm, add_zero]
  · rw [ite_eq_left ⟨r, hr, rfl⟩]
    linarith

/-- **The rates after level reduction to the level `0`**, from the rates `c` of the ordinary
locations and `ω` of the first locations on the register of the level `n`. -/
theorem rate_redTo : ∀ (n : ℕ) (ν : AdvNoise (jnoisy M n) I) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω →
    (∀ l, (∀ r ∈ (jlevel M n).R, l ≠ (jlevel M n).wl r) → ν.rate l ≤ c) →
    (∀ r ∈ (jlevel M n).R, ν.rate ((jlevel M n).wl r) ≤ ω) →
    (∀ l, (∀ r ∈ M.R, l ≠ M.wl r) → (redTo M n ν).rate l ≤ cR n c) ∧
      ∀ r ∈ M.R, (redTo M n ν).rate (M.wl r) ≤ ωR n c ω
  | 0, _, _, _, _, _, hc, hω => ⟨hc, hω⟩
  | n + 1, ν, c, ω, hc0, hω0, hc, hω => by
    have hc' : 0 ≤ kC * c ^ 3 := by have := kC_pos; positivity
    have h := jred_rate_le M n ν.rate_nonneg hc0 hω0 hc hω
    exact rate_redTo n ((jred M n).reduce ν) hc' (by positivity) h.1 h.2

/-- **The universal single-code threshold theorem with magic states injected inside the tower**
(`[[25, 1, 5]]` code, `t = 2`, adversarial form). Let `A` be a CSS circuit with causal
feed-forward bases whose magic register `M.R` first waits at minimal rank (`MagicU`; every other
qubit is prepared first). At every level of the tower the register is injected into the code by
a physical non-fault-tolerant encoder of 50 locations (`encL`), itself simulated by the higher
levels. For every adversarial local stochastic noise of rate at most `p ≤ p_th / 2` on all the
locations of the level `n`, encoders included (faults possibly depending on the logical record),
the outcome distribution is within `|L| p_th (p / p_th) ^ (3 ^ n) + 100 |R| p` of the ideal
adaptive Born law of `A` on its input, `p_th = C(5785, 3) ^ (-1/2)`. The Clifford part is
suppressed doubly exponentially; every injected magic state carries an error `O(p)`
independent of `n` (Section 13.2: injection is not fault tolerant). -/
theorem jinj_statDist_le_of_advNoise {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ BS5Tower.towerThreshold / 2)
    (n : ℕ) (ν : AdvNoise (jnoisy M n) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out A.bornLaw ≤
      Fintype.card A.C.L * (BS5Tower.towerThreshold * (p / BS5Tower.towerThreshold) ^ (3 ^ n)) +
        #M.R * (100 * p) := by
  have hth := thresholdRate_pos (t := 2) kC_pos
  have hK : kC * p ^ 2 ≤ 1 / 2 := by
    have h1 : p ^ 2 ≤ (BS5Tower.towerThreshold / 2) ^ 2 := pow_le_pow_left₀ hp0 hp 2
    have h2 := kC_mul_sq_towerThreshold
    have := kC_pos
    nlinarith
  rw [← jnoisy_zero_ideal M, ← redTo_out M n ν]
  refine (AdvNoise.totalVariationDistance_out_ideal_le_sum_rate _).trans ?_
  obtain ⟨hC, hΩ⟩ := rate_redTo M n ν hp0 hp0 (fun l _ => hν l) fun r _ => hν _
  have hω : ωR n p p ≤ 100 * p := by
    have := ωR_le n p hp0 hK
    linarith
  have hcard : (#(M.R.image M.wl) : ℝ) ≤ #M.R := by exact_mod_cast Finset.card_image_le
  have hc0 : 0 ≤ cR n p := by rw [cR_eq]; positivity
  calc ∑ l : A.C.L, (redTo M n ν).rate l
      ≤ ∑ l : A.C.L, (cR n p + if l ∈ M.R.image M.wl then 100 * p else 0) := by
        refine Finset.sum_le_sum fun l _ => ?_
        split_ifs with h
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
          linarith [hΩ r hr]
        · have : ∀ r ∈ M.R, l ≠ M.wl r := fun r hr he =>
            h (Finset.mem_image.mpr ⟨r, hr, he.symm⟩)
          linarith [hC l this]
    _ = Fintype.card A.C.L * cR n p + #(M.R.image M.wl) * (100 * p) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rw [cR_eq]
        gcongr

/-- **The universal single-code threshold theorem with injected magic states, physical form.**
Let the Pauli faults on the level `n` of the tower (encoders of every level included) be local
stochastic of rate at most `p ≤ p_th / 2`, `p_th = C(5785, 3) ^ (-1/2)`, fixed in advance. Then
the physical outcome distribution of the level `n` — the raw input placed at the encoder inputs
of the top level, `|0⟩` elsewhere (`liftM` applied `n` times), the controller decoding in time
order and choosing the transversal bases on the decoded record — is within
`|L| p_th (p / p_th) ^ (3 ^ n) + 100 |R| p` of the ideal adaptive Born law of `A`. -/
theorem jinj_statDist_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ BS5Tower.towerThreshold / 2) (n : ℕ)
    (ν : AdvNoise (pnoisy (jlevel M n).lv (jgood_level M n).ug) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (jlevel M n).lv.physLaw
        (ν.real i).val x) A.bornLaw
        ≤
      Fintype.card A.C.L * (BS5Tower.towerThreshold * (p / BS5Tower.towerThreshold) ^ (3 ^ n)) +
        #M.R * (100 * p) := by
  have hg := (jgood_level M n).ug
  let ν' : AdvNoise (jnoisy M n) I :=
    { w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := fun i => ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property, by
        rw [ULevel.lawG_const hg]; exact ULevel.isProbDist_physLaw hg _⟩
      rate := ν.rate
      sum_superset_le := ν.sum_superset_le }
  have h := jinj_statDist_le_of_advNoise M hp0 hp n ν' hν
  convert h using 2
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ν.w i * (jlevel M n).lv.lawG (fun _ => (ν.real i).val) x
  rw [ULevel.lawG_const hg]

end Main

/-! ### An instance: the magic state `|A⟩` injected at every level and measured -/

section Example

/-- **The injected magic state, measured in the `X` basis**, as a universal circuit: the qubit
`1` waits (the input position of the raw magic state `|A⟩ = T|+⟩`, `MTower.rhoA`) and is
measured in the `X` basis (`BS5Inj.exC`). -/
noncomputable abbrev exU : UCirc Bool where
  C := exC
  bas _ _ := true
  rk _ := 0
  causal := { sorted := by simp, bas := fun _ _ _ _ => rfl }
  ρ := MTower.rhoA
  hρ := MTower.isDensity_rhoA

/-- The magic register of `exU`: the qubit `1`, first waiting at the location `0`. -/
def exM : MagicU exU where
  R := {1}
  wl _ := 0
  ok := exC_injOK
  minr _ _ _ := le_rfl

theorem exU_qrecord (m : Fin 2 → Bool) :
    (rebase exC fun _ => true).qrecord 0 m = Function.update (0 : Fin 2 → Bool) 1 (m 1) := by
  funext l
  fin_cases l <;> simp [Circuit.qrecord, qrec, qupd, flipOf]

theorem exU_krausOf (m : Fin 2 → Bool) :
    (rebase exC fun _ => true).krausOf 0 m =
      if m 0 then 0 else Pauli.measProj (Pauli.X (1 : Fin 2)) (bf (m 1)) := by
  have h0 : toF (Pi.single (1 : Fin 2) false) = (0 : Fin 2 → F2) := by decide
  have hp : pmat (0 : Fin 2 → F2) 0 = 1 := map_one _
  simp only [Circuit.krausOf, kprod, kraus, baseKraus, faultX, faultZ, List.foldl_cons,
    List.foldl_nil, Matrix.mul_one, ↓reduceIte]
  rw [show ((0 : Fin 2 → Fault) 0).1.1.1 = false from rfl,
    show ((0 : Fin 2 → Fault) 0).2.1.1 = false from rfl,
    show ((0 : Fin 2 → Fault) 1).1.1.1 = false from rfl,
    show ((0 : Fin 2 → Fault) 1).2.1.1 = false from rfl, h0, hp, Matrix.one_mul, Matrix.one_mul]
  cases m 0 <;> simp

/-- **The ideal law of the injected magic state**: the outcome `0` has probability
`(2 + √2) / 4`. -/
theorem exU_bornLaw (x : Bool) :
    exU.bornLaw x = (1 + (if x then -1 else 1) * (Real.sqrt 2)⁻¹) / 2 := by
  have hs : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div_self', one_div]
  unfold UCirc.bornLaw
  rw [Finset.sum_eq_single (Function.update (0 : Fin 2 → Bool) 1 x) (fun r _ hr => ?_) (by simp)]
  · simp only [exU, exC, Function.update_self, ↓reduceIte, recDistI, exU_qrecord]
    rw [Finset.sum_eq_single (Function.update (0 : Fin 2 → Bool) 1 x) (fun m _ hm => ?_) (by simp)]
    · rw [ite_eq_left (by simp), exU_krausOf]
      simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
        Function.update_of_ne, Pi.zero_apply]
      rw [ite_eq_right_of_eq_false _ _ (show ((0 : Bool) = true) = False by decide)]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, measProj_X_conjTranspose,
        measProjX_mul_self, Matrix.trace_mul_comm, measProj_X, Matrix.mul_smul,
        Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_add,
        Matrix.trace_smul, trace_rhoA_X, MTower.isDensity_rhoA.trace_eq]
      cases x <;> simp [sg, show (1 : ZMod 2).val = 1 from rfl, hs] <;> ring
    · split_ifs with h
      · have h1 : m 1 = x := by simpa using congrFun h 1
        have h0 : m 0 = true := by
          by_contra h0
          refine hm (funext fun i => ?_)
          fin_cases i
          · simpa using h0
          · simpa using h1
        rw [exU_krausOf, ite_eq_left h0]
        simp
      · rfl
  · simp only [exU, exC]
    split_ifs with h
    · unfold recDistI
      simp only [exU_qrecord]
      rw [Finset.sum_eq_zero fun m _ => ite_eq_right_iff.mpr fun hm => ?_]
      · simp
      · exfalso
        refine hr (funext fun i => ?_)
        fin_cases i
        · have := congrFun hm 0
          simp at this
          simp [← this]
        · simpa using h
    · rfl

variable {I : Type} [Fintype I]

/-- **The magic state injected at every level of the tower, measured** (non-vacuity, no
noiseless magic state): the raw `|A⟩` enters at the encoder input of the top level, is encoded
by noisy encoders at every level, and is measured in the `X` basis through the level `n`. Under
every local stochastic Pauli noise of rate at most `p ≤ p_th / 2` on all locations, the outcome
`0` has probability within `2 p_th (p / p_th) ^ (3 ^ n) + 100 p` of `(2 + √2) / 4`. -/
theorem exU_inj_statDist_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ BS5Tower.towerThreshold / 2)
    (n : ℕ) (ν : AdvNoise (pnoisy (jlevel exM n).lv (jgood_level exM n).ug) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (jlevel exM n).lv.physLaw (ν.real i).val x)
        (fun x : Bool => (1 + (if x then -1 else 1) * (Real.sqrt 2)⁻¹) / 2) ≤
      2 * (BS5Tower.towerThreshold * (p / BS5Tower.towerThreshold) ^ (3 ^ n)) + 100 * p := by
  have h := jinj_statDist_le exM hp0 hp n ν hν
  rw [show exU.bornLaw = fun x : Bool => (1 + (if x then -1 else 1) * (Real.sqrt 2)⁻¹) / 2 from
    funext exU_bornLaw] at h
  have hR : #exM.R = 1 := rfl
  have hL : Fintype.card exU.C.L = 2 := rfl
  rw [hR, hL] at h
  simpa using h

end Example

end BS5Inj
