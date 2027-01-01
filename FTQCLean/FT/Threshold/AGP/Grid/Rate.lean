/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Level
import FTQCLean.FT.Threshold.AGP.Grid.Loads
import FTQCLean.FT.Threshold.AGP.Grid.Places

/-!
# The rates of the kinds of locations after one level of the placed gadgets

The locations of an exRec of the placed gadgets of the `[[7, 1, 3]]` code have the places of
`FTQCLean.FT.Threshold.AGP.Grid.Count` (`AGP.Grid.plc`). A malignant pair of locations is at a
counted pair of places (`AGP.Grid.malRel_of_mal`), and one faulty location is not malignant
(`AGP.Grid.not_mal_of_card_le_one`). Hence, if the rests, the other one-qubit locations and the
`CNOT`s of `FT(C)` have the rates `R 0`, `R 1` and `R 2`, the rate of a location of `C` after one
level is at most `AGP.Grid.flow`, a polynomial in these three numbers which depends on the kind of
the location only: half the sum over the ordered malignant pairs of places, and the cube of the
total rate over `6` for all sets of three locations.

## Main definitions

* `AGP.Grid.parts`, `AGP.Grid.Enc`: the errors of an exRec, by its gadgets, and their number.
* `AGP.Grid.plc`: the place of a location of an exRec.
* `AGP.Grid.flow`: **the rate of a location of a given kind after one level.**

## Main statements

* `AGP.Grid.sum_malFam_le`: **the rate of the malignant family of a location.**
* `AGP.Grid.levelReduction_rate_le`: the rates after one level of the simulation.

Source: K. M. Svore, D. P. DiVincenzo and B. M. Terhal, arXiv:quant-ph/0604090, Section 4 (the
flow map of the failure rates by types of locations); D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Theorem 14.6 and Section 15.2.2.
-/

open Finset
open CSSTower (wir)

namespace AGP

namespace Grid

/-! ### The five parts of a number of errors -/

/-- The first bit of the part `s` of the number of the errors of an exRec: the leading EC gadgets of
the two blocks (`0`, `1`), the gadget (`2`), the trailing EC gadgets (`3`, `4`). -/
def shS : ℕ → ℕ
  | 0 => 0
  | 1 => 11
  | 2 => 22
  | 3 => 30
  | _ => 41

/-- The first place of the part `s` of an exRec. -/
def baseS (c : Bool) : ℕ → ℕ
  | 0 => 0
  | 1 => 109
  | 2 => if c then 218 else 109
  | 3 => if c then 253 else 116
  | _ => 362

/-- The part `s` of a number of errors. -/
def fld (s X : ℕ) : ℕ :=
  match s with
  | 0 => X % 2048
  | 1 => (X >>> 11) % 2048
  | 2 => (X >>> 22) % 256
  | 3 => (X >>> 30) % 2048
  | _ => X >>> 41

/-- The parts of an exRec. -/
def slots (c : Bool) : List ℕ := if c then [0, 1, 2, 3, 4] else [0, 2, 3]

/-- The errors of the places of a part. -/
def blkS (c : Bool) (p : Pic) (s : ℕ) : List (List ℕ) := if s = 2 then spG c p else spE p

theorem fld_zero (s : ℕ) : fld s 0 = 0 := by
  unfold fld
  split <;> rfl

theorem fld_xor (s a b : ℕ) : fld s (a ^^^ b) = fld s a ^^^ fld s b := by
  have h11 : 2048 = 2 ^ 11 := rfl
  have h8 : 256 = 2 ^ 8 := rfl
  unfold fld
  split <;> simp only [Nat.shiftRight_xor_distrib, h11, h8, Nat.xor_mod_two_pow]

theorem fld_shiftLeft {s s' v : ℕ} (hs : s ∈ slots true) (hs' : s' ∈ slots true)
    (hv : v < if s' = 2 then 256 else 2048) : fld s (v <<< shS s') = if s = s' then v else 0 := by
  simp only [slots, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs hs'
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl | rfl | rfl <;>
    simp only [fld, shS, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at hv ⊢ <;>
    norm_num at hv ⊢ <;> omega

/-- The places of the parts, and the bounds of the numbers of their errors (kernel
computation). -/
theorem spans_check : ∀ c : Bool, ∀ p ∈ [Pic.X, Pic.Z], ∀ s ∈ slots c,
    ((List.range (blkS c p s).length).all fun n =>
      eqK ((spans c p).getD (baseS c s + n) []) (((blkS c p s).getD n []).map (· <<< shS s)) &&
        ((blkS c p s).getD n []).all (fun v => Nat.blt v (if s = 2 then 256 else 2048)) &&
        ((blkS c p s).getD n []).any (Nat.beq 0) &&
        Nat.beq (kind c (baseS c s + n)) (if s = 2 then kindG c n else kindE n)) = true := by
  decide +kernel

theorem length_blk : ∀ c : Bool, ∀ p ∈ [Pic.X, Pic.Z], (spG c p).length = (if c then 35 else 7) ∧
    (spE p).length = 109 := by
  decide +kernel

theorem slots_subset {c : Bool} {s : ℕ} (h : s ∈ slots c) : s ∈ slots true := by
  revert s
  cases c <;> decide

/-- The number of places of a part. -/
def lenS (c : Bool) (s : ℕ) : ℕ := if s = 2 then if c then 35 else 7 else 109

theorem length_blkS (c : Bool) (p : Pic) (s : ℕ) : (blkS c p s).length = lenS c s := by
  have h := length_blk c p (by cases p <;> simp)
  rw [blkS, lenS]
  split_ifs with h2 hc
  · rw [h.1, ite_eq_left hc]
  · rw [h.1, ite_eq_right hc]
  · exact h.2

/-- What the kernel computation says about the place `n` of the part `s`. -/
theorem place_spec {c : Bool} (p : Pic) {s n : ℕ} (hs : s ∈ slots c) (hn : n < lenS c s) :
    (spans c p).getD (baseS c s + n) [] = ((blkS c p s).getD n []).map (· <<< shS s) ∧
      (∀ v ∈ (blkS c p s).getD n [], v < if s = 2 then 256 else 2048) ∧
      0 ∈ (blkS c p s).getD n [] ∧
      kind c (baseS c s + n) = if s = 2 then kindG c n else kindE n := by
  have h := List.all_eq_true.mp (spans_check c p (by cases p <;> simp) s hs) n
    (List.mem_range.mpr (by rwa [length_blkS]))
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨eq_of_eqK h1, fun v hv => Nat.blt_eq.mp (List.all_eq_true.mp h2 v hv), mem_of_any h3,
    Nat.eq_of_beq_eq_true h4⟩

/-! ### The faults of an exRec -/

section Prog

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  {β : L → Bool} {g : L → Option (Fin 4) × Bool} {tw : Bool}

theorem nev_add (t : Row) (f f' : CSSTower.PF) :
    nev t (f + f') false = nev t f false ^^^ nev t f' false := by
  have key : ∀ (a b : Bool) (n : ℕ), (if a + b then n else 0) =
      (if a then n else 0) ^^^ (if b then n else 0) := fun a b n => by
    cases a <;> cases b <;> simp [Bool.add_eq_xor]
  simp only [nev, Prod.fst_add, Prod.snd_add, key, Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
  ac_rfl

theorem nev_zero (t : Row) : nev t 0 false = 0 := by
  simp [nev]

theorem ecVal_add (p : Pic) (φ φ' : Site P β g tw → CSSTower.PF) (k : CSSTower.Lnk P) :
    ecVal p (φ + φ') k = ecVal p φ k ^^^ ecVal p φ' k := by
  simp only [ecVal, ← xsum_map_xor, Pi.add_apply, nev_add]

theorem gadVal_add (p : Pic) (φ φ' : Site P β g tw → CSSTower.PF) (l : L) :
    gadVal p (φ + φ') 0 l = gadVal p φ 0 l ^^^ gadVal p φ' 0 l := by
  simp only [gadVal, ← xsum_map_xor, Pi.add_apply, Pi.zero_apply]
  exact congrArg xsum (List.map_congr_left fun i _ => nev_add _ _ _)

theorem lead_add (p : Pic) (φ φ' : Site P β g tw → CSSTower.PF) (l : L) (q : Q) :
    lead p (φ + φ') l q = lead p φ l q ^^^ lead p φ' l q := by
  unfold lead
  split_ifs
  · exact ecVal_add p φ φ' _
  · rfl

theorem trail_add (p : Pic) (φ φ' : Site P β g tw → CSSTower.PF) (l : L) (q : Q) :
    trail p (φ + φ') l q = trail p φ l q ^^^ trail p φ' l q := by
  unfold trail
  split_ifs
  · exact ecVal_add p φ φ' _
  · rfl

/-- **The parts of the errors of an exRec** which enter the defect of the location `l`: the leading
EC gadget of a preparation and a trailing EC gadget of a measurement do not. -/
noncomputable def parts (p : Pic) (φ : Site P β g tw → CSSTower.PF) (l : L) :
    CSSTower.Op Q → ℕ → ℕ
  | .prep _, 0 => 0
  | .prep q, 3 => trail p φ l q
  | .wait q, 0 => lead p φ l q
  | .wait q, 3 => trail p φ l q
  | .meas q, 0 => lead p φ l q
  | .meas _, 3 => 0
  | .cnot a _ _, 0 => lead p φ l a
  | .cnot _ c _, 1 => lead p φ l c
  | .cnot a _ _, 3 => trail p φ l a
  | .cnot _ c _, 4 => trail p φ l c
  | _, 2 => gadVal p φ 0 l
  | _, _ => 0

theorem parts_two (p : Pic) (φ : Site P β g tw → CSSTower.PF) (l : L) (op : CSSTower.Op Q) :
    parts p φ l op 2 = gadVal p φ 0 l := by
  cases op <;> rfl

theorem parts_add (p : Pic) (φ φ' : Site P β g tw → CSSTower.PF) (l : L) (op : CSSTower.Op Q)
    (s : ℕ) : parts p (φ + φ') l op s = parts p φ l op s ^^^ parts p φ' l op s := by
  unfold parts
  split <;> simp only [lead_add, trail_add, gadVal_add, Nat.xor_self]

/-- The number `X` encodes the errors `φ` of the exRec of `l`. -/
def Enc (p : Pic) (φ : Site P β g tw → CSSTower.PF) (l : L) (op : CSSTower.Op Q) (X : ℕ) : Prop :=
  ∀ s ∈ slots (isCnot op), parts p φ l op s = fld s X

theorem Enc.add {p : Pic} {φ φ' : Site P β g tw → CSSTower.PF} {l : L} {op : CSSTower.Op Q}
    {X X' : ℕ} (h : Enc p φ l op X) (h' : Enc p φ' l op X') : Enc p (φ + φ') l op (X ^^^ X') :=
  fun s hs => by rw [parts_add, h s hs, h' s hs, fld_xor]

/-- **The decision tells whether the location has a defect.** -/
theorem D_of_flip (hP : (P.map Prod.fst).Nodup) {p : Pic} {φ : Site P β g tw → CSSTower.PF} {l : L}
    {op : CSSTower.Op Q} (hx : (l, op) ∈ P) {X : ℕ} (hX : Enc p φ l op X)
    (h : Flip p φ l fun _ => false) : D (isCnot op) p X = true := by
  obtain ⟨op', q, hx', hq, hd, -⟩ := h
  obtain rfl : op' = op := Option.some_inj.mp
    ((Compile.lookup_eq_of_mem hP hx').symm.trans (Compile.lookup_eq_of_mem hP hx))
  have hf : ∀ s ∈ slots (isCnot op'), fld s X = parts p φ l op' s := fun s hs => (hX s hs).symm
  cases op' with
  | prep q' =>
    have h0 : X % 2048 = 0 := hf 0 (by simp [slots, isCnot])
    have h2 : (X >>> 22) % 256 = gadVal p φ 0 l := hf 2 (by simp [slots, isCnot])
    have h3 : (X >>> 30) % 2048 = trail p φ l q' := hf 3 (by simp [slots, isCnot])
    simp only [dfAt, defect] at hd
    split_ifs at hd
    simp only [D, isCnot, Bool.false_eq_true, ↓reduceIte, D1, h0, h2, h3]
    exact hd
  | wait q' =>
    have h0 : X % 2048 = lead p φ l q' := hf 0 (by simp [slots, isCnot])
    have h2 : (X >>> 22) % 256 = gadVal p φ 0 l := hf 2 (by simp [slots, isCnot])
    have h3 : (X >>> 30) % 2048 = trail p φ l q' := hf 3 (by simp [slots, isCnot])
    simp only [D, isCnot, Bool.false_eq_true, ↓reduceIte, D1, h0, h2, h3]
    exact hd
  | meas q' =>
    have h0 : X % 2048 = lead p φ l q' := hf 0 (by simp [slots, isCnot])
    have h2 : (X >>> 22) % 256 = gadVal p φ 0 l := hf 2 (by simp [slots, isCnot])
    have h3 : (X >>> 30) % 2048 = 0 := hf 3 (by simp [slots, isCnot])
    simp only [dfAt, defect] at hd
    split_ifs at hd
    simp only [D, isCnot, Bool.false_eq_true, ↓reduceIte, D1, h0, h2, h3]
    exact hd
  | cnot a c hac =>
    have h0 : X % 2048 = lead p φ l a := hf 0 (by simp [slots, isCnot])
    have h1 : (X >>> 11) % 2048 = lead p φ l c := hf 1 (by simp [slots, isCnot])
    have h2 : (X >>> 22) % 256 = gadVal p φ 0 l := hf 2 (by simp [slots, isCnot])
    have h3 : (X >>> 30) % 2048 = trail p φ l a := hf 3 (by simp [slots, isCnot])
    have h4 : X >>> 41 = trail p φ l c := hf 4 (by simp [slots, isCnot])
    simp only [dfAt, defect] at hd
    cases p <;>
    · simp only [D, isCnot, ↓reduceIte, D2, h0, h1, h2, h3, h4, Bool.or_eq_true]
      split_ifs at hd
      · exact Or.inl hd
      · exact Or.inr hd

/-! ### One fault -/

theorem xsum_single {A : Type} {f : A → ℕ} {a : A} :
    ∀ {l : List A}, l.Nodup → a ∈ l → (∀ b, b ≠ a → f b = 0) → xsum (l.map f) = f a
  | [], _, h, _ => by simp at h
  | b :: l, hn, h, h0 => by
    obtain ⟨hb, hn⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, xsum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · rw [xsum_eq_zero, Nat.xor_zero]
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact h0 c fun e => hb (e ▸ hc)
    · rw [xsum_single hn h h0, h0 b fun e => hb (e ▸ h), Nat.zero_xor]

theorem ecVal_single (p : Pic) (k k' : CSSTower.Lnk P) (e : Fin (ecL tw).length)
    (f : CSSTower.PF) :
    ecVal p (Pi.single (DagExRec.Site.ec k e) f : Site P β g tw → CSSTower.PF) k' =
      if k = k' then nev ((ecRows p tw).getD e.val (0, 0, 0, 0)) f false else 0 := by
  split_ifs with h
  · subst h
    rw [ecVal, xsum_single (List.nodup_finRange _) (List.mem_finRange e) fun b hb => ?_]
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne, nev_zero]
      exact fun h => hb (Prod.ext_iff.mp (Sum.inl.inj h)).2
  · refine xsum_eq_zero fun x hx => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
    rw [Pi.single_eq_of_ne, nev_zero]
    exact fun h' => h (Prod.ext_iff.mp (Sum.inl.inj h')).1.symm

theorem ecVal_single_gad (p : Pic) (j : L) (i : Fin (gadAt P β g tw j).length)
    (f : CSSTower.PF) (k : CSSTower.Lnk P) :
    ecVal p (Pi.single (DagExRec.Site.gad j i) f : Site P β g tw → CSSTower.PF) k = 0 := by
  refine xsum_eq_zero fun x hx => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  rw [Pi.single_eq_of_ne, nev_zero]
  exact fun h' => nomatch h'

theorem gadVal_single (p : Pic) (l : L) (i : Fin (gadAt P β g tw l).length) (f : CSSTower.PF) :
    gadVal p (Pi.single (DagExRec.Site.gad l i) f : Site P β g tw → CSSTower.PF) 0 l =
      nev ((gadRows p (gadOutAt (P := P) l) (gadAt P β g tw l)).getD i.val (0, 0, 0, 0))
        f false := by
  rw [gadVal, xsum_single (List.nodup_finRange _) (List.mem_finRange i) fun b hb => ?_]
  · rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne, Pi.zero_apply]
    · exact nev_zero _
    · exact fun h => hb (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)

theorem gadVal_single_ec (p : Pic) (k : CSSTower.Lnk P) (e : Fin (ecL tw).length)
    (f : CSSTower.PF) (l : L) :
    gadVal p (Pi.single (DagExRec.Site.ec k e) f : Site P β g tw → CSSTower.PF) 0 l = 0 := by
  refine xsum_eq_zero fun x hx => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  rw [Pi.single_eq_of_ne, Pi.zero_apply]
  · exact nev_zero _
  · exact fun h' => nomatch h'

theorem lead_single (hP : (P.map Prod.fst).Nodup) (p : Pic) (k : CSSTower.Lnk P)
    (e : Fin (ecL tw).length) (f : CSSTower.PF) (l : L) (q : Q) :
    lead p (Pi.single (DagExRec.Site.ec k e) f : Site P β g tw → CSSTower.PF) l q =
      if BitTower.Link.cons k = l ∧ k.val.2 = q then
        nev ((ecRows p tw).getD e.val (0, 0, 0, 0)) f false else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [lead_cons hP, ecVal_single, ite_eq_left rfl]
  · unfold lead
    split_ifs with h'
    · rw [ecVal_single, ite_eq_right]
      exact fun hk => h (hk ▸ h'.choose_spec)
    · rfl

theorem trail_single (p : Pic) (k : CSSTower.Lnk P) (e : Fin (ecL tw).length) (f : CSSTower.PF)
    (l : L) (q : Q) :
    trail p (Pi.single (DagExRec.Site.ec k e) f : Site P β g tw → CSSTower.PF) l q =
      if k.val = (l, q) then nev ((ecRows p tw).getD e.val (0, 0, 0, 0)) f false else 0 := by
  unfold trail
  split_ifs with h h' h'
  · rw [ecVal_single, ite_eq_left (Subtype.ext h')]
  · rw [ecVal_single, ite_eq_right fun hk => h' (congrArg Subtype.val hk)]
  · exact absurd (h' ▸ k.property) h
  · rfl

theorem lead_single_gad (p : Pic) (j : L) (i : Fin (gadAt P β g tw j).length) (f : CSSTower.PF)
    (l : L) (q : Q) :
    lead p (Pi.single (DagExRec.Site.gad j i) f : Site P β g tw → CSSTower.PF) l q = 0 := by
  unfold lead
  split_ifs
  · exact ecVal_single_gad _ _ _ _ _
  · rfl

theorem trail_single_gad (p : Pic) (j : L) (i : Fin (gadAt P β g tw j).length) (f : CSSTower.PF)
    (l : L) (q : Q) :
    trail p (Pi.single (DagExRec.Site.gad j i) f : Site P β g tw → CSSTower.PF) l q = 0 := by
  unfold trail
  split_ifs
  · exact ecVal_single_gad _ _ _ _ _
  · rfl

theorem parts_single_gad (p : Pic) (l : L) (i : Fin (gadAt P β g tw l).length) (f : CSSTower.PF)
    (op : CSSTower.Op Q) {s : ℕ} (hs : s ≠ 2) :
    parts p (Pi.single (DagExRec.Site.gad l i) f : Site P β g tw → CSSTower.PF) l op s = 0 := by
  rcases s with _ | _ | _ | _ | _ | s
  on_goal 3 => exact absurd rfl hs
  all_goals cases op <;> simp only [parts, lead_single_gad, trail_single_gad]

/-! ### The places of the locations -/

/-- The first qubit of an operation. -/
def fstQ : CSSTower.Op Q → Q
  | .prep q | .wait q | .meas q => q
  | .cnot a _ _ => a

/-- The part of the exRec of `l` of the EC gadget of `k`. -/
def slotE (l : L) (op : CSSTower.Op Q) (k : CSSTower.Lnk P) : ℕ :=
  if BitTower.Link.cons k = l then if k.val.2 = fstQ op then 0 else 1
  else if k.val.2 = fstQ op then 3 else 4

variable (β g tw) in
/-- **The place of a location** of the exRec of `l`. -/
def plc (l : L) (op : CSSTower.Op Q) : Site P β g tw → ℕ
  | Sum.inl (k, e) => baseS (isCnot op) (slotE l op k) + ((ecL tw).get e).2.1
  | Sum.inr ⟨j, i⟩ => baseS (isCnot op) 2 + ((gadAt P β g tw j).get i).2.1

/-- A link of the exRec of `l` carries a qubit of `l`, and it does not both enter and leave `l`. -/
theorem link_exRec (hP : (P.map Prod.fst).Nodup) {l : L} {op : CSSTower.Op Q} (hx : (l, op) ∈ P)
    {k : CSSTower.Lnk P} (h : BitTower.Link.cons k = l ∨ k.val.1 = l) :
    k.val.2 ∈ op.supp ∧ (BitTower.Link.cons k = l → k.val.1 ≠ l) := by
  have hS := CSSTower.nodup_skel_fst hP
  constructor
  · have h1 : k.val.2 ∈ BitTower.outs (CSSTower.skel P) l := by
      rcases h with rfl | rfl
      · exact BitTower.mem_outs_of_nextUse hS k.nextUse_eq
      · exact k.property.1
    obtain ⟨ins, h2, h3⟩ := BitTower.exists_of_mem_outs h1
    obtain ⟨⟨l', op'⟩, h4, h5⟩ := List.mem_map.mp h2
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h5
    obtain rfl : op' = op := Option.some_inj.mp
      ((Compile.lookup_eq_of_mem hP h4).symm.trans (Compile.lookup_eq_of_mem hP hx))
    exact CSSTower.Op.supp_toBit op' ▸ h3
  · rintro rfl h2
    have h3 := BitTower.lpos_lt_of_nextUse hS k.nextUse_eq
    rw [h2] at h3
    exact lt_irrefl _ h3

theorem slotE_mem {l : L} {op : CSSTower.Op Q} {k : CSSTower.Lnk P} (hk : k.val.2 ∈ op.supp) :
    slotE l op k ∈ slots (isCnot op) ∧ slotE l op k ≠ 2 := by
  unfold slotE
  cases op with
  | cnot a c h => split_ifs <;> simp [slots, isCnot]
  | prep q | wait q | meas q =>
    have h : k.val.2 = q := by simpa [CSSTower.Op.supp] using hk
    simp only [fstQ, h, ↓reduceIte]
    split_ifs <;> simp [slots, isCnot]

/-- The parts of one fault in the EC gadget of a link of the exRec of `l`: its values are in the
part of the link, or do not enter the defect. -/
theorem parts_single_ec (hP : (P.map Prod.fst).Nodup) (p : Pic) {l : L} {op : CSSTower.Op Q}
    (hx : (l, op) ∈ P) {k : CSSTower.Lnk P} (h : BitTower.Link.cons k = l ∨ k.val.1 = l)
    (e : Fin (ecL tw).length) (f : CSSTower.PF) :
    (∀ s ∈ slots (isCnot op), parts p
        (Pi.single (DagExRec.Site.ec k e) f : Site P β g tw → CSSTower.PF) l op s =
          if s = slotE l op k then nev ((ecRows p tw).getD e.val (0, 0, 0, 0)) f false else 0) ∨
      ∀ s ∈ slots (isCnot op), parts p
        (Pi.single (DagExRec.Site.ec k e) f : Site P β g tw → CSSTower.PF) l op s = 0 := by
  obtain ⟨hsupp, hne⟩ := link_exRec hP hx h
  have hT : ∀ q, trail p (Pi.single (DagExRec.Site.ec k e) f : Site P β g tw → CSSTower.PF) l q =
      if k.val.1 = l ∧ k.val.2 = q then nev ((ecRows p tw).getD e.val (0, 0, 0, 0)) f false
        else 0 := fun q => by
    rw [trail_single]
    exact if_congr Prod.ext_iff rfl rfl
  have hL := lead_single (β := β) (g := g) hP p k e f l
  have hG := gadVal_single_ec (β := β) (g := g) p k e f l
  generalize nev ((ecRows p tw).getD e.val (0, 0, 0, 0)) f false = v at *
  have hb : BitTower.Link.cons k = l ∧ k.val.1 ≠ l ∨ BitTower.Link.cons k ≠ l ∧ k.val.1 = l := by
    by_cases h1 : BitTower.Link.cons k = l
    · exact Or.inl ⟨h1, hne h1⟩
    · exact Or.inr ⟨h1, h.resolve_left h1⟩
  cases op with
  | cnot a c hac =>
    have hq : k.val.2 = a ∧ k.val.2 ≠ c ∨ k.val.2 ≠ a ∧ k.val.2 = c := by
      simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hsupp
      rcases hsupp with h1 | h1
      · exact Or.inl ⟨h1, h1 ▸ hac⟩
      · exact Or.inr ⟨h1 ▸ hac.symm, h1⟩
    refine Or.inl fun s hs => ?_
    simp only [slots, isCnot, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [parts, hT, hL, hG, slotE, fstQ, h1, h2, h3, h4, hac, hac.symm]
  | prep q =>
    obtain hq : k.val.2 = q := by simpa [CSSTower.Op.supp] using hsupp
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inr fun s hs => ?_
      simp only [slots, isCnot, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [parts, hT, hG, h2]
    · refine Or.inl fun s hs => ?_
      simp only [slots, isCnot, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [parts, hT, hG, slotE, fstQ, h1, h2, hq]
  | wait q =>
    obtain hq : k.val.2 = q := by simpa [CSSTower.Op.supp] using hsupp
    refine Or.inl fun s hs => ?_
    simp only [slots, isCnot, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs with rfl | rfl | rfl <;>
      simp [parts, hT, hL, hG, slotE, fstQ, h1, h2, hq]
  | meas q =>
    obtain hq : k.val.2 = q := by simpa [CSSTower.Op.supp] using hsupp
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl fun s hs => ?_
      simp only [slots, isCnot, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [parts, hL, hG, slotE, fstQ, h1, hq]
    · refine Or.inr fun s hs => ?_
      simp only [slots, isCnot, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [parts, hL, hG, h1]

/-- **The locations outside of the gadget of an arriving state**: all locations of the exRec, or
those of the EC gadgets. -/
def Reg (l : L) (op : CSSTower.Op Q) (s : Site P β g tw) : Prop :=
  arrives (g l).1 op = true → s.isLeft = true

theorem Reg.gad {l j : L} {op : CSSTower.Op Q} {i : Fin (gadAt P β g tw j).length}
    (h : Reg l op (DagExRec.Site.gad j i : Site P β g tw)) : arrives (g l).1 op = false := by
  rw [Bool.eq_false_iff]
  exact fun h' => absurd (h h') (by simp [DagExRec.Site.gad])

/-- **The errors of one fault** are errors of its place. -/
theorem exists_enc_single (hP : (P.map Prod.fst).Nodup) (p : Pic) {l : L} {op : CSSTower.Op Q}
    (hx : (l, op) ∈ P) {s : Site P β g tw} (hr : Reg l op s)
    (hs : (wir hP).inExRec l (fun _ => false) s = true) (f : CSSTower.PF) :
    plc β g tw l op s < size (isCnot op) ∧ ∃ v ∈ (spans (isCnot op) p).getD (plc β g tw l op s) [],
      Enc p (Pi.single s f) l op v := by
  have hsize : ∀ {i v : ℕ}, v ∈ (spans (isCnot op) p).getD i [] → i < size (isCnot op) :=
    lt_size_of_mem
  suffices h : ∃ v ∈ (spans (isCnot op) p).getD (plc β g tw l op s) [],
      Enc p (Pi.single s f) l op v from ⟨hsize h.choose_spec.1, h⟩
  rcases s with ⟨k, e⟩ | ⟨j, i⟩
  · obtain ⟨hn, hv⟩ := ecRow_mem tw p e f
    have hk : BitTower.Link.cons k = l ∨ k.val.1 = l :=
      (((wir hP).inExRec_ec _ _ k e).mp hs).imp id fun h => h.1
    obtain ⟨hsupp, hne⟩ := link_exRec hP hx hk
    obtain ⟨hslot, h2⟩ := slotE_mem (l := l) hsupp
    set σ := slotE l op k with hσ
    have hn' : ((ecL tw).get e).2.1 < lenS (isCnot op) σ := by rwa [lenS, ite_eq_right h2]
    obtain ⟨h3, h4, h5, -⟩ := place_spec p hslot hn'
    set v := nev ((ecRows p tw).getD e.val (0, 0, 0, 0)) f false with hvdef
    have hb : blkS (isCnot op) p σ = spE p := by rw [blkS, ite_eq_right h2]
    rw [hb] at h3 h4 h5
    change ∃ w ∈ (spans (isCnot op) p).getD (baseS (isCnot op) σ + ((ecL tw).get e).2.1) [], _
    rw [h3]
    have key : (∀ s ∈ slots (isCnot op), parts p
        (Pi.single (DagExRec.Site.ec k e) f : Site P β g tw → CSSTower.PF) l op s =
          if s = σ then v else 0) ∨ ∀ s ∈ slots (isCnot op), parts p
        (Pi.single (DagExRec.Site.ec k e) f : Site P β g tw → CSSTower.PF) l op s = 0 :=
      parts_single_ec hP p hx hk e f
    rcases key with key | key
    · refine ⟨v <<< shS σ, List.mem_map_of_mem hv, fun s hs => ?_⟩
      rw [fld_shiftLeft (slots_subset hs) (slots_subset hslot) (h4 v hv)]
      exact key s hs
    · refine ⟨0, List.mem_map.mpr ⟨0, h5, Nat.zero_shiftLeft _⟩, fun s hs => ?_⟩
      rw [fld_zero]
      exact key s hs
  · obtain rfl : j = l := of_decide_eq_true hs
    have h0 : ∀ i' : Fin (gadAt P β g tw j).length, ((gadAt P β g tw j).get i').2.1 <
        (if isCnot op then 35 else 7) ∧ nev ((gadRows p (gadOutAt (P := P) j)
          (gadAt P β g tw j)).getD i'.val (0, 0, 0, 0)) f false ∈
            (spG (isCnot op) p).getD ((gadAt P β g tw j).get i').2.1 [] := by
      rw [gadOutAt_eq hP hx, gadAt_eq hP hx]
      exact fun i' => gadRow_mem tw (β j) hr.gad p i' f
    obtain ⟨hn, hv⟩ := h0 i
    have h2 : 2 ∈ slots (isCnot op) := by cases isCnot op <;> decide
    obtain ⟨h3, h4, h5, -⟩ := place_spec p h2 (n := ((gadAt P β g tw j).get i).2.1)
      (by simpa only [lenS, ↓reduceIte] using hn)
    have hb : blkS (isCnot op) p 2 = spG (isCnot op) p := by rw [blkS, ite_eq_left rfl]
    rw [hb] at h3 h4 h5
    change ∃ w ∈ (spans (isCnot op) p).getD
      (baseS (isCnot op) 2 + ((gadAt P β g tw j).get i).2.1) [], _
    rw [h3]
    refine ⟨_, List.mem_map_of_mem hv, fun s hs => ?_⟩
    rw [fld_shiftLeft (slots_subset hs) (slots_subset h2) (h4 _ hv)]
    split_ifs with h
    · subst h
      rw [parts_two]
      exact gadVal_single p j i f
    · exact parts_single_gad p j i f op h

/-! ### The malignant sets -/

theorem enc_zero (p : Pic) (l : L) (op : CSSTower.Op Q) :
    Enc p (0 : Site P β g tw → CSSTower.PF) l op 0 := by
  intro s _
  have h := parts_add (P := P) (β := β) (g := g) (tw := tw) p 0 0 l op s
  rw [add_zero, Nat.xor_self] at h
  rw [h, fld_zero]

theorem D_zero : ∀ c : Bool, ∀ p ∈ [Pic.X, Pic.Z], D c p 0 = false := by
  decide +kernel

/-- **A malignant pair of locations is at a counted pair of places.** -/
theorem malRel_of_mal (hP : (P.map Prod.fst).Nodup) {l : L} {op : CSSTower.Op Q}
    (hx : (l, op) ∈ P) {s s' : Site P β g tw} (hr : Reg l op s) (hr' : Reg l op s') (hne : s ≠ s')
    (hs : (wir hP).inExRec l (fun _ => false) s = true)
    (hs' : (wir hP).inExRec l (fun _ => false) s' = true)
    (h : Mal l (fun _ => false) ({s, s'} : Finset (Site P β g tw))) :
    MalRel (isCnot op) (plc β g tw l op s) (plc β g tw l op s') := by
  obtain ⟨F, hF, p, hf⟩ := h
  obtain ⟨-, v, hv, h1⟩ := exists_enc_single hP p hx hr hs (p.part (F s))
  obtain ⟨-, w, hw, h2⟩ := exists_enc_single hP p hx hr' hs' (p.part (F s'))
  refine malRel_of_D hv hw (D_of_flip hP hx ?_ hf)
  have hφ : (fun t => p.part (F t)) = (Pi.single s (p.part (F s)) +
      Pi.single s' (p.part (F s')) : Site P β g tw → CSSTower.PF) := by
    funext t
    rw [Pi.add_apply]
    by_cases ht : t = s
    · subst ht
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
    · by_cases ht' : t = s'
      · subst ht'
        rw [Pi.single_eq_same, Pi.single_eq_of_ne ht, zero_add]
      · rw [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne ht', add_zero,
          hF t (by simp [ht, ht'])]
        cases p <;> rfl
  rw [hφ]
  exact h1.add h2

/-- **One faulty location is not malignant.** -/
theorem not_mal_of_card_le_one (hP : (P.map Prod.fst).Nodup) {l : L} {op : CSSTower.Op Q}
    (hx : (l, op) ∈ P) {S : Finset (Site P β g tw)} (hr : ∀ s ∈ S, Reg l op s) (hc : #S ≤ 1)
    (hS : ∀ s ∈ S, (wir hP).inExRec l (fun _ => false) s = true) :
    ¬ Mal l (fun _ => false) S := by
  rintro ⟨F, hF, p, hf⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hsS⟩
  · have hφ : (fun t => p.part (F t)) = (0 : Site P β g tw → CSSTower.PF) := by
      funext t
      rw [hF t (notMem_empty t)]
      cases p <;> rfl
    rw [hφ] at hf
    have h := D_of_flip hP hx (enc_zero p l op) hf
    rw [D_zero _ p (by cases p <;> simp)] at h
    cases h
  · obtain ⟨-, v, hv, h1⟩ := exists_enc_single hP p hx (hr s hsS) (hS s hsS) (p.part (F s))
    obtain ⟨-, w, hw, h2⟩ := exists_enc_single hP p hx (hr s hsS) (hS s hsS) 0
    refine not_malRel_self _ _ (malRel_of_D hv hw (D_of_flip hP hx ?_ hf))
    have hφ : (fun t => p.part (F t)) = (Pi.single s (p.part (F s)) + Pi.single s 0 :
        Site P β g tw → CSSTower.PF) := by
      funext t
      rw [Pi.single_zero, add_zero]
      by_cases ht : t = s
      · subst ht
        rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne ht, hF t fun h => ht (card_le_one.mp hc t h s hsS)]
        cases p <;> rfl
    rw [hφ]
    exact h1.add h2

/-! ### The rates of the places -/

theorem kindE_lt : ∀ n < 109, kindE n < 4 := by
  decide +kernel

theorem bnd_congr (tw : Bool) (j j' : ℕ) {k : ℕ} (hk : k < 4) : bnd tw j k = bnd tw j' k := by
  interval_cases k <;> rfl

theorem bnd_le : ∀ tw : Bool, ∀ j < 3, ∀ k < 6, (bnd tw j k).2.1 ≤ (bnd tw j k).1 := by
  decide +kernel

omit [DecidableEq Q] in
theorem opKind_lt (d : Option (Fin 4)) (op : CSSTower.Op Q) : opKind d op < 3 := by
  cases op <;> cases d <;> simp [opKind]

theorem placeRate_nonneg {R : ℕ → ℝ} (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1) (h2 : 0 ≤ R 2) (tw : Bool)
    {j k : ℕ} (hj : j < 3) (hk : k < 6) : 0 ≤ placeRate R (bnd tw j k) := by
  have h : ((bnd tw j k).2.1 : ℝ) ≤ (bnd tw j k).1 := by exact_mod_cast bnd_le tw j hj k hk
  have h1 := mul_nonneg (sub_nonneg.mpr h) h0
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (bnd tw j k).2.1) (h0.trans h01)
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (bnd tw j k).2.2) h2
  rw [placeRate]
  linarith

theorem sum_fin_eq (l : List Ent) (R : ℕ → ℝ) (m : ℕ) :
    ∑ i : Fin l.length, (if (l.get i).2.1 = m then R (lkind (l.get i)) else 0) =
      (l.map fun x => if x.2.1 = m then R (lkind x) else 0).sum := by
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem l fun x => if x.2.1 = m then R (lkind x) else 0

/-- The part of a location of the exRec of `l`, its number in the part, and the kind of its
place. -/
theorem plc_spec (hP : (P.map Prod.fst).Nodup) {l : L} {op : CSSTower.Op Q} (hx : (l, op) ∈ P)
    (k : CSSTower.Lnk P) (e : Fin (ecL tw).length)
    (hk : BitTower.Link.cons k = l ∨ k.val.1 = l) :
    slotE l op k ∈ slots (isCnot op) ∧ slotE l op k ≠ 2 ∧ ((ecL tw).get e).2.1 < 109 ∧
      kind (isCnot op) (baseS (isCnot op) (slotE l op k) + ((ecL tw).get e).2.1) =
        kindE ((ecL tw).get e).2.1 := by
  obtain ⟨hslot, h2⟩ := slotE_mem (l := l) (link_exRec hP hx hk).1
  have hn := (ecRow_mem tw .X e 0).1
  obtain ⟨-, -, -, h4⟩ := place_spec .X hslot (n := ((ecL tw).get e).2.1)
    (by rwa [lenS, ite_eq_right h2])
  exact ⟨hslot, h2, hn, h4.trans (ite_eq_right h2)⟩

/-- Places of different parts are different. -/
theorem part_unique {c : Bool} {s s' n n' : ℕ} (hs : s ∈ slots c) (hs' : s' ∈ slots c)
    (hn : n < lenS c s) (hn' : n' < lenS c s') (h : baseS c s + n = baseS c s' + n') :
    s = s' ∧ n = n' := by
  cases c <;> simp only [slots, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
    or_false] at hs hs' <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    rcases hs' with rfl | rfl | rfl | rfl | rfl <;>
    simp [baseS, lenS] at hn hn' h ⊢ <;> omega

/-- Two links of the exRec of `l` with the same part are equal. -/
theorem link_unique (hP : (P.map Prod.fst).Nodup) {l : L} {op : CSSTower.Op Q} (hx : (l, op) ∈ P)
    {k k' : CSSTower.Lnk P} (hk : BitTower.Link.cons k = l ∨ k.val.1 = l)
    (hk' : BitTower.Link.cons k' = l ∨ k'.val.1 = l) (h : slotE l op k = slotE l op k') :
    k = k' := by
  have h1 := (link_exRec hP hx hk).1
  have h2 := (link_exRec hP hx hk').1
  have hcq : (BitTower.Link.cons k = l ↔ BitTower.Link.cons k' = l) ∧
      (k.val.2 = fstQ op ↔ k'.val.2 = fstQ op) := by
    unfold slotE at h
    split_ifs at h <;> simp_all
  have hq : k.val.2 = k'.val.2 := by
    cases op with
    | cnot a c hac =>
      simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      by_cases h3 : k.val.2 = a
      · exact h3.trans (hcq.2.mp h3).symm
      · exact (h1.resolve_left h3).trans
          (h2.resolve_left fun h4 => h3 (hcq.2.mpr h4)).symm
    | prep q | wait q | meas q =>
      simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      exact h1.trans h2.symm
  by_cases h3 : BitTower.Link.cons k = l
  · exact BitTower.link_eq_of_cons_eq (CSSTower.nodup_skel_fst hP) hq (h3.trans (hcq.1.mp h3).symm)
  · exact Subtype.ext (Prod.ext ((hk.resolve_left h3).trans
      (hk'.resolve_left fun h4 => h3 (hcq.1.mpr h4)).symm) hq)

omit [DecidableEq Q] in
/-- The numbers of the places of a gadget. -/
theorem gadAt_lt (hP : (P.map Prod.fst).Nodup) {l : L} {op : CSSTower.Op Q} (hx : (l, op) ∈ P)
    (ha : arrives (g l).1 op = false)
    (i : Fin (gadAt P β g tw l).length) :
    ((gadAt P β g tw l).get i).2.1 < if isCnot op then 35 else 7 := by
  revert i
  rw [gadAt_eq hP hx]
  exact fun i => (gadRow_mem tw (β l) ha .X i 0).1

section Fin

variable [Fintype Q] [Fintype L]

/-- **The rate of a place** of the exRec of `l` is at most that of its kind. -/
theorem sum_place_le (hP : (P.map Prod.fst).Nodup) {l : L} {op : CSSTower.Op Q}
    (hx : (l, op) ∈ P) {R : ℕ → ℝ} (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1) (h2 : 0 ≤ R 2)
    {r : Site P β g tw → ℝ} (hr0 : ∀ s, 0 ≤ r s) {E : Finset (Site P β g tw)}
    (hE : E ⊆ (wir hP).exRec l fun _ => false) (hreg : ∀ s ∈ E, Reg l op s)
    (hr : ∀ s, Reg l op s → s ∈ (wir hP).exRec l (fun _ => false) →
      r s ≤ R (lkind (siteEnt P β g tw s))) (i : ℕ) :
    ∑ s ∈ E with plc β g tw l op s = i, r s ≤
      placeRate R (bnd tw (opKind (g l).1 op) (kind (isCnot op) i)) := by
  have hpos : 0 ≤ placeRate R (bnd tw (opKind (g l).1 op) (kind (isCnot op) i)) :=
    placeRate_nonneg h0 h01 h2 tw (opKind_lt _ _) (kind_lt _ _)
  classical
  rcases (E.filter fun s : Site P β g tw => plc β g tw l op s = i).eq_empty_or_nonempty with
    hem | ⟨s₀, hs₀⟩
  · rw [hem, sum_empty]
    exact hpos
  obtain ⟨hs₁, rfl⟩ := mem_filter.mp hs₀
  have hin := (wir hP).mem_exRec.mp (hE hs₁)
  have hreg₀ := hreg _ hs₁
  rcases s₀ with ⟨k, e⟩ | ⟨j, e⟩
  · have hk : BitTower.Link.cons k = l ∨ k.val.1 = l :=
      (((wir hP).inExRec_ec _ _ k e).mp hin).imp id fun h => h.1
    obtain ⟨h3, h4, h5, h6⟩ := plc_spec hP hx k e hk
    refine (sum_le_sum_of_subset_of_nonneg (t := (univ.filter fun e' =>
      ((ecL tw).get e').2.1 = ((ecL tw).get e).2.1).image fun e' => DagExRec.Site.ec k e')
        (fun s hs => ?_) fun s _ _ => hr0 s).trans ?_
    · obtain ⟨hs, hp⟩ := mem_filter.mp hs
      have hrs := hreg _ hs
      have hs := (wir hP).mem_exRec.mp (hE hs)
      rcases s with ⟨k', e'⟩ | ⟨j', e'⟩
      · have hk' : BitTower.Link.cons k' = l ∨ k'.val.1 = l :=
          (((wir hP).inExRec_ec _ _ k' e').mp hs).imp id fun h => h.1
        obtain ⟨h3', h4', h5', -⟩ := plc_spec hP hx k' e' hk'
        obtain ⟨h7, h8⟩ := part_unique h3' h3 (by rwa [lenS, ite_eq_right h4'])
          (by rwa [lenS, ite_eq_right h4]) hp
        obtain rfl := link_unique hP hx hk' hk h7
        exact mem_image.mpr ⟨e', mem_filter.mpr ⟨mem_univ _, h8⟩, rfl⟩
      · obtain rfl : j' = l := of_decide_eq_true hs
        have h2' : 2 ∈ slots (isCnot op) := by cases isCnot op <;> decide
        have hn := gadAt_lt (tw := tw) hP hx (β := β) (g := g) hrs.gad e'
        exact absurd (part_unique h2' h3 (by simpa only [lenS, ↓reduceIte] using hn)
          (by rwa [lenS, ite_eq_right h4]) hp).1.symm h4
    · have hinj : Function.Injective fun e' => (DagExRec.Site.ec k e' : Site P β g tw) :=
        fun a b hab => (Prod.ext_iff.mp (Sum.inl.inj hab)).2
      rw [sum_image hinj.injOn, sum_filter]
      refine (sum_le_sum fun e' _ => ?_).trans
        ((sum_fin_eq (ecL tw) R ((ecL tw).get e).2.1).trans_le ?_)
      · split_ifs
        · exact hr _ (fun _ => rfl) ((wir hP).mem_exRec.mpr
            (((wir hP).inExRec_ec _ _ k e').mpr (hk.imp id fun h => ⟨h, rfl⟩)))
        · exact le_rfl
      · rw [sum_load]
        change _ ≤ placeRate R (bnd tw (opKind (g l).1 op) (kind (isCnot op)
          (baseS (isCnot op) (slotE l op k) + ((ecL tw).get e).2.1)))
        rw [h6, bnd_congr tw _ 0 (kindE_lt _ h5)]
        exact loadRate_le h0 h01 h2
          (List.all_eq_true.mp (ec_load tw) _ (List.mem_range.mpr h5))
  · obtain rfl : j = l := of_decide_eq_true hin
    have h2' : 2 ∈ slots (isCnot op) := by cases isCnot op <;> decide
    have hn := gadAt_lt (tw := tw) hP hx (β := β) (g := g) hreg₀.gad e
    refine (sum_le_sum_of_subset_of_nonneg (t := (univ.filter fun e' =>
      ((gadAt P β g tw j).get e').2.1 = ((gadAt P β g tw j).get e).2.1).image
        fun e' => DagExRec.Site.gad j e') (fun s hs => ?_) fun s _ _ => hr0 s).trans ?_
    · obtain ⟨hs, hp⟩ := mem_filter.mp hs
      have hs := (wir hP).mem_exRec.mp (hE hs)
      rcases s with ⟨k', e'⟩ | ⟨j', e'⟩
      · have hk' : BitTower.Link.cons k' = j ∨ k'.val.1 = j :=
          (((wir hP).inExRec_ec _ _ k' e').mp hs).imp id fun h => h.1
        obtain ⟨h3', h4', h5', -⟩ := plc_spec hP hx k' e' hk'
        exact absurd (part_unique h3' h2' (by rwa [lenS, ite_eq_right h4'])
          (by simpa only [lenS, ↓reduceIte] using hn) hp).1 h4'
      · obtain rfl : j' = j := of_decide_eq_true hs
        exact mem_image.mpr ⟨e', mem_filter.mpr ⟨mem_univ _, Nat.add_left_cancel hp⟩, rfl⟩
    · have hinj : Function.Injective fun e' => (DagExRec.Site.gad j e' : Site P β g tw) :=
        fun a b hab => eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hab)).2
      rw [sum_image hinj.injOn, sum_filter]
      refine (sum_le_sum fun e' _ => ?_).trans
        ((sum_fin_eq (gadAt P β g tw j) R ((gadAt P β g tw j).get e).2.1).trans_le ?_)
      · split_ifs
        · exact hr _ (fun h => absurd h (by simp [hreg₀.gad]))
            ((wir hP).mem_exRec.mpr (((wir hP).inExRec_gad _ _ _ _).mpr rfl))
        · exact le_rfl
      · obtain ⟨-, -, -, h6⟩ := place_spec .X h2' (n := ((gadAt P β g tw j).get e).2.1)
          (by simpa only [lenS, ↓reduceIte] using hn)
        change _ ≤ placeRate R (bnd tw (opKind (g j).1 op) (kind (isCnot op)
          (baseS (isCnot op) 2 + ((gadAt P β g tw j).get e).2.1)))
        change 0 ≤ placeRate R (bnd tw (opKind (g j).1 op) (kind (isCnot op)
          (baseS (isCnot op) 2 + ((gadAt P β g tw j).get e).2.1))) at hpos
        rw [h6, ite_eq_left rfl] at hpos ⊢
        generalize ((gadAt P β g tw j).get e).2.1 = m at hpos ⊢
        rw [gadAt_eq hP hx]
        exact sum_le_of_okRuns h0 h01 h2 (gad_load tw (β j) hreg₀.gad) _ hpos

end Fin

end Prog

/-- The rates of the places in the exRec of a location of the kind `j`, by their kinds. -/
noncomputable def rates (tw : Bool) (j : ℕ) (R : ℕ → ℝ) (k : ℕ) : ℝ := placeRate R (bnd tw j k)

/-- **The rate of a location of the kind `j` after one level**, when the rests, the other
one-qubit locations and the `CNOT`s have the rates `R 0`, `R 1`, `R 2`: the kinds are those of the
location, with the class of a `CNOT` for `j = 2`. -/
noncomputable def flow (tw : Bool) (j : ℕ) (R : ℕ → ℝ) : ℝ :=
  quad (table (j == 2)) (rates tw j R) / 2 +
    (∑ k ∈ range 6, ((number (j == 2)).getD k 0 : ℝ) * rates tw j R k) ^ 3 / 6

section Rate

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  {β : L → Bool} {g : L → Option (Fin 4) × Bool} {tw : Bool} [Fintype Q] [Fintype L]

theorem isCnot_eq {Q : Type} (d : Option (Fin 4)) (op : CSSTower.Op Q) :
    isCnot op = (opKind d op == 2) := by
  cases op <;> cases d <;> rfl

/-- **The rate of a family of sets of locations of an exRec** (arXiv:quant-ph/0604090, Section 4)
which contains sets of three locations and pairs at counted pairs of places: it is at most the
polynomial `AGP.Grid.flow` of the kind of the location at the rates of the kinds of locations. The
sets are outside of the gadget of an arriving state. -/
theorem sum_fam_le (hP : (P.map Prod.fst).Nodup) {l : L} {op : CSSTower.Op Q}
    (hx : (l, op) ∈ P) {R : ℕ → ℝ} (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1) (h2 : 0 ≤ R 2)
    {r : Site P β g tw → ℝ} (hr0 : ∀ s, 0 ≤ r s)
    (hr : ∀ s, Reg l op s → s ∈ (wir hP).exRec l (fun _ => false) →
      r s ≤ R (lkind (siteEnt P β g tw s)))
    {𝓕 : Finset (Finset (Site P β g tw))}
    (h𝓕 : ∀ S ∈ 𝓕, S ⊆ (wir hP).exRec l (fun _ => false) ∧ (∀ s ∈ S, Reg l op s) ∧
      (#S = 3 ∨ #S = 2 ∧ ∀ a b, a ≠ b → S = {a, b} →
        MalRel (isCnot op) (plc β g tw l op a) (plc β g tw l op b))) :
    ∑ S ∈ 𝓕, ∏ s ∈ S, r s ≤ flow tw (opKind (g l).1 op) R := by
  classical
  have hE : ∀ s ∈ ((wir hP).exRec l fun _ => false).filter fun s : Site P β g tw => Reg l op s,
      s ∈ (wir hP).exRec l (fun _ => false) ∧ Reg l op s := fun s hs => mem_filter.mp hs
  have h := PostSelect.sum_prod_le_places
    (((wir hP).exRec l fun _ => false).filter fun s => Reg l op s) 𝓕 (plc β g tw l op)
    (size (isCnot op)) (MalRel (isCnot op)) (fun s hs =>
      (exists_enc_single hP .X hx (hE s hs).2 ((wir hP).mem_exRec.mp (hE s hs).1) 0).1)
    (fun S hS => by
      obtain ⟨h3, h4, h5⟩ := h𝓕 S hS
      exact ⟨fun s hs => mem_filter.mpr ⟨h3 hs, h4 s hs⟩, h5⟩) hr0
    (W := fun i => rates tw (opKind (g l).1 op) R (kind (isCnot op) i))
    (fun i _ => sum_place_le hP hx h0 h01 h2 hr0 (filter_subset _ _) (fun s hs => (hE s hs).2)
      hr i)
  rw [sum_malRel_eq, sum_kind_eq, isCnot_eq (g l).1 op] at h
  exact h

/-- **The rate of the malignant family of a location** which is not an arriving state. -/
theorem sum_malFam_le (hP : (P.map Prod.fst).Nodup) {l : L} {op : CSSTower.Op Q}
    (hx : (l, op) ∈ P) (ha : arrives (g l).1 op = false) {R : ℕ → ℝ} (h0 : 0 ≤ R 0)
    (h01 : R 0 ≤ R 1) (h2 : 0 ≤ R 2) {r : Site P β g tw → ℝ} (hr0 : ∀ s, 0 ≤ r s)
    (hr : ∀ s, r s ≤ R (lkind (siteEnt P β g tw s))) :
    ∑ S ∈ malFam hP l, ∏ s ∈ S, r s ≤ flow tw (opKind (g l).1 op) R := by
  classical
  have hreg : ∀ s : Site P β g tw, Reg l op s := fun s h => absurd h (by simp [ha])
  refine sum_fam_le hP hx h0 h01 h2 hr0 (fun s _ _ => hr s) fun S hS => ?_
  obtain ⟨hE, hS⟩ := mem_filter.mp hS
  have hE := mem_powerset.mp hE
  refine ⟨hE, fun s _ => hreg s, ?_⟩
  rcases hS with ⟨hc, hm⟩ | hc
  · refine Or.inr ⟨?_, ?_⟩
    · by_contra hne
      exact not_mal_of_card_le_one hP hx (fun s _ => hreg s) (by omega)
        (fun s hs => (wir hP).mem_exRec.mp (hE hs)) hm
    · rintro a b hab rfl
      exact malRel_of_mal hP hx (hreg a) (hreg b) hab ((wir hP).mem_exRec.mp (hE (by simp)))
        ((wir hP).mem_exRec.mp (hE (by simp))) hm
  · exact Or.inl hc

/-- **The rates after one level of the simulation with the placed gadgets** (Gottesman,
Theorem 14.6, for the malignant sets of the truncated exRecs): a location of `C` has a rate at most
the polynomial `AGP.Grid.flow` of its kind. -/
theorem levelReduction_rate_le {Out : Type} [Fintype Out] [DecidableEq Out]
    (C : CSSTower.Circuit Out) (g : C.L → Option (Fin 4) × Bool) (tw : Bool)
    (hcn : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false)
    (hms : ∀ l q, (l, CSSTower.Op.meas q) ∈ C.prog →
      ¬ BitTower.IsLink (CSSTower.skel C.prog) (l, q))
    {l : C.L} {op : CSSTower.Op C.Q} (hx : (l, op) ∈ C.prog) (ha : arrives (g l).1 op = false)
    {R : ℕ → ℝ} (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1) (h2 : 0 ≤ R 2)
    {r : (ft C g tw).L → ℝ} (hr0 : ∀ s, 0 ≤ r s)
    (hr : ∀ s, r s ≤ R (lkind (siteEnt C.prog C.basis g tw s))) :
    (levelReduction C g tw hcn hms).rate r l ≤ flow tw (opKind (g l).1 op) R :=
  sum_malFam_le C.nodup hx ha h0 h01 h2 hr0 hr

end Rate

end Grid

end AGP
