/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.StoredLevel
import FTQCLean.FT.Threshold.AGP.Hilbert.ECFrame

/-!
# The EC gadgets of the level with attempts

The level `FT(D)` with three attempts per verified ancilla (`AGP.Compile.ftN`, `ftNSt`, Section
14.5.2) runs the EC gadget of a link `k` of `D` as AGP's EC gadget with attempts
(`AGP.Compile.ecLoc`): the locations `0–99` once per attempt, then the rest, the rests `100–113`
preceded by the switch of the chosen attempt of each ancilla into its slot. This file identifies
the two: the qubits of the gadget (`AGP.Compile.ecQ k`), its locations with their bases and
shapes, and the switches, which are the moves of the choices of the attempts of `k` alone.

## Main statements

* `AGP.Compile.mem_movesInto_ec`, `AGP.Compile.head?_movesInto_ec`: **the moves into a location of
  an EC gadget** are those of the attempt chosen for its ancilla, at the switches `100–113` only.
* `AGP.Compile.rloc_ec`, `AGP.Compile.fLoc_ec`: **the location at a label of an EC gadget** is the
  entry `ecIdx a e` of `ecLoc` at the chosen attempts, on the qubits `ecQ k`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.5.2; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.3.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower (SelectCircuit FQ Lnk Select SP RLoc)

/-- The qubits of the attempts of the EC gadget are those of its ancilla `ecAncN e`. -/
theorem qubits_ec_att : ∀ z : Bool, ∀ e < 100, ∀ n ∈ ((ec 0 0 z).getD e (.restG 0)).qubits,
    14 ≤ n ∧ n < 42 ∧ ecAncN e = some (decide (28 ≤ n)) := by
  decide +kernel

/-- The qubits of the rest of the EC gadget are the data and the two ancillas, not their
verifiers. -/
theorem qubits_ec_main : ∀ z : Bool, ∀ e < 142, 100 ≤ e →
    ∀ n ∈ ((ec 0 0 z).getD e (.restG 0)).qubits, n < 7 ∨ (14 ≤ n ∧ n < 21) ∨ (28 ≤ n ∧ n < 35) := by
  decide +kernel

/-- The attempts of the EC gadget do not depend on the order of the coupling. -/
theorem getD_ec_att : ∀ z : Bool, ∀ e < 100,
    (ec 0 0 z).getD e (.restG 0) = (ec 0 0 false).getD e (.restG 0) := by
  decide +kernel

/-- An entry of a list flattened from pieces of the same length `c`. -/
theorem getElem?_flatMap_of_length {α β : Type*} {f : α → List β} {c : ℕ}
    (hf : ∀ o, (f o).length = c) {a : ℕ} (ha : a < c) :
    ∀ (l : List α) (e : ℕ), (l.flatMap f)[c * e + a]? = l[e]?.bind fun o => (f o)[a]?
  | [], e => by simp
  | o :: l, 0 => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [hf]; omega)]
    simp
  | o :: l, e + 1 => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith), hf,
      show c * (e + 1) + a - c = c * e + a by rw [Nat.mul_succ]; omega,
      getElem?_flatMap_of_length hf ha l e]
    simp

/-- The entry `3 e + a` of the attempts of the EC gadget: the location `e` in the attempt `a`. -/
theorem getElem?_ecAtt {e a : ℕ} (he : e < 100) (ha : a < 3) :
    ecAtt[3 * e + a]? = some (rlocAt (ecAttQ a) none ((ec 0 0 false).getD e (.restG 0))) := by
  rw [ecAtt, getElem?_flatMap_of_length (c := 3) (by simp) ha, List.getElem?_take,
    ite_eq_left (by omega : e < 100), List.getElem?_eq_getElem (by rw [AGP.length_ec]; omega)]
  simp only [Option.bind_some, List.getElem?_map, List.getElem?_range ha, Option.map_some]
  rw [List.getD_eq_getElem]

/-- The entry `300 + m` of the EC gadget: the location `100 + m` after the switch `ecSw`. -/
theorem getElem?_ecLoc_main {z : Bool} {a₀ aP m : ℕ} (hm : m < 42) :
    (ecLoc z a₀ aP)[300 + m]? =
      some (rlocAt ecMainQ (ecSw a₀ aP (100 + m)) ((ec 0 0 z).getD (100 + m) (.restG 0))) := by
  rw [ecLoc, List.getElem?_append_right (by rw [length_ecAtt]; omega), length_ecAtt,
    show 300 + m - 300 = m by omega, ecMain, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_drop, List.getElem?_eq_getElem (by rw [AGP.length_ec]; omega)]
  simp only [Option.map_some, zero_add]
  rw [List.getD_eq_getElem]

/-- The entry `3 e + a` of the EC gadget: the location `e < 100` in the attempt `a`. -/
theorem getElem?_ecLoc_att {z : Bool} {a₀ aP e a : ℕ} (he : e < 100) (ha : a < 3) :
    (ecLoc z a₀ aP)[3 * e + a]? =
      some (rlocAt (ecAttQ a) none ((ec 0 0 z).getD e (.restG 0))) := by
  rw [ecLoc, List.getElem?_append_left (by rw [length_ecAtt]; omega), getElem?_ecAtt he ha,
    getD_ec_att z e he]

/-- A placed location moved along an injective map is the placement along the composite. -/
theorem _root_.AGP.Op.place_map {X Y : Type} [DecidableEq X] [DecidableEq Y] (ι : ℕ → X)
    (f : X → Y) (hf : Function.Injective f) (o : Op) :
    (o.place ι).map f hf = o.place (f ∘ ι) := by
  cases o with
  | cnot c t =>
    by_cases h : ι c = ι t
    · simp only [Op.place, h, ↓reduceDIte, Function.comp_apply]
      rfl
    · have h' : ¬f (ι c) = f (ι t) := fun e => h (hf e)
      simp only [Op.place, h, h', ↓reduceDIte, Function.comp_apply]
      rfl
  | _ => rfl

section ECQ

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

/-- The local qubit `m` of the EC gadget of `k` on the qubits of `FT(D)` with three attempts. -/
def ecQf (k : Lnk P) (m : Fin 105) : QN P 2 :=
  if m.val < 7 then Sum.inl (Sum.inl k.val.2, Fin.ofNat 7 m.val)
  else if m.val < 21 then Sum.inl (CSSTower.eb k (decide (14 ≤ m.val)) 0, Fin.ofNat 7 m.val)
  else attQ (Sum.inl (k, decide (14 ≤ (m.val - 21) % 28))) (Fin.ofNat 3 ((m.val - 21) / 28))
    (CSSTower.eb k (decide (14 ≤ (m.val - 21) % 28)) (if (m.val - 21) % 14 < 7 then 0 else 1),
      Fin.ofNat 7 m.val)

theorem ecQf_injective (k : Lnk P) : Function.Injective (ecQf k) := by
  intro m m' h
  have hm := m.isLt
  have hm' := m'.isLt
  apply Fin.ext
  unfold ecQf at h
  split_ifs at h <;>
    simp only [attQ, CSSTower.eb, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
      false_and, decide_eq_decide, Fin.ext_iff, Fin.val_ofNat, true_and, and_true,
      Fin.isValue] at h <;> omega

/-- The attempt chosen for the ancilla `h` of the EC gadget of `k` on the record `r`. -/
def ecChoice (β : L → Bool) (r : LN P 2 → Bool) (k : Lnk P) (h : Bool) : ℕ :=
  ((attSel 2 β (Sum.inl (k, h))).choice r).val

/-- **The local qubits of the EC gadget of `k` among the qubits of `FT(D)` with three
attempts**: the data block of `k` (`0–6`), the slots of its two ancillas (`7–13`, `14–20`), and
the attempts `a` of the ancillas and their verifiers (`21 + 28 a`, …). -/
def ecQ (k : Lnk P) : Fin 105 ↪ QN P 2 :=
  ⟨ecQf k, ecQf_injective k⟩

theorem ecBlk_att (k : Lnk P) {n : ℕ} (h1 : 14 ≤ n) (h2 : n < 42) :
    ecBlk (L := L) k.val.2 k (n / 7) =
      CSSTower.eb k (decide (28 ≤ n)) (if (n - 14) % 14 < 7 then 0 else 1) := by
  have : n / 7 = 2 ∨ n / 7 = 3 ∨ n / 7 = 4 ∨ n / 7 = 5 := by omega
  rcases this with h | h | h | h <;> rw [h]
  · rw [decide_eq_false (by omega), ite_eq_left (by omega)]
    rfl
  · rw [decide_eq_false (by omega), ite_eq_right (by omega)]
    rfl
  · rw [decide_eq_true (by omega), ite_eq_left (by omega)]
    rfl
  · rw [decide_eq_true (by omega), ite_eq_right (by omega)]
    rfl

/-- The local qubit `n` of AGP's EC gadget in the attempt `a` is the qubit of the block of `n` in
the attempt `a` of its ancilla. -/
theorem ecQ_ecAttQ (k : Lnk P) {a n : ℕ} (ha : a < 3) (h1 : 14 ≤ n) (h2 : n < 42) :
    ecQ k (ecAttQ a n) =
      attQ (Sum.inl (k, decide (28 ≤ n))) (Fin.ofNat 3 a) (at7 (ecBlk k.val.2 k) n) := by
  have hv : (ecAttQ a n).val = 21 + 28 * a + (n - 14) := by
    simp only [ecAttQ, Fin.val_ofNat]
    rw [ite_eq_right (by omega)]
    omega
  simp only [ecQ, Function.Embedding.coeFn_mk, ecQf, hv, at7]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ecBlk_att k h1 h2]
  have e1 : (21 + 28 * a + (n - 14) - 21) % 28 = n - 14 := by omega
  have e2 : (21 + 28 * a + (n - 14) - 21) / 28 = a := by omega
  have e3 : (21 + 28 * a + (n - 14) - 21) % 14 = (n - 14) % 14 := by omega
  have e4 : decide (14 ≤ n - 14) = decide (28 ≤ n) := by simp only [decide_eq_decide]; omega
  have e5 : Fin.ofNat 7 (21 + 28 * a + (n - 14)) = Fin.ofNat 7 n :=
    Fin.ext (by simp only [Fin.val_ofNat]; omega)
  rw [e1, e2, e3, e4, e5]

/-- The local qubit `n` of the rest of AGP's EC gadget is the qubit of the block of `n`. -/
theorem ecQ_ecMainQ (k : Lnk P) {n : ℕ} (hn : n < 7 ∨ (14 ≤ n ∧ n < 21) ∨ (28 ≤ n ∧ n < 35)) :
    ecQ k (ecMainQ n) = Sum.inl (at7 (ecBlk k.val.2 k) n) := by
  have hv : (ecMainQ n).val = if n < 14 then n else if n < 21 then n - 7 else n - 14 := by
    simp only [ecMainQ, Fin.val_ofNat]
    split_ifs <;> omega
  simp only [ecQ, Function.Embedding.coeFn_mk, ecQf, hv, at7]
  rcases hn with hn | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left (by omega : n < 14), ite_eq_left hn]
    have : n / 7 = 0 := by omega
    rw [this]
    rfl
  · rw [ite_eq_right (by omega : ¬n < 14), ite_eq_left h2, ite_eq_right (by omega : ¬n - 7 < 7),
      ite_eq_left (by omega : n - 7 < 21)]
    have : n / 7 = 2 := by omega
    rw [this, decide_eq_false (by omega)]
    congr 2
    exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
  · rw [ite_eq_right (by omega : ¬n < 14), ite_eq_right (by omega : ¬n < 21),
      ite_eq_right (by omega : ¬n - 14 < 7), ite_eq_left (by omega : n - 14 < 21)]
    have : n / 7 = 4 := by omega
    rw [this, decide_eq_true (by omega)]
    congr 2
    exact Fin.ext (by simp only [Fin.val_ofNat]; omega)

/-- The switch of the rest `100 + i` of the EC gadget of `k`, on the qubits of `FT(D)`: the qubit
`i` of the attempt `a₀` of `|0̄⟩` into its slot. -/
theorem ecSw_map_zero (k : Lnk P) {a₀ : ℕ} (ha₀ : a₀ < 3) (aP : ℕ) (i : Fin 7) :
    (ecSw a₀ aP (100 + i.val)).map (Prod.map (ecQ k) (ecQ k)) =
      some (Sum.inl (CSSTower.eb k false 0, i),
        attQ (Sum.inl (k, false)) (Fin.ofNat 3 a₀) (CSSTower.eb k false 0, i)) := by
  have hi := i.isLt
  have e1 : (Fin.ofNat 105 (7 + (100 + i.val - 100)) : Fin 105) = ecMainQ (14 + i.val) :=
    Fin.ext (by simp only [ecMainQ, Fin.val_ofNat]; split_ifs <;> omega)
  have e2 : (Fin.ofNat 105 (21 + 28 * a₀ + (100 + i.val - 100)) : Fin 105) =
      ecAttQ a₀ (14 + i.val) :=
    Fin.ext (by simp only [ecAttQ, Fin.val_ofNat]; split_ifs <;> omega)
  rw [ecSw, ite_eq_right (by omega), ite_eq_left (by omega), e1, e2, Option.map_some,
    Prod.map_apply, ecQ_ecMainQ k (by omega), ecQ_ecAttQ k ha₀ (by omega) (by omega)]
  have e3 : (14 + i.val) / 7 = 2 := by omega
  have e4 : (Fin.ofNat 7 (14 + i.val) : Fin 7) = i := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  simp only [at7, e3, e4, decide_eq_false (by omega : ¬28 ≤ 14 + i.val)]
  rfl

/-- The switch of the rest `107 + i` of the EC gadget of `k`, on the qubits of `FT(D)`: the qubit
`i` of the attempt `aP` of `|+̄⟩` into its slot. -/
theorem ecSw_map_plus (k : Lnk P) (a₀ : ℕ) {aP : ℕ} (haP : aP < 3) (i : Fin 7) :
    (ecSw a₀ aP (107 + i.val)).map (Prod.map (ecQ k) (ecQ k)) =
      some (Sum.inl (CSSTower.eb k true 0, i),
        attQ (Sum.inl (k, true)) (Fin.ofNat 3 aP) (CSSTower.eb k true 0, i)) := by
  have hi := i.isLt
  have e1 : (Fin.ofNat 105 (14 + (107 + i.val - 107)) : Fin 105) = ecMainQ (28 + i.val) :=
    Fin.ext (by simp only [ecMainQ, Fin.val_ofNat]; split_ifs <;> omega)
  have e2 : (Fin.ofNat 105 (35 + 28 * aP + (107 + i.val - 107)) : Fin 105) =
      ecAttQ aP (28 + i.val) :=
    Fin.ext (by simp only [ecAttQ, Fin.val_ofNat]; split_ifs <;> omega)
  rw [ecSw, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), e1, e2,
    Option.map_some, Prod.map_apply, ecQ_ecMainQ k (by omega),
    ecQ_ecAttQ k haP (by omega) (by omega)]
  have e3 : (28 + i.val) / 7 = 4 := by omega
  have e4 : (Fin.ofNat 7 (28 + i.val) : Fin 7) = i := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  simp only [at7, e3, e4, decide_eq_true (by omega : 28 ≤ 28 + i.val)]
  rfl

end ECQ

section Moves

variable {Out : Type} {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

local notation "opAt" => siteLoc D.prog D.basis zf

/-- **The next use of the slot of an instance after its choice** is its slot site. -/
theorem nextUse_slot (x : AInst D.prog) (i : Fin 7) : ∃ w : Site D.prog,
    instOf D.prog w = none ∧ opAt w = .wait (mvQ D.basis x i) ∧
      parent w = parent (chSite x) ∧ siteTime zf (chSite x) < siteTime zf w ∧
      (∀ s, instOf D.prog s = none → mvQ D.basis x i ∈ (opAt s).supp →
        siteTime zf (chSite x) < siteTime zf s → siteTime zf w ≤ siteTime zf s) ∧
      BitTower.nextUse (CSSTower.skel (ftN D zf M).prog)
        (Sum.inl (embA M (Fin.last M) (chSite x)) : LN D.prog M)
        (Sum.inl (mvQ D.basis x i)) = some (Sum.inl (embA M 0 w)) := by
  obtain ⟨w, hw0, hww, hpw, hcw, hmin⟩ := exists_slot (zf := zf) x i
  refine ⟨w, hw0, hww, hpw, hcw, hmin, CSSTower.Circuit.nextUse_eq_some_iff.mpr
    ⟨time_lt_of_site hcw _ _, ⟨_, mem_plain hw0, ?_⟩, fun z hz hq hlt => ?_⟩⟩
  · rw [hww]
    exact mem_supp_inl.mpr (List.mem_singleton_self _)
  · obtain ⟨s, hs, hqs, rfl⟩ := use_inl hz hq
    have h1 := site_le_of_time hlt.le
    have h2 : siteTime zf (chSite x) ≠ siteTime zf s := by
      intro e
      have := eq_of_siteTime_eq (zf := zf) e
      rw [← this] at hs
      exact instOf_ne_none_of_mem_chInst (mem_chInst_chSite x) hs
    exact time_le_of_site (hmin s hs hqs (lt_of_le_of_ne h1 h2)) 0

/-- **A slot whose next use is a location of an EC gadget after its attempts** is a slot of an
ancilla of that gadget, and the location is its switch. -/
theorem eq_switch_of_nextUse_slot {x : AInst D.prog} {i : Fin 7} {k : Lnk D.prog} {e : Fin 142}
    {a : Fin (M + 1)} (hnu : BitTower.nextUse (CSSTower.skel (ftN D zf M).prog)
      (Sum.inl (embA M (Fin.last M) (chSite x)) : LN D.prog M) (Sum.inl (mvQ D.basis x i)) =
        some (Sum.inl (embA M a (DagExRec.Site.ec k e)))) :
    ∃ h, x = Sum.inl (k, h) ∧ e.val = swLoc h + i.val := by
  obtain ⟨w, hw0, hww, hpw, -, hmin, hnu'⟩ := nextUse_slot (zf := zf) (M := M) x i
  have hw : w = DagExRec.Site.ec k e := by
    have := congrArg (PSWiring.proj ecAnc (gadAnc D.prog))
      (Sum.inl_injective (Option.some_injective _ (hnu'.symm.trans hnu)))
    rwa [proj_embA, proj_embA] at this
  subst hw
  rcases x with ⟨k', h'⟩ | ⟨j, u⟩
  · have hq : (CSSTower.eb k' h' 0, i) ∈ (opAt (DagExRec.Site.ec k e)).supp := by
      rw [hww]
      exact List.mem_singleton_self _
    obtain ⟨e', he', h1, -⟩ := plain_anc hw0 hq
    simp only [DagExRec.Site.ec, Sum.inl.injEq, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    refine ⟨h', rfl, le_antisymm ?_ h1⟩
    have hsw := swLoc_add_lt h' i
    have hs0 : instOf D.prog (DagExRec.Site.ec k ⟨swLoc h' + i.val, by omega⟩) = none :=
      instOf_ec_eq_none.mpr (by have := le_swLoc h'; simp only; omega)
    have hm := hmin _ hs0 (by rw [siteLoc_ec_switch]; exact List.mem_singleton_self _)
      (chSite_lt_of_ec h' (by have := le_swLoc h'; simp only; omega))
    by_contra hlt
    exact absurd hm (not_le.mpr (siteTime_ec_lt (Fin.lt_def.mpr (by simp only; omega))))
  · exfalso
    obtain ⟨q, hq⟩ := exists_prep D.prog u
    have hmv : mvQ D.basis (Sum.inr ⟨j, u⟩ : AInst D.prog) i = (Sum.inl q, i) := by
      simp [mvQ, gadBlkAt, hq, gadBlk]
    have hkj : k.val.1 = j := hpw
    obtain ⟨g, hg, hgq, hgw, -⟩ := exists_gad (β := D.basis) (zf := zf) hq (a := q)
      (by simp [CSSTower.Op.supp]) i
    have hg0 : instOf D.prog (DagExRec.Site.gad j g) = none := by
      refine (instOf_gad_eq_none hq).mpr fun hp => ?_
      simp only [gadOff, hp, ↓reduceIte] at hg
      omega
    have hm := hmin _ hg0 (by rw [hmv]; exact hgq) (chSite_lt_of_prep u hg0 rfl)
    exact absurd hm (not_le.mpr (siteTime_lt_of_gad_ec g hkj e))

/-- **The next use of a slot qubit of an encoded choice is a location of a gadget**, not of an
EC gadget. -/
theorem nextUse_lift_ne_ec (hS : D.IsSwitched) {x : D.L × CSSTower.Op D.Q} {s : Site D.prog}
    (hs : IsLast zf x s) {g₀ : Select D.Q D.L} (h₀ : g₀ ∈ D.sel x.1) {q : D.Q}
    (hq : q ∈ g₀.slot) (i : Fin 7) (k : Lnk D.prog) (e : Fin 142) (a : Fin (M + 1)) :
    BitTower.nextUse (CSSTower.skel (ftN D zf M).prog) (Sum.inl (embA M 0 s) : LN D.prog M)
      (Sum.inl (Sum.inl q, i)) ≠ some (Sum.inl (embA M a (DagExRec.Site.ec k e))) := by
  obtain ⟨j, hj, hjw⟩ := (hS x hs.1 g₀ h₀).2.2.2 q hq
  obtain ⟨g', hg'⟩ := exists_gad_of_nextUse_lift (M := M) hs hj hjw i
  rw [hg']
  intro h
  have := congrArg (PSWiring.proj ecAnc (gadAnc D.prog))
    (Sum.inl_injective (Option.some_injective _ h))
  rw [proj_embA, proj_embA] at this
  cases this

theorem mem_ftSelSt {d : D.L → Bool} {s : Site D.prog} {g : Select (FQ D.prog) (Site D.prog)} :
    g ∈ ftSelSt D.prog D.sel D.basis zf d s ↔ ∃ x, IsLast zf x s ∧ ∃ g₀ ∈ D.sel x.1,
      g = encSelSt D.prog D.basis zf x d g₀ := by
  simp only [ftSelSt, List.mem_flatMap, IsLast]
  constructor
  · rintro ⟨x, hx, h⟩
    split_ifs at h with hl
    · obtain ⟨g₀, h₀, rfl⟩ := List.mem_map.mp h
      exact ⟨x, ⟨hx, hl⟩, g₀, h₀, rfl⟩
    · cases h
  · rintro ⟨x, ⟨hx, hl⟩, g₀, h₀, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [ite_eq_left hl]
    exact List.mem_map_of_mem h₀

/-- **The choices of `FT(D)` with attempts on the stored record**: the choice of an instance after
the last copy of its last site, and the encoded choices of `D` on the stored record after the last
site of a block. -/
theorem selSt_cases {d : D.L → Bool} {l : LN D.prog M}
    {g : Select (QN D.prog M) (LN D.prog M)} (hg : g ∈ (ftNSt D zf M d).sel l) :
    (∃ x, l = Sum.inl (embA M (Fin.last M) (chSite x)) ∧ g = attSel M D.basis x) ∨
    ∃ x s, IsLast zf x s ∧ l = Sum.inl (embA M 0 s) ∧ ∃ g₀ ∈ D.sel x.1,
      g = liftSel M (encSelSt D.prog D.basis zf x d g₀) := by
  change g ∈ selN M D.basis (ftSelSt D.prog D.sel D.basis zf d) l at hg
  rcases l with t | p
  swap
  · cases hg
  obtain ⟨a, s, rfl⟩ : ∃ a s, t = embA M a s := ⟨_, _, (embA_proj t).symm⟩
  cases hs : instOf D.prog s with
  | none =>
    rw [embA_of_none hs] at hg ⊢
    rw [selN_of_none D.basis _ hs] at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨x, hx, g₀, h₀, rfl⟩ := mem_ftSelSt.mp hg'
    exact Or.inr ⟨x, s, hx, rfl, g₀, h₀, rfl⟩
  | some x' =>
    by_cases ha : a.val = M
    · obtain rfl : a = Fin.last M := Fin.ext ha
      rw [selN_of_some_last D.basis _ hs] at hg
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
        rw [eq_chSite_of_mem_chInst hx]
        exact Or.inl ⟨x, rfl, rfl⟩
      · obtain ⟨g', hg', -⟩ := List.mem_map.mp hg
        obtain ⟨x, hx, -⟩ := mem_ftSelSt.mp hg'
        exact absurd (hs.symm.trans hx.spec.2.1) (by simp)
    · rw [selN_of_some_ne D.basis _ hs ha] at hg
      cases hg

theorem mem_slot_liftSt {x : D.L × CSSTower.Op D.Q} {d : D.L → Bool} {g₀ : Select D.Q D.L}
    {t : QN D.prog M} (ht : t ∈ (liftSel M (encSelSt D.prog D.basis zf x d g₀)).slot) :
    ∃ q ∈ g₀.slot, ∃ i : Fin 7, t = Sum.inl (Sum.inl q, i) := by
  simp only [liftSel, encSelSt, encBlk, List.mem_map, List.mem_flatMap, List.mem_ofFn] at ht
  obtain ⟨_, ⟨q, hq, i, rfl⟩, rfl⟩ := ht
  exact ⟨q, hq, i, rfl⟩

theorem mem_zip_attSel {x : AInst D.prog} {a : Fin (M + 1)} {p : QN D.prog M × QN D.prog M} :
    p ∈ (attSel M D.basis x).slot.zip ((attSel M D.basis x).blk a) ↔
      ∃ i, p = (Sum.inl (mvQ D.basis x i), attQ x a (mvQ D.basis x i)) := by
  simp only [attSel, List.zip_map', List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩

theorem prog_ftNSt (d : D.L → Bool) : (ftNSt D zf M d).prog = (ftN D zf M).prog :=
  rfl

/-- **The moves into a location of an EC gadget after its attempts** on the stored record: at the
switch `swLoc h + i`, the qubit `i` of the ancilla `h` and the qubit at its position in the chosen
attempt; none at the other locations. -/
theorem mem_movesInto_ec (hS : D.IsSwitched) (d : D.L → Bool)
    (c : CSSTower.Choice (QN D.prog M) (LN D.prog M)) {k : Lnk D.prog} {e : Fin 142}
    {a : Fin (M + 1)} {p : QN D.prog M × QN D.prog M} :
    p ∈ (ftNSt D zf M d).movesInto c (Sum.inl (embA M a (DagExRec.Site.ec k e))) ↔
      ∃ (h : Bool) (i : Fin 7), e.val = swLoc h + i.val ∧
        p = (Sum.inl (CSSTower.eb k h 0, i),
          attQ (Sum.inl (k, h)) (c (attSel M D.basis (Sum.inl (k, h))))
            (CSSTower.eb k h 0, i)) := by
  refine (SelectCircuit.mem_movesInto (D := ftNSt D zf M d) (p := p)).trans ?_
  constructor
  · rintro ⟨x, -, hmv, hnu⟩
    obtain ⟨g, hg, hpz⟩ := List.mem_flatMap.mp hmv
    rw [prog_ftNSt] at hnu
    rcases selSt_cases hg with ⟨x', hx, rfl⟩ | ⟨x₀, s, hs, hx, g₀, h₀, rfl⟩
    · obtain ⟨i, rfl⟩ := mem_zip_attSel.mp hpz
      rw [hx] at hnu
      obtain ⟨h, rfl, hei⟩ := eq_switch_of_nextUse_slot hnu
      exact ⟨h, i, hei, rfl⟩
    · obtain ⟨q, hq, i, hp⟩ := mem_slot_liftSt (List.of_mem_zip hpz).1
      rw [hx, hp] at hnu
      exact absurd hnu (nextUse_lift_ne_ec hS hs h₀ hq i k e a)
  · rintro ⟨h, i, hei, rfl⟩
    obtain ⟨op, hop⟩ := exists_mem_chSite (zf := zf) (M := M) (Sum.inl (k, h) : AInst D.prog)
    refine ⟨_, hop, List.mem_flatMap.mpr
      ⟨attSel M D.basis (Sum.inl (k, h)), ?_, mem_zip_attSel.mpr ⟨i, rfl⟩⟩, ?_⟩
    · obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp
        (instOf_ne_none_of_mem_chInst (mem_chInst_chSite (Sum.inl (k, h) : AInst D.prog)))
      have hm : attSel M D.basis (Sum.inl (k, h)) ∈ selN M D.basis
          (ftSelSt D.prog D.sel D.basis zf d)
          (Sum.inl (embA M (Fin.last M) (chSite (Sum.inl (k, h) : AInst D.prog)))) := by
        rw [selN_of_some_last D.basis _ hx']
        exact List.mem_append_left _ (List.mem_map_of_mem (mem_chInst_chSite _))
      exact hm
    · rw [prog_ftNSt]
      obtain ⟨w, hw0, hww, -, -, -, hnu⟩ := nextUse_slot (zf := zf) (M := M)
        (Sum.inl (k, h) : AInst D.prog) i
      have hq : (CSSTower.eb k h 0, i) ∈ (opAt w).supp := by
        rw [hww]
        exact List.mem_singleton_self _
      obtain ⟨e', rfl, -, -⟩ := plain_anc hw0 hq
      obtain ⟨h', hx', he'⟩ := eq_switch_of_nextUse_slot hnu
      obtain rfl : h = h' := (Prod.mk.inj (Sum.inl_injective hx')).2
      have : e' = e := Fin.ext (he'.trans hei.symm)
      subst this
      have hs0 : instOf D.prog (DagExRec.Site.ec k e') = none :=
        instOf_ec_eq_none.mpr (by have := le_swLoc h; omega)
      rw [embA_of_none hs0 a]
      exact hnu

/-- **The location at a label of `FT(D)` with attempts**: the location of its site, on the qubits
of its attempt. -/
theorem snd_of_fst_eq_embA {z : LN D.prog M × CSSTower.Op (QN D.prog M)}
    (hz : z ∈ (ftN D zf M).prog) {a : Fin (M + 1)} {s : Site D.prog}
    (h : z.1 = Sum.inl (embA M a s)) :
    (instOf D.prog s = none → z.2 = (opAt s).map Sum.inl Sum.inl_injective) ∧
      ∀ x, instOf D.prog s = some x → z.2 = (opAt s).map (attQ x a) (attQ_injective x a) := by
  rcases mem_ftN_prog.mp hz with ⟨s', hs', rfl⟩ | ⟨s', x', a', hs', rfl⟩ | ⟨x', a', i, rfl⟩
  · have e := congrArg (PSWiring.proj ecAnc (gadAnc D.prog)) (Sum.inl_injective h)
    rw [proj_embA, proj_embA] at e
    subst e
    exact ⟨fun _ => rfl, fun x hx => absurd (hs'.symm.trans hx) (by simp)⟩
  · have e := congrArg (PSWiring.proj ecAnc (gadAnc D.prog)) (Sum.inl_injective h)
    rw [proj_embA, proj_embA] at e
    subst e
    have ea := congrArg attIdxOf (Sum.inl_injective h)
    rw [attIdxOf_embA hs', attIdxOf_embA hs'] at ea
    subst ea
    refine ⟨fun hx => absurd (hs'.symm.trans hx) (by simp), fun x hx => ?_⟩
    obtain rfl : x' = x := Option.some_injective _ (hs'.symm.trans hx)
    rfl
  · cases h

theorem head?_eq_of_forall_mem {α : Type*} {L : List α} {p₀ : α} (h : ∀ p, p ∈ L ↔ p = p₀) :
    L.head? = some p₀ := by
  cases L with
  | nil => exact absurd ((h p₀).mpr rfl) List.not_mem_nil
  | cons p L' => exact congrArg some ((h p).mp List.mem_cons_self)

/-- **The switch before a location of an EC gadget** of `FT(D)` with three attempts, with the
choices `c`: the switch `ecSw` of AGP's EC gadget at the chosen attempts, on the qubits `ecQ k`. -/
theorem head?_movesInto_ec (hS : D.IsSwitched) (d : D.L → Bool)
    (c : CSSTower.Choice (QN D.prog 2) (LN D.prog 2)) (k : Lnk D.prog) (e : Fin 142) (a : Fin 3) :
    ((ftNSt D zf 2 d).movesInto c (Sum.inl (embA 2 a (DagExRec.Site.ec k e)))).head? =
      (ecSw (c (attSel 2 D.basis (Sum.inl (k, false)))).val
        (c (attSel 2 D.basis (Sum.inl (k, true)))).val e.val).map (Prod.map (ecQ k) (ecQ k)) := by
  by_cases h0 : 100 ≤ e.val ∧ e.val < 107
  · obtain ⟨i, he⟩ : ∃ i : Fin 7, e.val = 100 + i.val := ⟨⟨e.val - 100, by omega⟩, by simp; omega⟩
    have hc : (Fin.ofNat 3 (c (attSel 2 D.basis (Sum.inl (k, false)))).val : Fin 3) =
        c (attSel 2 D.basis (Sum.inl (k, false))) :=
      Fin.ext (Nat.mod_eq_of_lt (c (attSel 2 D.basis (Sum.inl (k, false)))).isLt)
    rw [he, ecSw_map_zero k (c _).isLt _ i, hc]
    refine head?_eq_of_forall_mem fun p => (mem_movesInto_ec hS d c).trans ⟨?_, ?_⟩
    · rintro ⟨h, i', hei, rfl⟩
      cases h
      · change e.val = 100 + i'.val at hei
        obtain rfl : i' = i := Fin.ext (by omega)
        rfl
      · change e.val = 107 + i'.val at hei
        omega
    · rintro rfl
      exact ⟨false, i, he, rfl⟩
  by_cases h1 : 107 ≤ e.val ∧ e.val < 114
  · obtain ⟨i, he⟩ : ∃ i : Fin 7, e.val = 107 + i.val := ⟨⟨e.val - 107, by omega⟩, by simp; omega⟩
    have hc : (Fin.ofNat 3 (c (attSel 2 D.basis (Sum.inl (k, true)))).val : Fin 3) =
        c (attSel 2 D.basis (Sum.inl (k, true))) :=
      Fin.ext (Nat.mod_eq_of_lt (c (attSel 2 D.basis (Sum.inl (k, true)))).isLt)
    rw [he, ecSw_map_plus k _ (c _).isLt i, hc]
    refine head?_eq_of_forall_mem fun p => (mem_movesInto_ec hS d c).trans ⟨?_, ?_⟩
    · rintro ⟨h, i', hei, rfl⟩
      cases h
      · change e.val = 100 + i'.val at hei
        omega
      · change e.val = 107 + i'.val at hei
        obtain rfl : i' = i := Fin.ext (by omega)
        rfl
    · rintro rfl
      exact ⟨true, i, he, rfl⟩
  have hn : ecSw (c (attSel 2 D.basis (Sum.inl (k, false)))).val
      (c (attSel 2 D.basis (Sum.inl (k, true)))).val e.val = none := by
    unfold ecSw
    split_ifs <;> first | rfl | omega
  rw [hn, Option.map_none]
  refine List.head?_eq_none_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_)
  obtain ⟨h, i, hei, -⟩ := (mem_movesInto_ec hS d c).mp hp
  have := i.isLt
  cases h
  · change e.val = 100 + i.val at hei
    omega
  · change e.val = 107 + i.val at hei
    omega

/-- The position in AGP's EC gadget with attempts of its location `e` in the attempt `a`. -/
def ecIdx (a e : ℕ) : ℕ :=
  if e < 100 then 3 * e + a else 200 + e

/-- **The locations of the EC gadget of `k` in `FT(D)` with three attempts on the stored record**:
the location at a label `(e, a)` of the gadget is the entry `ecIdx a e` of AGP's EC gadget with
attempts, at the attempts chosen on the record `m`, on the qubits `ecQ k`. -/
theorem rloc_ec (hS : D.IsSwitched) (d : D.L → Bool) (h2 : 2 ≤ (ftN D zf 2).prog.length)
    (x : Fin ((ftN D zf 2).prog.length - 2 + 2)) (m : LN D.prog 2 → Bool) {a : Fin 3}
    {k : Lnk D.prog} {e : Fin 142}
    (hx : ((ftN D zf 2).locAt h2 x).1 = Sum.inl (embA 2 a (DagExRec.Site.ec k e))) :
    ((ecLoc (zf k) (ecChoice D.basis m k false) (ecChoice D.basis m k true)).map
      (RLoc.map (ecQ k)))[ecIdx a e]? = some ((ftNSt D zf 2 d).rloc h2 x m) := by
  have hmem : (ftN D zf 2).locAt h2 x ∈ (ftN D zf 2).prog := List.getElem_mem _
  obtain ⟨hnone, hsome⟩ := snd_of_fst_eq_embA hmem hx
  have hsw := head?_movesInto_ec (zf := zf) hS d ((ftNSt D zf 2 d).choicesOn m) k e a
  rw [List.getElem?_map]
  unfold SelectCircuit.rloc
  by_cases he : e.val < 100
  · obtain ⟨h, hh⟩ : ∃ h, ecAncN e = some h :=
      Option.ne_none_iff_exists'.mp fun h0 => by unfold ecAncN at h0; split_ifs at h0
    rw [ecIdx, ite_eq_left he, getElem?_ecLoc_att he a.isLt, Option.map_some]
    have hi : instOf D.prog (DagExRec.Site.ec k e) = some (Sum.inl (k, h)) := by
      rw [instOf_ec, hh]
      rfl
    have hx' : ((ftNSt D zf 2 d).locAt h2 x).1 = Sum.inl (embA 2 a (DagExRec.Site.ec k e)) := hx
    have hop : ((ftNSt D zf 2 d).locAt h2 x).2 = (siteLoc D.prog D.basis zf
        (DagExRec.Site.ec k e)).map (attQ (Sum.inl (k, h)) a) (attQ_injective _ a) := hsome _ hi
    rw [hop, hx', hsw]
    refine congrArg some ?_
    simp only [RLoc.map, rlocAt]
    congr 1
    · rw [siteLoc_ec, Op.place_map, Op.place_map]
      refine Op.place_congr _ fun n hn => ?_
      obtain ⟨h1, h2', h3⟩ := qubits_ec_att (zf k) e he n hn
      obtain rfl : h = decide (28 ≤ n) := Option.some_injective _ (hh.symm.trans h3)
      rw [Function.comp_apply, Function.comp_apply, ecQ_ecAttQ k a.isLt h1 h2',
        Fin.ofNat_val_eq_self]
    · rw [ecSw, ite_eq_left he]
  · have hi : instOf D.prog (DagExRec.Site.ec k e) = none := instOf_ec_eq_none.mpr (by omega)
    have h3 : ecIdx a e = 300 + (e.val - 100) := by
      rw [ecIdx, ite_eq_right he]
      omega
    have h4 : 100 + (e.val - 100) = e.val := by omega
    rw [h3, getElem?_ecLoc_main (by omega), h4, Option.map_some]
    have hx' : ((ftNSt D zf 2 d).locAt h2 x).1 = Sum.inl (embA 2 a (DagExRec.Site.ec k e)) := hx
    have hop : ((ftNSt D zf 2 d).locAt h2 x).2 = (siteLoc D.prog D.basis zf
        (DagExRec.Site.ec k e)).map Sum.inl Sum.inl_injective := hnone hi
    rw [hop, hx', hsw]
    refine congrArg some ?_
    simp only [RLoc.map, rlocAt]
    congr 1
    rw [siteLoc_ec, Op.place_map, Op.place_map]
    refine Op.place_congr _ fun n hn => ?_
    rw [Function.comp_apply, Function.comp_apply,
      ecQ_ecMainQ k (qubits_ec_main (zf k) e e.isLt (by omega) n hn)]

/-- **The locations of the EC gadget of `k` in the level with frames and stored records**: the
entry `ecIdx a e` of AGP's EC gadget with attempts, at the attempts chosen on the record. -/
theorem fLoc_ec (hS : D.IsSwitched) (h2 : 2 ≤ (ftN D zf 2).prog.length)
    (x : Fin ((ftN D zf 2).prog.length - 2 + 2)) (m : FMem D zf 2) {a : Fin 3}
    {k : Lnk D.prog} {e : Fin 142}
    (hx : ((ftN D zf 2).locAt h2 x).1 = Sum.inl (embA 2 a (DagExRec.Site.ec k e))) :
    ((ecLoc (zf k) (ecChoice D.basis m.1 k false) (ecChoice D.basis m.1 k true)).map
      (RLoc.map (ecQ k)))[ecIdx a e]? = some (fLoc D zf 2 h2 x m) :=
  rloc_ec hS m.2.2 h2 x m.1 hx

end Moves

end Compile

end AGP
