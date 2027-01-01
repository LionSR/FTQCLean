/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Attempts.CSSAttempts
import FTQCLean.FT.Threshold.AGP.Compiled.PieceWords
import FTQCLean.FT.Threshold.AGP.ExRec.Join
import FTQCLean.FT.Threshold.CSSCircuit.Restrict

/-!
# Acceptance of the attempts of `FT(C)`

In the simulation `FT(C)` of Aliferis, Gottesman and Preskill (arXiv:quant-ph/0504218, §8.3) an
attempt at a verified ancilla is accepted when the word its verifier records lies in the simplex
code: zero syndrome and even parity (`AGP.Compile.accW`). This file states acceptance as a function
of the faults of the attempt (`AGP.Compile.accS`, an instance of `PSWiring.Acc`): the attempt of
the instance `x` alone (`AGP.Compile.attProg`), run from the zero state with the faults `ψ` and
without tape, is accepted when its verifier word is.

The tape does not change acceptance (`AGP.Compile.accW_verWord_tape`): the run is additive in the
tape, and the tape alone puts on the verifier a word of even parity of the simplex code
(`AGP.Compile.verWord_zero_codeword`), by the kernel checks of `AGP.Compile.ecSegA_ver` and
`AGP.Compile.prepSegA_ver` read through `AGP.run_piece_rec`.

## Main definitions

* `AGP.Compile.attProg`: the locations of the attempt of an instance.
* `AGP.Compile.verWord`: the word recorded by the verifier of an instance, its attempt run alone.
* `AGP.Compile.accS`: **acceptance of the ancillas of `FT(C)`**.

## Main statements

* `AGP.Compile.verWord_add_tape`, `AGP.Compile.verWord_zero_codeword`,
  `AGP.Compile.accW_verWord_tape`: the tape does not change acceptance.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 8.1–8.3,
Figs. 7, 12; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.5.2.
-/

namespace AGP

namespace Compile

open CSSTower (Select FQ Lnk SelectCircuit PSt)

section Acc

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (β : L → Bool) (zf : Lnk P → Bool)

/-- The basis of a site of `FT(C)`: that of its AGP location. -/
def sBasis (s : Site P) : Bool :=
  (siteOp P β zf s).basis

/-- **The locations of the attempts at the ancillas of a gadget**: the local locations `0–99` of
the EC gadget, `0–49` of the preparation gadget. -/
def segOf : AInst P → List (Site P × CSSTower.Op (FQ P))
  | Sum.inl (k, _) => (ecProg P β zf k).take 100
  | Sum.inr ⟨j, _⟩ => (gadProg P β zf j).take 50

/-- **The attempt of the instance `x`**: its locations, in order. -/
def attProg (x : AInst P) : List (Site P × CSSTower.Op (FQ P)) :=
  (segOf P β zf x).filter fun y => instOf P y.1 == some x

/-- **The attempt of `x` run alone**, in both pictures, from the zero states, with the faults `ψ`
and the tape `ω`. -/
def runAtt (x : AInst P) (ψ : Site P → CSSTower.Fault) (ω : Site P → Bool) :
    PSt (FQ P) (Site P) × PSt (FQ P) (Site P) :=
  (CSSTower.run (sBasis P β zf) (attProg P β zf x) (fun s => (ψ s).1) ω 0,
    CSSTower.run (fun s => !sBasis P β zf s) (attProg P β zf x) (fun s => (ψ s).2) ω 0)

/-- **The word recorded by the verifier of `x`**, its attempt run alone: each measurement read in
the picture of its basis. -/
def verWord (x : AInst P) (ψ : Site P → CSSTower.Fault) (ω : Site P → Bool) : CSSTower.W7 :=
  fun i => if sBasis P β zf (verSite x i) then (runAtt P β zf x ψ ω).2.r (verSite x i)
    else (runAtt P β zf x ψ ω).1.r (verSite x i)

theorem instOf_of_mem_attProg {x : AInst P} {y : Site P × CSSTower.Op (FQ P)}
    (hy : y ∈ attProg P β zf x) : instOf P y.1 = some x := by
  simpa [attProg] using (List.mem_filter.mp hy).2

/-- **Acceptance of the ancillas of `FT(C)`** (AGP §8.3): the attempt of an instance, run alone
with its faults and without tape, is accepted when its verifier word lies in the simplex code. -/
def accS : PSWiring.Acc (Lk := Lnk P) ecAnc (gadAnc P) CSSTower.Fault where
  acc x ψ := accW (verWord P β zf x ψ 0) = true
  acc_congr x ψ ψ' h := by
    have hm : ∀ y ∈ attProg P β zf x, ψ y.1 = ψ' y.1 := fun y hy =>
      h y.1 (instOf_of_mem_attProg P β zf hy)
    have e : runAtt P β zf x ψ 0 = runAtt P β zf x ψ' 0 := by
      unfold runAtt
      congr 1
      · exact CSSTower.run_congr (P := attProg P β zf x)
          (fun y hy => ⟨rfl, congrArg Prod.fst (hm y hy), rfl⟩) 0
      · exact CSSTower.run_congr (P := attProg P β zf x)
          (fun y hy => ⟨rfl, congrArg Prod.snd (hm y hy), rfl⟩) 0
    have hw : verWord P β zf x ψ 0 = verWord P β zf x ψ' 0 := by
      unfold verWord
      rw [e]
    exact Iff.of_eq (congrArg (fun w => accW w = true) hw)
  acc_zero x := by
    have e1 : (fun s => ((0 : Site P → CSSTower.Fault) s).1) = 0 := rfl
    have e2 : (fun s => ((0 : Site P → CSSTower.Fault) s).2) = 0 := rfl
    have e : runAtt P β zf x 0 0 = (0, 0) := by
      simp only [runAtt, e1, e2, CSSTower.run_zero]
    have hw : verWord P β zf x 0 0 = 0 := by
      funext i
      simp only [verWord, e]
      split <;> rfl
    rw [hw]
    simp only [accW, CSSTower.syn_zero, decide_true, Bool.true_and, CSSTower.par_zero]
    rfl

/-! ### The tape does not change acceptance -/

/-- **The verifier word is additive in the tape.** -/
theorem verWord_add_tape (x : AInst P) (ψ : Site P → CSSTower.Fault) (ω : Site P → Bool) :
    verWord P β zf x ψ ω = verWord P β zf x ψ 0 + verWord P β zf x 0 ω := by
  have hz : (0 : PSt (FQ P) (Site P)) + 0 = 0 := by
    ext <;> simp [CSSTower.PSt.add_v, CSSTower.PSt.add_r]
  have h1 := CSSTower.run_add (sBasis P β zf) (attProg P β zf x) (fun s => (ψ s).1) 0 0 ω 0 0
  have h2 := CSSTower.run_add (fun s => !sBasis P β zf s) (attProg P β zf x) (fun s => (ψ s).2)
    0 0 ω 0 0
  rw [hz, add_zero, zero_add] at h1 h2
  funext i
  simp only [verWord, runAtt, Pi.add_apply]
  have e1 : (fun s => ((0 : Site P → CSSTower.Fault) s).1) = 0 := rfl
  have e2 : (fun s => ((0 : Site P → CSSTower.Fault) s).2) = 0 := rfl
  rw [e1, e2, h1, h2]
  split <;> rfl

/-- **Acceptance of a word does not change by a word of even parity of the simplex code.** -/
theorem accW_add_of_codeword (w t : CSSTower.W7) (hs : CSSTower.syn t = 0)
    (hp : CSSTower.par t = false) : accW (w + t) = accW w := by
  simp only [accW, CSSTower.syn_add, CSSTower.par_add, hs, hp, add_zero]
  cases CSSTower.par w <;> rfl

/-! ### The tape alone gives a code word -/

/-- The qubits of a placed location are the placed qubits of the location. -/
theorem mem_supp_place {X : Type} [DecidableEq X] (ι : ℕ → X) (o : Op) {q : X} :
    q ∈ (o.place ι).supp ↔ ∃ n ∈ o.qubits, ι n = q := by
  cases o with
  | cnot c t =>
    by_cases hct : ι c = ι t
    · constructor
      · intro hq
        simp only [Op.place, hct, dite_true, CSSTower.Op.supp, List.mem_singleton] at hq
        exact ⟨t, by simp [Op.qubits], hq.symm⟩
      · rintro ⟨n, hn, rfl⟩
        simp only [Op.qubits, List.mem_cons, List.not_mem_nil, or_false] at hn
        simp only [Op.place, hct, dite_true, CSSTower.Op.supp, List.mem_singleton]
        rcases hn with h | h <;> subst h
        · exact hct
        · rfl
    · simp [Op.place, hct, CSSTower.Op.supp, Op.qubits, eq_comm]
  | _ => simp [Op.place, CSSTower.Op.supp, Op.qubits, eq_comm]

/-- A placed location acts inside a set of qubits when its qubits are placed inside it. -/
theorem inside_place {X : Type} [DecidableEq X] (ι : ℕ → X) (o : Op) (S : X → Bool) :
    (o.place ι).inside S = o.qubits.all fun n => S (ι n) := by
  rw [Bool.eq_iff_iff, CSSTower.Op.inside, List.all_eq_true, List.all_eq_true]
  constructor
  · exact fun h n hn => h _ ((mem_supp_place ι o).mpr ⟨n, hn, rfl⟩)
  · intro h q hq
    obtain ⟨n, hn, rfl⟩ := (mem_supp_place ι o).mp hq
    exact h n hn

/-- The number with no bits set is `0`. -/
theorem ofBits_eq_zero {f : ℕ → Bool} (h : ∀ q, f q = false) (N : ℕ) : ofBits f N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [ofBits, ih, h]

/-- The site of the local number `a` of the EC gadget of `k`. -/
def ecSiteN (k : Lnk P) (a : ℕ) : Site P :=
  DagExRec.Site.ec k (Fin.ofNat 142 a)

/-- **The attempts of the EC gadget of `k` as a placed list of locations.** -/
theorem ecProg_take (k : Lnk P) : (ecProg P β zf k).take 100 =
    (List.range 100).map fun a => (ecSiteN P k a,
      ((ecSegA (zf k)).getD a (.restG 0)).place (at7 (ecBlk k.val.2 k))) := by
  refine List.ext_getElem (by simp [ecProg]) fun i h1 h2 => ?_
  have hi : i < 100 := by simpa using h2
  simp only [List.getElem_take, ecProg, List.getElem_map, List.getElem_finRange,
    List.getElem_range, siteLoc, siteOp, siteBlk, ecOpAt, DagExRec.Site.ec, ecSiteN, ecSegA]
  congr 2
  · exact Prod.ext rfl (Fin.ext (by simp [Nat.mod_eq_of_lt (show i < 142 by omega)]))
  · simp [hi]

/-- **The records of a filtered piece**: dropping the locations of a placed list of locations
outside a set of qubits, when every location lies inside it or outside it, does not change the
records of the measurements inside it; read in the picture they are the words of the frame run of
the tape. -/
theorem rec_filter_piece {X L' : Type} [DecidableEq X] [DecidableEq L'] (m : ℕ) [NeZero m]
    (os : List Op) (hok : ∀ o ∈ os, o.IsCSSOn m) (u : ℕ → Bool)
    (hum : ∀ q, u q = true → q < m) (hU : ∀ o ∈ os, ∀ q ∈ o.qubits, u q = true) {ι : ℕ → X}
    (hι : Set.InjOn ι {q | u q = true}) {lab : ℕ → L'} (hlab : Set.InjOn lab {a | a < os.length})
    (p : Pic) {β : L' → Bool}
    (hβ : ∀ a < os.length, β (lab a) = p.basis (os.getD a (.restG 0)).basis)
    (ω : L' → Bool) (S : X → Bool)
    (hS : ∀ a < os.length, ∀ q ∈ (os.getD a (.restG 0)).qubits,
      ∀ q' ∈ (os.getD a (.restG 0)).qubits, S (ι q) = S (ι q'))
    (hlast : IsMeasuredLast os) {a₀ b : ℕ} (ha : a₀ + 7 ≤ os.length)
    (hm : ∀ i < 7, (os.getD (a₀ + i) (.restG 0)).measuredIn p = some (b + i))
    (hin : ∀ i < 7, S (ι (b + i)) = true) :
    (fun i : Fin 7 => (CSSTower.run β (((List.range os.length).map fun a =>
        (lab a, (os.getD a (.restG 0)).place ι)).filter (·.2.inside S)) 0 ω 0).r
        (lab (a₀ + i))) =
      wd (pieceRun os p (fun a => ω (lab a)) 0) b := by
  have h := run_piece_rec m os hok u hum hU hι hlab p hβ ω 0 hlast ha hm
  rw [ofBits_eq_zero (f := fun q => u q && (0 : PSt X L').v (ι q))
    (fun q => by cases u q <;> rfl) m] at h
  rw [← h]
  funext i
  have hnd : (((List.range os.length).map fun a =>
      (lab a, (os.getD a (.restG 0)).place ι)).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact List.Nodup.map_on (fun a ha a' ha' e => hlab (List.mem_range.mp ha)
      (List.mem_range.mp ha') e) List.nodup_range
  have hsep : ∀ y ∈ (List.range os.length).map (fun a =>
      (lab a, (os.getD a (.restG 0)).place ι)),
      y.2.inside S = false → ∀ q ∈ y.2.supp, S q = false := by
    intro y hy hyS q hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    rw [List.mem_range] at ha
    obtain ⟨n, hn, rfl⟩ := (mem_supp_place ι _).mp hq
    rw [inside_place] at hyS
    obtain ⟨n', hn', h'⟩ := List.all_eq_false.mp hyS
    rw [hS a ha n hn n' hn']
    simpa using h'
  have hmem : (lab (a₀ + i), (os.getD (a₀ + i) (.restG 0)).place ι) ∈
      (List.range os.length).map (fun a => (lab a, (os.getD a (.restG 0)).place ι)) :=
    List.mem_map.mpr ⟨a₀ + i, List.mem_range.mpr (by omega), rfl⟩
  have hins : ((os.getD (a₀ + i) (.restG 0)).place ι).inside S = true := by
    rw [inside_place, List.all_eq_true]
    intro n hn
    rw [hS _ (by omega) n hn _ (Op.mem_qubits_of_measuredIn (hm i i.isLt))]
    exact hin i i.isLt
  exact ((CSSTower.run_filter_inside S β 0 ω _ hnd hsep (fun _ _ => rfl)
    (fun _ _ _ => rfl)).2 _ hmem hins).symm

/-- A test with the same value `c` at all members of a nonempty list holds of all of them when
`c` does. -/
theorem all_eq_const {l : List ℕ} (hl : l ≠ []) {f : ℕ → Bool} {c : Bool}
    (h : ∀ n ∈ l, f n = c) : l.all f = c := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
  cases c
  · exact List.all_eq_false.mpr ⟨x, hx, by simp [h x hx]⟩
  · exact List.all_eq_true.mpr h

/-- Every location acts on a qubit. -/
theorem Op.qubits_ne_nil (o : Op) : o.qubits ≠ [] := by
  cases o <;> simp [Op.qubits]

/-! #### The attempts of the EC gadget -/

/-- **The ancilla blocks of the instance `h` of the EC gadget of `k`**: the ancilla and its
verifier. -/
def ecAncBlk (k : Lnk P) (h : Bool) (q : FQ P) : Bool :=
  decide (q.1 = CSSTower.eb k h 0 ∨ q.1 = CSSTower.eb k h 1)

/-- The instance of a local qubit of the EC gadget, by its block. -/
theorem ecQAnc_eq (n : ℕ) : ecQAnc n =
    if n / 7 = 2 ∨ n / 7 = 3 then some false else if n / 7 = 4 ∨ n / 7 = 5 then some true
    else none := by
  unfold ecQAnc
  split_ifs <;> first | rfl | omega

/-- The local qubits of the EC gadget in the ancilla blocks of the instance `h`. -/
theorem ecAncBlk_at7 (k : Lnk P) (h : Bool) {n : ℕ} (hn : n < 42) :
    ecAncBlk P k h (at7 (ecBlk k.val.2 k) n) = (ecQAnc n == some h) := by
  rw [ecQAnc_eq]
  simp only [ecAncBlk, at7]
  rcases (by omega : n / 7 = 0 ∨ n / 7 = 1 ∨ n / 7 = 2 ∨ n / 7 = 3 ∨ n / 7 = 4 ∨ n / 7 = 5)
    with hc | hc | hc | hc | hc | hc <;>
  · simp only [hc]
    cases h <;> simp [ecBlk, CSSTower.eb]

/-- The attempts of the EC gadget, as locations of the gadget. -/
theorem getD_ecSegA (z : Bool) {a : ℕ} (ha : a < 100) :
    (ecSegA z).getD a (.restG 0) = (ec 0 0 z).getD a (.restG 0) := by
  simp [ecSegA, ha]

/-- **Each attempt of the EC gadget lies inside the blocks of its instance or outside them.** -/
theorem ecAncBlk_op (z : Bool) (k : Lnk P) (h : Bool) {a : ℕ} (ha : a < 100) {n : ℕ}
    (hn : n ∈ ((ecSegA z).getD a (.restG 0)).qubits) :
    ecAncBlk P k h (at7 (ecBlk k.val.2 k) n) = (ecAncN a == some h) := by
  rw [getD_ecSegA z ha] at hn
  have h1 := List.all_eq_true.mp (ecSegA_inst z a ha) n hn
  have h2 : n < 42 := by
    have hmem : (ec 0 0 z).getD a (.restG 0) ∈ ec 0 0 z := by
      rw [List.getD_eq_getElem _ _ (by rw [AGP.length_ec]; omega)]
      exact List.getElem_mem _
    have := qubits_ec z _ hmem n hn
    omega
  rw [ecAncBlk_at7 P k h h2, eq_of_beq h1]

/-- The attempts of the EC gadget are its first `100` locations. -/
theorem length_ecSegA (z : Bool) : (ecSegA z).length = 100 := by
  simp [ecSegA, AGP.length_ec]

/-- The instance of a site of the EC gadget. -/
theorem instOf_ecSiteN (k : Lnk P) {a : ℕ} (ha : a < 142) :
    instOf P (ecSiteN P k a) = (ecAncN a).map fun h => Sum.inl (k, h) := by
  simp [instOf, ecSiteN, DagExRec.Site.ec, PSWiring.inst1, ecAnc, Nat.mod_eq_of_lt ha]

/-- **The attempt of the instance `h` of the EC gadget of `k`**: the attempts of the gadget inside
the blocks of the instance. -/
theorem attProg_ec (k : Lnk P) (h : Bool) : attProg P β zf (Sum.inl (k, h)) =
    ((List.range (ecSegA (zf k)).length).map fun a => (ecSiteN P k a,
      ((ecSegA (zf k)).getD a (.restG 0)).place (at7 (ecBlk k.val.2 k)))).filter
      (·.2.inside (ecAncBlk P k h)) := by
  rw [attProg, segOf, ecProg_take, length_ecSegA]
  refine List.filter_congr fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  rw [List.mem_range] at ha
  rw [inside_place, all_eq_const (Op.qubits_ne_nil _) fun n hn => ecAncBlk_op P (zf k) k h ha hn,
    instOf_ecSiteN P k (by omega)]
  cases ecAncN a <;> simp

/-- The verifiers of the EC gadget are measured in the basis of their instance. -/
theorem basis_ecVer (z h : Bool) :
    ∀ i < 7, ((ec 0 0 z).getD (verLoc h + i) (.restG 0)).basis = h := by
  cases z <;> cases h <;> decide +kernel

/-- The basis of the sites of the EC gadget. -/
theorem sBasis_ecSiteN (k : Lnk P) {a : ℕ} (ha : a < 142) :
    sBasis P β zf (ecSiteN P k a) = ((ec 0 0 (zf k)).getD a (.restG 0)).basis := by
  simp [sBasis, ecSiteN, siteOp, ecOpAt, DagExRec.Site.ec, Nat.mod_eq_of_lt ha]

/-- The verifier of an instance of the EC gadget, by the local numbers. -/
theorem verSite_ec (k : Lnk P) (h : Bool) (i : Fin 7) :
    verSite (Sum.inl (k, h)) i = ecSiteN P k (verLoc h + i) := by
  have hi : verLoc h + i < 142 := by cases h <;> simp [verLoc] <;> omega
  simp only [verSite, ecSiteN, DagExRec.Site.ec, Sum.inl.injEq, Prod.mk.injEq, true_and]
  exact Fin.ext (by simp only [Fin.val_ofNat]; exact (Nat.mod_eq_of_lt hi).symm)

/-- **The verifier word as a record of one picture**: that of the basis `h` of the verifier. -/
theorem verWord_eq_run (x : AInst P) (h : Bool) (hb : ∀ i, sBasis P β zf (verSite x i) = h)
    (ψ : Site P → CSSTower.Fault) (ω : Site P → Bool) :
    verWord P β zf x ψ ω = fun i => (CSSTower.run (fun s => (readPic h).basis (sBasis P β zf s))
      (attProg P β zf x) (fun s => if h then (ψ s).2 else (ψ s).1) ω 0).r (verSite x i) := by
  funext i
  simp only [verWord, hb i, runAtt]
  cases h <;> rfl

/-- **The tape alone on the verifier of an ancilla of the EC gadget**: the word of the frame run of
the attempts. -/
theorem verWord_zero_ec (k : Lnk P) (h : Bool) (ω : Site P → Bool) :
    verWord P β zf (Sum.inl (k, h)) 0 ω =
      wd (pieceRun (ecSegA (zf k)) (readPic h) (fun a => ω (ecSiteN P k a)) 0) (verBase h) := by
  have hb : ∀ i, sBasis P β zf (verSite (Sum.inl (k, h)) i) = h := fun i => by
    have hi : verLoc h + i < 142 := by cases h <;> simp [verLoc] <;> omega
    rw [verSite_ec, sBasis_ecSiteN P β zf k hi, basis_ecVer (zf k) h i i.isLt]
  rw [verWord_eq_run P β zf _ h hb]
  have hF : (fun s => if h then ((0 : Site P → CSSTower.Fault) s).2
      else ((0 : Site P → CSSTower.Fault) s).1) = 0 := by
    cases h <;> rfl
  have hum : ∀ q, ecU q = true → q < 42 := fun q hq => by
    simp only [ecU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
    omega
  have hU : ∀ o ∈ ecSegA (zf k), ∀ q ∈ o.qubits, ecU q = true := fun o ho q hq => by
    have := qubits_ec (zf k) o (List.mem_of_mem_take ho) q hq
    simp only [ecU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hι : Set.InjOn (at7 (ecBlk (L := L) k.val.2 k)) {q | ecU q = true} :=
    (injOn_at7 (injOn_ecBlk k.val.2 k)).mono fun q hq => by
      simp only [Set.mem_ofPred_eq, ecU, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hq ⊢
      omega
  have hlab : Set.InjOn (ecSiteN P k) {a | a < (ecSegA (zf k)).length} := fun a ha a' ha' e => by
    simp only [Set.mem_ofPred_eq, length_ecSegA] at ha ha'
    simp only [ecSiteN, DagExRec.Site.ec, Sum.inl.injEq, Prod.mk.injEq, true_and] at e
    have := congrArg Fin.val e
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (show a < 142 by omega),
      Nat.mod_eq_of_lt (show a' < 142 by omega)] using this
  have hβ : ∀ a < (ecSegA (zf k)).length, (readPic h).basis (sBasis P β zf (ecSiteN P k a)) =
      (readPic h).basis ((ecSegA (zf k)).getD a (.restG 0)).basis := fun a ha => by
    rw [length_ecSegA] at ha
    rw [sBasis_ecSiteN P β zf k (by omega), getD_ecSegA (zf k) ha]
  have hS : ∀ a < (ecSegA (zf k)).length, ∀ q ∈ ((ecSegA (zf k)).getD a (.restG 0)).qubits,
      ∀ q' ∈ ((ecSegA (zf k)).getD a (.restG 0)).qubits,
      ecAncBlk P k h (at7 (ecBlk k.val.2 k) q) = ecAncBlk P k h (at7 (ecBlk k.val.2 k) q') :=
    fun a ha q hq q' hq' => by
      rw [length_ecSegA] at ha
      rw [ecAncBlk_op P (zf k) k h ha hq, ecAncBlk_op P (zf k) k h ha hq']
  have hin : ∀ i < 7, ecAncBlk P k h (at7 (ecBlk k.val.2 k) (verBase h + i)) = true :=
    fun i hi => by
      rw [ecAncBlk_at7 P k h (by cases h <;> simp [verBase] <;> omega)]
      cases h
      · have h1 : 14 ≤ 21 + i ∧ 21 + i < 28 := by omega
        simp [verBase, ecQAnc, h1]
      · have h1 : ¬ (14 ≤ 35 + i ∧ 35 + i < 28) := by omega
        have h2 : 28 ≤ 35 + i ∧ 35 + i < 42 := by omega
        simp [verBase, ecQAnc, h1, h2]
  rw [hF, attProg_ec]
  simp only [verSite_ec]
  exact rec_filter_piece 42 (ecSegA (zf k)) (isCSSOn_ecSegA _) ecU hum hU hι hlab (readPic h) hβ ω
    (ecAncBlk P k h) hS (isMeasuredLast_ecSegA _)
    (by rw [length_ecSegA]; cases h <;> simp [verLoc]) (measuredIn_ecSegA _ h) hin

/-! #### The attempt of the preparation gadget -/

omit [DecidableEq Q] in
/-- A preparation of `C` at `j`. -/
theorem exists_prep {j : L} (u : PrepAt P j) : ∃ q, P.lookup j = some (.prep q) := by
  have h := u.property
  unfold isPrepAt at h
  rcases hl : P.lookup j with _ | (q | _ | _ | _) <;> simp_all

/-- The site of the local location `a` of the gadget of the preparation `j` (taken modulo `57`). -/
def prepSiteN {j : L} (u : PrepAt P j) (a : ℕ) : Site P :=
  DagExRec.Site.gad j (prepLoc u (a % 57) (Nat.mod_lt _ (by norm_num)))

/-- The attempt of the preparation gadget is its first `50` locations. -/
theorem length_prepSegA (b : Bool) : (prepSegA b).length = 50 := by
  cases b <;> decide +kernel

/-- The attempt of the preparation gadget, as locations of the gadget. -/
theorem getD_prepSegA (b : Bool) {a : ℕ} (ha : a < 50) :
    (prepSegA b).getD a (.restG 0) = (prepOps b).getD a (.restG 0) := by
  simp [prepSegA, ha]

/-- **The attempt of the gadget of the preparation `j` as a placed list of locations.** -/
theorem gadProg_take {j : L} (u : PrepAt P j) {q : Q} (hq : P.lookup j = some (.prep q)) :
    (gadProg P β zf j).take 50 = (List.range (prepSegA (β j)).length).map fun a =>
      (prepSiteN P u a,
        ((prepSegA (β j)).getD a (.restG 0)).place (at7 (gadBlk j (β j) (.prep q)))) := by
  have hlen : (gadProg P β zf j).length = 57 := by
    simp [gadProg, gadLen_of_isPrepAt P u.property]
  rw [length_prepSegA]
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have hi : i < 50 := by simpa using h2
  simp only [List.getElem_take, gadProg, List.getElem_map, List.getElem_finRange,
    List.getElem_range, siteLoc, siteOp, siteBlk, gadOpAt, gadBlkAt, prepSiteN, DagExRec.Site.gad,
    Fin.cast_mk, hq]
  refine Prod.ext ?_ ?_
  · simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Fin.ext (by simp [prepLoc, Nat.mod_eq_of_lt (show i < 57 by omega)])
  · rw [getD_prepSegA _ hi]
    rfl

/-- The instance of a site of the attempt of the preparation gadget. -/
theorem instOf_prepSiteN {j : L} (u : PrepAt P j) {a : ℕ} (ha : a < 50) :
    instOf P (prepSiteN P u a) = some (Sum.inr ⟨j, u⟩) := by
  have hg : gadAnc P j (prepLoc u (a % 57) (Nat.mod_lt _ (by norm_num))) = some u := by
    have h : isPrepAt P j = true ∧ (prepLoc u (a % 57) (Nat.mod_lt _ (by norm_num))).val < 50 :=
      ⟨u.property, by simp [prepLoc]; omega⟩
    simp only [gadAnc, h, and_self, dite_true]
  simp only [instOf, prepSiteN, DagExRec.Site.gad, PSWiring.inst1, hg, Option.map_some]

/-- **The attempt of the preparation `j`**: the attempt of its gadget, all of it. -/
theorem attProg_prep {j : L} (u : PrepAt P j) {q : Q} (hq : P.lookup j = some (.prep q)) :
    attProg P β zf (Sum.inr ⟨j, u⟩) =
      ((List.range (prepSegA (β j)).length).map fun a => (prepSiteN P u a,
        ((prepSegA (β j)).getD a (.restG 0)).place (at7 (gadBlk j (β j) (.prep q))))).filter
        (·.2.inside fun _ => true) := by
  rw [attProg, segOf, gadProg_take P β zf u hq]
  refine List.filter_congr fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  rw [List.mem_range, length_prepSegA] at ha
  rw [inside_place, instOf_prepSiteN P u ha]
  simp

/-- The verifier of the preparation gadget is measured in the basis of the preparation. -/
theorem basis_prepVer (b : Bool) : ∀ i < 7, ((prepOps b).getD (43 + i) (.restG 0)).basis = b := by
  cases b <;> decide +kernel

/-- The basis of the sites of the gadget of a preparation. -/
theorem sBasis_prepSiteN {j : L} (u : PrepAt P j) {q : Q} (hq : P.lookup j = some (.prep q))
    {a : ℕ} (ha : a < 57) :
    sBasis P β zf (prepSiteN P u a) = ((prepOps (β j)).getD a (.restG 0)).basis := by
  simp only [sBasis, prepSiteN, siteOp, DagExRec.Site.gad, gadOpAt, prepLoc, hq,
    Nat.mod_eq_of_lt ha]
  rfl

/-- The verifier of the preparation, by the local numbers. -/
theorem verSite_prep {j : L} (u : PrepAt P j) (i : Fin 7) :
    verSite (Sum.inr ⟨j, u⟩) i = prepSiteN P u (43 + i) := by
  simp only [verSite, prepSiteN, DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
    true_and]
  exact Fin.ext (by simp [prepLoc, Nat.mod_eq_of_lt (show 43 + (i : ℕ) < 57 by omega)])

/-- **The tape alone on the verifier of the preparation `j`**: the word of the frame run of the
attempt. -/
theorem verWord_zero_prep {j : L} (u : PrepAt P j) (ω : Site P → Bool) :
    verWord P β zf (Sum.inr ⟨j, u⟩) 0 ω =
      wd (pieceRun (prepSegA (β j)) (readPic (β j)) (fun a => ω (prepSiteN P u a)) 0) 7 := by
  obtain ⟨q, hq⟩ := exists_prep P u
  have hb : ∀ i, sBasis P β zf (verSite (Sum.inr ⟨j, u⟩) i) = β j := fun i => by
    rw [verSite_prep, sBasis_prepSiteN P β zf u hq (by omega), basis_prepVer _ i i.isLt]
  rw [verWord_eq_run P β zf _ (β j) hb]
  have hF : (fun s => if β j then ((0 : Site P → CSSTower.Fault) s).2
      else ((0 : Site P → CSSTower.Fault) s).1) = 0 := by
    cases β j <;> rfl
  have hι : Set.InjOn (at7 (gadBlk (Lk := Lnk P) j (β j) (CSSTower.Op.prep q)))
      {n | decide (n < 14) = true} :=
    (injOn_at7 (A := {0, 1}) fun c hc c' hc' h => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hc'
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
        simp_all [gadBlk, CSSTower.gb]).mono
      fun n hn => by
        simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hn
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
  have hlab : Set.InjOn (prepSiteN P u) {a | a < (prepSegA (β j)).length} := fun a ha a' ha' e => by
    simp only [Set.mem_ofPred_eq, length_prepSegA] at ha ha'
    simp only [prepSiteN, DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
      true_and] at e
    have := congrArg Fin.val e
    simpa [prepLoc, Nat.mod_eq_of_lt (show a < 57 by omega),
      Nat.mod_eq_of_lt (show a' < 57 by omega)] using this
  have hβ : ∀ a < (prepSegA (β j)).length,
      (readPic (β j)).basis (sBasis P β zf (prepSiteN P u a)) =
      (readPic (β j)).basis ((prepSegA (β j)).getD a (.restG 0)).basis := fun a ha => by
    rw [length_prepSegA] at ha
    rw [sBasis_prepSiteN P β zf u hq (by omega), getD_prepSegA _ ha]
  rw [hF, attProg_prep P β zf u hq]
  simp only [verSite_prep]
  exact rec_filter_piece 14 (prepSegA (β j)) (isCSSOn_prepSegA _) (fun n => decide (n < 14))
    (fun n hn => by simpa using hn)
    (fun o ho n hn => by simpa using (isCSSOn_prepSegA _ o ho).1 n hn) hι hlab (readPic (β j)) hβ
    ω (fun _ => true) (fun _ _ _ _ _ _ => rfl) (isMeasuredLast_prepSegA _)
    (by rw [length_prepSegA]) (measuredIn_prepSegA _) fun _ _ => rfl

/-! #### The tape does not change acceptance -/

/-- **The tape alone puts on each verifier a word of even parity of the simplex code.** -/
theorem verWord_zero_codeword (x : AInst P) (ω : Site P → Bool) :
    CSSTower.syn (verWord P β zf x 0 ω) = 0 ∧ CSSTower.par (verWord P β zf x 0 ω) = false := by
  rcases x with ⟨k, h⟩ | ⟨j, u⟩
  · rw [verWord_zero_ec]
    exact verTape_codeword (ecSegA_ver (zf k) h) _
  · rw [verWord_zero_prep]
    exact verTape_codeword (prepSegA_ver (β j)) _

/-- **The tape does not change acceptance** (AGP §8.3): an attempt is accepted with a tape when it
is accepted without it. -/
theorem accW_verWord_tape (x : AInst P) (ψ : Site P → CSSTower.Fault) (ω : Site P → Bool) :
    accW (verWord P β zf x ψ ω) = accW (verWord P β zf x ψ 0) := by
  rw [verWord_add_tape]
  exact accW_add_of_codeword _ _ (verWord_zero_codeword P β zf x ω).1
    (verWord_zero_codeword P β zf x ω).2

end Acc

end Compile

end AGP
