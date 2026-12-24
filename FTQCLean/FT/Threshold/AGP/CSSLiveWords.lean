/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSPieceWords

/-!
# The live blocks of `FT(C)` hold codewords of the decoded tape

Run `FT(C)` (`AGP.Compile.ft`, every EC gadget coupling its `|0̄⟩` ancilla first) in one picture
with no faults and a tape `ω`, and run `C` in the same picture with no faults and the tape
`AGP.Compile.tapeC C ω` decoded from it: at a preparation, the parity of the word that its gadget
puts on its block in the picture that does not see its basis. Then, location by location, the
data block of every live qubit of `C` (one whose last location so far is not a measurement,
`AGP.Compile.deadStep`) holds a word of zero syndrome whose parity is the bit of that qubit in
the run of `C` (`AGP.Compile.LiveWords`). The syndrome measurement of the EC gadget of every link
out of a location other than a measurement records a word of zero syndrome, and the measurement
gadget records, in the picture that sees its basis, a word of zero syndrome whose parity is the
record of the measurement in the run of `C` (`AGP.Compile.liveWords_foldl`).

The step through one location (`AGP.Compile.liveWords_blockProg`) reads each gadget on words
(`FTQCLean.FT.Threshold.AGP.CSSPieceWords`); a qubit read by a location other than a preparation
is live when measurements are destructive (P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §2), as in `AGP.Compile.liveRel_foldl_trStep`.

## Main definitions

* `AGP.Compile.randPic`: the picture that does not see a basis.
* `AGP.Compile.tapeC`: the tape of `C` decoded from the tape of `FT(C)`.
* `AGP.Compile.LiveWords`: the live blocks hold codewords of the bits of the run of `C`.

## Main statements

* `AGP.Compile.trailing_words`: the trailing EC gadgets of a location on words.
* `AGP.Compile.liveWords_blockProg`: the part of `FT(C)` replacing one location.
* `AGP.Compile.liveWords_foldl`: the parts replacing a list of locations.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§2, 5, 6.2, 8.1;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1, Definition 10.6.
-/

namespace AGP

namespace Compile

open CSSTower (PSt)

/-- **The picture that does not see the basis `b`**: the `X` picture for `b`, the `Z` picture
otherwise. -/
def randPic (b : Bool) : Pic :=
  if b then .X else .Z

theorem basis_randPic (b : Bool) : (randPic b).basis b = true := by
  cases b <;> rfl

theorem eq_randPic {p : Pic} {b : Bool} (h : p.basis b = true) : p = randPic b := by
  cases p <;> cases b <;> simp_all [randPic, Pic.basis]

variable {Out : Type} (C : CSSTower.Circuit Out)

/-- **The tape of `C` decoded from the tape `ω` of `FT(C)`**: at a preparation, the parity of the
word its gadget puts on its block in the picture that does not see its basis; elsewhere, the bit
of the first location of its gadget. -/
def tapeC (ω : Site C.prog → Bool) (j : C.L) : Bool :=
  if h : 0 < gadLen (C.prog.lookup j) then
    if (C.prog.lookup j).any CSSTower.Op.isPrep then
      CSSTower.par (wd (gTape (prepOps (C.basis j)) (randPic (C.basis j))
        fun a => ω (gadLab C j h a)) 0)
    else ω (gadLab C j h 0)
  else false

/-- The decoded tape at a preparation. -/
theorem tapeC_prep (ω : Site C.prog → Bool) {j : C.L} {q : C.Q}
    (hl : C.prog.lookup j = some (.prep q)) :
    tapeC C ω j = CSSTower.par (wd (gTape (prepOps (C.basis j)) (randPic (C.basis j))
      fun a => ω (gadLab C j (gadLen_pos C hl) a)) 0) := by
  have hp : (C.prog.lookup j).any CSSTower.Op.isPrep = true := by
    rw [hl]
    rfl
  simp only [tapeC, gadLen_pos C hl, ↓reduceDIte, hp, ↓reduceIte]

/-- **The live blocks hold codewords of the bits of the run of `C`**: in the state `S` of
`FT(C)` every data block not marked dead has a word of zero syndrome whose parity is the bit of
its qubit in the state `c` of `C`. -/
def LiveWords (dead : C.Q → Bool) (S : PSt (CSSTower.FQ C.prog) (Site C.prog))
    (c : PSt C.Q C.L) : Prop :=
  ∀ q, dead q = false → CSSTower.syn (blockWord C.prog S q) = 0 ∧
    CSSTower.par (blockWord C.prog S q) = c.v q

variable {C}

/-- The qubit of a link out of a location is a qubit of that location. -/
theorem mem_supp_of_link {j : C.L} {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)
    (k : CSSTower.Lnk C.prog) (hk : k.val.1 = j) : k.val.2 ∈ op.supp := by
  have h := k.property.1
  rwa [hk, BitTower.outs_eq_of_mem C.nodup_skel (CSSTower.Circuit.mem_skel hj),
    CSSTower.Op.supp_toBit] at h

/-- The syndrome word of the EC gadget of `k` reads only its records. -/
theorem ecWord_congr (p : Pic) {r r' : Site C.prog → Bool} (k : CSSTower.Lnk C.prog)
    (h : ∀ e, r (DagExRec.Site.ec k e) = r' (DagExRec.Site.ec k e)) :
    ecWord p r k = ecWord p r' k := by
  funext i
  simp only [ecWord, ecRec]
  split_ifs
  · exact h _
  · rfl

/-- The word of the measurement gadget of `j` reads only its records. -/
theorem measWord_congr {r r' : Site C.prog → Bool} (j : C.L)
    (h : ∀ g, r (DagExRec.Site.gad j g) = r' (DagExRec.Site.gad j g)) :
    measWord r j = measWord r' j := by
  funext i
  simp only [measWord, gadRec]
  split_ifs
  · exact h _
  · rfl

/-! ### The trailing EC gadgets of a location -/

/-- **The trailing EC gadgets of `j` on the qubits `qs`**: they keep the data blocks of the other
qubits, the syndrome and the parity of the data blocks of `qs`, and the syndrome measurement of
the EC gadget of a link from `j` records a word of the syndrome of its data block. -/
theorem trailing_words (p : Pic) (j : C.L) (ω : Site C.prog → Bool) :
    ∀ (qs : List C.Q), qs.Nodup → ∀ S : PSt (CSSTower.FQ C.prog) (Site C.prog),
    (∀ q, q ∉ qs → blockWord C.prog (CSSTower.run (pBasis C p)
        (DagExRec.trailingECs (ecProg C.prog C.basis (fun _ => true)) j qs) 0 ω S) q =
      blockWord C.prog S q) ∧
    (∀ q ∈ qs, CSSTower.syn (blockWord C.prog (CSSTower.run (pBasis C p)
        (DagExRec.trailingECs (ecProg C.prog C.basis (fun _ => true)) j qs) 0 ω S) q) =
        CSSTower.syn (blockWord C.prog S q) ∧
      CSSTower.par (blockWord C.prog (CSSTower.run (pBasis C p)
        (DagExRec.trailingECs (ecProg C.prog C.basis (fun _ => true)) j qs) 0 ω S) q) =
        CSSTower.par (blockWord C.prog S q)) ∧
    (∀ k : CSSTower.Lnk C.prog, k.val.1 = j → k.val.2 ∈ qs →
      CSSTower.syn (ecWord p (CSSTower.run (pBasis C p)
        (DagExRec.trailingECs (ecProg C.prog C.basis (fun _ => true)) j qs) 0 ω S).r k) =
        CSSTower.syn (blockWord C.prog S k.val.2)) := by
  intro qs
  induction qs with
  | nil =>
    intro _ S
    exact ⟨fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil,
      fun _ _ h => absurd h List.not_mem_nil⟩
  | cons q qs ih =>
    intro hqs S
    rw [List.nodup_cons] at hqs
    have hsplit : DagExRec.trailingECs (ecProg C.prog C.basis (fun _ => true)) j (q :: qs) =
        (if h : BitTower.IsLink (CSSTower.skel C.prog) (j, q) then
          ecProg C.prog C.basis (fun _ => true) ⟨(j, q), h⟩ else []) ++
        DagExRec.trailingECs (ecProg C.prog C.basis (fun _ => true)) j qs := by
      simp only [DagExRec.trailingECs, List.flatMap_cons]
    rw [hsplit, CSSTower.run_append]
    set S₁ := CSSTower.run (pBasis C p) (if h : BitTower.IsLink (CSSTower.skel C.prog) (j, q) then
      ecProg C.prog C.basis (fun _ => true) ⟨(j, q), h⟩ else []) 0 ω S with hS₁
    have h1 : ∀ q', q' ≠ q → blockWord C.prog S₁ q' = blockWord C.prog S q' := fun q' hq' => by
      rw [hS₁]
      split_ifs with h
      · exact ecProg_blockWord C p ⟨(j, q), h⟩ ω S hq'
      · rfl
    have h2 : CSSTower.syn (blockWord C.prog S₁ q) = CSSTower.syn (blockWord C.prog S q) ∧
        CSSTower.par (blockWord C.prog S₁ q) = CSSTower.par (blockWord C.prog S q) := by
      rw [hS₁]
      split_ifs with h
      · have := (ec_words C p ⟨(j, q), h⟩ ω S).1
        have hc := ecTape_codeword p fun a => ω (ecLab C ⟨(j, q), h⟩ a)
        simp only at this
        rw [this, CSSTower.syn_add, CSSTower.par_add, hc.1, hc.2.1]
        exact ⟨add_zero _, by cases CSSTower.par (blockWord C.prog S q) <;> rfl⟩
      · exact ⟨rfl, rfl⟩
    obtain ⟨ih1, ih2, ih3⟩ := ih hqs.2 S₁
    refine ⟨fun q' hq' => ?_, fun q' hq' => ?_, fun k hk hkq => ?_⟩
    · rw [List.mem_cons, not_or] at hq'
      rw [ih1 q' hq'.2, h1 q' hq'.1]
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · rw [ih1 _ hqs.1]
        exact h2
      · have hne : q' ≠ q := fun e => hqs.1 (e ▸ hq')
        rw [(ih2 q' hq').1, (ih2 q' hq').2, h1 q' hne]
        exact ⟨rfl, rfl⟩
    · rcases List.mem_cons.mp hkq with hkq | hkq
      · have hkeq : k = ⟨(j, q), hk ▸ hkq ▸ k.property⟩ := Subtype.ext (Prod.ext hk hkq)
        have hrec : ecWord p (CSSTower.run (pBasis C p)
            (DagExRec.trailingECs (ecProg C.prog C.basis (fun _ => true)) j qs) 0 ω S₁).r k =
            ecWord p S₁.r k := by
          refine ecWord_congr p k fun e => CSSTower.run_r_of_notMem (fun hm => ?_) S₁
          obtain ⟨k', e', -, -, hk', he⟩ :=
            (DagExRec.mem_trailingECs (ecProg_fst C.basis (fun _ => true))).mp hm
          obtain ⟨rfl, -⟩ := DagExRec.Site.ec_injective2 he
          exact hqs.1 (hkq ▸ hk')
        rw [hrec, hkeq, hS₁]
        have hl : BitTower.IsLink (CSSTower.skel C.prog) (j, q) := hk ▸ hkq ▸ k.property
        simp only [hl, ↓reduceDIte]
        rw [(ec_words C p ⟨(j, q), hl⟩ ω S).2, CSSTower.syn_add,
          (ecTape_codeword p fun a => ω (ecLab C ⟨(j, q), hl⟩ a)).2.2, add_zero]
      · have hne : k.val.2 ≠ q := fun e => hqs.1 (e ▸ hkq)
        rw [ih3 k hk hkq, h1 _ hne]

/-! ### One location -/

section Step

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (b : Bool) (l : L) (w : Bool)
  (s : PSt Q L)

/-- A preparation without fault puts the tape bit on its qubit in the picture that does not see
its basis. -/
theorem step_prep_v (q : Q) :
    (CSSTower.step b l (.prep q) 0 w s).v q = if b then w else 0 := by
  cases b <;> simp [CSSTower.step]

/-- A `CNOT` without fault adds the bit of one qubit to the other. -/
theorem step_cnot_v {a c : Q} (h : a ≠ c) :
    (CSSTower.step b l (.cnot a c h) 0 w s).v a = s.v a + (if b then s.v c else 0) ∧
      (CSSTower.step b l (.cnot a c h) 0 w s).v c = s.v c + (if b then 0 else s.v a) := by
  cases b <;> simp [CSSTower.step, h]

/-- A measurement without fault, read in the picture, records the bit of its qubit. -/
theorem step_meas_r (q : Q) : (CSSTower.step false l (.meas q) 0 w s).r l = s.v q := by
  simp [CSSTower.step]

/-- A wait without fault keeps its qubit. -/
theorem step_wait_v (q : Q) : (CSSTower.step b l (.wait q) 0 w s).v q = s.v q := by
  simp [CSSTower.step]

end Step

/-- **The part of `FT(C)` replacing one location keeps the live blocks codewords of the run of
`C`**, with the dead blocks updated (`AGP.Compile.deadStep`), when the blocks it reads are live;
the syndrome measurements of the EC gadgets of the links out of a location other than a
measurement record words of zero syndrome, and the measurement gadget records, in the picture
that sees its basis, a word of zero syndrome whose parity is the record of the measurement. -/
theorem liveWords_blockProg (p : Pic) (ω : Site C.prog → Bool) {x : C.L × CSSTower.Op C.Q}
    (hx : x ∈ C.prog) (dead : C.Q → Bool)
    (hlive : x.2.isPrep = false → ∀ q ∈ x.2.supp, dead q = false)
    {S : PSt (CSSTower.FQ C.prog) (Site C.prog)} {c : PSt C.Q C.L} (h : LiveWords C dead S c) :
    LiveWords C (deadStep dead x)
        (CSSTower.run (pBasis C p) (blockProg C.prog C.basis (fun _ => true) x) 0 ω S)
        (CSSTower.step (p.basis (C.basis x.1)) x.1 x.2 0 (tapeC C ω x.1) c) ∧
    (x.2.isMeas = false → ∀ k : CSSTower.Lnk C.prog, k.val.1 = x.1 →
      CSSTower.syn (ecWord p (CSSTower.run (pBasis C p)
        (blockProg C.prog C.basis (fun _ => true) x) 0 ω S).r k) = 0) ∧
    (x.2.isMeas = true → p.basis (C.basis x.1) = false →
      CSSTower.syn (measWord (CSSTower.run (pBasis C p)
        (blockProg C.prog C.basis (fun _ => true) x) 0 ω S).r x.1) = 0 ∧
      CSSTower.par (measWord (CSSTower.run (pBasis C p)
        (blockProg C.prog C.basis (fun _ => true) x) 0 ω S).r x.1) =
        (CSSTower.step (p.basis (C.basis x.1)) x.1 x.2 0 (tapeC C ω x.1) c).r x.1) := by
  obtain ⟨j, op⟩ := x
  have hl : C.prog.lookup j = some op := lookup_eq_of_mem C.nodup hx
  simp only [blockProg, CSSTower.run_append]
  set S₀ := CSSTower.run (pBasis C p) (gadProg C.prog C.basis (fun _ => true) j) 0 ω S with hS₀
  obtain ⟨t1, t2, t3⟩ := trailing_words p j ω op.supp (CSSTower.Op.supp_nodup op) S₀
  set c' := CSSTower.step (p.basis (C.basis j)) j op 0 (tapeC C ω j) c with hc'
  have hout : ∀ q ∉ op.supp, blockWord C.prog S₀ q = blockWord C.prog S q := fun q hq =>
    gadProg_blockWord p hl ω S hq
  have hin : op.isMeas = false → ∀ q ∈ op.supp, CSSTower.syn (blockWord C.prog S₀ q) = 0 ∧
      CSSTower.par (blockWord C.prog S₀ q) = c'.v q := by
    intro hm q hq
    cases op with
    | prep q₀ =>
      simp only [CSSTower.Op.supp, List.mem_singleton] at hq
      subst hq
      have hw := prep_words p hl ω S
      have hc := prepTape_codeword (C.basis j) p fun a => ω (gadLab C j (gadLen_pos C hl) a)
      rw [hS₀, hw, hc', step_prep_v]
      refine ⟨hc.1, ?_⟩
      cases hb : p.basis (C.basis j)
      · exact hc.2 hb
      · simp only [↓reduceIte]
        rw [tapeC_prep C ω hl, ← eq_randPic hb]
    | cnot a c₀ hac =>
      have ha := h a (hlive rfl a (by simp [CSSTower.Op.supp]))
      have hc := h c₀ (hlive rfl c₀ (by simp [CSSTower.Op.supp]))
      obtain ⟨wa, wc⟩ := cnot_words p hl ω S
      obtain ⟨va, vc⟩ := step_cnot_v (p.basis (C.basis j)) j (tapeC C ω j) c hac
      simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hS₀, hc']
      rcases hq with rfl | rfl
      · rw [wa, va]
        cases p.basis (C.basis j) <;>
          simp [CSSTower.syn_add, CSSTower.par_add, ha.1, ha.2, hc.1, hc.2]
      · rw [wc, vc]
        cases p.basis (C.basis j) <;>
          simp [CSSTower.syn_add, CSSTower.par_add, ha.1, ha.2, hc.1, hc.2]
    | meas q₀ => simp [CSSTower.Op.isMeas] at hm
    | wait q₀ =>
      simp only [CSSTower.Op.supp, List.mem_singleton] at hq
      subst hq
      have hlq : dead q = false := hlive rfl q (by simp [CSSTower.Op.supp])
      rw [hS₀, wait_words p hl ω S, hc', step_wait_v]
      exact h q hlq
  have hrec : ∀ g, (CSSTower.run (pBasis C p)
      (DagExRec.trailingECs (ecProg C.prog C.basis (fun _ => true)) j op.supp) 0 ω S₀).r
        (DagExRec.Site.gad j g) = S₀.r (DagExRec.Site.gad j g) := fun g =>
    CSSTower.run_r_of_notMem (fun hm => by
      obtain ⟨k', e', -, -, -, he⟩ :=
        (DagExRec.mem_trailingECs (ecProg_fst C.basis (fun _ => true))).mp hm
      simp [DagExRec.Site.ec, DagExRec.Site.gad] at he) S₀
  refine ⟨fun q hq => ?_, fun hm k hk => ?_, fun hm hb => ?_⟩
  · by_cases hqs : q ∈ op.supp
    · simp only [deadStep, hqs, ↓reduceIte] at hq
      rw [(t2 q hqs).1, (t2 q hqs).2]
      exact hin hq q hqs
    · simp only [deadStep, hqs, ↓reduceIte] at hq
      rw [t1 q hqs, hout q hqs, hc', CSSTower.step_v_of_notMem hqs]
      exact h q hq
  · have hkq := mem_supp_of_link hx k hk
    rw [t3 k hk hkq]
    exact (hin hm _ hkq).1
  · cases op with
    | meas q =>
      have hlq : dead q = false := hlive rfl q (by simp [CSSTower.Op.supp])
      rw [measWord_congr j hrec, hS₀, meas_words p hl hb ω S, hc']
      rw [hb, step_meas_r]
      exact h q hlq
    | _ => simp [CSSTower.Op.isMeas] at hm

/-! ### A list of locations -/

/-- **The parts of `FT(C)` replacing later locations keep the records of a site** whose location
is not among them. -/
theorem run_r_flatMap_blockProg (β : Site C.prog → Bool) (G : Site C.prog → CSSTower.PF)
    (ω : Site C.prog → Bool) (xs : List (C.L × CSSTower.Op C.Q)) (S : PSt (CSSTower.FQ C.prog)
    (Site C.prog)) {l : Site C.prog}
    (hl : ∀ y ∈ xs, Sum.elim (fun a => a.1.val.1) (fun a => a.1) l ≠ y.1) :
    (CSSTower.run β (xs.flatMap (blockProg C.prog C.basis (fun _ => true))) G ω S).r l = S.r l :=
  CSSTower.run_r_of_notMem (fun hm => by
    rw [List.map_flatMap] at hm
    obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hm
    exact hl y hy (DagExRec.owner_of_mem_block (ecProg_fst C.basis (fun _ => true))
      (gadProg_fst C.basis (fun _ => true) y.1) hm)) S

/-- **The parts of `FT(C)` replacing a list of locations keep the live blocks codewords of the
run of `C`**, when every block marked dead is next used by a preparation and every measured
block is next used by a preparation; the syndrome measurements of the EC gadgets of the links
out of locations other than measurements record words of zero syndrome, and the measurement
gadgets record, in the picture that sees their basis, words of zero syndrome whose parities are
the records of the measurements in the run of `C`. -/
theorem liveWords_foldl (p : Pic) (ω : Site C.prog → Bool) :
    ∀ (xs : List (C.L × CSSTower.Op C.Q)), (∀ x ∈ xs, x ∈ C.prog) → (xs.map Prod.fst).Nodup →
    ∀ (dead : C.Q → Bool), (∀ q, dead q = true → FirstPrep xs q) →
    (∀ pre x rest, xs = pre ++ x :: rest → x.2.isMeas = true → ∀ q ∈ x.2.supp,
      FirstPrep rest q) →
    ∀ {S : PSt (CSSTower.FQ C.prog) (Site C.prog)} {c : PSt C.Q C.L}, LiveWords C dead S c →
    LiveWords C (xs.foldl deadStep dead)
        (CSSTower.run (pBasis C p) (xs.flatMap (blockProg C.prog C.basis (fun _ => true))) 0 ω S)
        (CSSTower.run (fun l => p.basis (C.basis l)) xs 0 (tapeC C ω) c) ∧
    (∀ x ∈ xs, x.2.isMeas = false → ∀ k : CSSTower.Lnk C.prog, k.val.1 = x.1 →
      CSSTower.syn (ecWord p (CSSTower.run (pBasis C p)
        (xs.flatMap (blockProg C.prog C.basis (fun _ => true))) 0 ω S).r k) = 0) ∧
    (∀ x ∈ xs, x.2.isMeas = true → p.basis (C.basis x.1) = false →
      CSSTower.syn (measWord (CSSTower.run (pBasis C p)
        (xs.flatMap (blockProg C.prog C.basis (fun _ => true))) 0 ω S).r x.1) = 0 ∧
      CSSTower.par (measWord (CSSTower.run (pBasis C p)
        (xs.flatMap (blockProg C.prog C.basis (fun _ => true))) 0 ω S).r x.1) =
        (CSSTower.run (fun l => p.basis (C.basis l)) xs 0 (tapeC C ω) c).r x.1) := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ dead _ _ S c h
    exact ⟨h, fun _ hx => absurd hx List.not_mem_nil, fun _ hx => absurd hx List.not_mem_nil⟩
  | cons x xs ih =>
    intro hxs hnd dead hdead hD S c h
    rw [List.map_cons, List.nodup_cons] at hnd
    have hlive : x.2.isPrep = false → ∀ q ∈ x.2.supp, dead q = false := by
      intro hp q hq
      by_contra hd
      have := hdead q (Bool.eq_true_of_not_eq_false hd) x (by simp [hq])
      simp [hp] at this
    obtain ⟨h1, hE1, hM1⟩ := liveWords_blockProg p ω (hxs x List.mem_cons_self) dead hlive h
    have hdead' : ∀ q, deadStep dead x q = true → FirstPrep xs q := by
      intro q hq
      by_cases hqx : q ∈ x.2.supp
      · simp only [deadStep, hqx, ↓reduceIte] at hq
        exact hD [] x xs rfl hq q hqx
      · simp only [deadStep, hqx, ↓reduceIte] at hq
        intro y hy
        refine hdead q hq y ?_
        simp [hqx, hy]
    obtain ⟨i1, i2, i3⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hnd.2
      (deadStep dead x) hdead' (fun pre y rest e => hD (x :: pre) y rest (by simp [e])) h1
    have hown : ∀ y ∈ xs, x.1 ≠ y.1 := fun y hy he => hnd.1 (he ▸ List.mem_map_of_mem hy)
    simp only [List.flatMap_cons, List.foldl_cons, CSSTower.run_append, CSSTower.run_cons]
    refine ⟨i1, fun y hy hm k hk => ?_, fun y hy hm hb => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · rw [ecWord_congr p k fun e => run_r_flatMap_blockProg _ _ ω xs _
          fun z hz e' => hown z hz (hk.symm.trans e')]
        exact hE1 hm k hk
      · exact i2 y hy hm k hk
    · rcases List.mem_cons.mp hy with rfl | hy
      · rw [measWord_congr y.1 fun g => run_r_flatMap_blockProg _ _ ω xs _ fun z hz =>
          hown z hz, CSSTower.run_r_of_notMem hnd.1]
        exact hM1 hm hb
      · exact i3 y hy hm hb

end Compile

end AGP
