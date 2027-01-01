/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.ExtPairs
import FTQCLean.FT.Threshold.PostSelC4.Good

/-!
# The malignant pairs of the extended rectangles of `FT(C)`

The locations of the extended rectangle of a location `x` of `C` in `FT(C)` are numbered as in
`FTQCLean.FT.Threshold.PostSelC4.ExtPairs` (`PostSelC4.Compile.locNum`): the slots are the blocks
of the gadget of `x`, and a `CNOT` of the basis `true` is read as a `CNOT` of the basis `false`
with its two qubits exchanged (`PostSelC4.Compile.extFail_relabel`). The effects of the faults of
the extended rectangle on its logical bits, parities and checks are additive in the faults
(`PostSelC4.Compile.dataAt_add`), and those of a fault at one location are packed in the number
`PostSelC4.Compile.lcode` of its local number (`PostSelC4.Compile.dataAt_single`). So a malignant
set of at most two locations is a malignant pair of the count in the kernel
(`PostSelC4.Compile.lpair_locNum_of_isMal`): no set of at most one location is malignant, and at
most `1531` pairs of locations of an extended rectangle are.

## Main definitions

* `PostSelC4.Compile.lkOp`, `PostSelC4.Compile.lkB`, `PostSelC4.Compile.lkQ`: a location in its
  own numbering.
* `PostSelC4.Compile.locNum`: the local numbers of the locations of an extended rectangle.
* `PostSelC4.Compile.malPairs`: the malignant pairs of an extended rectangle.

## Main statements

* `PostSelC4.Compile.lpair_locNum_of_isMal`: a malignant set of two locations is a malignant pair
  of the local count.
* `PostSelC4.Compile.not_isMal_of_card_le_one`: no set of at most one location is malignant.
* `PostSelC4.Compile.two_le_card_of_mem_badSet`: a bad location has at least two faults in its
  extended rectangle.
* `PostSelC4.Compile.card_malPairs_le`: at most `1531` malignant pairs in an extended rectangle.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§6–7 (the malignant pairs of locations of an extended
rectangle); D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), L8909–8921.
-/

open Finset CSSTower

namespace PostSelC4.Compile

/-! ### A location in its own numbering -/

section Relabel

variable {Q : Type} [DecidableEq Q]

/-- **The kind of a location in its own numbering**: a `CNOT` from the qubit `0` to the qubit
`1`, or a wait, a preparation or a measurement of the qubit `0`. -/
def lkOp : CSSTower.Op Q → CSSTower.Op (Fin 2)
  | .cnot _ _ _ => .cnot 0 1 (by decide)
  | .wait _ => .wait 0
  | .prep _ => .prep 0
  | .meas _ => .meas 0

/-- The basis of a location in its own numbering: `false` for a `CNOT`, whose basis `true`
exchanges its two qubits, and the basis `b` otherwise. -/
def lkB (b : Bool) : CSSTower.Op Q → Bool
  | .cnot _ _ _ => false
  | _ => b

/-- **The qubit of the local qubit `i`** of a location of the basis `b`: the qubit of the block `i`
of the gadget of a `CNOT` (`PostSelC4.Compile.cq`), and the qubit of any other location. -/
def lkQ (b : Bool) : CSSTower.Op Q → Fin 2 → Q
  | .cnot a c _ => fun i => cq b a c i
  | .wait q | .prep q | .meas q => fun _ => q

/-- The slot of the qubit `q` of a location of the basis `b`: the block of its gadget holding
`q`. -/
def slotOf (b : Bool) : CSSTower.Op Q → Q → ℕ
  | .cnot a c _, q => if q = cq b a c 0 then 0 else 1
  | _, _ => 0

omit [DecidableEq Q] in
theorem lKind_lkOp (b : Bool) (op : CSSTower.Op Q) : LKind (lkOp op) (lkB b op) := by
  cases op <;> simp [LKind, lkOp, lkB]

theorem slotOf_lt (b : Bool) (op : CSSTower.Op Q) (q : Q) : slotOf b op q < 2 := by
  cases op with
  | cnot a c h =>
    simp only [slotOf]
    split_ifs <;> omega
  | _ => simp [slotOf]

omit [DecidableEq Q] in
/-- The local qubits of a location are those of its kind. -/
theorem mem_supp_lkOp (op : CSSTower.Op Q) (i : Fin 2) :
    i ∈ (lkOp op).supp ↔ (∃ a c h, op = .cnot a c h) ∨ i = 0 := by
  cases op with
  | cnot a c h => fin_cases i <;> simp [lkOp, Op.supp, h]
  | _ => fin_cases i <;> simp [lkOp, Op.supp]

/-- **The local qubit `i` is the qubit `q` exactly at its slot.** -/
theorem lkQ_eq_iff {b : Bool} {op : CSSTower.Op Q} {q : Q} (hq : q ∈ op.supp) {i : Fin 2}
    (hi : i ∈ (lkOp op).supp) : lkQ b op i = q ↔ (i : ℕ) = slotOf b op q := by
  cases op with
  | cnot a c h =>
    have h' : c ≠ a := Ne.symm h
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    fin_cases i <;> cases b <;> rcases hq with rfl | rfl <;> simp [lkQ, slotOf, cq, h, h']
  | _ q' =>
    simp only [Op.supp, List.mem_singleton] at hq
    subst hq
    rcases (mem_supp_lkOp _ i).mp hi with ⟨_, _, _, h⟩ | rfl
    · exact absurd h (by simp)
    · simp [lkQ, slotOf]

/-- The slot of a qubit of a location is one of its local qubits. -/
theorem slot_mem_supp (b : Bool) {op : CSSTower.Op Q} {q : Q} (hq : q ∈ op.supp) :
    (⟨slotOf b op q, slotOf_lt b op q⟩ : Fin 2) ∈ (lkOp op).supp := by
  cases op with
  | cnot a c h =>
    simp only [slotOf]
    split_ifs <;> simp [lkOp, Op.supp]
  | _ => simp [lkOp, Op.supp, slotOf]

theorem leadUsed_slotOf (b : Bool) {op : CSSTower.Op Q} (q : Q) (hp : op.isPrep = false) :
    leadUsed (lkOp op) (slotOf b op q) = true := by
  cases op with
  | cnot a c h =>
    simp only [slotOf, lkOp, leadUsed]
    split_ifs <;> decide
  | prep => simp [Op.isPrep] at hp
  | _ => rfl

theorem trailUsed_slotOf (b : Bool) {op : CSSTower.Op Q} (q : Q) (hm : ∀ q', op ≠ .meas q') :
    trailUsed (lkOp op) (slotOf b op q) = true := by
  cases op with
  | cnot a c h =>
    simp only [slotOf, lkOp, trailUsed]
    split_ifs <;> decide
  | meas q' => exact absurd rfl (hm q')
  | _ => rfl

/-- **A location in its own numbering fails as the location does.** -/
theorem extFail_relabel (p : AGP.Pic) (b : Bool) (op : CSSTower.Op Q)
    (m kept ti pi si la mu so : Q → Bool) :
    extFail (p.basis b) (!p.basis b) op m kept ti pi si la mu so =
      extFail (p.basis (lkB b op)) (!p.basis (lkB b op)) (lkOp op) (m ∘ lkQ b op)
        (kept ∘ lkQ b op) (ti ∘ lkQ b op) (pi ∘ lkQ b op) (si ∘ lkQ b op) (la ∘ lkQ b op)
        (mu ∘ lkQ b op) (so ∘ lkQ b op) := by
  cases op with
  | cnot a c h =>
    have h' : c ≠ a := Ne.symm h
    cases b <;> cases p <;>
      simp [extFail, extAcc, extOK, undoOut, Op.supp, lkOp, lkB, lkQ, cq, AGP.Pic.basis, h',
        Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]
  | _ q => cases p <;> simp [extFail, extAcc, extOK, undoOut, Op.supp, lkOp, lkB, lkQ]

/-- **The failure reads the data at the qubits of the location only.** -/
theorem extFail_congr_supp {bb rd : Bool} {op : CSSTower.Op Q}
    {m kept ti pi si la mu so m' kept' ti' pi' si' la' mu' so' : Q → Bool}
    (h : ∀ q ∈ op.supp, m q = m' q ∧ kept q = kept' q ∧ ti q = ti' q ∧ pi q = pi' q ∧
      si q = si' q ∧ la q = la' q ∧ mu q = mu' q ∧ so q = so' q) :
    extFail bb rd op m kept ti pi si la mu so =
      extFail bb rd op m' kept' ti' pi' si' la' mu' so' := by
  cases op with
  | cnot a c hac =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h a (by simp [Op.supp])
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h c (by simp [Op.supp])
    simp [extFail, extAcc, extOK, undoOut, Op.supp, h1, h2, h3, h4, h5, h6, h7, h8, g1, g2, g3, g4,
      g5, g6, g7, g8]
  | prep q =>
    obtain ⟨h1, h2, -, -, h5, h6, h7, h8⟩ := h q (by simp [Op.supp])
    simp [extFail, extAcc, extOK, undoOut, Op.supp, h1, h2, h5, h6, h7, h8]
  | meas q =>
    obtain ⟨h1, -, h3, h4, h5, h6, h7, -⟩ := h q (by simp [Op.supp])
    simp [extFail, extAcc, extOK, Op.supp, h1, h3, h4, h5, h6, h7]
  | wait q =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h q (by simp [Op.supp])
    simp [extFail, extAcc, extOK, undoOut, Op.supp, h1, h2, h3, h4, h5, h6, h7, h8]

end Relabel

/-! ### The bits of the local effects -/

theorem packB_append (l₁ l₂ : List Bool) :
    packB (l₁ ++ l₂) = packB l₁ + 2 ^ l₁.length * packB l₂ := by
  induction l₁ with
  | nil => simp [packB]
  | cons b l ih =>
    simp only [List.cons_append, packB, ih, List.length_cons, pow_succ]
    ring

theorem lcode_lead {op : CSSTower.Op (Fin 2)} {b : Bool} {p : AGP.Pic} {i e : ℕ} (hi : i < 2)
    (he : e < 28) (hu : leadUsed op i = true) (g : PF) :
    lcode op b p (28 * i + e) g = edCode p (sgl e g) <<< (3 * i) := by
  have h1 : (28 * i + e) / 28 = i := by omega
  have h2 : (28 * i + e) % 28 = e := by omega
  simp [lcode, h1, h2, hu, show 28 * i + e < 56 by omega]

theorem lcode_gad {op : CSSTower.Op (Fin 2)} {b : Bool} {p : AGP.Pic} {g₀ : ℕ} (hg : g₀ < 6)
    (g : PF) : lcode op b p (56 + g₀) g = gadCode op b p (sgl g₀ g) := by
  simp [lcode, show 56 + g₀ < 62 by omega]

theorem lcode_trail {op : CSSTower.Op (Fin 2)} {b : Bool} {p : AGP.Pic} {i e : ℕ} (hi : i < 2)
    (he : e < 28) (hu : trailUsed op i = true) (g : PF) :
    lcode op b p (62 + 28 * i + e) g = if edSig p (sgl e g) then 2 ^ (10 + i) else 0 := by
  have h1 : (62 + 28 * i + e - 62) / 28 = i := by omega
  have h2 : (62 + 28 * i + e - 62) % 28 = e := by omega
  simp [lcode, h1, h2, hu, show ¬62 + 28 * i + e < 56 by omega,
    show ¬62 + 28 * i + e < 62 by omega, show 62 + 28 * i + e < 118 by omega]

/-- The bits of the effects of a fault of a leading error detection. -/
theorem testBit_edCode_shift (p : AGP.Pic) (f : ℕ → PF) {i s : ℕ} (hi : i < 2) (hs : s < 2) :
    (edCode p f <<< (3 * s)).testBit (3 * i) = (decide (i = s) && edTau p f) ∧
      (edCode p f <<< (3 * s)).testBit (3 * i + 1) = (decide (i = s) && edPar p f) ∧
      (edCode p f <<< (3 * s)).testBit (3 * i + 2) = (decide (i = s) && edSig p f) ∧
      (edCode p f <<< (3 * s)).testBit (6 + 2 * i) = false ∧
      (edCode p f <<< (3 * s)).testBit (7 + 2 * i) = false ∧
      (edCode p f <<< (3 * s)).testBit (10 + i) = false := by
  interval_cases i <;> interval_cases s <;>
    simp only [edCode, Nat.testBit_shiftLeft, testBit_packB] <;> simp

/-- The bits of the effects of a fault of a trailing error detection. -/
theorem testBit_trail (c : Bool) {i s : ℕ} (hi : i < 2) (hs : s < 2) :
    (if c then 2 ^ (10 + s) else 0).testBit (3 * i) = false ∧
      (if c then 2 ^ (10 + s) else 0).testBit (3 * i + 1) = false ∧
      (if c then 2 ^ (10 + s) else 0).testBit (3 * i + 2) = false ∧
      (if c then 2 ^ (10 + s) else 0).testBit (6 + 2 * i) = false ∧
      (if c then 2 ^ (10 + s) else 0).testBit (7 + 2 * i) = false ∧
      (if c then 2 ^ (10 + s) else 0).testBit (10 + i) = (decide (i = s) && c) := by
  interval_cases i <;> interval_cases s <;> cases c <;> decide

/-! ### The effects of the faults of `FT(C)` -/

section Effects

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

theorem picF_add (p : AGP.Pic) (f g : Fault) : picF p (f + g) = picF p f + picF p g := by
  cases p <;> rfl

theorem pullF_add {L' : Type} {n : ℕ} (lab : Fin n → L') (F G : L' → PF) :
    pullF lab (F + G) = pullF lab F + pullF lab G := by
  funext a
  by_cases h : a < n <;> simp [pullF, h]

theorem edF_add (p : AGP.Pic) (Φ Ψ : Site P → Fault) (k : EdLnk P) :
    edF p (Φ + Ψ) k = edF p Φ k + edF p Ψ k := by
  rw [edF, edF, edF, ← pullF_add]
  congr 1
  funext s
  exact picF_add p (Φ s) (Ψ s)

theorem gadF_add (p : AGP.Pic) (Φ Ψ : Site P → Fault) (x : L) :
    gadF p (Φ + Ψ) x = gadF p Φ x + gadF p Ψ x := by
  rw [gadF, gadF, gadF, ← pullF_add]
  congr 1
  funext s
  exact picF_add p (Φ s) (Ψ s)

theorem lin_lrun_add (qs as : List ℕ) (os : List AGP.Op) (n : ℕ) (p : AGP.Pic) (f f' : ℕ → PF) :
    lin qs as (lrun os n p (f + f') 0 0) =
      lin qs as (lrun os n p f 0 0) + lin qs as (lrun os n p f' 0 0) := by
  have h := lrun_add os n p f f' 0 0 0 0
  rw [add_zero] at h
  rw [h, lin_add]

theorem edTau_add (p : AGP.Pic) (f f' : ℕ → PF) : edTau p (f + f') = edTau p f + edTau p f' :=
  lin_lrun_add _ _ _ _ _ _ _

theorem edPar_add (p : AGP.Pic) (f f' : ℕ → PF) : edPar p (f + f') = edPar p f + edPar p f' :=
  lin_lrun_add _ _ _ _ _ _ _

theorem edSig_add (p : AGP.Pic) (f f' : ℕ → PF) : edSig p (f + f') = edSig p f + edSig p f' :=
  lin_lrun_add _ _ _ _ _ _ _

theorem gadLam_add (os : List AGP.Op) (n : ℕ) (p : AGP.Pic) (b : ℕ) (f f' : ℕ → PF) :
    gadLam os n p b (f + f') = gadLam os n p b f + gadLam os n p b f' :=
  lin_lrun_add _ _ _ _ _ _ _

theorem gadMu_add (os : List AGP.Op) (n : ℕ) (p : AGP.Pic) (b : ℕ) (f f' : ℕ → PF) :
    gadMu os n p b (f + f') = gadMu os n p b f + gadMu os n p b f' :=
  lin_lrun_add _ _ _ _ _ _ _

theorem measLam_add (b : Bool) (p : AGP.Pic) (f f' : ℕ → PF) :
    measLam b p (f + f') = measLam b p f + measLam b p f' :=
  lin_lrun_add _ _ _ _ _ _ _

theorem measMu_add (b : Bool) (p : AGP.Pic) (f f' : ℕ → PF) :
    measMu b p (f + f') = measMu b p f + measMu b p f' :=
  lin_lrun_add _ _ _ _ _ _ _

theorem tauIn_add (p : AGP.Pic) (Φ Ψ : Site P → Fault) (x : L) (q : Q) :
    tauIn p (Φ + Ψ) x q = tauIn p Φ x q + tauIn p Ψ x q := by
  unfold tauIn
  split_ifs
  · rw [edF_add, edTau_add]
  · rfl

theorem pIn_add (p : AGP.Pic) (Φ Ψ : Site P → Fault) (x : L) (q : Q) :
    pIn p (Φ + Ψ) x q = pIn p Φ x q + pIn p Ψ x q := by
  unfold pIn
  split_ifs
  · rw [edF_add, edPar_add]
  · rfl

theorem sigIn_add (p : AGP.Pic) (Φ Ψ : Site P → Fault) (x : L) (q : Q) :
    sigIn p (Φ + Ψ) x q = sigIn p Φ x q + sigIn p Ψ x q := by
  unfold sigIn
  split_ifs
  · rw [edF_add, edSig_add]
  · rfl

theorem sigOut_add (p : AGP.Pic) (Φ Ψ : Site P → Fault) (x : L) (q : Q) :
    sigOut p (Φ + Ψ) x q = sigOut p Φ x q + sigOut p Ψ x q := by
  unfold sigOut
  split_ifs
  · rw [edF_add, edSig_add]
  · rfl

variable (β : L → Bool)

theorem laAt_add (p : AGP.Pic) (Φ Ψ : Site P → Fault) (x : L) (q : Q) :
    laAt β p (Φ + Ψ) x q = laAt β p Φ x q + laAt β p Ψ x q := by
  unfold laAt lamQ
  rcases P.lookup x with _ | (_ | _ | _ | _)
  · rfl
  · dsimp only
    split_ifs
    · rfl
    · rw [gadF_add, gadLam_add]
  · dsimp only
    rw [gadF_add, gadLam_add]
  · dsimp only
    rw [gadF_add, measLam_add]
  · dsimp only
    rw [gadF_add, gadLam_add]

theorem muAt_add (p : AGP.Pic) (Φ Ψ : Site P → Fault) (x : L) (q : Q) :
    muAt β p (Φ + Ψ) x q = muAt β p Φ x q + muAt β p Ψ x q := by
  unfold muAt muQ
  rcases P.lookup x with _ | (_ | _ | _ | _)
  · rfl
  all_goals
    dsimp only
    rw [gadF_add]
  · rw [gadMu_add]
  · rw [gadMu_add]
  · rw [measMu_add]
  · rw [gadMu_add]

theorem laAt_eq_false {p : AGP.Pic} {Φ : Site P → Fault} {x : L} (h : gadF p Φ x = 0) (q : Q) :
    laAt β p Φ x q = false := by
  unfold laAt lamQ
  rw [h]
  rcases P.lookup x with _ | (_ | _ | _ | _) <;>
    simp [gadLam_zero, measLam_zero, Bool.zero_eq_false]

theorem muAt_eq_false {p : AGP.Pic} {Φ : Site P → Fault} {x : L} (h : gadF p Φ x = 0) (q : Q) :
    muAt β p Φ x q = false := by
  unfold muAt muQ
  rw [h]
  rcases P.lookup x with _ | (_ | _ | _ | _) <;> simp [gadMu_zero, measMu_zero]

end Effects

/-! ### A fault at one location -/

section Single

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

theorem edF_single_self (p : AGP.Pic) (k : EdLnk P) (e : Fin 28) (φ : Fault) :
    edF p (Pi.single (DagExRec.Site.ec k e : Site P) φ) k = sgl e.val (picF p φ) := by
  rw [edF_eq_sgl e fun e' he' => Pi.single_eq_of_ne
    (fun h => he' (DagExRec.Site.ec_injective2 h).2) _, Pi.single_eq_same]

theorem edF_single_of_ne (p : AGP.Pic) {k : EdLnk P} {s : Site P}
    (h : ∀ e, s ≠ DagExRec.Site.ec k e) (φ : Fault) : edF p (Pi.single s φ) k = 0 :=
  edF_eq_zero fun e => Pi.single_eq_of_ne (Ne.symm (h e)) _

theorem gadF_single_self (p : AGP.Pic) (x : L) (g : Fin (gadLen (P.lookup x))) (φ : Fault) :
    gadF p (Pi.single (gadS P x g) φ) x = sgl g.val (picF p φ) := by
  rw [gadF_eq_sgl g fun g' hg' => Pi.single_eq_of_ne
    (fun h => hg' (DagExRec.Site.gad_injective x h)) _, Pi.single_eq_same]

theorem gadF_single_of_ne (p : AGP.Pic) {x : L} {s : Site P} (h : ∀ g, s ≠ gadS P x g)
    (φ : Fault) : gadF p (Pi.single s φ) x = 0 :=
  gadF_eq_zero fun g => Pi.single_eq_of_ne (Ne.symm (h g)) _

open Classical in
/-- The effect of a fault at the location `e` of the error detection of the link `k` on the error
detection of the link entering the consumer of `k` on `q`, for an effect `E` vanishing without
faults. -/
theorem inE_single_self (hP : (P.map Prod.fst).Nodup) {E : (ℕ → PF) → Bool} (hE : E 0 = false)
    (p : AGP.Pic) (k : EdLnk P) (e : Fin 28) (φ : Fault) (q : Q) :
    (if h : ∃ k' : EdLnk P, k'.cons = k.cons ∧ k'.val.2 = q then
        E (edF p (Pi.single (DagExRec.Site.ec k e : Site P) φ) h.choose) else false) =
      (decide (q = k.val.2) && E (sgl e.val (picF p φ))) := by
  by_cases hq : q = k.val.2
  · subst hq
    have h : ∃ k' : EdLnk P, k'.cons = k.cons ∧ k'.val.2 = k.val.2 := ⟨k, rfl, rfl⟩
    rw [dite_eq_left h, EdLnk.eq_of_cons_eq hP h.choose_spec.2 h.choose_spec.1,
      edF_single_self]
    simp
  · by_cases h : ∃ k' : EdLnk P, k'.cons = k.cons ∧ k'.val.2 = q
    · rw [dite_eq_left h, edF_single_of_ne p (fun e' => ec_ne_ec (fun hk => hq ?_) e e') φ, hE]
      · simp [hq]
      · exact h.choose_spec.2.symm.trans (congrArg (fun k' : EdLnk P => k'.val.2) hk).symm
    · rw [dite_eq_right h]
      simp [hq]

open Classical in
/-- A fault outside the error detections of the links entering `x` has no effect on them. -/
theorem inE_single_of {E : (ℕ → PF) → Bool} (hE : E 0 = false) (p : AGP.Pic) {s : Site P}
    {x : L} (hs : ∀ k : EdLnk P, k.cons = x → ∀ e, s ≠ DagExRec.Site.ec k e) (φ : Fault) (q : Q) :
    (if h : ∃ k' : EdLnk P, k'.cons = x ∧ k'.val.2 = q then
        E (edF p (Pi.single s φ) h.choose) else false) = false := by
  split_ifs with h
  · rw [edF_single_of_ne p (hs _ h.choose_spec.1) φ, hE]
  · rfl

/-- A fault outside the error detections of the links leaving `x` has no effect on their
checks. -/
theorem sigOut_single_of (p : AGP.Pic) {s : Site P} {x : L}
    (hs : ∀ k : EdLnk P, k.val.1 = x → ∀ e, s ≠ DagExRec.Site.ec k e) (φ : Fault) (q : Q) :
    sigOut p (Pi.single s φ) x q = false := by
  unfold sigOut
  split_ifs with h
  · rw [edF_single_of_ne p (hs ⟨(x, q), h⟩ rfl) φ, edSig_zero]
  · rfl

/-- The effect of a fault of the error detection of the link `k` on the checks of the error
detections of the links leaving the source of `k`. -/
theorem sigOut_single_self (p : AGP.Pic) (k : EdLnk P) (e : Fin 28) (φ : Fault) (q : Q) :
    sigOut p (Pi.single (DagExRec.Site.ec k e : Site P) φ) k.val.1 q =
      (decide (q = k.val.2) && edSig p (sgl e.val (picF p φ))) := by
  obtain ⟨⟨y, q₀⟩, hk⟩ := k
  unfold sigOut
  by_cases hq : q = q₀
  · subst hq
    rw [dite_eq_left hk, edF_single_self]
    simp
  · split_ifs with h
    · rw [edF_single_of_ne p (fun e' he' => hq ?_) φ, edSig_zero]
      · simp [hq]
      · have := congrArg (fun k : EdLnk P => k.val.2) (DagExRec.Site.ec_injective2 he').1
        exact this.symm
    · simp [hq]

end Single

/-! ### The local numbers of an extended rectangle -/

theorem packB_six_add (l : List Bool) :
    packB [false, false, false, false, false, false] + 64 * packB l =
      packB ([false, false, false, false, false, false] ++ l) := by
  rw [packB_append]
  rfl

/-- The bits of the effects of a fault of a gadget outside its logical bits and parities. -/
theorem testBit_gadCode (op : CSSTower.Op (Fin 2)) (b : Bool) (p : AGP.Pic) (f : ℕ → PF) {i : ℕ}
    (hi : i < 2) : (gadCode op b p f).testBit (3 * i) = false ∧
      (gadCode op b p f).testBit (3 * i + 1) = false ∧
      (gadCode op b p f).testBit (3 * i + 2) = false ∧
      (gadCode op b p f).testBit (10 + i) = false := by
  cases op <;> interval_cases i <;> simp only [gadCode, packB_six_add, testBit_packB] <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

section Tower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  (β : L → Bool)

variable (P) in
/-- The slot of the qubit `q` at the location `x`. -/
def slotQ (x : L) (q : Q) : ℕ :=
  match P.lookup x with
  | some op => slotOf (β x) op q
  | none => 0

theorem slotQ_eq {x : L} {op : CSSTower.Op Q} (hop : P.lookup x = some op) (q : Q) :
    slotQ P β x q = slotOf (β x) op q := by
  simp [slotQ, hop]

theorem slotQ_lt (x : L) (q : Q) : slotQ P β x q < 2 := by
  unfold slotQ
  split
  · exact slotOf_lt _ _ _
  · omega

/-- **The local number of a location of the extended rectangle of `x`**: `28 i + e` for the
location `e` of the leading error detection of the slot `i`, `56 + g` for the location `g` of the
gadget and `62 + 28 i + e` for the trailing error detection of the slot `i`. -/
def locNum (x : L) : Site P → ℕ
  | Sum.inl (k, e) =>
    if k.cons = x then 28 * slotQ P β x k.val.2 + e else 62 + 28 * slotQ P β x k.val.2 + e
  | Sum.inr ⟨_, g⟩ => 56 + g

/-- A link entering a location carries one of its qubits, and the location is no preparation. -/
theorem mem_supp_of_cons (hP : (P.map Prod.fst).Nodup) {x : L} {op : CSSTower.Op Q}
    (hop : P.lookup x = some op) {k : EdLnk P} (hk : k.cons = x) :
    k.val.2 ∈ op.supp ∧ op.isPrep = false := by
  subst hk
  have hP' : ((skel P).map Prod.fst).Nodup := by rw [map_fst_skel]; exact hP
  have h1 := BitTower.mem_outs_of_nextUse hP' k.nextUse_eq
  have hs : (k.cons, op.toBit) ∈ skel P :=
    List.mem_map.mpr ⟨_, mem_of_lookup_eq_some hop, rfl⟩
  rw [BitTower.outs_eq_of_mem hP' hs, Op.supp_toBit] at h1
  refine ⟨h1, ?_⟩
  have h2 := k.property
  unfold edAt at h2
  simp only [k.nextUse_eq, hop, Bool.and_eq_true, Option.any_some, Bool.not_eq_true'] at h2
  exact h2.2

theorem fst_ne_cons (hP : (P.map Prod.fst).Nodup) (k : EdLnk P) : k.val.1 ≠ k.cons := fun h =>
  (EdLnk.lpos_lt hP k).ne (by rw [h])

/-- **The effects of the faults `Φ` in the extended rectangle of `x`**, of the kind `op`, in the
picture `p` are those packed in the number `v` (as in `PostSelC4.Compile.lfail`), at every local
qubit. -/
def DataAt (p : AGP.Pic) (Φ : Site P → Fault) (x : L) (op : CSSTower.Op Q) (v : ℕ) : Prop :=
  ∀ i ∈ (lkOp op).supp, tauIn p Φ x (lkQ (β x) op i) = v.testBit (3 * i) ∧
    pIn p Φ x (lkQ (β x) op i) = v.testBit (3 * i + 1) ∧
    sigIn p Φ x (lkQ (β x) op i) = v.testBit (3 * i + 2) ∧
    laAt β p Φ x (lkQ (β x) op i) = v.testBit (6 + 2 * i) ∧
    muAt β p Φ x (lkQ (β x) op i) = v.testBit (7 + 2 * i) ∧
    sigOut p Φ x (lkQ (β x) op i) = v.testBit (10 + i)

/-- **The effects add up.** -/
theorem dataAt_add {p : AGP.Pic} {Φ Ψ : Site P → Fault} {x : L} {op : CSSTower.Op Q} {v w : ℕ}
    (h : DataAt β p Φ x op v) (h' : DataAt β p Ψ x op w) :
    DataAt β p (Φ + Ψ) x op (v ^^^ w) := fun i hi => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h i hi
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h' i hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tauIn_add, h1, g1, Nat.testBit_xor, Bool.add_eq_xor]
  · rw [pIn_add, h2, g2, Nat.testBit_xor, Bool.add_eq_xor]
  · rw [sigIn_add, h3, g3, Nat.testBit_xor, Bool.add_eq_xor]
  · rw [laAt_add, h4, g4, Nat.testBit_xor, Bool.add_eq_xor]
  · rw [muAt_add, h5, g5, Nat.testBit_xor, Bool.add_eq_xor]
  · rw [sigOut_add, h6, g6, Nat.testBit_xor, Bool.add_eq_xor]

/-- **A failing extended rectangle fails in its own numbering**, with the effects `v`. -/
theorem lfail_of_dataAt {p : AGP.Pic} {m kept : Q → Bool} {Ψ : Site P → Fault} {x : L}
    {op : CSSTower.Op Q} (hop : P.lookup x = some op) {v : ℕ} (hd : DataAt β p Ψ x op v)
    (hf : extFailAt β p m kept Ψ x = true) : lfail (lkOp op) (lkB (β x) op) p v = true := by
  simp only [extFailAt, hop] at hf
  rw [extFail_relabel] at hf
  have hpk : ∀ (g : Q → Bool) (i : Fin 2),
      (packB [g (lkQ (β x) op 0), g (lkQ (β x) op 1)]).testBit i = (g ∘ lkQ (β x) op) i := by
    intro g i
    rw [testBit_packB]
    fin_cases i <;> rfl
  have hlt : ∀ a b : Bool, packB [a, b] < 4 := by decide
  unfold lfail
  simp only [List.any_eq_true, List.mem_range]
  refine ⟨_, hlt (m (lkQ (β x) op 0)) (m (lkQ (β x) op 1)), _,
    hlt (kept (lkQ (β x) op 0)) (kept (lkQ (β x) op 1)), ?_⟩
  rw [← hf]
  refine extFail_congr_supp fun i hi => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd i hi
  exact ⟨hpk m i, hpk kept i, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm⟩

omit [DecidableEq L] in
/-- The block of the gadget of a `CNOT` holding its local qubit `i` is `i`. -/
theorem blkIdx_cq (b : Bool) {a c : Q} (h : a ≠ c) {i : ℕ} (hi : i < 2) :
    blkIdx b a (cq b a c i) = i := by
  have h' : c ≠ a := Ne.symm h
  interval_cases i <;> cases b <;> simp [blkIdx, cq, h']

/-- The effects of the gadget of `x` at its local qubits are the bits of its packed effects. -/
theorem laAt_muAt_lkQ {x : L} {op : CSSTower.Op Q} (hop : P.lookup x = some op) {i : Fin 2}
    (hi : i ∈ (lkOp op).supp) (p : AGP.Pic) (Φ : Site P → Fault) :
    laAt β p Φ x (lkQ (β x) op i) =
        (gadCode (lkOp op) (lkB (β x) op) p (gadF p Φ x)).testBit (6 + 2 * i) ∧
      muAt β p Φ x (lkQ (β x) op i) =
        (gadCode (lkOp op) (lkB (β x) op) p (gadF p Φ x)).testBit (7 + 2 * i) := by
  unfold laAt lamQ muAt muQ
  rw [hop]
  obtain ⟨i, hi2⟩ := i
  cases op with
  | cnot a c h =>
    simp only [lkQ, blkIdx_cq (β x) h hi2, lkOp, gadCode, packB_six_add,
      testBit_packB]
    interval_cases i <;> exact ⟨rfl, rfl⟩
  | prep q =>
    obtain rfl : i = 0 := by simpa [lkOp, Op.supp, Fin.ext_iff] using hi
    simp only [lkOp, lkB, gadCode, packB_six_add, testBit_packB]
    cases p.basis (β x) <;> exact ⟨rfl, rfl⟩
  | meas q =>
    obtain rfl : i = 0 := by simpa [lkOp, Op.supp, Fin.ext_iff] using hi
    simp only [lkOp, lkB, gadCode, packB_six_add, testBit_packB]
    exact ⟨rfl, rfl⟩
  | wait q =>
    obtain rfl : i = 0 := by simpa [lkOp, Op.supp, Fin.ext_iff] using hi
    simp only [lkOp, gadCode, packB_six_add, testBit_packB]
    exact ⟨rfl, rfl⟩

/-- **A fault of a leading error detection** has the effects of its local number. -/
theorem dataAt_single_lead (hP : (P.map Prod.fst).Nodup) {x : L} {op : CSSTower.Op Q}
    (hop : P.lookup x = some op) {k : EdLnk P} (hk : k.cons = x) (e : Fin 28) (φ : Fault)
    (p : AGP.Pic) :
    DataAt β p (Pi.single (DagExRec.Site.ec k e : Site P) φ) x op
      (lcode (lkOp op) (lkB (β x) op) p (locNum β x (DagExRec.Site.ec k e : Site P))
        (picF p φ)) := by
  subst hk
  obtain ⟨hq, hpr⟩ := mem_supp_of_cons hP hop rfl
  have hnum : locNum β k.cons (DagExRec.Site.ec k e : Site P) =
      28 * slotOf (β k.cons) op k.val.2 + e := by
    simp [locNum, DagExRec.Site.ec, slotQ_eq β hop]
  rw [hnum, lcode_lead (slotOf_lt _ _ _) e.isLt (leadUsed_slotOf _ _ hpr)]
  intro i hi
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ :=
    testBit_edCode_shift p (sgl e (picF p φ)) i.isLt (slotOf_lt (β k.cons) op k.val.2)
  have hiff : decide (lkQ (β k.cons) op i = k.val.2) =
      decide ((i : ℕ) = slotOf (β k.cons) op k.val.2) :=
    decide_eq_decide.mpr (lkQ_eq_iff hq hi)
  have hgad : gadF p (Pi.single (DagExRec.Site.ec k e : Site P) φ) k.cons = 0 :=
    gadF_single_of_ne p (fun g => ec_ne_gadS k e _ g) φ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold tauIn
    rw [inE_single_self hP (edTau_zero p), b1, hiff]
  · unfold pIn
    rw [inE_single_self hP (edPar_zero p), b2, hiff]
  · unfold sigIn
    rw [inE_single_self hP (edSig_zero p), b3, hiff]
  · rw [laAt_eq_false β hgad, b4]
  · rw [muAt_eq_false β hgad, b5]
  · rw [b6, sigOut_single_of p (fun k' hk' e' he' => fst_ne_cons hP k ?_) φ]
    obtain rfl := (DagExRec.Site.ec_injective2 he').1
    exact hk'

/-- **A fault of a trailing error detection** has the effects of its local number. -/
theorem dataAt_single_trail (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P) {x : L}
    {op : CSSTower.Op Q} (hop : P.lookup x = some op) {k : EdLnk P} (hk : k.val.1 = x)
    (e : Fin 28) (φ : Fault) (p : AGP.Pic) :
    DataAt β p (Pi.single (DagExRec.Site.ec k e : Site P) φ) x op
      (lcode (lkOp op) (lkB (β x) op) p (locNum β x (DagExRec.Site.ec k e : Site P))
        (picF p φ)) := by
  subst hk
  have hed : edAt P (k.val.1, k.val.2) = true := k.property
  obtain ⟨op', hop', hm, hq⟩ := exists_lookup_of_edAt hP hH hed
  obtain rfl : op' = op := Option.some_injective _ (hop'.symm.trans hop)
  have hne : k.cons ≠ k.val.1 := fun h => fst_ne_cons hP k h.symm
  have hnum : locNum β k.val.1 (DagExRec.Site.ec k e : Site P) =
      62 + 28 * slotOf (β k.val.1) op' k.val.2 + e := by
    simp [locNum, DagExRec.Site.ec, slotQ_eq β hop, hne]
  rw [hnum, lcode_trail (slotOf_lt _ _ _) e.isLt (trailUsed_slotOf _ _ hm)]
  intro i hi
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ :=
    testBit_trail (edSig p (sgl e (picF p φ))) i.isLt (slotOf_lt (β k.val.1) op' k.val.2)
  have hiff : decide (lkQ (β k.val.1) op' i = k.val.2) =
      decide ((i : ℕ) = slotOf (β k.val.1) op' k.val.2) :=
    decide_eq_decide.mpr (lkQ_eq_iff hq hi)
  have hgad : gadF p (Pi.single (DagExRec.Site.ec k e : Site P) φ) k.val.1 = 0 :=
    gadF_single_of_ne p (fun g => ec_ne_gadS k e _ g) φ
  have hin : ∀ k' : EdLnk P, k'.cons = k.val.1 → ∀ e',
      (DagExRec.Site.ec k e : Site P) ≠ DagExRec.Site.ec k' e' := fun k' hk' e' he' =>
    hne (by obtain rfl := (DagExRec.Site.ec_injective2 he').1; exact hk')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold tauIn
    rw [inE_single_of (edTau_zero p) p hin, b1]
  · unfold pIn
    rw [inE_single_of (edPar_zero p) p hin, b2]
  · unfold sigIn
    rw [inE_single_of (edSig_zero p) p hin, b3]
  · rw [laAt_eq_false β hgad, b4]
  · rw [muAt_eq_false β hgad, b5]
  · rw [sigOut_single_self, b6, hiff]

/-- **A fault of the gadget** has the effects of its local number. -/
theorem dataAt_single_gad {x : L} {op : CSSTower.Op Q} (hop : P.lookup x = some op)
    (g : Fin (gadLen (P.lookup x))) (φ : Fault) (p : AGP.Pic) :
    DataAt β p (Pi.single (gadS P x g) φ) x op
      (lcode (lkOp op) (lkB (β x) op) p (locNum β x (gadS P x g)) (picF p φ)) := by
  have hnum : locNum β x (gadS P x g) = 56 + g := rfl
  have hf := gadF_single_self p x g φ
  rw [hnum, lcode_gad (lt_of_lt_of_le g.isLt (gadLen_le _)), ← hf]
  intro i hi
  obtain ⟨b1, b2, b3, b6⟩ := testBit_gadCode (lkOp op) (lkB (β x) op) p
    (gadF p (Pi.single (gadS P x g) φ) x) i.isLt
  obtain ⟨b4, b5⟩ := laAt_muAt_lkQ β hop hi p (Pi.single (gadS P x g) φ)
  have hin : ∀ k : EdLnk P, k.cons = x → ∀ e,
      (gadS P x g) ≠ DagExRec.Site.ec k e := fun k _ e he => ec_ne_gadS k e x g he.symm
  refine ⟨?_, ?_, ?_, b4, b5, ?_⟩
  · unfold tauIn
    rw [inE_single_of (edTau_zero p) p hin, b1]
  · unfold pIn
    rw [inE_single_of (edPar_zero p) p hin, b2]
  · unfold sigIn
    rw [inE_single_of (edSig_zero p) p hin, b3]
  · rw [b6, sigOut_single_of p (fun k _ e he => ec_ne_gadS k e x g he.symm) φ]

/-- **A fault at one location of the extended rectangle of `x`** has the effects of its local
number. -/
theorem dataAt_single (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P) {x : L}
    {op : CSSTower.Op Q} (hop : P.lookup x = some op) {s : Site P} (hs : InExt x s) (φ : Fault)
    (p : AGP.Pic) :
    DataAt β p (Pi.single s φ) x op
      (lcode (lkOp op) (lkB (β x) op) p (locNum β x s) (picF p φ)) := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · rcases hs with h | h
    · exact dataAt_single_lead β hP hop h e φ p
    · exact dataAt_single_trail β hP hH hop h e φ p
  · obtain rfl : j = x := hs
    exact dataAt_single_gad β hop g φ p

/-- The local numbers lie below `118`. -/
theorem locNum_lt {x : L} {s : Site P} (hs : InExt x s) : locNum β x s < 118 := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · have := slotQ_lt (P := P) β x k.val.2
    have he := e.isLt
    simp only [locNum]
    split_ifs <;> omega
  · obtain rfl : j = x := hs
    have := lt_of_lt_of_le g.isLt (gadLen_le _)
    simp only [locNum]
    omega

/-- **Distinct locations of an extended rectangle have distinct local numbers.** -/
theorem locNum_injOn (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P) {x : L}
    {op : CSSTower.Op Q} (hop : P.lookup x = some op) {s s' : Site P} (hs : InExt x s)
    (hs' : InExt x s') (h : locNum β x s = locNum β x s') : s = s' := by
  have hslot : ∀ {q q' : Q}, q ∈ op.supp → q' ∈ op.supp → slotOf (β x) op q = slotOf (β x) op q' →
      q = q' := fun {q q'} hq hq' he => by
    have h1 := (lkQ_eq_iff (b := β x) hq (slot_mem_supp (β x) hq)).mpr rfl
    have h2 := (lkQ_eq_iff (b := β x) hq' (slot_mem_supp (β x) hq')).mpr rfl
    rw [← h1, ← h2]
    simp only [he]
  have htr : ∀ k : EdLnk P, k.val.1 = x → k.val.2 ∈ op.supp := fun k hk => by
    have hed : edAt P (x, k.val.2) = true := by rw [← hk]; exact k.property
    obtain ⟨op', hop', -, hq⟩ := exists_lookup_of_edAt hP hH hed
    rwa [Option.some_injective _ (hop'.symm.trans hop)] at hq
  rcases s with ⟨k, e⟩ | ⟨j, g⟩ <;> rcases s' with ⟨k', e'⟩ | ⟨j', g'⟩
  · have he := e.isLt
    have he' := e'.isLt
    have hl := slotQ_lt (P := P) β x k.val.2
    have hl' := slotQ_lt (P := P) β x k'.val.2
    simp only [locNum, slotQ_eq β hop] at h hl hl'
    rcases hs with hc | hc <;> rcases hs' with hc' | hc'
    · simp only [hc, hc', ↓reduceIte] at h
      have h1 : slotOf (β x) op k.val.2 = slotOf (β x) op k'.val.2 := by omega
      have h2 : (e : ℕ) = e' := by omega
      have hkk := EdLnk.eq_of_cons_eq hP (hslot (mem_supp_of_cons hP hop hc).1
        (mem_supp_of_cons hP hop hc').1 h1) (hc.trans hc'.symm)
      subst hkk
      rw [Fin.ext h2]
    · have : k'.cons ≠ x := fun h' => fst_ne_cons hP k' (hc'.trans h'.symm)
      simp only [hc, this, ↓reduceIte] at h
      omega
    · have : k.cons ≠ x := fun h' => fst_ne_cons hP k (hc.trans h'.symm)
      simp only [hc', this, ↓reduceIte] at h
      omega
    · have h3 : k.cons ≠ x := fun h' => fst_ne_cons hP k (hc.trans h'.symm)
      have h4 : k'.cons ≠ x := fun h' => fst_ne_cons hP k' (hc'.trans h'.symm)
      simp only [h3, h4, ↓reduceIte] at h
      have h1 : slotOf (β x) op k.val.2 = slotOf (β x) op k'.val.2 := by omega
      have h2 : (e : ℕ) = e' := by omega
      have hq := hslot (htr k hc) (htr k' hc') h1
      have hkk : k = k' := Subtype.ext (Prod.ext (hc.trans hc'.symm) hq)
      subst hkk
      rw [Fin.ext h2]
  · have := slotQ_lt (P := P) β x k.val.2
    have := lt_of_lt_of_le g'.isLt (gadLen_le _)
    simp only [locNum] at h
    split_ifs at h <;> omega
  · have := slotQ_lt (P := P) β x k'.val.2
    have := lt_of_lt_of_le g.isLt (gadLen_le _)
    simp only [locNum] at h
    split_ifs at h <;> omega
  · obtain rfl : j = x := hs
    obtain rfl : j' = j := hs'
    simp only [locNum, Nat.add_left_cancel_iff] at h
    rw [Fin.ext h]

/-- **A malignant set of two locations of an extended rectangle is a malignant pair** of the
count of `FTQCLean.FT.Threshold.PostSelC4.ExtPairs`, at their local numbers. -/
theorem lpair_locNum_of_isMal (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P) {x : L}
    {op : CSSTower.Op Q} (hop : P.lookup x = some op) {s s' : Site P} (hs : InExt x s)
    (hs' : InExt x s') (h : IsMal β x {s, s'}) :
    lpair (lkOp op) (lkB (β x) op) (locNum β x s) (locNum β x s') = true := by
  obtain ⟨p, m, kept, Ψ, hΨ, hf⟩ := h
  set φ' : Fault := if s' = s then 0 else Ψ s' with hφ'
  have hΨe : Ψ = Pi.single s (Ψ s) + Pi.single s' φ' := by
    funext t
    simp only [Pi.add_apply, Pi.single_apply, hφ']
    by_cases hts : t = s
    · subst hts
      by_cases h' : t = s'
      · subst h'
        simp
      · simp [h']
    · by_cases hts' : t = s'
      · subst hts'
        simp [hts]
      · have h0 : Ψ t = 0 := by
          by_contra hne
          rcases mem_insert.mp (hΨ t hne) with h | h
          · exact hts h
          · exact hts' (mem_singleton.mp h)
        simp [hts, hts', h0]
  have hd := dataAt_add β (dataAt_single β hP hH hop hs (Ψ s) p)
    (dataAt_single β hP hH hop hs' φ' p)
  rw [← hΨe] at hd
  have hl := lfail_of_dataAt β hop hd hf
  unfold lpair
  simp only [List.any_eq_true]
  exact ⟨p, by cases p <;> simp, _, List.mem_map.mpr ⟨picF p (Ψ s), mem_pfs _, rfl⟩, _,
    List.mem_map.mpr ⟨picF p φ', mem_pfs _, rfl⟩, hl⟩

/-- **No set of at most one location of an extended rectangle is malignant.** -/
theorem not_isMal_of_card_le_one (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P) {x : L}
    {T : Finset (Site P)} (hT : ∀ s ∈ T, InExt x s) (hc : T.card ≤ 1) : ¬IsMal β x T := by
  intro h
  by_cases hne : T.Nonempty
  · obtain ⟨t, ht⟩ := hne
    have hsub : T ⊆ {t, t} := fun u hu => by
      rw [Finset.card_le_one.mp hc u hu t ht]
      exact mem_insert_self _ _
    cases hop : P.lookup x with
    | none =>
      obtain ⟨p, m, kept, Ψ, -, hf⟩ := h
      simp [extFailAt, hop] at hf
    | some op =>
      obtain ⟨p, m, kept, Ψ, hΨ, hf⟩ := h
      have h2 := lpair_locNum_of_isMal β hP hH hop (hT t ht) (hT t ht)
        ⟨p, m, kept, Ψ, fun u hu => hsub (hΨ u hu), hf⟩
      rw [lpair_self (lKind_lkOp _ _) (locNum_lt β (hT t ht))] at h2
      exact Bool.false_ne_true h2
  · obtain ⟨p, m, kept, Ψ, hΨ, hf⟩ := h
    have h0 : Ψ = 0 := funext fun u => by
      by_contra hu
      exact hne ⟨u, hΨ u hu⟩
    rw [h0, extFailAt_zero] at hf
    exact Bool.false_ne_true hf

section Count

variable [Fintype Q] [Fintype L]

/-- The locations of the extended rectangle of `y`. -/
noncomputable def extSites (y : L) : Finset (Site P) :=
  univ.filter (InExt y)

theorem mem_extSites {y : L} {s : Site P} : s ∈ extSites y ↔ InExt y s := by
  classical
  simp [extSites]

open Classical in
/-- **A bad location has at least two faults** in its truncated extended rectangle. -/
theorem two_le_card_of_mem_badSet (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P)
    {Φ : Site P → Fault} {x : L} (hx : x ∈ badSet hP β Φ) :
    2 ≤ ((edWiring P hP).faultsIn (faultSupp Φ) x
      ((edWiring P hP).cutBy (fun y _ => IsBadRect β y) (faultSupp Φ) x)).card := by
  rcases (mem_badSet_iff hP β).mp hx with h | h
  · exact le_trans (by norm_num) (h.trans (card_filter_le _ _))
  · by_contra hc
    refine not_isMal_of_card_le_one β hP hH (fun s hs => ?_) (by omega) h
    exact inExt_of_inExRec hP (mem_filter.mp hs).2

open Classical in
/-- **The malignant pairs of the extended rectangle of `x`.** -/
noncomputable def malPairs (x : L) : Finset (Finset (Site P)) :=
  ((extSites x).powersetCard 2).filter (IsMal β x)

/-- **At most `1531` malignant pairs in an extended rectangle** (the count of the `CNOT`;
`546` for a wait, `128` for a preparation and `84` or `88` for a measurement). -/
theorem card_malPairs_le (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P) (x : L) :
    (malPairs (P := P) β x).card ≤ 1531 := by
  classical
  cases hop : P.lookup x with
  | none =>
    have : malPairs (P := P) β x = ∅ := filter_false_of_mem fun U _ ⟨p, m, kept, Ψ, _, hf⟩ => by
      simp [extFailAt, hop] at hf
    rw [this, card_empty]
    omega
  | some op =>
    let f : ℕ × ℕ → Finset (Site P) := fun q =>
      (extSites x).filter fun s => locNum β x s = q.1 ∨ locNum β x s = q.2
    have hf : ∀ {t t' : Site P}, InExt x t → InExt x t' → f (locNum β x t, locNum β x t') =
        {t, t'} := fun {t t'} ht ht' => by
      ext u
      simp only [f, mem_filter, mem_extSites, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hu, h1 | h1⟩
        · exact Or.inl (locNum_injOn β hP hH hop hu ht h1)
        · exact Or.inr (locNum_injOn β hP hH hop hu ht' h1)
      · rintro (rfl | rfl)
        · exact ⟨ht, Or.inl rfl⟩
        · exact ⟨ht', Or.inr rfl⟩
    have hc := card_lpair_le (lKind_lkOp (β x) op)
    have hmem : ∀ a b, a < 118 → b < 118 → a < b → lpair (lkOp op) (lkB (β x) op) a b = true →
        (a, b) ∈ ((Finset.range 118 ×ˢ Finset.range 118).filter fun q =>
          q.1 < q.2 ∧ lpair (lkOp op) (lkB (β x) op) q.1 q.2 = true) := fun a b ha hb hab hl => by
      rw [mem_filter, mem_product, mem_range, mem_range]
      exact ⟨⟨ha, hb⟩, hab, hl⟩
    generalize ((Finset.range 118 ×ˢ Finset.range 118).filter fun q =>
      q.1 < q.2 ∧ lpair (lkOp op) (lkB (β x) op) q.1 q.2 = true) = T at hc hmem
    refine le_trans ((card_le_card (t := T.image f) fun U hU => ?_).trans card_image_le) hc
    rw [malPairs, mem_filter, mem_powersetCard] at hU
    obtain ⟨⟨hsub, hcard⟩, hU2⟩ := hU
    obtain ⟨s, s', hss', rfl⟩ := card_eq_two.mp hcard
    have hs := mem_extSites.mp (hsub (mem_insert_self _ _))
    have hs' := mem_extSites.mp (hsub (mem_insert_of_mem (mem_singleton_self _)))
    have hne : locNum β x s ≠ locNum β x s' := fun h => hss' (locNum_injOn β hP hH hop hs hs' h)
    rw [mem_image]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨_, hmem _ _ (locNum_lt β hs) (locNum_lt β hs') hlt
        (lpair_locNum_of_isMal β hP hH hop hs hs' hU2), hf hs hs'⟩
    · exact ⟨_, hmem _ _ (locNum_lt β hs') (locNum_lt β hs) hlt
        (lpair_locNum_of_isMal β hP hH hop hs' hs (by rwa [pair_comm])),
        (hf hs' hs).trans (pair_comm _ _)⟩

open Classical in
/-- **The admissible sets of a bad location** (Procedure 14.1): the faults in the truncated
extended rectangle of a bad location `x` contain three locations of the extended rectangle of
`x` or a malignant pair of it. -/
theorem exists_mem_fam_of_mem_badSet (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P)
    {Φ : Site P → Fault} {x : L} (hx : x ∈ badSet hP β Φ) :
    ∃ U ∈ (extSites x).powersetCard 3 ∪ malPairs β x,
      U ⊆ (edWiring P hP).faultsIn (faultSupp Φ) x
        ((edWiring P hP).cutBy (fun y _ => IsBadRect β y) (faultSupp Φ) x) := by
  set S := (edWiring P hP).faultsIn (faultSupp Φ) x
    ((edWiring P hP).cutBy (fun y _ => IsBadRect β y) (faultSupp Φ) x) with hSdef
  have hS : ∀ s ∈ S, InExt x s := fun s hs => inExt_of_inExRec hP (mem_filter.mp hs).2
  by_cases h3 : 3 ≤ S.card
  · obtain ⟨U, hU, hc⟩ := exists_subset_card_eq h3
    refine ⟨U, mem_union_left _ (mem_powersetCard.mpr ⟨fun s hs => ?_, hc⟩), hU⟩
    exact mem_extSites.mpr (hS s (hU hs))
  · have h2 := two_le_card_of_mem_badSet β hP hH hx
    rw [← hSdef] at h2
    rcases (mem_badSet_iff hP β).mp hx with h | h
    · exact absurd (h.trans (card_filter_le _ _)) h3
    · refine ⟨S, mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨fun s hs => mem_extSites.mpr (hS s hs), by omega⟩, h⟩), subset_rfl⟩

end Count

end Tower

end PostSelC4.Compile
