/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BitCircuit

/-!
# The fault-tolerant simulation by the repetition code, as a bit circuit

This file constructs, for every `t`, the fault-tolerant simulation `FT(C)` (Gottesman,
Definition 10.6) of a bit circuit `C` (`FTQCLean.FT.Tower.BitCircuit`) by the repetition code of
length `n = 2 t + 1`, which corrects `t` bit flips, and shows that `FT(C)` is again a bit circuit
(`BitTower.ft`). Its locations are exactly the elementary locations of the gadgets: the
`DagExRec.Site`s of the wiring of `C`, the locations `a` of the EC gadget on every link and the
`n` locations of the gadget of every location of `C`. This is what makes the tower
`C_{k+1} = FT(C_k)` of Section 14.7 a tower of circuits of one kind.

## The gadgets

Every bit `q` of `C` becomes the block `(q, 0), …, (q, n - 1)`; a logical bit `b` is encoded as
`b … b`. Every register cell `c` becomes the `n` cells `(inl c, i)`, decoded by majority
(`BitTower.dec`), and every block `q` gets the `n` scratch cells `(inr q, i)` of its EC gadgets.

* **Transversal gadgets** (`BitTower.lift`, `BitTower.gadList`): the gadget of a location applies
  it on every slice `i`: a one-bit gate on every bit of the block, its classical input being the
  decoded register; a two-bit gate on the pairs `((a, i), (b, i))` (the transversal `CNOT`, or
  any two-bit map, which maps codewords `b … b` to codewords); the measurement of every bit of the
  block into the cells `(inl c, i)`.
* **EC gadget** (`BitTower.ecList`): measure the `n` bits of the block into the scratch cells,
  then apply to every bit the `X` controlled by "the recorded bit differs from the majority of the
  recorded bits". These are `2 n` elementary locations; the majority vote is classical processing.
* **`FT(C)`** (`BitTower.ftProg`): every location of `C` is replaced by its gadget followed by the
  EC gadgets of its outgoing links (a bit that is not used again gets no EC).

## Main definitions

* `BitTower.maj`, `BitTower.dec`, `BitTower.corr`: majority, decoding of the register, and the
  correction control of the EC gadget.
* `BitTower.lift`, `BitTower.gadList`, `BitTower.ecList`, `BitTower.ecsOf`, `BitTower.ftProg`.
* `BitTower.ecOut`: the output block of an EC gadget as a function of its input and its faults.
* `BitTower.ft`: `FT(C)` as a bit circuit.

## Main statements

* `BitTower.maj_eq_of_subset`: majority decodes a block with at most `t` wrong bits.
* `BitTower.slice_run_gadList`: the transversal gadget acts slice by slice.
* `BitTower.run_ecsOf_x_of_link`, `BitTower.run_ecsOf_x_of_not`: the EC gadgets act block by block.
* `BitTower.ecOut_ne_maj` (**ECRP**, positional form): the output of an EC gadget is the codeword
  of its majority vote, except at the positions of its faulty locations.
* `BitTower.recV_ne` (**ECCP**, positional form): the recorded bits are wrong only where the input
  is wrong or a measurement is faulty.
* `BitTower.nodup_ftProg`, `BitTower.mem_ftProg`: the locations of `FT(C)` are the sites, each
  exactly once.
* The gadget properties of Definitions 10.10–10.18 at the level of elementary locations, for every
  `t`, in the counting form of the book: `BitTower.ecrp` (ECRP), `BitTower.eccp` (ECCP),
  `BitTower.gpp` (GPP and GCP for one- and two-bit gates), `BitTower.pcp` (PPP and PCP),
  `BitTower.mcp` (MCP). The proof of Lemma 14.5 uses their positional forms.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.6, 10.7–10.12 (the gadget properties, here for the repetition code
and bit flips), Section 12.1 (repetition code), Definition 14.2.
-/

open Finset

namespace BitTower

/-! ### Majority decoding -/

section Majority

variable (t : ℕ)

/-- The majority of `2 t + 1` bits. -/
def maj (v : Fin (2 * t + 1) → Bool) : Bool :=
  decide (t + 1 ≤ (univ.filter fun i => v i = true).card)

variable {t}

/-- **Majority decoding** corrects `t` errors: if the bits differing from `b` lie in a set of at
most `t` positions, the majority is `b`. -/
theorem maj_eq_of_subset {v : Fin (2 * t + 1) → Bool} {b : Bool} {W : Finset (Fin (2 * t + 1))}
    (hW : ∀ i, v i ≠ b → i ∈ W) (hc : W.card ≤ t) : maj t v = b := by
  cases b with
  | false =>
    have hs : (univ.filter fun i => v i = true) ⊆ W := fun i hi =>
      hW i (by simp only [mem_filter, mem_univ, true_and] at hi; simp [hi])
    have := card_le_card hs
    simp only [maj, decide_eq_false_iff_not, not_le]
    omega
  | true =>
    have hs : (univ.filter fun i => ¬v i = true) ⊆ W := fun i hi =>
      hW i (by simpa using hi)
    have h1 := card_le_card hs
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * t + 1))))
      (fun i => v i = true)
    rw [card_univ, Fintype.card_fin] at h2
    simp only [maj, decide_eq_true_eq]
    omega

end Majority

/-! ### The transversal gadgets -/

section Gadgets

variable (t : ℕ) {Q K : Type}

/-- The decoded register: the majority of the `n` cells `(inl c, i)` of every cell `c`. -/
def dec (r : (K ⊕ Q) × Fin (2 * t + 1) → Bool) (c : K) : Bool :=
  maj t fun i => r (Sum.inl c, i)

/-- The control of the correction of the bit `i` of the block `q` by its EC gadget: the recorded
bit differs from the majority of the recorded bits. -/
def corr (q : Q) (i : Fin (2 * t + 1)) (r : (K ⊕ Q) × Fin (2 * t + 1) → Bool) : Bool :=
  xor (r (Sum.inr q, i)) (maj t fun j => r (Sum.inr q, j))

/-- **The transversal gadget** of a location, on the slice `i`. -/
def lift (i : Fin (2 * t + 1)) :
    Instr Q K → Instr (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))
  | .gate q f => .gate (q, i) fun r => f (dec t r)
  | .gate2 a b h g => .gate2 (a, i) (b, i) (fun he => h (Prod.ext_iff.mp he).1) g
  | .meas q c => .meas (q, i) (Sum.inl c, i)

/-- The slice `i` of a state of `FT(C)`: the bits `(q, i)` and the cells `(inl c, i)`. -/
def slice (i : Fin (2 * t + 1)) (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) :
    St Q K :=
  ⟨fun q => s.x (q, i), fun c => s.r (Sum.inl c, i)⟩

variable [DecidableEq Q] [DecidableEq K]

/-- One transversal location acts on its slice as the location, with the control evaluated on the
decoded register, and leaves the other slices alone. -/
theorem slice_apply_lift (ins : Instr Q K) (i j : Fin (2 * t + 1)) (o : Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) :
    slice t j ((lift t i ins).apply o s) =
      if j = i then ins.applyC o (dec t s.r) (slice t i s) else slice t j s := by
  split_ifs with h
  · subst h
    cases ins <;> cases o <;>
      · ext
        · simp [slice, lift, Instr.apply, Instr.applyC, Instr.qact, Instr.qfault,
            Function.update_apply]
        · simp [slice, lift, Instr.apply, Instr.applyC, Instr.ract, Instr.rfault,
            Function.update_apply]
  · cases ins <;> cases o <;>
      · ext
        · simp [slice, lift, Instr.apply, Instr.applyC, Instr.qact, Instr.qfault, h]
        · simp [slice, lift, Instr.apply, Instr.applyC, Instr.ract, Instr.rfault, h]

theorem apply_lift_r_inr (ins : Instr Q K) (i : Fin (2 * t + 1)) (o : Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) (q : Q) (j : Fin (2 * t + 1)) :
    ((lift t i ins).apply o s).r (Sum.inr q, j) = s.r (Sum.inr q, j) := by
  cases ins <;> cases o <;> simp [lift, Instr.apply, Instr.applyC, Instr.ract, Instr.rfault]

/-- The decoded register read by a transversal location is not changed by the transversal
gadget: only a measurement writes the register, and a measurement reads no register. -/
theorem applyC_dec_apply_lift (ins : Instr Q K) (i : Fin (2 * t + 1)) (o o' : Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) :
    ins.applyC o' (dec t ((lift t i ins).apply o s).r) = ins.applyC o' (dec t s.r) := by
  funext s'
  cases ins <;> cases o <;> cases o' <;> rfl

/-- **The transversal gadget acts slice by slice**: after the transversal locations of the slices
`is`, the slice `j` has undergone the location (faulty or not as `F` says) when `j ∈ is`, with
the control evaluated on the decoded register before the gadget, and is unchanged otherwise. -/
theorem slice_run_gadList {L' : Type} (ins : Instr Q K) (site : Fin (2 * t + 1) → L')
    (F : L' → Option Fault) :
    ∀ (is : List (Fin (2 * t + 1))), is.Nodup →
      ∀ (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))),
        (∀ j, slice t j (run (is.map fun i => (site i, lift t i ins)) F s) =
          if j ∈ is then ins.applyC (F (site j)) (dec t s.r) (slice t j s)
          else slice t j s) ∧
        ∀ q j, (run (is.map fun i => (site i, lift t i ins)) F s).r (Sum.inr q, j) =
          s.r (Sum.inr q, j)
  | [], _, s => ⟨fun j => by simp, fun _ _ => rfl⟩
  | i :: is, hnd, s => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ih1, ih2⟩ := slice_run_gadList ins site F is hnd.2 ((lift t i ins).apply (F (site i)) s)
    rw [List.map_cons, run_cons]
    refine ⟨fun j => ?_, fun q j => by rw [ih2, apply_lift_r_inr]⟩
    rw [ih1 j, applyC_dec_apply_lift, slice_apply_lift]
    by_cases hj : j ∈ is
    · have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
      simp [hj, hji]
    · by_cases hji : j = i
      · subst hji
        simp [hj]
      · simp [hj, hji]

end Gadgets

/-! ### The EC gadget -/

section EC

variable (t : ℕ) {Q K L' : Type} [DecidableEq Q] [DecidableEq K]

/-- The instructions acting on the blocks and cells of `FT(C)`. -/
abbrev FInstr' (Q K : Type) : Type :=
  Instr (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))

/-- The bit left by a measurement location (faulty or not) on a bit of value `b`. -/
def fx (o : Option Fault) (b : Bool) : Bool :=
  match o with
  | some w => w.1
  | none => b

/-- The bit recorded by a measurement location (faulty or not) on a bit of value `b`. -/
def fr (o : Option Fault) (b : Bool) : Bool :=
  match o with
  | some w => w.2
  | none => b

/-- The measurement phase of the EC gadget: the bits `(q, i)` are measured into the scratch cells
`(inr q, i)` by the locations `sm i`. -/
def measPhase (q : Q) (sm : Fin (2 * t + 1) → L') (is : List (Fin (2 * t + 1))) :
    List (L' × Instr (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) :=
  is.map fun i => (sm i, .meas (q, i) (Sum.inr q, i))

/-- The correction phase of the EC gadget: the bit `(q, i)` is flipped by the location `sc i`
when its recorded bit differs from the majority. -/
def corrPhase (q : Q) (sc : Fin (2 * t + 1) → L') (is : List (Fin (2 * t + 1))) :
    List (L' × Instr (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) :=
  is.map fun i => (sc i, .gate (q, i) fun r b => xor b (corr t q i r))

theorem meas_apply_x (q : Q) (i : Fin (2 * t + 1)) (o : Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) (q' : Q) (j : Fin (2 * t + 1)) :
    ((Instr.meas (q, i) (Sum.inr q, i) : FInstr' t Q K).apply o s).x (q', j) =
      if q' = q ∧ j = i then fx o (s.x (q, i)) else s.x (q', j) := by
  by_cases h : q' = q ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    cases o <;> simp [Instr.apply, Instr.applyC, Instr.qact, Instr.qfault, fx]
  · have h' : (q', j) ≠ (q, i) := fun he => h (Prod.ext_iff.mp he)
    cases o <;> simp [Instr.apply, Instr.applyC, Instr.qact, Instr.qfault, h, h']

theorem meas_apply_r_inr (q : Q) (i : Fin (2 * t + 1)) (o : Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) (q' : Q) (j : Fin (2 * t + 1)) :
    ((Instr.meas (q, i) (Sum.inr q, i) : FInstr' t Q K).apply o s).r (Sum.inr q', j) =
      if q' = q ∧ j = i then fr o (s.x (q, i)) else s.r (Sum.inr q', j) := by
  by_cases h : q' = q ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    cases o <;> simp [Instr.apply, Instr.applyC, Instr.ract, Instr.rfault, fr]
  · have h' : ((Sum.inr q', j) : (K ⊕ Q) × Fin (2 * t + 1)) ≠ (Sum.inr q, i) := fun he =>
      h (by simpa using he)
    cases o <;> simp [Instr.apply, Instr.applyC, Instr.ract, Instr.rfault, h, h']

theorem meas_apply_r_inl (q : Q) (i : Fin (2 * t + 1)) (o : Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) (c : K) (j : Fin (2 * t + 1)) :
    ((Instr.meas (q, i) (Sum.inr q, i) : FInstr' t Q K).apply o s).r (Sum.inl c, j) =
      s.r (Sum.inl c, j) := by
  cases o <;> simp [Instr.apply, Instr.applyC, Instr.ract, Instr.rfault]

theorem run_measPhase (q : Q) (sm : Fin (2 * t + 1) → L') (F : L' → Option Fault) :
    ∀ (is : List (Fin (2 * t + 1))), is.Nodup →
      ∀ (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))),
        (∀ q' j, (run (measPhase t (K := K) q sm is) F s).x (q', j) =
          if q' = q ∧ j ∈ is then fx (F (sm j)) (s.x (q, j)) else s.x (q', j)) ∧
        (∀ q' j, (run (measPhase t (K := K) q sm is) F s).r (Sum.inr q', j) =
          if q' = q ∧ j ∈ is then fr (F (sm j)) (s.x (q, j)) else s.r (Sum.inr q', j)) ∧
        (∀ c j, (run (measPhase t q sm is) F s).r (Sum.inl c, j) = s.r (Sum.inl c, j))
  | [], _, s => ⟨fun _ _ => by simp [measPhase], fun _ _ => by simp [measPhase],
      fun _ _ => rfl⟩
  | i :: is, hnd, s => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ih1, ih2, ih3⟩ := run_measPhase q sm F is hnd.2
      ((Instr.meas (q, i) (Sum.inr q, i) : FInstr' t Q K).apply (F (sm i)) s)
    simp only [measPhase, List.map_cons, run_cons] at ih1 ih2 ih3 ⊢
    refine ⟨fun q' j => ?_, fun q' j => ?_, fun c j => by rw [ih3, meas_apply_r_inl]⟩
    · rw [ih1, meas_apply_x, meas_apply_x]
      by_cases hj : j ∈ is
      · have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
        by_cases hq : q' = q <;> simp [hj, hji, hq]
      · by_cases hji : j = i
        · subst hji
          by_cases hq : q' = q <;> simp [hj, hq]
        · by_cases hq : q' = q <;> simp [hj, hji, hq]
    · rw [ih2, meas_apply_x, meas_apply_r_inr]
      by_cases hj : j ∈ is
      · have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
        by_cases hq : q' = q <;> simp [hj, hji, hq]
      · by_cases hji : j = i
        · subst hji
          by_cases hq : q' = q <;> simp [hj, hq]
        · by_cases hq : q' = q <;> simp [hj, hji, hq]

theorem gate_apply_x (q : Q) (i : Fin (2 * t + 1))
    (f : ((K ⊕ Q) × Fin (2 * t + 1) → Bool) → Bool → Bool) (o : Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) (q' : Q) (j : Fin (2 * t + 1)) :
    ((Instr.gate (q, i) f : FInstr' t Q K).apply o s).x (q', j) =
      if q' = q ∧ j = i then fx o (f s.r (s.x (q, i))) else s.x (q', j) := by
  by_cases h : q' = q ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    cases o <;> simp [Instr.apply, Instr.applyC, Instr.qact, Instr.qfault, fx]
  · have h' : (q', j) ≠ (q, i) := fun he => h (Prod.ext_iff.mp he)
    cases o <;> simp [Instr.apply, Instr.applyC, Instr.qact, Instr.qfault, h, h']

theorem gate_apply_r (q : Q) (i : Fin (2 * t + 1))
    (f : ((K ⊕ Q) × Fin (2 * t + 1) → Bool) → Bool → Bool) (o : Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) :
    ((Instr.gate (q, i) f : FInstr' t Q K).apply o s).r = s.r := by
  cases o <;> rfl

theorem run_corrPhase (q : Q) (sc : Fin (2 * t + 1) → L') (F : L' → Option Fault) :
    ∀ (is : List (Fin (2 * t + 1))), is.Nodup →
      ∀ (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))),
        (∀ q' j, (run (corrPhase t (K := K) q sc is) F s).x (q', j) =
          if q' = q ∧ j ∈ is then fx (F (sc j)) (xor (s.x (q, j)) (corr t q j s.r))
          else s.x (q', j)) ∧
        (run (corrPhase t q sc is) F s).r = s.r
  | [], _, s => ⟨fun _ _ => by simp [corrPhase], rfl⟩
  | i :: is, hnd, s => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ih1, ih2⟩ := run_corrPhase q sc F is hnd.2
      ((Instr.gate (q, i) (fun r b => xor b (corr t q i r)) : FInstr' t Q K).apply
        (F (sc i)) s)
    simp only [corrPhase, List.map_cons, run_cons] at ih1 ih2 ⊢
    refine ⟨fun q' j => ?_, ih2.trans (gate_apply_r (t := t) (K := K) q i _ _ s)⟩
    rw [ih1, gate_apply_x, gate_apply_x, gate_apply_r]
    by_cases hj : j ∈ is
    · have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
      by_cases hq : q' = q <;> simp [hj, hji, hq]
    · by_cases hji : j = i
      · subst hji
        by_cases hq : q' = q <;> simp [hj, hq]
      · by_cases hq : q' = q <;> simp [hj, hji, hq]

variable {t}

/-- The bits recorded by the measurement phase of an EC gadget on the input block `v`. -/
def recV (F : L' → Option Fault) (sm : Fin (2 * t + 1) → L') (v : Fin (2 * t + 1) → Bool)
    (i : Fin (2 * t + 1)) : Bool :=
  fr (F (sm i)) (v i)

/-- **The output of the EC gadget** on the input block `v`, with the measurement locations `sm`
and the correction locations `sc`. -/
def ecOut (F : L' → Option Fault) (sm sc : Fin (2 * t + 1) → L') (v : Fin (2 * t + 1) → Bool)
    (i : Fin (2 * t + 1)) : Bool :=
  fx (F (sc i)) (xor (fx (F (sm i)) (v i)) (xor (recV F sm v i) (maj t (recV F sm v))))

/-- **ECRP for the repetition code, positional form**: the output of the EC gadget is the codeword
of the majority of its recorded bits, except at the positions `i` whose measurement or correction
location is faulty. -/
theorem ecOut_ne_maj {F : L' → Option Fault} {sm sc : Fin (2 * t + 1) → L'}
    {v : Fin (2 * t + 1) → Bool} {i : Fin (2 * t + 1)}
    (h : ecOut F sm sc v i ≠ maj t (recV F sm v)) : F (sm i) ≠ none ∨ F (sc i) ≠ none := by
  by_contra hc
  simp only [not_or, not_not] at hc
  apply h
  simp [ecOut, recV, fx, fr, hc.1, hc.2]

/-- **ECCP for the repetition code, positional form**: a recorded bit differs from `b` only where
the input differs from `b` or the measurement location is faulty. -/
theorem recV_ne {F : L' → Option Fault} {sm : Fin (2 * t + 1) → L'} {v : Fin (2 * t + 1) → Bool}
    {i : Fin (2 * t + 1)} {b : Bool} (h : recV F sm v i ≠ b) : F (sm i) ≠ none ∨ v i ≠ b := by
  by_contra hc
  simp only [not_or, not_not] at hc
  apply h
  simp [recV, fr, hc.1, hc.2]

end EC

/-! ### The fault-tolerant simulation -/

section FT

variable (t : ℕ) {Q K L : Type} [DecidableEq Q] [DecidableEq K] [DecidableEq L]

/-- The locations of an EC gadget: `n` measurements and `n` corrections. -/
abbrev ECLoc : Type :=
  Fin (2 * t + 1) ⊕ Fin (2 * t + 1)

/-- **The locations of `FT(C)`**: the location `a` of the EC gadget of every link, and the `n`
locations of the gadget of every location of `C` (`DagExRec.Site`). -/
abbrev Site (P : List (L × Instr Q K)) : Type :=
  DagExRec.Site (Loc := L) (Link P) (ECLoc t) (fun _ => Fin (2 * t + 1))

/-- The instructions of `FT(C)`. -/
abbrev FInstr (Q K : Type) : Type :=
  FInstr' t Q K

variable (P : List (L × Instr Q K))

/-- **The gadget of the location `l`**: the transversal location, slice by slice. -/
def gadList (l : L) (ins : Instr Q K) : List (Site t P × FInstr t Q K) :=
  (List.finRange (2 * t + 1)).map fun i => (DagExRec.Site.gad l i, lift t i ins)

/-- **The EC gadget of the link `k`**: measurement of the block into its scratch cells, then the
correction of every bit that disagrees with the majority. -/
def ecList (k : Link P) : List (Site t P × FInstr t Q K) :=
  measPhase t k.val.2 (fun i => DagExRec.Site.ec k (Sum.inl i)) (List.finRange (2 * t + 1)) ++
    corrPhase t k.val.2 (fun i => DagExRec.Site.ec k (Sum.inr i)) (List.finRange (2 * t + 1))

/-- The EC gadgets of the outgoing links of the location `l`, on its bits `qs`. -/
def ecsOf (l : L) (qs : List Q) : List (Site t P × FInstr t Q K) :=
  qs.flatMap fun q => if h : IsLink P (l, q) then ecList t P ⟨(l, q), h⟩ else []

/-- **The program of `FT(C)`** (Gottesman, Definition 10.6): every location is replaced by its
gadget followed by the EC gadgets of its outgoing links. -/
def ftProg : List (Site t P × FInstr t Q K) :=
  P.flatMap fun x => gadList t P x.1 x.2 ++ ecsOf t P x.1 x.2.supp

/-- The measurement locations of the EC gadget of the link `k`. -/
abbrev smOf (k : Link P) (i : Fin (2 * t + 1)) : Site t P :=
  DagExRec.Site.ec k (Sum.inl i)

/-- The correction locations of the EC gadget of the link `k`. -/
abbrev scOf (k : Link P) (i : Fin (2 * t + 1)) : Site t P :=
  DagExRec.Site.ec k (Sum.inr i)

variable {t P}

/-- **The run of an EC gadget**: it replaces its block `v` by `ecOut`, and leaves the other bits
and the cells `(inl c, i)` alone. -/
theorem run_ecList (k : Link P) (F : Site t P → Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) :
    (∀ q' j, (run (ecList t P k) F s).x (q', j) =
      if q' = k.val.2 then ecOut F (smOf t P k) (scOf t P k) (fun i => s.x (k.val.2, i)) j
      else s.x (q', j)) ∧
    ∀ c j, (run (ecList t P k) F s).r (Sum.inl c, j) = s.r (Sum.inl c, j) := by
  rw [ecList, run_append]
  obtain ⟨m1, m2, m3⟩ := run_measPhase t (K := K) k.val.2 (smOf t P k) F _
    (List.nodup_finRange _) s
  obtain ⟨c1, c2⟩ := run_corrPhase t (K := K) k.val.2 (scOf t P k) F _ (List.nodup_finRange _)
    (run (measPhase t k.val.2 (smOf t P k) (List.finRange (2 * t + 1))) F s)
  refine ⟨fun q' j => ?_, fun c j => by rw [c2, m3]⟩
  rw [c1]
  by_cases hq : q' = k.val.2
  · subst hq
    simp only [List.mem_finRange, and_true, ↓reduceIte]
    rw [m1]
    simp only [List.mem_finRange, and_self, ↓reduceIte, corr, m2]
    rfl
  · simp [hq, m1]

omit [DecidableEq K] in
theorem ecsOf_cons (l : L) (q₀ : Q) (qs : List Q) :
    ecsOf t P l (q₀ :: qs) =
      (if h : IsLink P (l, q₀) then ecList t P ⟨(l, q₀), h⟩ else []) ++ ecsOf t P l qs :=
  rfl

/-- The EC gadgets of a location act on the blocks of its outgoing links. -/
theorem run_ecsOf (l : L) (F : Site t P → Option Fault) :
    ∀ (qs : List Q), qs.Nodup → ∀ (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))),
      (∀ q' j, ∀ (h : IsLink P (l, q')), q' ∈ qs →
        (run (ecsOf t P l qs) F s).x (q', j) =
          ecOut F (smOf t P ⟨(l, q'), h⟩) (scOf t P ⟨(l, q'), h⟩) (fun i => s.x (q', i)) j) ∧
      (∀ q' j, (q' ∉ qs ∨ ¬IsLink P (l, q')) → (run (ecsOf t P l qs) F s).x (q', j) = s.x (q', j))
        ∧ ∀ c j, (run (ecsOf t P l qs) F s).r (Sum.inl c, j) = s.r (Sum.inl c, j)
  | [], _, s => ⟨fun _ _ _ h => by simp at h, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | q₀ :: qs, hnd, s => by
    rw [List.nodup_cons] at hnd
    rw [ecsOf_cons, run_append]
    set s₁ := run (if h : IsLink P (l, q₀) then ecList t P ⟨(l, q₀), h⟩ else []) F s
    have hs₁ : (∀ q' j, q' ≠ q₀ ∨ ¬IsLink P (l, q₀) → s₁.x (q', j) = s.x (q', j)) ∧
        (∀ j (h : IsLink P (l, q₀)), s₁.x (q₀, j) =
          ecOut F (smOf t P ⟨(l, q₀), h⟩) (scOf t P ⟨(l, q₀), h⟩) (fun i => s.x (q₀, i)) j) ∧
        ∀ c j, s₁.r (Sum.inl c, j) = s.r (Sum.inl c, j) := by
      by_cases hl : IsLink P (l, q₀)
      · have hs : s₁ = run (ecList t P ⟨(l, q₀), hl⟩) F s := by simp [s₁, hl]
        obtain ⟨e1, e2⟩ := run_ecList (t := t) (P := P) ⟨(l, q₀), hl⟩ F s
        refine ⟨fun q' j h => ?_, fun j _ => ?_, fun c j => by rw [hs, e2]⟩
        · rw [hs, e1]
          have : q' ≠ q₀ := h.resolve_right (not_not.mpr hl)
          simp [this]
        · rw [hs, e1]
          simp
      · have hs : s₁ = s := by simp [s₁, hl]
        exact ⟨fun _ _ _ => by rw [hs], fun _ h => absurd h hl, fun _ _ => by rw [hs]⟩
    obtain ⟨ih1, ih2, ih3⟩ := run_ecsOf l F qs hnd.2 s₁
    refine ⟨fun q' j h hq => ?_, fun q' j h => ?_, fun c j => by rw [ih3, hs₁.2.2]⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · rw [ih2 _ _ (Or.inl hnd.1), hs₁.2.1 j h]
      · have hne : q' ≠ q₀ := fun he => hnd.1 (he ▸ hq)
        rw [ih1 q' j h hq]
        congr 1
        funext i
        exact hs₁.1 q' i (Or.inl hne)
    · have h' : q' ∉ qs ∨ ¬IsLink P (l, q') := by
        rcases h with h | h
        · exact Or.inl fun hm => h (List.mem_cons_of_mem _ hm)
        · exact Or.inr h
      rw [ih2 q' j h', hs₁.1 q' j ?_]
      rcases h with h | h
      · exact Or.inl fun he => h (he ▸ List.mem_cons_self)
      · by_cases he : q' = q₀
        · exact Or.inr (he ▸ h)
        · exact Or.inl he

/-! ### The locations of `FT(C)` are its sites, each exactly once -/

variable (t P) in
/-- The location of `C` whose exRec part a site is: the producer of the link of an EC location,
the location of a gadget location. -/
def owner : Site t P → L
  | Sum.inl (k, _) => k.val.1
  | Sum.inr ⟨j, _⟩ => j

omit [DecidableEq K] in
theorem ecList_fst (k : Link P) : (ecList t P k).map Prod.fst =
    (List.finRange (2 * t + 1)).map (fun i => (DagExRec.Site.ec k (Sum.inl i) : Site t P)) ++
      (List.finRange (2 * t + 1)).map fun i => (DagExRec.Site.ec k (Sum.inr i) : Site t P) := by
  simp [ecList, measPhase, corrPhase, Function.comp_def]

omit [DecidableEq K] in
theorem nodup_ecList (k : Link P) : ((ecList t P k).map Prod.fst).Nodup := by
  rw [ecList_fst, List.nodup_append]
  refine ⟨(List.nodup_finRange _).map fun i i' h => ?_, (List.nodup_finRange _).map
    fun i i' h => ?_, fun a ha b hb => ?_⟩
  · simpa [DagExRec.Site.ec] using h
  · simpa [DagExRec.Site.ec] using h
  · simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨i', rfl⟩ := hb
    simp [DagExRec.Site.ec]

omit [DecidableEq K] in
theorem mem_ecList {k : Link P} {s : Site t P} (h : s ∈ (ecList t P k).map Prod.fst) :
    ∃ a, s = DagExRec.Site.ec k a := by
  rw [ecList_fst, List.mem_append] at h
  simp only [List.mem_map, List.mem_finRange, true_and] at h
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

omit [DecidableEq K] in
theorem mem_ecsOf {l : L} {qs : List Q} {s : Site t P}
    (h : s ∈ (ecsOf t P l qs).map Prod.fst) :
    ∃ (k : Link P) (a : ECLoc t), k.val.1 = l ∧ k.val.2 ∈ qs ∧ s = DagExRec.Site.ec k a := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
  by_cases hl : IsLink P (l, q)
  · rw [dite_eq_left hl] at hy
    obtain ⟨a, ha⟩ := mem_ecList (List.mem_map.mpr ⟨y, hy, rfl⟩)
    exact ⟨⟨(l, q), hl⟩, a, rfl, hq, ha⟩
  · rw [dite_eq_right hl] at hy
    simp at hy

omit [DecidableEq K] in
theorem mem_dite_ecList {l : L} {q : Q} {s : Site t P}
    (h : s ∈ (if h : IsLink P (l, q) then ecList t P ⟨(l, q), h⟩ else []).map Prod.fst) :
    ∃ (k : Link P) (a : ECLoc t), k.val = (l, q) ∧ s = DagExRec.Site.ec k a := by
  by_cases hl : IsLink P (l, q)
  · rw [dite_eq_left hl] at h
    obtain ⟨a, ha⟩ := mem_ecList h
    exact ⟨_, a, rfl, ha⟩
  · rw [dite_eq_right hl] at h
    simp at h

omit [DecidableEq K] in
theorem nodup_ecsOf (l : L) {qs : List Q} (hqs : qs.Nodup) :
    ((ecsOf t P l qs).map Prod.fst).Nodup := by
  rw [ecsOf, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun q _ => ?_, (List.Nodup.pairwise_of_forall_ne hqs fun q _ q' _ hne => ?_)⟩
  · by_cases hl : IsLink P (l, q)
    · rw [dite_eq_left hl]
      exact nodup_ecList _
    · rw [dite_eq_right hl]
      simp
  · intro s hs hs'
    obtain ⟨k, c, hk, rfl⟩ := mem_dite_ecList hs
    obtain ⟨k', c', hk', he⟩ := mem_dite_ecList hs'
    have := (DagExRec.Site.ec_injective2 he).1
    subst this
    exact hne ((congrArg Prod.snd hk).symm.trans (congrArg Prod.snd hk'))

omit [DecidableEq K] in
theorem nodup_block (x : L × Instr Q K) :
    ((gadList t P x.1 x.2 ++ ecsOf t P x.1 x.2.supp).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, nodup_ecsOf x.1 x.2.supp_nodup, fun a ha b hb => ?_⟩
  · rw [gadList, List.map_map]
    exact (List.nodup_finRange _).map fun i i' h => DagExRec.Site.gad_injective x.1 h
  · obtain ⟨k, c, -, -, rfl⟩ := mem_ecsOf hb
    simp only [gadList, List.map_map, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply] at ha
    obtain ⟨i, rfl⟩ := ha
    exact (DagExRec.Site.ec_ne_gad (Lg := fun _ : L => Fin (2 * t + 1)) k c x.1 i).symm

omit [DecidableEq K] in
theorem owner_of_mem_block {x : L × Instr Q K} {s : Site t P}
    (h : s ∈ (gadList t P x.1 x.2 ++ ecsOf t P x.1 x.2.supp).map Prod.fst) :
    owner t P s = x.1 := by
  rw [List.map_append, List.mem_append] at h
  rcases h with h | h
  · simp only [gadList, List.map_map, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply] at h
    obtain ⟨i, rfl⟩ := h
    rfl
  · obtain ⟨k, a, hk, -, rfl⟩ := mem_ecsOf h
    exact hk

omit [DecidableEq K] in
/-- **The locations of `FT(C)` are pairwise distinct.** -/
theorem nodup_ftProg (hP : (P.map Prod.fst).Nodup) : ((ftProg t P).map Prod.fst).Nodup := by
  rw [ftProg, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => nodup_block x, ?_⟩
  have hpw : P.Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp hP
  refine hpw.imp fun {x y} hne s hs hs' => hne ?_
  rw [← owner_of_mem_block hs, ← owner_of_mem_block hs']

omit [DecidableEq K] in
/-- **Every site is a location of `FT(C)`**: the gadget of every location of `C` and the EC
gadget of every link occur in `FT(C)`. -/
theorem mem_ftProg (hc : ∀ l : L, l ∈ P.map Prod.fst) (s : Site t P) :
    s ∈ (ftProg t P).map Prod.fst := by
  rw [ftProg, List.map_flatMap, List.mem_flatMap]
  rcases s with ⟨k, a⟩ | ⟨j, i⟩
  · obtain ⟨ins, hmem, hq⟩ := exists_of_mem_outs k.property.1
    refine ⟨(k.val.1, ins), hmem, ?_⟩
    rw [List.map_append, List.mem_append]
    refine Or.inr (List.mem_map.mpr ?_)
    have hk : IsLink P (k.val.1, k.val.2) := k.property
    have hmem' : (ecList t P k).map Prod.fst ⊆ (ecsOf t P k.val.1 ins.supp).map Prod.fst := by
      intro s hs
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
      refine List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨k.val.2, hq, ?_⟩, rfl⟩
      rw [dite_eq_left hk]
      exact hy
    have hs : (Sum.inl (k, a) : Site t P) ∈ (ecList t P k).map Prod.fst := by
      rw [ecList_fst, List.mem_append]
      rcases a with i | i
      · exact Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
    exact List.mem_map.mp (hmem' hs)
  · obtain ⟨⟨j', ins⟩, hmem, hj⟩ := List.mem_map.mp (hc j)
    simp only at hj
    subst hj
    refine ⟨(j', ins), hmem, ?_⟩
    rw [List.map_append, List.mem_append]
    refine Or.inl ?_
    simp only [gadList, List.map_map, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply]
    exact ⟨i, rfl⟩

end FT

/-! ### `FT(C)` as a bit circuit -/

variable (t : ℕ) {Out : Type}

/-- **The fault-tolerant simulation `FT(C)` as a bit circuit** (Gottesman, Definition 10.6, with
the repetition code of length `2 t + 1`): bits `Q × Fin n`, register `(K ⊕ Q) × Fin n`, the sites
of the wiring of `C` as locations, and the readout of `C` applied to the majority-decoded
register. -/
def ft (C : BitCircuit Out) : BitCircuit Out where
  Q := C.Q × Fin (2 * t + 1)
  K := (C.K ⊕ C.Q) × Fin (2 * t + 1)
  L := Site t C.prog
  prog := ftProg t C.prog
  nodup := nodup_ftProg C.nodup
  complete := mem_ftProg C.complete
  readout r := C.readout (dec t r)

@[simp]
theorem ft_prog (C : BitCircuit Out) : (ft t C).prog = ftProg t C.prog := rfl

theorem ft_readout (C : BitCircuit Out) (r : (C.K ⊕ C.Q) × Fin (2 * t + 1) → Bool) :
    (ft t C).readout r = C.readout (dec t r) := rfl

/-! ### The gadget properties of Definitions 10.10–10.18 for the repetition code -/

section Properties

variable {t : ℕ} {Q K L' : Type} [DecidableEq Q] [DecidableEq K]

/-- The number of bits of a block that differ from the codeword `b … b`. -/
def blockErr (v : Fin (2 * t + 1) → Bool) (b : Bool) : ℕ :=
  (univ.filter fun i => v i ≠ b).card

/-- The number of positions of an EC gadget whose measurement or correction location is faulty. -/
def ecFaults (F : L' → Option Fault) (sm sc : Fin (2 * t + 1) → L') : ℕ :=
  (univ.filter fun i => F (sm i) ≠ none ∨ F (sc i) ≠ none).card

/-- The number of faulty locations of a transversal gadget. -/
def gadFaults (F : L' → Option Fault) (site : Fin (2 * t + 1) → L') : ℕ :=
  (univ.filter fun i => F (site i) ≠ none).card

/-- **ECRP** (Gottesman, Definition 10.17) for the EC gadget of the repetition code: whatever its
input, the output is within the number of faulty positions of the codeword of its majority
vote. -/
theorem ecrp (F : L' → Option Fault) (sm sc : Fin (2 * t + 1) → L') (v : Fin (2 * t + 1) → Bool) :
    blockErr (ecOut F sm sc v) (maj t (recV F sm v)) ≤ ecFaults F sm sc :=
  card_le_card fun _i hi => mem_filter.mpr ⟨mem_univ _, ecOut_ne_maj (mem_filter.mp hi).2⟩

/-- **ECCP** (Gottesman, Definition 10.18) for the EC gadget of the repetition code: if the input
has `r` errors with respect to `b … b` and `r + s ≤ t`, `s` the number of faulty positions, the
majority vote is `b`, and the output has at most `s` errors and still decodes to `b`. -/
theorem eccp {F : L' → Option Fault} {sm sc : Fin (2 * t + 1) → L'} {v : Fin (2 * t + 1) → Bool}
    {b : Bool} (h : blockErr v b + ecFaults F sm sc ≤ t) :
    maj t (recV F sm v) = b ∧ blockErr (ecOut F sm sc v) b ≤ ecFaults F sm sc ∧
      maj t (ecOut F sm sc v) = b := by
  have hm : maj t (recV F sm v) = b := by
    refine maj_eq_of_subset (W := (univ.filter fun i => v i ≠ b) ∪
      univ.filter fun i => F (sm i) ≠ none ∨ F (sc i) ≠ none) (fun i hi => ?_)
      ((card_union_le _ _).trans h)
    rcases recV_ne hi with h1 | h1
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inl h1⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
  have he : blockErr (ecOut F sm sc v) b ≤ ecFaults F sm sc := hm ▸ ecrp F sm sc v
  exact ⟨hm, he, maj_eq_of_subset (W := univ.filter fun i => ecOut F sm sc v i ≠ b)
    (fun i hi => mem_filter.mpr ⟨mem_univ _, hi⟩) (he.trans (by omega))⟩

/-- The transversal gadget acts on every slice as the location, with the decoded register. -/
theorem slice_run_gadget (ins : Instr Q K) (site : Fin (2 * t + 1) → L') (F : L' → Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) (i : Fin (2 * t + 1)) :
    slice t i (run ((List.finRange (2 * t + 1)).map fun i => (site i, lift t i ins)) F s) =
      ins.applyC (F (site i)) (dec t s.r) (slice t i s) := by
  rw [(slice_run_gadList t ins site F _ (List.nodup_finRange _) s).1 i,
    ite_eq_left (List.mem_finRange i)]

/-- A slice of a transversal gadget whose location is not faulty and whose inputs are the bits
`x` outputs the ideal action on `x`. -/
theorem run_gadget_x_of_good {ins : Instr Q K} {site : Fin (2 * t + 1) → L'}
    {F : L' → Option Fault} {s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))}
    {i : Fin (2 * t + 1)} {x : Q → Bool} (hF : F (site i) = none)
    (hx : ∀ q' ∈ ins.supp, s.x (q', i) = x q') {q : Q} (hq : q ∈ ins.supp) :
    (run ((List.finRange (2 * t + 1)).map fun i => (site i, lift t i ins)) F s).x (q, i) =
      ins.qact (dec t s.r) x q := by
  have h := congrArg (fun s' => s'.x q) (slice_run_gadget ins site F s i)
  simp only [slice, hF] at h
  rw [h]
  exact Instr.qact_congr hq _ hx

/-- **GPP and GCP** (Gottesman, Definitions 10.10 and 10.11) for the transversal gadget of a
one- or two-bit gate: an output block differs from the codeword of the ideal output on at most
the sum of the errors of the input blocks and the number of faulty locations. In particular, when
this sum is at most `t`, the output decodes to the ideal output. -/
theorem gpp (ins : Instr Q K) (site : Fin (2 * t + 1) → L') (F : L' → Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) (x : Q → Bool) {q : Q}
    (hq : q ∈ ins.supp) :
    blockErr (fun i =>
        (run ((List.finRange (2 * t + 1)).map fun i => (site i, lift t i ins)) F s).x (q, i))
        (ins.qact (dec t s.r) x q) ≤
      ∑ q' ∈ ins.supp.toFinset, blockErr (fun i => s.x (q', i)) (x q') + gadFaults F site := by
  refine (card_le_card (t := (ins.supp.toFinset.biUnion fun q' =>
    univ.filter fun i => s.x (q', i) ≠ x q') ∪ univ.filter fun i => F (site i) ≠ none)
    fun i hi => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))
  have hi := (mem_filter.mp hi).2
  by_contra hn
  simp only [mem_union, mem_biUnion, List.mem_toFinset, mem_filter, mem_univ, true_and,
    not_or, not_exists, not_and, not_not] at hn
  exact hi (run_gadget_x_of_good hn.2 hn.1 hq)

/-- **PPP and PCP** (Gottesman, Definitions 10.13 and 10.14) for the transversal preparation:
whatever its input, the output block has at most as many errors as faulty locations. -/
theorem pcp (q : Q) (site : Fin (2 * t + 1) → L') (F : L' → Option Fault)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) :
    blockErr (fun i => (run ((List.finRange (2 * t + 1)).map fun i =>
        (site i, lift t i (Instr.prep q : Instr Q K))) F s).x (q, i)) false ≤
      gadFaults F site := by
  refine card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, fun hF => ?_⟩
  have hi := (mem_filter.mp hi).2
  have h := congrArg (fun s' => s'.x q) (slice_run_gadget (Instr.prep q : Instr Q K) site F s i)
  simp only [slice, hF] at h hi
  rw [h] at hi
  simp [Instr.prep, Instr.applyC, Instr.qact] at hi

/-- **MCP** (Gottesman, Definition 10.15) for the transversal measurement: if the input block has
`r` errors with respect to `b … b` and `r + s ≤ t`, `s` the number of faulty locations, the
decoded outcome is `b`. -/
theorem mcp {q : Q} {c : K} {site : Fin (2 * t + 1) → L'} {F : L' → Option Fault}
    {s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))} {b : Bool}
    (h : blockErr (fun i => s.x (q, i)) b + gadFaults F site ≤ t) :
    dec t (run ((List.finRange (2 * t + 1)).map fun i =>
      (site i, lift t i (Instr.meas q c : Instr Q K))) F s).r c = b := by
  refine maj_eq_of_subset (W := (univ.filter fun i => s.x (q, i) ≠ b) ∪
    univ.filter fun i => F (site i) ≠ none) (fun i hi => ?_) ((card_union_le _ _).trans h)
  have hs := congrArg (fun s' => s'.r c) (slice_run_gadget (Instr.meas q c : Instr Q K) site F s i)
  simp only [slice] at hs
  rw [hs] at hi
  by_cases hF : F (site i) = none
  · rw [hF] at hi
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by
      simpa [Instr.applyC, Instr.ract, slice] using hi⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hF⟩)

end Properties

end BitTower
