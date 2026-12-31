/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MultiBlock
import FTQCLean.FT.GenericThreshold

/-!
# Level reduction for multi-block circuits

This file proves Gottesman's Lemma 14.5 and Theorem 14.6 (level reduction) for the fault-tolerant
simulation `FT(C)` of a circuit `C` on `m` code blocks with one- and two-block gates, by an
arbitrary located multi-block protocol in the Pauli-frame model, for any stabilizer code of
distance at least `2 t + 1`. The result is an instance of the library's interface
`LevelReduction`, so the threshold theorems of `FTQCLean.FT.Threshold.Threshold` and
`FTQCLean.FT.GenericThreshold` apply to it.

## The model

* **Circuit.** `C` prepares each of `m` blocks, applies `n` gates in sequence, each a one-block
  gate `MBGate.one g b` or a two-block gate `MBGate.two g b₁ b₂` (for instance a transversal
  `CNOT`), and measures each block. Its locations are `MBLoc m n` (the preparations, the gates,
  the measurements) and its links `MBCircuit.Link` (the output of every preparation and of every
  gate on every block it acts on); the consumer of a link is the next location acting on its
  block (`MBCircuit.wiring`). Waits need no location of their own: a block a gate does not act on
  keeps its link.
* **Protocol.** `PauliFrame.MBProtocol` extends a located one-block protocol
  (`PauliFrame.LocatedProtocol`) by located two-block gate gadgets with GPP and GCP for frame
  actions on pairs of frames.
* **Noisy `FT(C)`** (`MBProtocol.ftCircuit`): a realization confined to a fault path is a branch of
  every gadget with all faulty locations in it; its outcome is the tuple of the outcome flips of
  the `m` measurements with respect to the ideal outcomes on the same branch.
* **Noisy `C`** (`MBProtocol.logCircuit`): logical Pauli frames of the `m` blocks; a faulty
  location acts ideally and is followed by an arbitrary logical Pauli error on its output links
  (in the frame model this is Gottesman's noisy location, Section 14.4.3), a faulty measurement
  reports an arbitrary flip. Recording the faults as errors after the ideal action, rather than as
  the output frames themselves, is what makes the comparison work for entangled blocks: the
  difference between `FT(C)` and `C` is then carried by one fixed tuple of prepared logical
  frames through the whole circuit.
* **Determinism.** As for one block, the flips are meaningful outcomes when the ideal outcomes are
  deterministic (`MBProtocol.IsDeterministic`); this holds for every circuit when the preparation
  target is the code itself.

## Main definitions

* `PauliFrame.MBGate`, `PauliFrame.MBLoc`, `PauliFrame.MBCircuit.Link`,
  `PauliFrame.MBCircuit.wiring`: multi-block circuits.
* `PauliFrame.MBProtocol`: a located multi-block fault-tolerant protocol (Definition 10.5 with
  two-block gates).
* `PauliFrame.MBProtocol.ftCircuit`, `PauliFrame.MBProtocol.logCircuit`,
  `PauliFrame.MBProtocol.levelReduction`.
* `PauliFrame.idealMBProtocol`, `PauliFrame.cssCNOTProtocol`: located multi-block protocols for
  every stabilizer code and, with the transversal `CNOT`, for every CSS code.

## Main statements

* `PauliFrame.MBProtocol.opCorrect_of_good`: **Theorem 14.1** for the exRec of any gate of the
  circuit, one- or two-block, truncated as Procedure 14.1 decides.
* `PauliFrame.MBProtocol.exists_logFlip_eqBy` (**Lemma 14.5** for any criterion whose good exRecs
  are correct) and `PauliFrame.MBProtocol.exists_logFlip_eq` (Lemma 14.5 with Definition 14.4).
* `PauliFrame.MBProtocol.flip_eq_zero_of_good` (**Theorem 14.2** for multi-block circuits).
* `PauliFrame.MBProtocol.reduce_rate`, `PauliFrame.MBProtocol.levelReduces` (**Theorem 14.6**,
  eqs. (14.42), (14.49)).
* `PauliFrame.MBProtocol.statDist_out_le`, `PauliFrame.MBProtocol.statDist_out_le_thresholdRate`:
  one level of fault tolerance for multi-block circuits, also in threshold form (eq. (14.50)).
* `PauliFrame.MBCircuit.deg_gate`, `PauliFrame.MBProtocol.card_exRec_le`: a two-block gate exRec
  has four EC gadgets.
* `PauliFrame.idealMBProtocol_statDist_out_le`, `PauliFrame.cssCNOTProtocol_statDist_out_le`:
  the statements for explicit protocols (non-vacuity).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.2–14.6, Theorems 14.1, 14.2, Lemma 14.5, Procedure 14.1,
Theorem 14.6 and eqs. (14.42), (14.49), (14.50).
-/

open Finset DagExRec

namespace PauliFrame

/-- The point distribution at `a` on a finite type. -/
def pointDistOn {α : Type*} [DecidableEq α] (a x : α) : ℝ :=
  if x = a then 1 else 0

theorem isProbDist_pointDistOn {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    IsProbDist (pointDistOn a) where
  nonneg x := by
    unfold pointDistOn
    split_ifs <;> norm_num
  sum_eq_one := by simp [pointDistOn]

/-! ### Circuits on several code blocks -/

/-- A gate of a circuit on `m` code blocks: a one-block gate with label in `G₁` on the block `b`,
or a two-block gate with label in `G₂` on the distinct blocks `b₁` (first input) and `b₂`. -/
inductive MBGate (m : ℕ) (G₁ G₂ : Type*)
  | one (g : G₁) (b : Fin m)
  | two (g : G₂) (b₁ b₂ : Fin m) (h : b₁ ≠ b₂)

namespace MBGate

variable {m : ℕ} {G₁ G₂ : Type*}

/-- The gate acts on the block `b`. -/
def acts : MBGate m G₁ G₂ → Fin m → Bool
  | one _ b₀, b => decide (b = b₀)
  | two _ b₁ b₂ _, b => decide (b = b₁) || decide (b = b₂)

/-- The blocks the gate acts on. -/
def blocks (o : MBGate m G₁ G₂) : Finset (Fin m) :=
  univ.filter fun b => o.acts b = true

theorem mem_blocks {o : MBGate m G₁ G₂} {b : Fin m} : b ∈ o.blocks ↔ o.acts b = true := by
  simp [blocks]

theorem card_blocks_le (o : MBGate m G₁ G₂) : o.blocks.card ≤ 2 := by
  cases o with
  | one g b₀ =>
    refine (card_le_card (t := {b₀}) fun b hb => ?_).trans (by simp)
    simpa [mem_blocks, acts] using hb
  | two g b₁ b₂ h =>
    refine (card_le_card (t := {b₁, b₂}) fun b hb => ?_).trans (card_le_two)
    simpa [mem_blocks, acts] using hb

end MBGate

/-- The locations of a circuit on `m` blocks with `n` gates: the preparation of every block, the
gates, and the measurement of every block. -/
abbrev MBLoc (m n : ℕ) : Type :=
  Fin m ⊕ (Fin n ⊕ Fin m)

namespace MBLoc

variable {m n : ℕ}

/-- The preparation of the block `b`. -/
def prep (b : Fin m) : MBLoc m n := Sum.inl b

/-- The gate `i`. -/
def gate (i : Fin n) : MBLoc m n := Sum.inr (Sum.inl i)

/-- The measurement of the block `b`. -/
def meas (b : Fin m) : MBLoc m n := Sum.inr (Sum.inr b)

/-- The time step of a location: the preparations at `0`, the gate `i` at `i + 1`, the
measurements at `n + 1`. -/
def rk : MBLoc m n → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl i) => i.val + 1
  | Sum.inr (Sum.inr _) => n + 1

@[simp] theorem rk_prep (b : Fin m) : rk (prep b : MBLoc m n) = 0 := rfl

@[simp] theorem rk_gate (i : Fin n) : rk (gate i : MBLoc m n) = i.val + 1 := rfl

@[simp] theorem rk_meas (b : Fin m) : rk (meas b : MBLoc m n) = n + 1 := rfl

theorem rk_le (j : MBLoc m n) : rk j ≤ n + 1 := by
  rcases j with b | i | b
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ i.isLt.le
  · exact le_rfl

theorem card_eq : Fintype.card (MBLoc m n) = 2 * m + n := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

end MBLoc

namespace MBCircuit

variable {m n : ℕ} {G₁ G₂ : Type*} (op : Fin n → MBGate m G₁ G₂)

/-- The links of the circuit: the output of the preparation of every block, and the output of
every gate on every block it acts on. In `FT(C)` an EC gadget sits on every link. -/
abbrev Link : Type _ :=
  Fin m ⊕ {p : Fin n × Fin m // (op p.1).acts p.2 = true}

variable {op}

/-- The block carried by a link. -/
def Link.blk : Link op → Fin m
  | Sum.inl b => b
  | Sum.inr p => p.val.2

/-- The location producing a link. -/
def Link.prod : Link op → MBLoc m n
  | Sum.inl b => MBLoc.prep b
  | Sum.inr p => MBLoc.gate p.val.1

variable (op)

/-- The next location acting on the block `b` from the time step `r + 1` on: the first gate
`i ≥ r` acting on `b`, or the measurement of `b`. -/
def nextLoc (b : Fin m) (r : ℕ) : MBLoc m n :=
  if h : r < n then
    if (op ⟨r, h⟩).acts b = true then MBLoc.gate ⟨r, h⟩ else nextLoc b (r + 1)
  else MBLoc.meas b
termination_by n - r

theorem nextLoc_of_lt (b : Fin m) {r : ℕ} (h : r < n) :
    nextLoc op b r =
      if (op ⟨r, h⟩).acts b = true then MBLoc.gate ⟨r, h⟩ else nextLoc op b (r + 1) := by
  rw [nextLoc, dite_eq_left h]

theorem nextLoc_of_le (b : Fin m) {r : ℕ} (h : n ≤ r) : nextLoc op b r = MBLoc.meas b := by
  rw [nextLoc, dite_eq_right (by omega)]

/-- The next location after the time step `r` comes later. -/
theorem lt_rk_nextLoc (b : Fin m) : ∀ r, r ≤ n → r < MBLoc.rk (nextLoc op b r) := by
  intro r hr
  induction h : n - r generalizing r with
  | zero =>
    rw [nextLoc_of_le op b (by omega)]
    simp only [MBLoc.rk_meas]
    omega
  | succ d ih =>
    rw [nextLoc_of_lt op b (by omega)]
    split_ifs
    · simp
    · have := ih (r + 1) (by omega) (by omega)
      omega

/-- The next location after the time step `r` comes no later than any gate `i ≥ r` acting on
`b`. -/
theorem rk_nextLoc_le (b : Fin m) {i : Fin n} (hi : (op i).acts b = true) :
    ∀ r, r ≤ i.val → MBLoc.rk (nextLoc op b r) ≤ i.val + 1 := by
  intro r hr
  induction h : i.val - r generalizing r with
  | zero =>
    have hri : r = i.val := by omega
    subst hri
    rw [nextLoc_of_lt op b i.isLt, ite_eq_left hi]
    simp
  | succ d ih =>
    rw [nextLoc_of_lt op b (by omega)]
    split_ifs
    · simp only [MBLoc.rk_gate]
      omega
    · exact ih (r + 1) (by omega) (by omega)

/-- The next location acting on `b` is a gate acting on `b` or the measurement of `b`. -/
theorem nextLoc_cases (b : Fin m) : ∀ r, (∃ i, nextLoc op b r = MBLoc.gate i ∧
    (op i).acts b = true) ∨ nextLoc op b r = MBLoc.meas b := by
  intro r
  induction h : n - r generalizing r with
  | zero => exact Or.inr (nextLoc_of_le op b (by omega))
  | succ d ih =>
    rw [nextLoc_of_lt op b (by omega)]
    split_ifs with hb
    · exact Or.inl ⟨_, rfl, hb⟩
    · exact ih (r + 1) (by omega)

variable {op}

/-- The location consuming a link: the next location acting on its block. -/
def Link.cons : Link op → MBLoc m n
  | Sum.inl b => nextLoc op b 0
  | Sum.inr p => nextLoc op p.val.2 (p.val.1.val + 1)

theorem Link.cons_eq (k : Link op) : k.cons = nextLoc op k.blk (MBLoc.rk k.prod) := by
  rcases k with b | p <;> rfl

theorem Link.rk_prod_le (k : Link op) : MBLoc.rk k.prod ≤ n := by
  rcases k with b | p
  · exact Nat.zero_le _
  · exact p.val.1.isLt

variable (op) in
/-- **The wiring of a multi-block circuit**: links go from their producer to the next location
acting on their block. -/
def wiring : Wiring (MBLoc m n) (Link op) where
  prod := Link.prod
  cons := Link.cons
  rk := MBLoc.rk
  rk_lt k := by
    rw [Link.cons_eq]
    exact lt_rk_nextLoc op _ _ (Link.rk_prod_le k)
  depth := n + 2
  rk_lt_depth j := Nat.lt_succ_of_le (MBLoc.rk_le j)

/-- Two links of the same block with the same consumer are equal. -/
theorem Link.eq_of_cons_eq {k k' : Link op} (hb : k.blk = k'.blk) (hc : k.cons = k'.cons) :
    k = k' := by
  have key : ∀ k k' : Link op, k.blk = k'.blk → MBLoc.rk k.prod < MBLoc.rk k'.prod →
      MBLoc.rk k.cons < MBLoc.rk k'.cons := by
    intro k k' hb hlt
    rcases k' with b' | p'
    · simp [Link.prod] at hlt
    · have hlt' : MBLoc.rk k.prod < p'.val.1.val + 1 := hlt
      have hk : MBLoc.rk k.cons ≤ p'.val.1.val + 1 := by
        rw [Link.cons_eq, hb]
        exact rk_nextLoc_le op _ p'.property _ (by omega)
      have := (wiring op).rk_lt (Sum.inr p')
      simp only [wiring, Link.prod, MBLoc.rk_gate] at this
      exact lt_of_le_of_lt hk this
  rcases lt_trichotomy (MBLoc.rk k.prod) (MBLoc.rk k'.prod) with h | h | h
  · exact absurd (congrArg MBLoc.rk hc) (key k k' hb h).ne
  · rcases k with b | p <;> rcases k' with b' | p'
    · simp only [Link.blk] at hb
      rw [hb]
    · simp [Link.prod] at h
    · simp [Link.prod] at h
    · simp only [Link.blk] at hb
      simp only [Link.prod, MBLoc.rk_gate, add_left_inj] at h
      exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext h) hb))
  · exact absurd (congrArg MBLoc.rk hc) (key k' k hb.symm h).ne'

variable (op)

/-- The link carrying the block `b` after the time step `r`: the output of the last location at
a time step at most `r` acting on `b` (its preparation, or the last gate `i < r` acting on it). -/
def lastLink (b : Fin m) : ℕ → Link op
  | 0 => Sum.inl b
  | r + 1 =>
    if h : r < n then
      if hb : (op ⟨r, h⟩).acts b = true then Sum.inr ⟨(⟨r, h⟩, b), hb⟩ else lastLink b r
    else lastLink b r

theorem lastLink_succ_of_acts (b : Fin m) {r : ℕ} (h : r < n) (hb : (op ⟨r, h⟩).acts b = true) :
    lastLink op b (r + 1) = Sum.inr ⟨(⟨r, h⟩, b), hb⟩ := by
  rw [lastLink, dite_eq_left h, dite_eq_left hb]

theorem lastLink_succ_of_not_acts (b : Fin m) {r : ℕ} (h : r < n)
    (hb : ¬ (op ⟨r, h⟩).acts b = true) : lastLink op b (r + 1) = lastLink op b r := by
  rw [lastLink, dite_eq_left h, dite_eq_right hb]

theorem lastLink_succ_of_le (b : Fin m) {r : ℕ} (h : n ≤ r) :
    lastLink op b (r + 1) = lastLink op b r := by
  rw [lastLink, dite_eq_right (by omega)]

@[simp]
theorem blk_lastLink (b : Fin m) (r : ℕ) : (lastLink op b r).blk = b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases h : r < n
    · by_cases hb : (op ⟨r, h⟩).acts b = true
      · rw [lastLink_succ_of_acts op b h hb]
        rfl
      · rw [lastLink_succ_of_not_acts op b h hb, ih]
    · rw [lastLink_succ_of_le op b (by omega), ih]

/-- The link carrying `b` after the time step `r` is consumed by the next location acting on
`b`. -/
theorem cons_lastLink (b : Fin m) : ∀ r, r ≤ n → (lastLink op b r).cons = nextLoc op b r := by
  intro r hr
  induction r with
  | zero => rfl
  | succ r ih =>
    have h : r < n := by omega
    by_cases hb : (op ⟨r, h⟩).acts b = true
    · rw [lastLink_succ_of_acts op b h hb]
      rfl
    · rw [lastLink_succ_of_not_acts op b h hb, ih (by omega), nextLoc_of_lt op b h,
        ite_eq_right hb]

/-- The links entering a gate are consumed by it. -/
theorem cons_lastLink_gate {b : Fin m} {i : Fin n} (hb : (op i).acts b = true) :
    (lastLink op b i.val).cons = MBLoc.gate i := by
  rw [cons_lastLink op b _ i.isLt.le, nextLoc_of_lt op b i.isLt, ite_eq_left hb]

/-- The links entering the measurements are consumed by them. -/
theorem cons_lastLink_meas (b : Fin m) : (lastLink op b n).cons = MBLoc.meas b := by
  rw [cons_lastLink op b _ le_rfl, nextLoc_of_le op b le_rfl]

/-- The output link of the gate `i` on the block `b` it acts on (a dummy link otherwise). -/
def outLink (i : Fin n) (b : Fin m) : Link op :=
  if hb : (op i).acts b = true then Sum.inr ⟨(i, b), hb⟩ else Sum.inl b

@[simp]
theorem blk_outLink (i : Fin n) (b : Fin m) : (outLink op i b).blk = b := by
  unfold outLink
  split_ifs <;> rfl

theorem prod_outLink {i : Fin n} {b : Fin m} (hb : (op i).acts b = true) :
    (outLink op i b).prod = MBLoc.gate i := by
  rw [outLink, dite_eq_left hb]
  rfl

theorem outLink_eq {i : Fin n} {b : Fin m} (hb : (op i).acts b = true) :
    outLink op i b = Sum.inr ⟨(i, b), hb⟩ := by
  rw [outLink, dite_eq_left hb]

/-- The faults of the preparation of `b` and of the EC gadget after it, if the exRec is not
truncated there, are at most the faults of the preparation exRec. -/
theorem card_prep_le_faultsIn {Le : Type*} {Lg : MBLoc m n → Type*}
    {Φ : Finset (Site (Link op) Le Lg)} {cut : Link op → Bool} (b : Fin m) {s : Finset Le}
    {A : Finset (Lg (MBLoc.prep b))}
    (hs : cut (Sum.inl b) = false → ∀ a ∈ s, Site.ec (Sum.inl b) a ∈ Φ)
    (hA : ∀ a ∈ A, Site.gad (MBLoc.prep b) a ∈ Φ) :
    (if cut (Sum.inl b) = true then 0 else s.card) + A.card ≤
      ((wiring op).faultsIn Φ (MBLoc.prep b) cut).card := by
  by_cases hct : cut (Sum.inl b) = true
  · simpa [hct] using (wiring op).sum_card_le_card_faultsIn (cut := cut) ∅ (fun _ => s) A
      (by simp) (by simp) hA
  · have hf : cut (Sum.inl b) = false := by simpa using hct
    simpa [hct] using (wiring op).sum_card_le_card_faultsIn (cut := cut) {Sum.inl b} (fun _ => s) A
      (fun k hk => by rw [mem_singleton.mp hk]; exact Or.inr ⟨rfl, hf⟩)
      (fun k hk => by rw [mem_singleton.mp hk]; exact hs hf) hA

/-- **The faults of a gate exRec.** The faults of the EC gadgets before the gate `i`, of the EC
gadgets after it at which the exRec is not truncated, and of the gate gadget are at most the faults
of the exRec of `i`. -/
theorem sum_card_gate_le_faultsIn {Le : Type*} {Lg : MBLoc m n → Type*}
    {Φ : Finset (Site (Link op) Le Lg)} {cut : Link op → Bool} (i : Fin n)
    (s : Link op → Finset Le) {A : Finset (Lg (MBLoc.gate i))}
    (hlead : ∀ b ∈ (op i).blocks, ∀ a ∈ s (lastLink op b i.val),
      Site.ec (lastLink op b i.val) a ∈ Φ)
    (htrail : ∀ b ∈ (op i).blocks, cut (outLink op i b) = false →
      ∀ a ∈ s (outLink op i b), Site.ec (outLink op i b) a ∈ Φ)
    (hA : ∀ a ∈ A, Site.gad (MBLoc.gate i) a ∈ Φ) :
    ∑ b ∈ (op i).blocks, (s (lastLink op b i.val)).card +
        ∑ b ∈ (op i).blocks.filter (fun b => cut (outLink op i b) = false),
          (s (outLink op i b)).card + A.card ≤
      ((wiring op).faultsIn Φ (MBLoc.gate i) cut).card := by
  have hleadc : ∀ b ∈ (op i).blocks, (lastLink op b i.val).cons = MBLoc.gate i :=
    fun b hb => cons_lastLink_gate op (MBGate.mem_blocks.mp hb)
  have htrailp : ∀ b ∈ (op i).blocks, (outLink op i b).prod = MBLoc.gate i :=
    fun b hb => prod_outLink op (MBGate.mem_blocks.mp hb)
  have hdisj : Disjoint ((op i).blocks.image fun b => lastLink op b i.val)
      (((op i).blocks.filter fun b => cut (outLink op i b) = false).image (outLink op i)) := by
    refine disjoint_left.mpr fun k hk hk' => ?_
    obtain ⟨b₁, hb₁, rfl⟩ := mem_image.mp hk
    obtain ⟨b₂, hb₂, he⟩ := mem_image.mp hk'
    have h1 := (wiring op).rk_lt (lastLink op b₁ i.val)
    have h2 : (lastLink op b₁ i.val).prod = MBLoc.gate i := he ▸ htrailp b₂ (mem_filter.mp hb₂).1
    change MBLoc.rk (lastLink op b₁ i.val).prod < MBLoc.rk (lastLink op b₁ i.val).cons at h1
    rw [h2, hleadc b₁ hb₁] at h1
    exact lt_irrefl _ h1
  have hsum := (wiring op).sum_card_le_card_faultsIn (j := MBLoc.gate i) (cut := cut)
    (((op i).blocks.image fun b => lastLink op b i.val) ∪
      ((op i).blocks.filter fun b => cut (outLink op i b) = false).image (outLink op i)) s A
    (fun k hk => by
      rcases mem_union.mp hk with hk | hk
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hk
        exact Or.inl (hleadc b hb)
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hk
        exact Or.inr ⟨htrailp b (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩)
    (fun k hk => by
      rcases mem_union.mp hk with hk | hk
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hk
        exact hlead b hb
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hk
        exact htrail b (mem_filter.mp hb).1 (mem_filter.mp hb).2) hA
  rwa [sum_union hdisj, sum_image (fun b₁ _ b₂ _ h => by simpa using congrArg Link.blk h),
    sum_image (fun b₁ _ b₂ _ h => by simpa using congrArg Link.blk h)] at hsum

end MBCircuit

/-! ### Located multi-block protocols -/

/-- **A located multi-block fault-tolerant protocol** (Gottesman, Definition 10.5, with
two-block gates): a located one-block protocol (EC, preparation, one-block gates with labels in
`G₁`, measurement) together with a two-block gate gadget for every label of `G₂`, satisfying GPP
and GCP for the frame action `act₂ g` on pairs of frames, with located faults. -/
structure MBProtocol (ι : Type) [Fintype ι] (V : Submodule F2 (Symp ι F2)) (t : ℕ)
    (G₁ G₂ Le Lp Lm : Type) (Lg₁ : G₁ → Type) (Lg₂ : G₂ → Type) extends
    LocatedProtocol ι V t G₁ Le Lp Lm Lg₁ where
  /-- Branches of the two-block gate gadgets. -/
  Φ₂ : G₂ → Type
  /-- The two-block gate gadgets. -/
  gate₂ : (g : G₂) → PairGadget ι (Φ₂ g)
  /-- The action of the logical two-block gates on pairs of logical frames. -/
  act₂ : G₂ → (Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2)
  act₂_frame : ∀ g, IsPairFrameAction V (act₂ g)
  gate₂_ft : ∀ g, (gate₂ g).IsFTGate V t (act₂ g)
  /-- The locations of the faults of the two-block gate gadgets. -/
  gate₂Loc : (g : G₂) → Located (gate₂ g).faults (Lg₂ g)

namespace MBGate

variable {m : ℕ} {G₁ G₂ : Type*}

/-- The type of the locations of the gadget of a gate. -/
def locTy (Lg₁ : G₁ → Type) (Lg₂ : G₂ → Type) : MBGate m G₁ G₂ → Type
  | one g _ => Lg₁ g
  | two g _ _ _ => Lg₂ g

/-- The locations of the gadget of a gate form a finite type. -/
instance instFintypeLocTy {Lg₁ : G₁ → Type} {Lg₂ : G₂ → Type} [∀ g, Fintype (Lg₁ g)]
    [∀ g, Fintype (Lg₂ g)] : (o : MBGate m G₁ G₂) → Fintype (o.locTy Lg₁ Lg₂)
  | one g _ => inferInstanceAs (Fintype (Lg₁ g))
  | two g _ _ _ => inferInstanceAs (Fintype (Lg₂ g))

/-- The locations of the gadget of a gate have decidable equality. -/
instance instDecidableEqLocTy {Lg₁ : G₁ → Type} {Lg₂ : G₂ → Type} [∀ g, DecidableEq (Lg₁ g)]
    [∀ g, DecidableEq (Lg₂ g)] : (o : MBGate m G₁ G₂) → DecidableEq (o.locTy Lg₁ Lg₂)
  | one g _ => inferInstanceAs (DecidableEq (Lg₁ g))
  | two g _ _ _ => inferInstanceAs (DecidableEq (Lg₂ g))

end MBGate

namespace MBCircuit

variable {m n : ℕ} {G₁ G₂ : Type*} (op : Fin n → MBGate m G₁ G₂)

/-- The type of the locations of the gadget of a location of the circuit. -/
def locTy (Lp Lm : Type) (Lg₁ : G₁ → Type) (Lg₂ : G₂ → Type) : MBLoc m n → Type
  | Sum.inl _ => Lp
  | Sum.inr (Sum.inl i) => (op i).locTy Lg₁ Lg₂
  | Sum.inr (Sum.inr _) => Lm

variable {Lp Lm : Type} {Lg₁ : G₁ → Type} {Lg₂ : G₂ → Type}

instance instFintypeLocTy [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg₁ g)]
    [∀ g, Fintype (Lg₂ g)] : ∀ j, Fintype (locTy op Lp Lm Lg₁ Lg₂ j)
  | Sum.inl _ => inferInstanceAs (Fintype Lp)
  | Sum.inr (Sum.inl i) => inferInstanceAs (Fintype ((op i).locTy Lg₁ Lg₂))
  | Sum.inr (Sum.inr _) => inferInstanceAs (Fintype Lm)

instance instDecidableEqLocTy [DecidableEq Lp] [DecidableEq Lm] [∀ g, DecidableEq (Lg₁ g)]
    [∀ g, DecidableEq (Lg₂ g)] : ∀ j, DecidableEq (locTy op Lp Lm Lg₁ Lg₂ j)
  | Sum.inl _ => inferInstanceAs (DecidableEq Lp)
  | Sum.inr (Sum.inl i) => inferInstanceAs (DecidableEq ((op i).locTy Lg₁ Lg₂))
  | Sum.inr (Sum.inr _) => inferInstanceAs (DecidableEq Lm)

/-- The physical locations of `FT(C)`: the locations of the EC gadget of every link and of the
gadget of every location. -/
abbrev Sites (Le Lp Lm : Type) (Lg₁ : G₁ → Type) (Lg₂ : G₂ → Type) : Type _ :=
  Site (Link op) Le (locTy op Lp Lm Lg₁ Lg₂)

end MBCircuit

namespace MBProtocol

open MBCircuit

variable {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}
  {G₁ G₂ Le Lp Lm : Type} {Lg₁ : G₁ → Type} {Lg₂ : G₂ → Type}
  (P : MBProtocol ι V t G₁ G₂ Le Lp Lm Lg₁ Lg₂)

/-! #### The gadget of a gate -/

section Gate

variable {m : ℕ}

/-- The branch type of the gadget of a gate. -/
def GateBr : MBGate m G₁ G₂ → Type
  | .one g _ => P.Φg g
  | .two g _ _ _ => P.Φ₂ g

/-- The output frames of the gadget of a gate on the input frames `s` of all blocks, on the block
`b` it acts on. -/
def opOut : (o : MBGate m G₁ G₂) → P.GateBr o → (Fin m → Symp ι F2) → Fin m → Symp ι F2
  | .one g b₀, φ, s, _ => (P.gate g).out (s b₀) φ
  | .two g b₁ b₂ _, φ, s, b =>
    if b = b₁ then ((P.gate₂ g).out (s b₁, s b₂) φ).1 else ((P.gate₂ g).out (s b₁, s b₂) φ).2

/-- The number of faults of the gadget of a gate. -/
def opFaults : (o : MBGate m G₁ G₂) → P.GateBr o → ℕ
  | .one g _, φ => (P.gate g).faults φ
  | .two g _ _ _, φ => (P.gate₂ g).faults φ

/-- The faulty locations of the gadget of a gate. -/
def opSupp : (o : MBGate m G₁ G₂) → P.GateBr o → Finset (o.locTy Lg₁ Lg₂)
  | .one g _, φ => (P.gateLoc g).supp φ
  | .two g _ _ _, φ => (P.gate₂Loc g).supp φ

theorem opFaults_le : ∀ (o : MBGate m G₁ G₂) (φ : P.GateBr o), P.opFaults o φ ≤ (P.opSupp o φ).card
  | .one g _, φ => (P.gateLoc g).faults_le φ
  | .two g _ _ _, φ => (P.gate₂Loc g).faults_le φ

/-- The action of a logical gate on the logical frames of all blocks. -/
def opActFun : MBGate m G₁ G₂ → (Fin m → Symp ι F2) → Fin m → Symp ι F2
  | .one g b₀, s, b => if b = b₀ then P.act g (s b₀) else s b
  | .two g b₁ b₂ _, s, b =>
    if b = b₁ then (P.act₂ g (s b₁, s b₂)).1 else if b = b₂ then (P.act₂ g (s b₁, s b₂)).2
    else s b

/-- The action of a logical gate on the logical frames of all blocks, as an additive map. -/
def opAct (o : MBGate m G₁ G₂) : (Fin m → Symp ι F2) →+ (Fin m → Symp ι F2) where
  toFun := P.opActFun o
  map_zero' := by
    funext b
    cases o with
    | one g b₀ =>
      simp only [opActFun, Pi.zero_apply, map_zero, ite_self]
    | two g b₁ b₂ _ =>
      simp only [opActFun, Pi.zero_apply, Prod.mk_zero_zero, map_zero, Prod.fst_zero,
        Prod.snd_zero, ite_self]
  map_add' s s' := by
    funext b
    cases o with
    | one g b₀ =>
      simp only [opActFun, Pi.add_apply, map_add]
      split_ifs <;> rfl
    | two g b₁ b₂ _ =>
      simp only [opActFun, Pi.add_apply]
      rw [show (s b₁ + s' b₁, s b₂ + s' b₂) = (s b₁, s b₂) + (s' b₁, s' b₂) from rfl, map_add]
      split_ifs <;> rfl

theorem opAct_apply (o : MBGate m G₁ G₂) (s : Fin m → Symp ι F2) (b : Fin m) :
    P.opAct o s b = P.opActFun o s b :=
  rfl

/-- A gate does not change the blocks it does not act on. -/
theorem opAct_of_not_acts {o : MBGate m G₁ G₂} {b : Fin m} (hb : ¬ o.acts b = true)
    (s : Fin m → Symp ι F2) : P.opAct o s b = s b := by
  rw [opAct_apply]
  cases o with
  | one g b₀ =>
    simp only [MBGate.acts, decide_eq_true_eq] at hb
    simp [opActFun, hb]
  | two g b₁ b₂ _ =>
    simp only [MBGate.acts, Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
    simp [opActFun, hb.1, hb.2]

/-- On the blocks a gate acts on, its action only depends on these blocks. -/
theorem opAct_congr {o : MBGate m G₁ G₂} {s s' : Fin m → Symp ι F2}
    (h : ∀ b, o.acts b = true → s b = s' b) {b : Fin m} (hb : o.acts b = true) :
    P.opAct o s b = P.opAct o s' b := by
  rw [opAct_apply, opAct_apply]
  cases o with
  | one g b₀ =>
    have h0 := h b₀ (by simp [MBGate.acts])
    have hb0 : b = b₀ := by simpa [MBGate.acts] using hb
    subst hb0
    simp only [opActFun, h0, ↓reduceIte]
  | two g b₁ b₂ _ =>
    have h1 := h b₁ (by simp [MBGate.acts])
    have h2 := h b₂ (by simp [MBGate.acts])
    have hb' : b = b₁ ∨ b = b₂ := by simpa [MBGate.acts] using hb
    rcases hb' with rfl | rfl <;> simp only [opActFun, h1, h2]

/-- A logical gate keeps tuples of stabilizers. -/
theorem opAct_mem (o : MBGate m G₁ G₂) {s : Fin m → Symp ι F2} (hs : ∀ b, s b ∈ V) (b : Fin m) :
    P.opAct o s b ∈ V := by
  rw [opAct_apply]
  cases o with
  | one g b₀ =>
    simp only [opActFun]
    split_ifs
    · exact (P.act_frame g).map_mem _ (hs b₀)
    · exact hs b
  | two g b₁ b₂ _ =>
    simp only [opActFun]
    have := (P.act₂_frame g).map_mem (s b₁, s b₂) (hs b₁) (hs b₂)
    split_ifs
    · exact this.1
    · exact this.2
    · exact hs b

/-- A logical gate keeps tuples of normalizer elements. -/
theorem opAct_dual (o : MBGate m G₁ G₂) {s : Fin m → Symp ι F2}
    (hs : ∀ b, s b ∈ Symp.dual V) (b : Fin m) : P.opAct o s b ∈ Symp.dual V := by
  rw [opAct_apply]
  cases o with
  | one g b₀ =>
    simp only [opActFun]
    split_ifs
    · exact (P.act_frame g).map_dual _ (hs b₀)
    · exact hs b
  | two g b₁ b₂ _ =>
    simp only [opActFun]
    have := (P.act₂_frame g).map_dual (s b₁, s b₂) (hs b₁) (hs b₂)
    split_ifs
    · exact this.1
    · exact this.2
    · exact hs b

/-- **Theorem 14.1 for the exRec of a gate of a multi-block circuit**, one-block or two-block,
truncated or not: if the leading ECs (input frames `x`, branches `ψ`), the gate gadget and the
trailing ECs that are present (removed where `c` holds, branches `θ`) have at most `t` faults, the
ideal decoder after the exRec gives the logical gate applied to the ideal decoders after the
leading ECs, on every block the gate acts on. -/
theorem opCorrect_of_good (o : MBGate m G₁ G₂) (φ : P.GateBr o) (x : Fin m → Symp ι F2)
    (ψ θ : Fin m → P.Φe) (c : Fin m → Bool)
    (hgood : ∑ b ∈ o.blocks, P.ec.faults (ψ b) + P.opFaults o φ +
      ∑ b ∈ o.blocks, P.ec.optFaults (c b) (θ b) ≤ t) {b : Fin m} (hb : o.acts b = true) :
    vDec V (P.ec.optOut (c b) (P.opOut o φ (fun b' => P.ec.out (x b') (ψ b')) b) (θ b)) +
      P.opAct o (fun b' => vDec V (P.ec.out (x b') (ψ b'))) b ∈ V := by
  have hD := P.decoderSpec
  cases o with
  | one g b₀ =>
    have hb0 : b = b₀ := by simpa [MBGate.acts] using hb
    subst hb0
    have hbl : (MBGate.one g b : MBGate m G₁ G₂).blocks = {b} := by
      ext b'
      simp [MBGate.mem_blocks, MBGate.acts]
    rw [hbl, sum_singleton, sum_singleton] at hgood
    simp only [opFaults] at hgood
    rw [opAct_apply]
    simp only [opOut, opActFun, ↓reduceIte]
    exact GateGadget.optCorrect_of_good hD P.ec_ftec (P.gate_ft g) (P.act_frame g) P.ec_ftec
      (c b) (x b) (ψ b) φ (θ b) hgood
  | two g b₁ b₂ hne =>
    have hbl : (MBGate.two g b₁ b₂ hne : MBGate m G₁ G₂).blocks = {b₁, b₂} := by
      ext b'
      simp [MBGate.mem_blocks, MBGate.acts]
    rw [hbl, sum_pair hne, sum_pair hne] at hgood
    simp only [opFaults] at hgood
    have h := PairGadget.exRecCorrect_of_good hD P.ec_ftec (P.gate₂_ft g) (P.act₂_frame g)
      P.ec_ftec (c b₁, c b₂) (φ := ⟨ψ b₁, ψ b₂, φ, θ b₁, θ b₂⟩)
      (by unfold PairGadget.exRecFaults; dsimp only; omega) (x b₁, x b₂)
    rw [opAct_apply]
    have hb' : b = b₁ ∨ b = b₂ := by simpa [MBGate.acts] using hb
    rcases hb' with rfl | rfl
    · simp only [opOut, opActFun, ↓reduceIte]
      exact h.1
    · simp only [opOut, opActFun, Ne.symm hne, ↓reduceIte]
      exact h.2

end Gate

/-! #### The noisy fault-tolerant simulation -/

variable {m n : ℕ} (op : Fin n → MBGate m G₁ G₂)

/-- A branch of `FT(C)`: a branch of every gadget (the preparation of every block, the EC gadget
of every link, the gadget of every gate and the measurement of every block) and the randomness of
the ideal measurements. -/
structure Branches where
  /-- The branch of the preparation of every block. -/
  prep : Fin m → P.Φp
  /-- The branch of the EC gadget of every link. -/
  ec : Link op → P.Φe
  /-- The branch of the gadget of every gate. -/
  gate : (i : Fin n) → P.GateBr (op i)
  /-- The branch of the measurement of every block. -/
  meas : Fin m → P.Φm
  /-- The randomness of the ideal measurement of every block. -/
  ρ : Fin m → P.R

variable {P op}

/-- The frames of the blocks after the time step `r`: after the EC gadgets of the links of the
time step. -/
def Branches.st (br : P.Branches op) : ℕ → Fin m → Symp ι F2
  | 0, b => P.ec.out (P.prep.out (br.prep b)) (br.ec (Sum.inl b))
  | r + 1, b =>
    if h : r < n then
      if hb : (op ⟨r, h⟩).acts b = true then
        P.ec.out (P.opOut (op ⟨r, h⟩) (br.gate ⟨r, h⟩) (br.st r) b)
          (br.ec (Sum.inr ⟨(⟨r, h⟩, b), hb⟩))
      else br.st r b
    else br.st r b

/-- The frame entering the EC gadget of a link: the output of its producer. -/
def Branches.inFrame (br : P.Branches op) : Link op → Symp ι F2
  | Sum.inl b => P.prep.out (br.prep b)
  | Sum.inr p => P.opOut (op p.val.1) (br.gate p.val.1) (br.st p.val.1.val) p.val.2

/-- The frame leaving the EC gadget of a link. -/
def Branches.outFrame (br : P.Branches op) (k : Link op) : Symp ι F2 :=
  P.ec.out (br.inFrame k) (br.ec k)

/-- The frame of a block after a time step is the frame leaving the EC gadget of the link that
carries it. -/
theorem Branches.st_eq (br : P.Branches op) (b : Fin m) (r : ℕ) :
    br.st r b = br.outFrame (lastLink op b r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases h : r < n
    · by_cases hb : (op ⟨r, h⟩).acts b = true
      · rw [lastLink_succ_of_acts op b h hb, Branches.st, dite_eq_left h, dite_eq_left hb]
        rfl
      · rw [lastLink_succ_of_not_acts op b h hb, Branches.st, dite_eq_left h,
          dite_eq_right hb, ih]
    · rw [lastLink_succ_of_le op b (by omega), Branches.st, dite_eq_right h, ih]

/-- The outcome flips of `FT(C)`: the outcome of the measurement gadget of every block relative to
the ideal outcome `form (base ρ) measOp` on the same branch. -/
def Branches.flip (br : P.Branches op) (b : Fin m) : F2 :=
  P.meas.outcome (br.ρ b) (br.st n b) (br.meas b) + Symp.form (P.base (br.ρ b)) P.measOp

/-- The branch is confined to the fault path `Φ`: every faulty location of every gadget lies in
`Φ`. -/
def Branches.Confined (br : P.Branches op) (Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)) : Prop :=
  (∀ b, ∀ a ∈ P.prepLoc.supp (br.prep b),
    (Site.gad (Lg := locTy op Lp Lm Lg₁ Lg₂) (MBLoc.prep b) a : Sites op Le Lp Lm Lg₁ Lg₂) ∈ Φ) ∧
  (∀ k, ∀ a ∈ P.ecLoc.supp (br.ec k), (Site.ec k a : Sites op Le Lp Lm Lg₁ Lg₂) ∈ Φ) ∧
  (∀ i, ∀ a ∈ P.opSupp (op i) (br.gate i),
    (Site.gad (Lg := locTy op Lp Lm Lg₁ Lg₂) (MBLoc.gate i) a : Sites op Le Lp Lm Lg₁ Lg₂) ∈
      Φ) ∧
  (∀ b, ∀ a ∈ P.measLoc.supp (br.meas b),
    (Site.gad (Lg := locTy op Lp Lm Lg₁ Lg₂) (MBLoc.meas b) a : Sites op Le Lp Lm Lg₁ Lg₂) ∈ Φ)

/-! #### The noisy logical circuit -/

variable (V op) in
/-- The faults recorded on the logical circuit: the logical Pauli error after every faulty
preparation or gate location on each of its output links, and the outcome flip of every faulty
measurement location. -/
structure LogicalFaults where
  /-- The logical error on an output link of a faulty location. -/
  frame : Link op → Symp ι F2
  frame_mem : ∀ k, frame k ∈ Symp.dual V
  /-- The outcome flip of a faulty measurement. -/
  bit : Fin m → F2

variable (P op)

/-- The logical frames of the blocks of the noisy logical circuit `C` after the time step `r`,
when the locations of `B` are faulty with the faults `o`: a faulty location acts ideally and is
followed by the logical Pauli error `o.frame` on its output links (Gottesman, Section 14.4.3:
in the Pauli-frame model a noisy location is the ideal location followed by an arbitrary
Pauli error). -/
def logFrame (B : Finset (MBLoc m n)) (o : LogicalFaults V op) : ℕ → Fin m → Symp ι F2
  | 0, b => if MBLoc.prep b ∈ B then o.frame (Sum.inl b) else 0
  | r + 1, b =>
    if h : r < n then
      if hb : (op ⟨r, h⟩).acts b = true then
        P.opAct (op ⟨r, h⟩) (logFrame B o r) b +
          if (MBLoc.gate ⟨r, h⟩ : MBLoc m n) ∈ B then o.frame (Sum.inr ⟨(⟨r, h⟩, b), hb⟩)
          else 0
      else logFrame B o r b
    else logFrame B o r b

/-- The outcome flips of the noisy logical circuit. -/
def logFlip (B : Finset (MBLoc m n)) (o : LogicalFaults V op) (b : Fin m) : F2 :=
  if (MBLoc.meas b : MBLoc m n) ∈ B then o.bit b else Symp.form (P.logFrame op B o n b) P.measOp

theorem logFrame_empty (o : LogicalFaults V op) : ∀ r, P.logFrame op ∅ o r = 0 := by
  intro r
  induction r with
  | zero =>
    funext b
    simp [logFrame]
  | succ r ih =>
    funext b
    unfold logFrame
    rw [ih]
    split_ifs <;> simp_all

theorem logFlip_empty (o : LogicalFaults V op) : P.logFlip op ∅ o = 0 := by
  funext b
  simp [logFlip, logFrame_empty]

/-- The logical action of the first `r` time steps of `C`. -/
def compAct : ℕ → ((Fin m → Symp ι F2) →+ (Fin m → Symp ι F2))
  | 0 => AddMonoidHom.id _
  | r + 1 => if h : r < n then (P.opAct (op ⟨r, h⟩)).comp (compAct r) else compAct r

theorem compAct_succ {r : ℕ} (h : r < n) (v : Fin m → Symp ι F2) :
    P.compAct op (r + 1) v = P.opAct (op ⟨r, h⟩) (P.compAct op r v) := by
  rw [compAct, dite_eq_left h]
  rfl

theorem compAct_mem (r : ℕ) {v : Fin m → Symp ι F2} (hv : ∀ b, v b ∈ V) (b : Fin m) :
    P.compAct op r v b ∈ V := by
  induction r generalizing b with
  | zero => exact hv b
  | succ r ih =>
    by_cases h : r < n
    · rw [compAct_succ P op h]
      exact P.opAct_mem _ ih b
    · rw [compAct, dite_eq_right h]
      exact ih b

/-- **The ideal outcomes of `C` are deterministic**: the measured operator commutes, on every
block, with the image of the stabilizer space of the prepared states under the gates of `C`. -/
def IsDeterministic : Prop :=
  ∀ τ : Fin m → Symp ι F2, (∀ b, τ b ∈ P.prepTarget) → ∀ b,
    Symp.form (P.compAct op n τ b) P.measOp = 0

/-- A circuit of gates acting trivially on logical frames (waits) has deterministic ideal outcomes
as soon as the measured operator commutes with the target stabilizer space. -/
theorem isDeterministic_of_opAct_eq_id (hop : ∀ i, P.opAct (op i) = AddMonoidHom.id _)
    (hP : ∀ τ ∈ P.prepTarget, Symp.form τ P.measOp = 0) : P.IsDeterministic op := by
  have hcomp : ∀ r, P.compAct op r = AddMonoidHom.id _ := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      by_cases h : r < n
      · refine AddMonoidHom.ext fun v => ?_
        rw [compAct_succ P op h, ih, hop]
        rfl
      · rw [compAct, dite_eq_right h, ih]
  intro τ hτ b
  rw [hcomp]
  exact hP (τ b) (hτ b)

/-- When the preparation target is the code itself, every circuit has deterministic ideal
outcomes in the frame model. -/
theorem isDeterministic_of_prepTarget_eq (h : P.prepTarget = V) : P.IsDeterministic op := by
  intro τ hτ b
  rw [Symp.form_comm]
  exact Symp.mem_dual'.mp P.measOp_mem _ (P.compAct_mem op n (fun b => h ▸ hτ b) b)

/-! #### Lemma 14.5 -/

section Lemma145

variable {P op}
variable (Bad : MBLoc m n → (Link op → Bool) → Finset (Sites op Le Lp Lm Lg₁ Lg₂) → Prop)
  [∀ j c S, Decidable (Bad j c S)]

/-- Whether the trailing EC on the link `k` is removed from the exRec of its producer by
Procedure 14.1 with the criterion `Bad`: the consumer of `k` is bad. -/
def linkCut (Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)) (k : Link op) : Bool :=
  (wiring op).flagBy Bad Φ k.cons

/-- The logical frame carried by the link `k` in the proof of Lemma 14.5: the ideal decoder
applied after the EC gadget of the link, or before it when the consumer of the link is bad (the
EC then belongs to the bad exRec, and the exRec of the producer is truncated). -/
noncomputable def logical (Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)) (br : P.Branches op)
    (k : Link op) : Symp ι F2 :=
  vDec V (P.ec.optOut (linkCut Bad Φ k) (br.inFrame k) (br.ec k))

/-- The logical frames of the blocks after the time step `r`. -/
noncomputable def logL (Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)) (br : P.Branches op) (r : ℕ)
    (b : Fin m) : Symp ι F2 :=
  logical Bad Φ br (lastLink op b r)

theorem logical_mem_dual (Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)) (br : P.Branches op)
    (k : Link op) : logical Bad Φ br k ∈ Symp.dual V :=
  vDec_mem_dual V _

/-- When the consumer of a link is not bad, its logical frame is read after its EC gadget. -/
theorem logical_of_notMem {Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)} {br : P.Branches op}
    {k : Link op} (h : k.cons ∉ (wiring op).badBy Bad Φ) :
    logical Bad Φ br k = vDec V (br.outFrame k) := by
  have hc : linkCut Bad Φ k = false := by
    rw [Wiring.mem_badBy_iff_flagBy] at h
    simpa [linkCut] using h
  rw [logical, hc]
  rfl

/-- The faults of the logical circuit read off a branch of `FT(C)`: after a bad location the
difference between the logical frame its exRec actually produces and the ideal action on its
input logical frames; at a bad measurement the actual flip. -/
noncomputable def logicalFaultsBy (Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)) (br : P.Branches op) :
    LogicalFaults V op where
  frame
    | Sum.inl b => logical Bad Φ br (Sum.inl b)
    | Sum.inr p => logical Bad Φ br (Sum.inr p) +
        P.opAct (op p.val.1) (logL Bad Φ br p.val.1.val) p.val.2
  frame_mem
    | Sum.inl _ => logical_mem_dual Bad Φ br _
    | Sum.inr _ => (Symp.dual V).add_mem (logical_mem_dual Bad Φ br _)
        (P.opAct_dual _ (fun _ => logical_mem_dual Bad Φ br _) _)
  bit := br.flip

/-- **What the good exRecs provide in Lemma 14.5**: each exRec that Procedure 14.1 (with the
criterion `Bad`) does not mark bad is correct, truncated or not as Procedure 14.1 decides
(Definitions 14.5 and 14.6): a preparation exRec yields a logical frame of the target, a gate
exRec acts as the ideal one- or two-block gate on the decoded frames of the blocks it acts on, and
a measurement exRec yields the ideal outcome of the decoded frame. -/
structure GoodCorrect (Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)) (br : P.Branches op) : Prop where
  prep : ∀ b, (MBLoc.prep b : MBLoc m n) ∉ (wiring op).badBy Bad Φ →
    logical Bad Φ br (Sum.inl b) ∈ P.prepTarget
  gate : ∀ i, (MBLoc.gate i : MBLoc m n) ∉ (wiring op).badBy Bad Φ → ∀ b
    (hb : (op i).acts b = true), logical Bad Φ br (Sum.inr ⟨(i, b), hb⟩) +
      P.opAct (op i) (fun b' => vDec V (br.st i.val b')) b ∈ V
  meas : ∀ b, (MBLoc.meas b : MBLoc m n) ∉ (wiring op).badBy Bad Φ →
    br.flip b = Symp.form (vDec V (br.st n b)) P.measOp

/-- The logical frames of the prepared blocks that the invariant of Lemma 14.5 compares with:
the logical frame of a good preparation (an element of the target stabilizer space), and `0`
after a bad one. -/
noncomputable def tauBy (Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)) (br : P.Branches op)
    (b : Fin m) : Symp ι F2 :=
  if (MBLoc.prep b : MBLoc m n) ∈ (wiring op).badBy Bad Φ then 0
  else logical Bad Φ br (Sum.inl b)

variable {Bad}

theorem tauBy_mem {Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)} {br : P.Branches op}
    (hok : GoodCorrect Bad Φ br) (b : Fin m) : tauBy Bad Φ br b ∈ P.prepTarget := by
  unfold tauBy
  split_ifs with h
  · exact P.prepTarget.zero_mem
  · exact hok.prep b h

/-- **The invariant of Lemma 14.5.** Along the circuit, the logical frames of the blocks of
`FT(C)` agree with the frames of the noisy logical circuit up to the image under the gates of the
prepared logical frames `tauBy` (which act trivially on the ideal state) and elements of `V`. -/
theorem invariantBy {Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)} {br : P.Branches op}
    (hok : GoodCorrect Bad Φ br) : ∀ r, r ≤ n → ∀ b,
      logL Bad Φ br r b + P.logFrame op ((wiring op).badBy Bad Φ) (logicalFaultsBy Bad Φ br) r b +
        P.compAct op r (tauBy Bad Φ br) b ∈ V := by
  intro r
  induction r with
  | zero =>
    intro _ b
    change logical Bad Φ br (Sum.inl b) + (if (MBLoc.prep b : MBLoc m n) ∈ _ then
      logical Bad Φ br (Sum.inl b) else 0) + tauBy Bad Φ br b ∈ V
    unfold tauBy
    split_ifs
    · rw [ZModModule.add_self, add_zero]
      exact V.zero_mem
    · rw [add_zero, ZModModule.add_self]
      exact V.zero_mem
  | succ r ih =>
    intro hr b
    have h : r < n := by omega
    have IH := ih (by omega)
    set i : Fin n := ⟨r, h⟩ with hi
    set B := (wiring op).badBy Bad Φ
    set o := logicalFaultsBy Bad Φ br
    by_cases hb : (op i).acts b = true
    · have hL : logL Bad Φ br (r + 1) b = logical Bad Φ br (Sum.inr ⟨(i, b), hb⟩) := by
        rw [logL, lastLink_succ_of_acts op b h hb]
      have hF : P.logFrame op B o (r + 1) b = P.opAct (op i) (P.logFrame op B o r) b +
          if (MBLoc.gate i : MBLoc m n) ∈ B then o.frame (Sum.inr ⟨(i, b), hb⟩) else 0 := by
        rw [logFrame, dite_eq_left h, dite_eq_left hb]
      have hD : P.opAct (op i) (logL Bad Φ br r) b + P.opAct (op i) (P.logFrame op B o r) b +
          P.opAct (op i) (P.compAct op r (tauBy Bad Φ br)) b ∈ V := by
        have := P.opAct_mem (op i) IH b
        rwa [show (fun b => logL Bad Φ br r b + P.logFrame op B o r b +
            P.compAct op r (tauBy Bad Φ br) b) = logL Bad Φ br r + P.logFrame op B o r +
            P.compAct op r (tauBy Bad Φ br) from rfl, map_add, map_add] at this
      rw [hL, hF, compAct_succ P op h]
      by_cases hg : (MBLoc.gate i : MBLoc m n) ∈ B
      · rw [ite_eq_left hg]
        change logical Bad Φ br (Sum.inr ⟨(i, b), hb⟩) + (P.opAct (op i) (P.logFrame op B o r) b +
          (logical Bad Φ br (Sum.inr ⟨(i, b), hb⟩) +
            P.opAct (op i) (logL Bad Φ br r) b)) + P.opAct (op i) (P.compAct op r (tauBy Bad Φ br))
              b ∈ V
        have : logical Bad Φ br (Sum.inr ⟨(i, b), hb⟩) + (P.opAct (op i) (P.logFrame op B o r) b +
            (logical Bad Φ br (Sum.inr ⟨(i, b), hb⟩) + P.opAct (op i) (logL Bad Φ br r) b)) +
              P.opAct (op i) (P.compAct op r (tauBy Bad Φ br)) b =
            P.opAct (op i) (logL Bad Φ br r) b + P.opAct (op i) (P.logFrame op B o r) b +
              P.opAct (op i) (P.compAct op r (tauBy Bad Φ br)) b := by f2_abel
        rw [this]
        exact hD
      · rw [ite_eq_right hg, add_zero]
        have hcorr := hok.gate i hg b hb
        have hcongr : P.opAct (op i) (fun b' => vDec V (br.st i.val b')) b =
            P.opAct (op i) (logL Bad Φ br r) b := by
          refine P.opAct_congr (fun b' hb' => ?_) hb
          rw [logL, logical_of_notMem Bad (by rw [cons_lastLink_gate op hb']; exact hg), ← br.st_eq]
        rw [hcongr] at hcorr
        have : logical Bad Φ br (Sum.inr ⟨(i, b), hb⟩) + P.opAct (op i) (P.logFrame op B o r) b +
              P.opAct (op i) (P.compAct op r (tauBy Bad Φ br)) b =
            (logical Bad Φ br (Sum.inr ⟨(i, b), hb⟩) + P.opAct (op i) (logL Bad Φ br r) b) +
              (P.opAct (op i) (logL Bad Φ br r) b + P.opAct (op i) (P.logFrame op B o r) b +
                P.opAct (op i) (P.compAct op r (tauBy Bad Φ br)) b) := by f2_abel
        rw [this]
        exact V.add_mem hcorr hD
    · have hL : logL Bad Φ br (r + 1) b = logL Bad Φ br r b := by
        rw [logL, logL, lastLink_succ_of_not_acts op b h hb]
      have hF : P.logFrame op B o (r + 1) b = P.logFrame op B o r b := by
        rw [logFrame, dite_eq_left h, dite_eq_right hb]
      rw [hL, hF, compAct_succ P op h, P.opAct_of_not_acts hb]
      exact IH b

/-- **Lemma 14.5** (Gottesman, p. 266) for multi-block circuits in the Pauli-frame model, for
Procedure 14.1 with any criterion whose good exRecs are correct. Let the ideal outcomes of `C` be
deterministic. For every fault path `Φ` of `FT(C)` and every branch of `FT(C)`, the noisy logical
circuit `C` in which the locations whose exRecs are bad are replaced by noisy locations, and all
other locations are ideal, has the same outcome flips on all blocks. -/
theorem exists_logFlip_eqBy (hdet : P.IsDeterministic op) {Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)}
    {br : P.Branches op} (hok : GoodCorrect Bad Φ br) :
    ∃ o : LogicalFaults V op, P.logFlip op ((wiring op).badBy Bad Φ) o = br.flip := by
  refine ⟨logicalFaultsBy Bad Φ br, funext fun b => ?_⟩
  unfold logFlip
  split_ifs with hm
  · rfl
  · have hinv := invariantBy hok n le_rfl b
    have hL : logL Bad Φ br n b = vDec V (br.st n b) := by
      rw [logL, logical_of_notMem Bad (by rw [cons_lastLink_meas op b]; exact hm), ← br.st_eq]
    rw [hok.meas b hm, ← hL]
    have hτ := hdet (tauBy Bad Φ br) (tauBy_mem hok) b
    set x := logL Bad Φ br n b
    set y := P.logFrame op ((wiring op).badBy Bad Φ) (logicalFaultsBy Bad Φ br) n b
    set z := P.compAct op n (tauBy Bad Φ br) b
    have h1 : (x + z) + y ∈ V := by
      have : (x + z) + y = x + y + z := by abel
      rw [this]
      exact hinv
    have h2 := form_eq_of_add_mem P.measOp_mem h1
    rw [map_add, LinearMap.add_apply, hτ, add_zero] at h2
    exact h2.symm

end Lemma145

/-! #### Theorem 14.1 inside `FT(C)` -/

section Count

variable {P op} {Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)} {br : P.Branches op}

theorem sum_optFaults_eq {Φe : Type} (E : ECGadget ι Φe) (s : Finset (Fin m)) (c : Fin m → Bool)
    (θ : Fin m → Φe) :
    ∑ b ∈ s, E.optFaults (c b) (θ b) = ∑ b ∈ s.filter (fun b => c b = false), E.faults (θ b) := by
  rw [sum_filter]
  refine sum_congr rfl fun b _ => ?_
  unfold ECGadget.optFaults
  cases c b <;> simp

/-- **Theorem 14.1 inside `FT(C)`**: with the criterion of Definition 14.4, every exRec that
Procedure 14.1 does not mark bad has at most `t` faults of the branch, hence is correct. -/
theorem goodCorrect_count (hb : br.Confined Φ) : GoodCorrect (Wiring.countBad t) Φ br := by
  have hD := P.decoderSpec
  refine ⟨fun b h0 => ?_, fun i hg b hbact => ?_, fun b hm => ?_⟩
  · -- preparation exRecs
    have hcard := (wiring op).card_faultsIn_le_of_notMem_bad h0
    set c := linkCut (Wiring.countBad t) Φ (Sum.inl b : Link op) with hc
    have hcut : (wiring op).cutOf t Φ (MBLoc.prep b) (Sum.inl b) = c :=
      Wiring.cutBy_of_prod_eq _ rfl
    have hsum := card_prep_le_faultsIn op b (cut := (wiring op).cutOf t Φ (MBLoc.prep b))
      (fun _ => hb.2.1 (Sum.inl b)) (hb.1 b)
    rw [hcut] at hsum
    have hp : P.prep.faults (br.prep b) ≤ Finset.card (α := locTy op Lp Lm Lg₁ Lg₂ (MBLoc.prep b))
        (P.prepLoc.supp (br.prep b)) := P.prepLoc.faults_le _
    have he := P.ecLoc.faults_le (br.ec (Sum.inl b))
    have hfaults : P.prep.faults (br.prep b) + P.ec.optFaults c (br.ec (Sum.inl b)) ≤ t := by
      unfold ECGadget.optFaults
      cases hct : c <;> simp [hct] at hsum ⊢ <;> omega
    exact PrepGadget.optCorrect_of_good hD P.hat_le_prepTarget P.prepTarget_le_dual P.prep_ppp
      P.prep_pcp P.ec_ftec c (br.prep b) (br.ec (Sum.inl b)) hfaults
  · -- gate exRecs
    have hcard := (wiring op).card_faultsIn_le_of_notMem_bad hg
    set lead : Fin m → Link op := fun b' => lastLink op b' i.val with hlead
    set trail : Fin m → Link op := outLink op i with htrail
    set c : Fin m → Bool := fun b' => linkCut (Wiring.countBad t) Φ (trail b') with hc
    have hcut : ∀ b' ∈ (op i).blocks,
        (wiring op).cutOf t Φ (MBLoc.gate i) (trail b') = c b' := fun b' hb' =>
      Wiring.cutBy_of_prod_eq _ (prod_outLink op (MBGate.mem_blocks.mp hb'))
    have hsum := sum_card_gate_le_faultsIn op i (cut := (wiring op).cutOf t Φ (MBLoc.gate i))
      (fun k => P.ecLoc.supp (br.ec k)) (fun b' _ => hb.2.1 (lead b'))
      (fun b' _ _ => hb.2.1 (trail b')) (hb.2.2.1 i)
    rw [filter_congr (q := fun b' => c b' = false) fun b' hb' => by
      rw [← hcut b' hb']] at hsum
    change ∑ b' ∈ (op i).blocks, (P.ecLoc.supp (br.ec (lead b'))).card +
      ∑ b' ∈ (op i).blocks.filter (fun b' => c b' = false),
        (P.ecLoc.supp (br.ec (trail b'))).card + _ ≤ _ at hsum
    have h1 : ∑ b' ∈ (op i).blocks, P.ec.faults (br.ec (lead b')) ≤
        ∑ b' ∈ (op i).blocks, (P.ecLoc.supp (br.ec (lead b'))).card :=
      sum_le_sum fun b' _ => P.ecLoc.faults_le _
    have h2 : ∑ b' ∈ (op i).blocks, P.ec.optFaults (c b') (br.ec (trail b')) ≤
        ∑ b' ∈ (op i).blocks.filter (fun b' => c b' = false),
          (P.ecLoc.supp (br.ec (trail b'))).card := by
      rw [sum_optFaults_eq]
      exact sum_le_sum fun b' _ => P.ecLoc.faults_le _
    have h3 : P.opFaults (op i) (br.gate i) ≤ Finset.card
        (α := locTy op Lp Lm Lg₁ Lg₂ (MBLoc.gate i)) (P.opSupp (op i) (br.gate i)) :=
      P.opFaults_le (op i) (br.gate i)
    have hgood : ∑ b' ∈ (op i).blocks, P.ec.faults (br.ec (lead b')) +
        P.opFaults (op i) (br.gate i) +
        ∑ b' ∈ (op i).blocks, P.ec.optFaults (c b') (br.ec (trail b')) ≤ t := by
      omega
    have hcorr := P.opCorrect_of_good (op i) (br.gate i) (fun b' => br.inFrame (lead b'))
      (fun b' => br.ec (lead b')) (fun b' => br.ec (trail b')) c hgood hbact
    have hst : ∀ b', P.ec.out (br.inFrame (lead b')) (br.ec (lead b')) = br.st i.val b' :=
      fun b' => (br.st_eq b' i.val).symm
    simp only [hst] at hcorr
    have ht : trail b = Sum.inr ⟨(i, b), hbact⟩ := outLink_eq op hbact
    have hl : logical (Wiring.countBad t) Φ br (Sum.inr ⟨(i, b), hbact⟩) =
        vDec V (P.ec.optOut (c b) (P.opOut (op i) (br.gate i) (br.st i.val) b)
          (br.ec (trail b))) := by
      rw [hc]
      dsimp only
      rw [ht]
      rfl
    rw [hl]
    exact hcorr
  · -- measurement exRecs
    have hcard := (wiring op).card_faultsIn_le_of_notMem_bad hm
    have hsum := (wiring op).sum_card_le_card_faultsIn (Φ := Φ) (j := MBLoc.meas b)
      (cut := (wiring op).cutOf t Φ (MBLoc.meas b)) {lastLink op b n}
      (fun k => P.ecLoc.supp (br.ec k)) (P.measLoc.supp (br.meas b))
      (fun k hk => by
        rw [mem_singleton] at hk
        subst hk
        exact Or.inl (cons_lastLink_meas op b))
      (fun k _ a ha => hb.2.1 k a ha) (fun a ha => hb.2.2.2 b a ha)
    rw [sum_singleton] at hsum
    have h1 := P.ecLoc.faults_le (br.ec (lastLink op b n))
    have h2 : P.meas.faults (br.meas b) ≤ Finset.card (α := locTy op Lp Lm Lg₁ Lg₂ (MBLoc.meas b))
        (P.measLoc.supp (br.meas b)) := P.measLoc.faults_le _
    have hmeas := MeasGadget.exRecCorrect_of_good (φ := (br.ec (lastLink op b n), br.meas b)) hD
      P.ec_ftec P.meas_mcp (fun ρ l l' h => form_ideal_congr P.measOp_mem P.base ρ l l' h)
      (br.ρ b) (by
        change P.ec.faults (br.ec (lastLink op b n)) + P.meas.faults (br.meas b) ≤ t
        omega) (br.inFrame (lastLink op b n))
    rw [Branches.flip, br.st_eq]
    change P.meas.outcome (br.ρ b) (P.ec.out (br.inFrame (lastLink op b n))
      (br.ec (lastLink op b n))) (br.meas b) + _ = _
    rw [show P.meas.outcome (br.ρ b) (P.ec.out (br.inFrame (lastLink op b n))
      (br.ec (lastLink op b n))) (br.meas b) = Symp.form (P.base (br.ρ b) +
        vDec V (P.ec.out (br.inFrame (lastLink op b n)) (br.ec (lastLink op b n)))) P.measOp
      from hmeas]
    rw [map_add, LinearMap.add_apply, add_comm, ← add_assoc, ZModModule.add_self, zero_add]
    rfl

/-- **Lemma 14.5** (Gottesman, p. 266) for multi-block circuits in the Pauli-frame model, with the
bad exRecs of Definition 14.4. Let the ideal outcomes of `C` be deterministic. For every fault
path `Φ` of `FT(C)` and every branch of `FT(C)` confined to `Φ`, the noisy logical circuit `C` in
which the locations whose exRecs are bad (Procedure 14.1) are replaced by noisy locations, and all
other locations are ideal, has the same outcome flips. -/
theorem exists_logFlip_eq (hdet : P.IsDeterministic op) (hb : br.Confined Φ) :
    ∃ o : LogicalFaults V op, P.logFlip op ((wiring op).bad t Φ) o = br.flip :=
  exists_logFlip_eqBy hdet (goodCorrect_count hb)

/-- **Theorem 14.2** (Gottesman, p. 253) for multi-block circuits: if every exRec of `FT(C)`
contains at most `t` faults of the fault path, the outcomes are the ideal ones. -/
theorem flip_eq_zero_of_good (hdet : P.IsDeterministic op) (hb : br.Confined Φ)
    (hgood : ∀ j, ((wiring op).faultsIn Φ j fun _ => false).card ≤ t) : br.flip = 0 := by
  obtain ⟨o, ho⟩ := exists_logFlip_eq hdet hb
  rw [← ho, (wiring op).bad_eq_empty_of_faultsIn hgood, logFlip_empty]

end Count

/-! #### Level reduction -/

section LevelReduction

/-- **The noisy fault-tolerant simulation `FT(C)`** of a multi-block circuit (Definition 10.6) in
the Pauli-frame model, as a `NoisyCircuit`: a realization confined to the fault path `Φ` is a
branch of `FT(C)` confined to `Φ`, and its outcome is the tuple of the outcome flips of the
blocks. A realization without faults has the ideal outcome by Theorem 14.2. -/
noncomputable def ftCircuit (hdet : P.IsDeterministic op) :
    NoisyCircuit (Sites op Le Lp Lm Lg₁ Lg₂) (Fin m → F2) where
  Real Φ := {br : P.Branches op // br.Confined Φ}
  out br := pointDistOn br.val.flip
  ideal := pointDistOn 0
  isProbDist_out _ := isProbDist_pointDistOn _
  isProbDist_ideal := isProbDist_pointDistOn _
  out_empty br := by
    change pointDistOn br.val.flip = pointDistOn 0
    rw [flip_eq_zero_of_good hdet br.property fun j => by simp [Wiring.faultsIn]]

/-- **The noisy logical circuit `C`** on `m` blocks in the Pauli-frame model: a realization
confined to `B` is a choice of logical faults at the locations of `B`, and its outcome is the
tuple of the outcome flips. Without faults the flips are `0`. -/
def logCircuit : NoisyCircuit (MBLoc m n) (Fin m → F2) where
  Real _ := LogicalFaults V op
  out {B} o := pointDistOn (P.logFlip op B o)
  ideal := pointDistOn 0
  isProbDist_out _ := isProbDist_pointDistOn _
  isProbDist_ideal := isProbDist_pointDistOn _
  out_empty o := by
    change pointDistOn (P.logFlip op ∅ o) = pointDistOn 0
    rw [logFlip_empty]

variable [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg₁ g)] [∀ g, Fintype (Lg₂ g)]

/-- **Level reduction for multi-block circuits** (Gottesman, Lemma 14.5 and Theorem 14.6, with
the malignant sets of the location `j` all sets of `t + 1` locations of its exRec): an instance of
the library's interface `LevelReduction` between the noisy `FT(C)` and the noisy logical circuit
`C` on `m` blocks with one- and two-block gates, derived from the generic gadget properties. -/
noncomputable def levelReduction (hdet : P.IsDeterministic op) :
    LevelReduction (P.ftCircuit op hdet) (P.logCircuit op) where
  bad := (wiring op).bad t
  malignant j := ((wiring op).exRec j fun _ => false).powersetCard (t + 1)
  sim r := by
    obtain ⟨o, ho⟩ := exists_logFlip_eq hdet r.property
    exact ⟨o, by change pointDistOn _ = pointDistOn _; rw [ho]⟩
  exists_disjoint_witness Φ := (wiring op).exists_disjoint_witness_full Φ

end LevelReduction

end MBProtocol

/-! ### The size of the extended rectangles -/

namespace MBCircuit

variable {m n : ℕ} {G₁ G₂ : Type*} {op : Fin n → MBGate m G₁ G₂}

/-- Two outputs of the same location on the same block are equal. -/
theorem Link.eq_of_prod_eq {k k' : Link op} (hp : k.prod = k'.prod) (hb : k.blk = k'.blk) :
    k = k' := by
  rcases k with b | p <;> rcases k' with b' | p'
  · exact congrArg Sum.inl hb
  · exact absurd hp (by simp [Link.prod, MBLoc.prep, MBLoc.gate])
  · exact absurd hp (by simp [Link.prod, MBLoc.prep, MBLoc.gate])
  · have h1 : p.val.1 = p'.val.1 := by simpa [Link.prod, MBLoc.gate] using hp
    exact congrArg Sum.inr (Subtype.ext (Prod.ext h1 hb))

theorem Link.blk_mem_blocks_of_cons {k : Link op} {i : Fin n} (h : k.cons = MBLoc.gate i) :
    (op i).acts k.blk = true := by
  rw [Link.cons_eq] at h
  rcases nextLoc_cases op k.blk (MBLoc.rk k.prod) with ⟨i', hi', ha⟩ | hm
  · rw [hi'] at h
    have : i' = i := by simpa [MBLoc.gate] using h
    exact this ▸ ha
  · rw [hm] at h
    exact absurd h (by simp [MBLoc.meas, MBLoc.gate])

variable (op)

/-- The links of a location, sent to (output or not, block), are injective. -/
theorem injOn_deg (j : MBLoc m n) :
    Set.InjOn (fun k : Link op => (decide (k.prod = j), k.blk))
      ↑(univ.filter fun k : Link op => (wiring op).cons k = j ∨ (wiring op).prod k = j) := by
  intro k hk k' hk' h
  rw [mem_coe, mem_filter] at hk hk'
  replace hk := hk.2
  replace hk' := hk'.2
  simp only [Prod.mk.injEq, decide_eq_decide] at h
  by_cases hp : k.prod = j
  · exact Link.eq_of_prod_eq (hp.trans (h.1.mp hp).symm) h.2
  · have hc : k.cons = j := hk.resolve_right hp
    have hc' : k'.cons = j := hk'.resolve_right fun h' => hp (h.1.mpr h')
    exact Link.eq_of_cons_eq h.2 (hc.trans hc'.symm)

/-- A preparation exRec has one EC gadget. -/
theorem deg_prep (b : Fin m) : (wiring op).deg (MBLoc.prep b) ≤ 1 := by
  refine (card_le_card_of_injOn _ (t := {(true, b)}) (fun k hk => ?_) (injOn_deg op _)).trans
    (by simp)
  rw [mem_coe, mem_filter] at hk
  replace hk := hk.2
  have hp : k.prod = MBLoc.prep b := by
    refine hk.resolve_left fun hc => ?_
    have := (wiring op).rk_lt k
    change MBLoc.rk k.prod < MBLoc.rk k.cons at this
    change k.cons = MBLoc.prep b at hc
    rw [hc] at this
    simp at this
  rcases k with b' | p
  · have : b' = b := by simpa [Link.prod, MBLoc.prep] using hp
    subst this
    simp [Link.prod, Link.blk]
  · exact absurd hp (by simp [Link.prod, MBLoc.prep, MBLoc.gate])

/-- A measurement exRec has one EC gadget. -/
theorem deg_meas (b : Fin m) : (wiring op).deg (MBLoc.meas b) ≤ 1 := by
  refine (card_le_card_of_injOn _ (t := {(false, b)}) (fun k hk => ?_) (injOn_deg op _)).trans
    (by simp)
  rw [mem_coe, mem_filter] at hk
  replace hk := hk.2
  have hnp : k.prod ≠ MBLoc.meas b := by
    rcases k with b' | p <;> simp [Link.prod, MBLoc.prep, MBLoc.gate, MBLoc.meas]
  have hc : k.cons = MBLoc.meas b := hk.resolve_right hnp
  have hb : k.blk = b := by
    rw [Link.cons_eq] at hc
    rcases nextLoc_cases op k.blk (MBLoc.rk k.prod) with ⟨i', hi', -⟩ | hm
    · rw [hi'] at hc
      exact absurd hc (by simp [MBLoc.meas, MBLoc.gate])
    · rw [hm] at hc
      simpa [MBLoc.meas] using hc
  simp [hnp, hb]

/-- A gate exRec has two EC gadgets per block of the gate. -/
theorem deg_gate (i : Fin n) : (wiring op).deg (MBLoc.gate i) ≤ 2 * (op i).blocks.card := by
  refine (card_le_card_of_injOn _ (t := (univ : Finset Bool) ×ˢ (op i).blocks)
    (fun k hk => ?_) (injOn_deg op _)).trans (by simp)
  rw [mem_coe, mem_filter] at hk
  replace hk := hk.2
  refine mem_product.mpr ⟨mem_univ _, MBGate.mem_blocks.mpr ?_⟩
  rcases hk with hc | hp
  · exact Link.blk_mem_blocks_of_cons hc
  · rcases k with b' | p
    · exact absurd hp (by simp [wiring, Link.prod, MBLoc.prep, MBLoc.gate])
    · have : p.val.1 = i := by simpa [wiring, Link.prod, MBLoc.gate] using hp
      exact this ▸ p.property

end MBCircuit

namespace MBGate

variable {m : ℕ} {G₁ G₂ : Type*}

theorem blocks_one (g : G₁) (b : Fin m) : (one g b : MBGate m G₁ G₂).blocks = {b} := by
  ext b'
  simp [mem_blocks, acts]

end MBGate

namespace MBProtocol

open MBCircuit

variable {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}
  {G₁ G₂ Le Lp Lm : Type} {Lg₁ : G₁ → Type} {Lg₂ : G₂ → Type}
  (P : MBProtocol ι V t G₁ G₂ Le Lp Lm Lg₁ Lg₂) {m n : ℕ} (op : Fin n → MBGate m G₁ G₂)

variable (Le Lp Lm Lg₁ Lg₂) in
/-- The exRecs of a multi-block protocol with EC, preparation, one-block gate, two-block gate and
measurement locations of the types `Le`, `Lp`, `Lg₁ g`, `Lg₂ g` and `Lm` have at most `A`
locations: the preparation exRec (preparation and trailing EC), every one-block gate exRec (two
ECs and the gate gadget), every two-block gate exRec (four ECs and the gate gadget) and the
measurement exRec (leading EC and measurement). -/
def ExRecSizeLE [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg₁ g)]
    [∀ g, Fintype (Lg₂ g)] (A : ℕ) : Prop :=
  Fintype.card Le + Fintype.card Lp ≤ A ∧
    (∀ g, 2 * Fintype.card Le + Fintype.card (Lg₁ g) ≤ A) ∧
    (∀ g, 4 * Fintype.card Le + Fintype.card (Lg₂ g) ≤ A) ∧ Fintype.card Le + Fintype.card Lm ≤ A

variable [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg₁ g)] [∀ g, Fintype (Lg₂ g)]

omit [Fintype ι] in
theorem card_gate_le {A : ℕ} (hA : ExRecSizeLE Le Lp Lm Lg₁ Lg₂ A) :
    ∀ o : MBGate m G₁ G₂,
      2 * o.blocks.card * Fintype.card Le + Fintype.card (o.locTy Lg₁ Lg₂) ≤ A
  | .one g b => by
    rw [MBGate.blocks_one, card_singleton]
    have := hA.2.1 g
    change 2 * 1 * Fintype.card Le + Fintype.card (Lg₁ g) ≤ A
    omega
  | .two g b₁ b₂ h => by
    have hc := (MBGate.two g b₁ b₂ h : MBGate m G₁ G₂).card_blocks_le
    have := hA.2.2.1 g
    change 2 * _ * Fintype.card Le + Fintype.card (Lg₂ g) ≤ A
    nlinarith

omit [Fintype ι] in
/-- **The size of the exRecs of `FT(C)`**: every (truncated) exRec has at most `A` locations. -/
theorem card_exRec_le {A : ℕ} (hA : ExRecSizeLE Le Lp Lm Lg₁ Lg₂ A) (j : MBLoc m n)
    (cut : Link op → Bool) :
    ((wiring op).exRec (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂) j cut).card ≤ A := by
  refine ((wiring op).card_exRec_le j cut).trans ?_
  rcases j with b | i | b
  · have := deg_prep op b
    have h := hA.1
    change (wiring op).deg (MBLoc.prep b) * Fintype.card Le + Fintype.card Lp ≤ A
    nlinarith
  · have := deg_gate op i
    have h := card_gate_le (Le := Le) (Lp := Lp) (Lm := Lm) hA (op i)
    change (wiring op).deg (MBLoc.gate i) * Fintype.card Le +
      Fintype.card ((op i).locTy Lg₁ Lg₂) ≤ A
    nlinarith
  · have := deg_meas op b
    have h := hA.2.2.2
    change (wiring op).deg (MBLoc.meas b) * Fintype.card Le + Fintype.card Lm ≤ A
    nlinarith

variable [DecidableEq Le] [DecidableEq Lp] [DecidableEq Lm] [∀ g, DecidableEq (Lg₁ g)]
  [∀ g, DecidableEq (Lg₂ g)]

instance : DecidableEq (Sites op Le Lp Lm Lg₁ Lg₂) := fun x y => by
  haveI : DecidableEq (Σ j, locTy op Lp Lm Lg₁ Lg₂ j) := inferInstance
  haveI : DecidableEq (Link op × Le) := inferInstance
  exact instDecidableEqSum x y

/-- **Theorem 14.6 for multi-block circuits** (Gottesman, p. 267, eq. (14.42) with the malignant
sets of `t + 1` locations): noise `ν` on `FT(C)` is simulated by the noise `reduce ν` on `C`,
whose rate at the location `j` is the sum, over the sets `S` of `t + 1` locations of the exRec of
`j`, of `∏_{l ∈ S} p_l`. -/
theorem reduce_rate (hdet : P.IsDeterministic op) {I : Type*} [Fintype I]
    (ν : AdvNoise (P.ftCircuit op hdet) I) (j : MBLoc m n) :
    ((P.levelReduction op hdet).reduce ν).out = ν.out ∧
      ((P.levelReduction op hdet).reduce ν).rate j =
        ∑ S ∈ ((wiring op).exRec (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂) j
          fun _ => false).powersetCard (t + 1), ∏ l ∈ S, ν.rate l :=
  ⟨(P.levelReduction op hdet).reduce_out ν, rfl⟩

/-- **Level reduction with uniform rates for multi-block circuits** (Gottesman, eq. (14.49)):
noise of rate at most `q` on `FT(C)` is simulated by noise of rate at most
`A.choose (t + 1) * q ^ (t + 1)` on `C`, when the exRecs have at most `A` locations. -/
theorem levelReduces (hdet : P.IsDeterministic op) (I : Type*) [Fintype I] {A : ℕ}
    (hA : ExRecSizeLE Le Lp Lm Lg₁ Lg₂ A) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (P.ftCircuit op hdet) (P.logCircuit op) q (A.choose (t + 1) * q ^ (t + 1)) :=
  (P.levelReduction op hdet).levelReduces_choose (fun j => (wiring op).exRec j fun _ => false)
    (fun _ => subset_rfl) (fun j => card_exRec_le op hA j _) hq

/-- **One level of fault tolerance for multi-block circuits**: under noise of rate at most `q` on
`FT(C)`, the outcome flips of all `m` blocks are `0` except with probability at most
`(2 m + n) * A.choose (t + 1) * q ^ (t + 1)`, where `2 m + n` is the number of locations of `C`
(Gottesman, Section 14.6.2, eqs. (14.49) and (14.59) for one level). -/
theorem statDist_out_le (hdet : P.IsDeterministic op) {I : Type*} [Fintype I] {A : ℕ}
    (hA : ExRecSizeLE Le Lp Lm Lg₁ Lg₂ A) {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise (P.ftCircuit op hdet) I) (hν : ∀ l, ν.rate l ≤ q) :
    statDist ν.out (pointDistOn 0) ≤ (2 * m + n) * (A.choose (t + 1) * q ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := P.levelReduces op hdet I hA hq ν hν
  rw [← hout]
  have h := ν'.statDist_out_ideal_le_card_mul hrate
  rw [MBLoc.card_eq] at h
  exact_mod_cast h

/-- **One level of fault tolerance for multi-block circuits in threshold form** (Gottesman,
eqs. (14.49), (14.50)): with `c = A.choose (t + 1)` and `p_th = c ^ (-1 / t)`, the outcome of
`FT(C)` under noise of rate `p` is within `(2 m + n) * p_th * (p / p_th) ^ (t + 1)` of ideal. -/
theorem statDist_out_le_thresholdRate (hdet : P.IsDeterministic op) {I : Type*} [Fintype I]
    {A : ℕ} (hA : ExRecSizeLE Le Lp Lm Lg₁ Lg₂ A) (ht : t ≠ 0) (hAt : t + 1 ≤ A) {p : ℝ}
    (hp : 0 ≤ p) (ν : AdvNoise (P.ftCircuit op hdet) I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (pointDistOn 0) ≤ (2 * m + n) * (thresholdRate (A.choose (t + 1)) t *
      (p / thresholdRate (A.choose (t + 1)) t) ^ (t + 1)) := by
  have hc : (0 : ℝ) < A.choose (t + 1) := by exact_mod_cast Nat.choose_pos hAt
  have h := P.statDist_out_le op hdet hA hp ν hν
  have hform := mul_pow_sum_eq_thresholdRate hc ht p 1
  simp only [range_one, sum_singleton, pow_zero, pow_one] at hform
  rwa [show (A.choose (t + 1) : ℝ) * p ^ (t + 1) = p * ((A.choose (t + 1) : ℝ) * p ^ t) by ring,
    hform] at h

end MBProtocol

end PauliFrame

/-! ### Multi-block protocols for every stabilizer code and every CSS code -/

namespace PauliFrame

section Ideal

variable {ι : Type} [Fintype ι] (V : Submodule F2 (Symp ι F2)) (t : ℕ)

/-- The two-block gate gadget of `idealMBProtocol` for the frame action `w`: the ideal decoders,
the ideal two-block gate, and a Pauli error on each block. -/
noncomputable def idealPair (w : Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2) :
    PairGadget ι (Symp ι F2 × Symp ι F2) where
  out e φ := w (vDec V e.1, vDec V e.2) + φ
  faults φ := Symp.weight φ.1 + Symp.weight φ.2

/-- Pauli errors on two blocks are located on the qubits they act on. -/
def pairSympLocated :
    Located (fun φ : Symp ι F2 × Symp ι F2 => Symp.weight φ.1 + Symp.weight φ.2) (ι ⊕ ι) where
  supp φ := (Symp.support φ.1).disjSum (Symp.support φ.2)
  faults_le φ := by
    rw [card_disjSum]
    rfl

variable {V t}

theorem idealPair_isFTGate (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {w : Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2} (hw : IsPairFrameAction V w) :
    (idealPair V w).IsFTGate V t w := by
  refine ⟨fun r₁ r₂ e φ _ _ _ => ⟨⟨φ.1, ?_, ?_⟩, ⟨φ.2, ?_, ?_⟩⟩,
    fun r₁ r₂ e l φ hl₁ hl₂ h₁ h₂ hrs => ?_⟩
  · change Symp.weight φ.1 ≤ r₁ + r₂ + (Symp.weight φ.1 + Symp.weight φ.2)
    omega
  · change (w (vDec V e.1, vDec V e.2) + φ).1 + φ.1 ∈ Symp.dual V
    rw [Prod.fst_add, add_assoc, ZModModule.add_self, add_zero]
    exact (hw.map_dual (vDec V e.1, vDec V e.2) (vDec_mem_dual V _) (vDec_mem_dual V _)).1
  · change Symp.weight φ.2 ≤ r₁ + r₂ + (Symp.weight φ.1 + Symp.weight φ.2)
    omega
  · change (w (vDec V e.1, vDec V e.2) + φ).2 + φ.2 ∈ Symp.dual V
    rw [Prod.snd_add, add_assoc, ZModModule.add_self, add_zero]
    exact (hw.map_dual (vDec V e.1, vDec V e.2) (vDec_mem_dual V _) (vDec_mem_dual V _)).2
  · change r₁ + r₂ + (Symp.weight φ.1 + Symp.weight φ.2) ≤ t at hrs
    have d₁ := idealDec_add_mem hV (span_range_subtype_val V) hd
      (isSympDecoder_minWeightSympDecoder _ t) (by omega) hl₁ h₁
    have d₂ := idealDec_add_mem hV (span_range_subtype_val V) hd
      (isSympDecoder_minWeightSympDecoder _ t) (by omega) hl₂ h₂
    obtain ⟨c₁, c₂⟩ := hw.add_mem (a := (vDec V e.1, vDec V e.2)) (b := l) d₁ d₂
    refine ⟨⟨φ.1, by omega, ?_⟩, ⟨φ.2, by omega, ?_⟩⟩
    · change (w (vDec V e.1, vDec V e.2) + φ).1 + φ.1 + (w l).1 ∈ V
      rw [Prod.fst_add, add_assoc _ φ.1 φ.1, ZModModule.add_self, add_zero]
      exact c₁
    · change (w (vDec V e.1, vDec V e.2) + φ).2 + φ.2 + (w l).2 ∈ V
      rw [Prod.snd_add, add_assoc _ φ.2 φ.2, ZModModule.add_self, add_zero]
      exact c₂

/-- **A located multi-block protocol for every stabilizer code** of distance at least `2 t + 1`,
every family of one-block frame actions `act` and every family of two-block frame actions `act₂`:
`idealProtocol` with ideal two-block gates followed by Pauli errors on both blocks. -/
noncomputable def idealMBProtocol (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {G₁ G₂ : Type} (act : G₁ → (Symp ι F2 →+ Symp ι F2)) (hact : ∀ g, IsFrameAction V (act g))
    (act₂ : G₂ → (Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2))
    (hact₂ : ∀ g, IsPairFrameAction V (act₂ g)) {P : Symp ι F2} (hP : P ∈ Symp.dual V) :
    MBProtocol ι V t G₁ G₂ ι ι (Fin (2 * t + 1)) (fun _ => ι) (fun _ => ι ⊕ ι) where
  toLocatedProtocol := idealProtocol hV hd act hact hP
  Φ₂ _ := Symp ι F2 × Symp ι F2
  gate₂ g := idealPair V (act₂ g)
  act₂ := act₂
  act₂_frame := hact₂
  gate₂_ft g := idealPair_isFTGate hV hd (hact₂ g)
  gate₂Loc _ := pairSympLocated

theorem exRecSizeLE_idealMBProtocol (t : ℕ) {G₁ G₂ : Type} :
    MBProtocol.ExRecSizeLE ι ι (Fin (2 * t + 1)) (fun _ : G₁ => ι) (fun _ : G₂ => ι ⊕ ι)
      (max (6 * Fintype.card ι) (Fintype.card ι + (2 * t + 1))) := by
  refine ⟨le_max_of_le_left (by omega), fun _ => le_max_of_le_left (by dsimp only; omega),
    fun _ => le_max_of_le_left ?_, ?_⟩
  · simp only [Fintype.card_sum]
    omega
  · rw [Fintype.card_fin]
    exact le_max_right _ _

/-- **One level of fault tolerance for multi-block circuits on every stabilizer code**: the
multi-block level reduction applied to `idealMBProtocol`, for every circuit of one- and two-block
gates on `m` blocks, with exRecs of at most `A = max (6 |ι|) (|ι| + 2 t + 1)` locations. -/
theorem idealMBProtocol_statDist_out_le [DecidableEq ι] (hV : V ≤ Symp.dual V)
    (hd : DistGE V (2 * t + 1)) {G₁ G₂ : Type} (act : G₁ → (Symp ι F2 →+ Symp ι F2))
    (hact : ∀ g, IsFrameAction V (act g))
    (act₂ : G₂ → (Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2))
    (hact₂ : ∀ g, IsPairFrameAction V (act₂ g)) {P : Symp ι F2} (hP : P ∈ Symp.dual V)
    {m n : ℕ} (op : Fin n → MBGate m G₁ G₂) {I : Type*} [Fintype I] {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise ((idealMBProtocol hV hd act hact act₂ hact₂ hP).ftCircuit op
      ((idealMBProtocol hV hd act hact act₂ hact₂ hP).isDeterministic_of_prepTarget_eq op rfl))
      I)
    (hν : ∀ l, ν.rate l ≤ q) :
    statDist ν.out (pointDistOn 0) ≤ (2 * m + n) *
      ((max (6 * Fintype.card ι) (Fintype.card ι + (2 * t + 1))).choose (t + 1) *
        q ^ (t + 1)) :=
  (idealMBProtocol hV hd act hact act₂ hact₂ hP).statDist_out_le op _
    (exRecSizeLE_idealMBProtocol t) hq ν hν

/-- **A located multi-block protocol with the transversal `CNOT` for every CSS code** of distance
at least `2 t + 1`: `idealProtocol` for the one-block gates, and the transversal `CNOT` gadget
(with its faults located on the pairs of qubits) as the two-block gate. -/
noncomputable def cssCNOTProtocol [DecidableEq ι] (C : CSSCode ι)
    (hd : C.toStabCode.DistGE (2 * t + 1)) {G₁ : Type} (act : G₁ → (Symp ι F2 →+ Symp ι F2))
    (hact : ∀ g, IsFrameAction C.toStabCode.hat (act g)) {P : Symp ι F2}
    (hP : P ∈ Symp.dual C.toStabCode.hat) :
    MBProtocol ι C.toStabCode.hat t G₁ Unit ι ι (Fin (2 * t + 1)) (fun _ => ι) (fun _ => ι) where
  toLocatedProtocol := idealProtocol C.toStabCode.hat_le_dual (StabCode.distGE_iff_frame.1 hd)
    act hact hP
  Φ₂ _ := Symp ι F2 × Symp ι F2
  gate₂ _ := transversalCNOT
  act₂ _ := cnotHom
  act₂_frame _ := isPairFrameAction_cnotHom C
  gate₂_ft _ := transversalCNOT_isFTGate C t
  gate₂Loc _ := transversalCNOTLocated

theorem exRecSizeLE_cssCNOTProtocol (t : ℕ) {G₁ : Type} :
    MBProtocol.ExRecSizeLE ι ι (Fin (2 * t + 1)) (fun _ : G₁ => ι) (fun _ : Unit => ι)
      (max (5 * Fintype.card ι) (Fintype.card ι + (2 * t + 1))) := by
  refine ⟨le_max_of_le_left (by omega), fun _ => le_max_of_le_left (by dsimp only; omega),
    fun _ => le_max_of_le_left (by dsimp only; omega), ?_⟩
  rw [Fintype.card_fin]
  exact le_max_right _ _

/-- **One level of fault tolerance for circuits with transversal `CNOT`s on every CSS code**: for
every circuit on `m` blocks of one-block gates and transversal `CNOT`s between blocks, the
outcomes of `FT(C)` under adversarial local stochastic noise of rate `q` are within
`(2 m + n) * A.choose (t + 1) * q ^ (t + 1)` of ideal, `A = max (5 |ι|) (|ι| + 2 t + 1)`. The
transversal `CNOT` exRecs are the two-block exRecs of eqs. (14.2), (14.6) and (14.7). -/
theorem cssCNOTProtocol_statDist_out_le [DecidableEq ι] (C : CSSCode ι)
    (hd : C.toStabCode.DistGE (2 * t + 1)) {G₁ : Type} (act : G₁ → (Symp ι F2 →+ Symp ι F2))
    (hact : ∀ g, IsFrameAction C.toStabCode.hat (act g)) {P : Symp ι F2}
    (hP : P ∈ Symp.dual C.toStabCode.hat) {m n : ℕ} (op : Fin n → MBGate m G₁ Unit)
    {I : Type*} [Fintype I] {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise ((cssCNOTProtocol C hd act hact hP).ftCircuit op
      ((cssCNOTProtocol C hd act hact hP).isDeterministic_of_prepTarget_eq op rfl)) I)
    (hν : ∀ l, ν.rate l ≤ q) :
    statDist ν.out (pointDistOn 0) ≤ (2 * m + n) *
      ((max (5 * Fintype.card ι) (Fintype.card ι + (2 * t + 1))).choose (t + 1) *
        q ^ (t + 1)) :=
  (cssCNOTProtocol C hd act hact hP).statDist_out_le op _ (exRecSizeLE_cssCNOTProtocol t) hq ν hν

end Ideal

end PauliFrame
