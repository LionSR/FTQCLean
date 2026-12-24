/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSPieceRun
import FTQCLean.FT.Threshold.AGP.CSSCompile

/-!
# The gadgets of `FT(C)` on codewords, with a tape

The gadgets of `FT(C)` (`AGP.Compile.gadOps`, `AGP.ecS`) act on the words of their data blocks,
in one picture and without faults, as follows; the tape of the gadget adds codewords, which do not
change the syndrome, and, except at a preparation, do not change the parity:

* **the EC gadget** keeps the word of its data block up to a codeword of even parity, and its
  syndrome measurement read in the picture records the word of the data block up to a codeword
  (`AGP.Compile.wd_ec`, `AGP.Compile.ecTape_codeword`); its ancillas are prepared inside it, so
  their bits before it do not matter;
* **the preparation gadget** puts a codeword on its data block, whatever its bits before; in the
  picture that sees its basis the codeword has even parity (`AGP.Compile.wd_prep`,
  `AGP.Compile.prepTape_codeword`);
* **the `CNOT` gadget** adds the word of its control block of the picture to its target block
  (`AGP.Compile.wd_cnot0`, `AGP.Compile.wd_cnot7`);
* **the measurement gadget** records the word of its block in the picture that sees its basis
  (`AGP.Compile.wd_meas`), and in the other picture adds the tape bits of its qubits;
* **the wait gadget** keeps its block (`AGP.Compile.wd_wait`).

Each statement is the linear algebra of the frame run of the gadget (`AGP.pieceRun`): it is
checked in the kernel on the single bits of the input and the single bits of the tape, and holds
at every input and tape by additivity (`AGP.sum_run_ofBits`, `AGP.sum_run_tapeVec`).

## Main statements

* `AGP.Compile.wd_ec`, `AGP.Compile.wd_prep`, `AGP.Compile.wd_cnot0`, `AGP.Compile.wd_cnot7`,
  `AGP.Compile.wd_meas`, `AGP.Compile.wd_wait`: the gadgets on words.
* `AGP.Compile.ecTape_codeword`, `AGP.Compile.prepTape_codeword`: their tapes add codewords.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 7.2.2, 8.1,
Figs. 7, 12; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1, Section 12.3.
-/

namespace AGP

namespace Compile

open FrameCircuit

/-! ### Words of single bits -/

/-- The word with the single bit `i`. -/
def unitW (i : ℕ) : CSSTower.W7 :=
  fun j => decide ((j : ℕ) = i)

/-- The single fault component `1` at the location `a`. -/
def single (a : ℕ) : ℕ → ℕ :=
  fun j => if j = a then 1 else 0

/-- The syndrome of the word of a state is additive in the state. -/
theorem syn_wd_xor (b y z : ℕ) : CSSTower.syn (wd (y ^^^ z) b) =
    CSSTower.syn (wd y b) + CSSTower.syn (wd z b) := by
  rw [wd_xor, CSSTower.syn_add]

/-- The parity of the word of a state is additive in the state. -/
theorem par_wd_xor (b y z : ℕ) : CSSTower.par (wd (y ^^^ z) b) =
    CSSTower.par (wd y b) + CSSTower.par (wd z b) := by
  rw [wd_xor, CSSTower.par_add]

/-! ### The EC gadget -/

/-- The frame steps of the EC gadget in the picture `p`, its tape bits made faults. -/
def ecSteps (p : Pic) : List Step :=
  stepsFrom p 0 ((ecS 0 0 true).map (Op.tapeOp p))

/-- The first qubit of the ancilla whose measurement the picture `p` reads in the EC gadget: the
`|+̄⟩` ancilla in the `X` picture, the `|0̄⟩` ancilla in the `Z` picture. -/
def synPos : Pic → ℕ
  | .X => 28
  | .Z => 14

/-- The check of the tape of the EC gadget: every single tape bit adds a codeword of even parity
to the data block and a codeword to the syndrome measurement. -/
def ecCheckTape (p : Pic) (a k : ℕ) : Bool :=
  (List.range' a k).all fun t => !((ecS 0 0 true).getD t (.restG 0)).isTape p ||
    (decide (CSSTower.syn (wd (run (single t) (ecSteps p) 0) 0) = 0) &&
      !CSSTower.par (wd (run (single t) (ecSteps p) 0) 0) &&
      decide (CSSTower.syn (wd (run (single t) (ecSteps p) 0) (synPos p)) = 0))

/-- The check of the data block of the EC gadget: a single bit of the data block stays, and is
recorded by the syndrome measurement. -/
def ecCheckData (p : Pic) : Bool :=
  (List.range 7).all fun i =>
    decide (wd (run (fun _ => 0) (ecSteps p) (2 ^ i)) 0 = unitW i) &&
      decide (wd (run (fun _ => 0) (ecSteps p) (2 ^ i)) (synPos p) = unitW i)

/-- The check of the ancillas of the EC gadget: a single bit of an ancilla before the gadget does
not reach the data block or the syndrome measurement. -/
def ecCheckAnc (p : Pic) : Bool :=
  (List.range' 14 28).all fun q =>
    decide (wd (run (fun _ => 0) (ecSteps p) (2 ^ q)) 0 = 0) &&
      decide (wd (run (fun _ => 0) (ecSteps p) (2 ^ q)) (synPos p) = 0)

theorem ecCheckTape_X0 : ecCheckTape .X 0 52 = true := by decide +kernel
theorem ecCheckTape_X1 : ecCheckTape .X 52 52 = true := by decide +kernel
theorem ecCheckTape_X2 : ecCheckTape .X 104 52 = true := by decide +kernel
theorem ecCheckTape_Z0 : ecCheckTape .Z 0 52 = true := by decide +kernel
theorem ecCheckTape_Z1 : ecCheckTape .Z 52 52 = true := by decide +kernel
theorem ecCheckTape_Z2 : ecCheckTape .Z 104 52 = true := by decide +kernel
theorem ecCheckData_X : ecCheckData .X = true := by decide +kernel
theorem ecCheckData_Z : ecCheckData .Z = true := by decide +kernel
theorem ecCheckAnc_X : ecCheckAnc .X = true := by decide +kernel
theorem ecCheckAnc_Z : ecCheckAnc .Z = true := by decide +kernel

/-! ### From single bits to all inputs and tapes -/

/-- The offset form of a single bit: the bit `q - o` of the word for `o ≤ q < o + 7`. -/
def offW (o q : ℕ) : CSSTower.W7 :=
  if o ≤ q ∧ q < o + 7 then unitW (q - o) else 0

/-- **The sum of the single bits from an offset**: the bits `f q` placed at `q - o` for
`o ≤ q < o + 7` give the word of the bits `f` from `o`. -/
theorem sum_offW (f : ℕ → Bool) {N : ℕ} (o : ℕ) (hN : o + 7 ≤ N) :
    (∑ q ∈ Finset.range N, if f q then offW o q else 0) = fun i : Fin 7 => f (o + i) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single (o + (j : ℕ))]
  · cases hfj : f (o + j)
    · rfl
    · change offW o (o + j) j = true
      simp [offW, unitW]
  · intro q hq hne
    cases hfq : f q
    · rfl
    · change offW o q j = false
      unfold offW
      split_ifs with h
      · exact decide_eq_false (by omega)
      · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- A sum of indicator terms of a sum is the sum of the sums. -/
theorem sum_ite_add (f : ℕ → Bool) (E E' : ℕ → CSSTower.W7) (N : ℕ) :
    (∑ q ∈ Finset.range N, if f q then E q + E' q else 0) =
      (∑ q ∈ Finset.range N, if f q then E q else 0) +
        ∑ q ∈ Finset.range N, if f q then E' q else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- **The word of the run without tape from single input bits.** -/
theorem wd_run_ofBits (ss : List Step) (f : ℕ → Bool) (N b : ℕ) (E : ℕ → CSSTower.W7)
    (hE : ∀ q < N, f q = true → wd (run (fun _ => 0) ss (2 ^ q)) b = E q) :
    wd (run (fun _ => 0) ss (ofBits f N)) b = ∑ q ∈ Finset.range N, if f q then E q else 0 := by
  rw [sum_run_ofBits (fun y => wd y b) (fun y z => wd_xor y z b)]
  refine Finset.sum_congr rfl fun q hq => ?_
  cases hf : f q
  · rfl
  · exact hE q (Finset.mem_range.mp hq) hf

/-- **The word of a frame run** is that of the run without tape plus that of the tape alone. -/
theorem wd_pieceRun (os : List Op) (p : Pic) (ω : ℕ → Bool) (x b : ℕ) :
    wd (pieceRun os p ω x) b =
      wd (run (fun _ => 0) (stepsFrom p 0 (os.map (Op.tapeOp p))) x) b +
        wd (run (tapeVec os p ω) (stepsFrom p 0 (os.map (Op.tapeOp p))) 0) b := by
  rw [pieceRun, run_eq_xor, wd_xor]

/-- **A function of the word that vanishes on every single tape bit vanishes on the tape.** -/
theorem eq_zero_of_tape {W : Type} [AddCommGroup W] (G : ℕ → W)
    (hG : ∀ y z, G (y ^^^ z) = G y + G z) (os : List Op) (p : Pic) (ω : ℕ → Bool)
    (h : ∀ a < os.length, (os.getD a (.restG 0)).isTape p = true →
      G (run (single a) (stepsFrom p 0 (os.map (Op.tapeOp p))) 0) = 0) :
    G (run (tapeVec os p ω) (stepsFrom p 0 (os.map (Op.tapeOp p))) 0) = 0 := by
  rw [sum_run_tapeVec G hG _ _ os.length (tapeVec_cases os p ω)]
  refine Finset.sum_eq_zero fun a ha => ?_
  split_ifs with h1
  · have ht : (os.getD a (.restG 0)).isTape p = true := by
      by_contra hn
      unfold tapeVec at h1
      rw [Bool.eq_false_iff.mpr hn, Bool.false_and] at h1
      simp at h1
    exact h a (Finset.mem_range.mp ha) ht
  · rfl

/-- The tape of a list of locations without tape bits in the picture is zero. -/
theorem tapeVec_eq_zero {os : List Op} {p : Pic} (h : (os.all fun o => !o.isTape p) = true)
    (ω : ℕ → Bool) : tapeVec os p ω = fun _ => 0 := by
  funext a
  unfold tapeVec
  by_cases ha : a < os.length
  · have := List.all_eq_true.mp h _ (List.getElem_mem ha)
    rw [List.getD_eq_getElem _ _ ha]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    simp [this]
  · simp [ha]

/-! ### The EC gadget on codewords -/

/-- **The tape of the EC gadget** in the picture `p`: its frame run from the zero state. -/
def ecTape (p : Pic) (ω : ℕ → Bool) : ℕ :=
  run (tapeVec (ecS 0 0 true) p ω) (ecSteps p) 0

/-- **The tape of the EC gadget adds a codeword of even parity to its data block, and a codeword
to its syndrome measurement.** -/
theorem ecTape_codeword (p : Pic) (ω : ℕ → Bool) :
    CSSTower.syn (wd (ecTape p ω) 0) = 0 ∧ CSSTower.par (wd (ecTape p ω) 0) = false ∧
      CSSTower.syn (wd (ecTape p ω) (synPos p)) = 0 := by
  have hlen : (ecS 0 0 true).length = 156 := length_ecS 0 0 true
  have hT : ∀ a < 156, ((ecS 0 0 true).getD a (.restG 0)).isTape p = true →
      CSSTower.syn (wd (run (single a) (ecSteps p) 0) 0) = 0 ∧
        CSSTower.par (wd (run (single a) (ecSteps p) 0) 0) = false ∧
        CSSTower.syn (wd (run (single a) (ecSteps p) 0) (synPos p)) = 0 := by
    intro a ha ht
    obtain ⟨c, hc, hca⟩ : ∃ c, ecCheckTape p c 52 = true ∧ c ≤ a ∧ a < c + 52 := by
      rcases (by omega : a < 52 ∨ (52 ≤ a ∧ a < 104) ∨ 104 ≤ a) with h | h | h <;> cases p
      · exact ⟨0, ecCheckTape_X0, by omega⟩
      · exact ⟨0, ecCheckTape_Z0, by omega⟩
      · exact ⟨52, ecCheckTape_X1, by omega⟩
      · exact ⟨52, ecCheckTape_Z1, by omega⟩
      · exact ⟨104, ecCheckTape_X2, by omega⟩
      · exact ⟨104, ecCheckTape_Z2, by omega⟩
    have := List.all_eq_true.mp hc a (List.mem_range'_1.mpr ⟨hca.1, hca.2⟩)
    simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨?_, ?_, ?_⟩
  · exact eq_zero_of_tape (fun y => CSSTower.syn (wd y 0)) (fun y z => syn_wd_xor 0 y z) _ p ω
      (fun a ha ht => (hT a (hlen ▸ ha) ht).1)
  · exact eq_zero_of_tape (fun y => CSSTower.par (wd y 0)) (fun y z => par_wd_xor 0 y z) _ p ω
      (fun a ha ht => (hT a (hlen ▸ ha) ht).2.1)
  · exact eq_zero_of_tape (fun y => CSSTower.syn (wd y (synPos p)))
      (fun y z => syn_wd_xor (synPos p) y z) _ p ω (fun a ha ht => (hT a (hlen ▸ ha) ht).2.2)

/-- **The EC gadget on its data block**, with any bits of its ancillas before it: its data block
and its syndrome measurement read in the picture hold the word of the data block plus the word of
the tape. -/
theorem wd_ec (p : Pic) (ω : ℕ → Bool) (f : ℕ → Bool)
    (hf : ∀ q, 7 ≤ q → q < 14 → f q = false) {b : ℕ} (hb : b = 0 ∨ b = synPos p) :
    wd (pieceRun (ecS 0 0 true) p ω (ofBits f 42)) b = (fun i : Fin 7 => f i) +
      wd (ecTape p ω) b := by
  rw [wd_pieceRun, ← ecSteps, ← ecTape]
  congr 1
  rw [wd_run_ofBits (ecSteps p) f 42 b (offW 0) fun q hq hfq => ?_, sum_offW f 0 (by omega)]
  · simp only [Nat.zero_add]
  · by_cases h1 : q < 7
    · have := List.all_eq_true.mp (show ecCheckData p = true by cases p <;> decide +kernel) q
        (List.mem_range.mpr h1)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [offW, Nat.zero_le, true_and, Nat.zero_add, h1, ↓reduceIte, Nat.sub_zero]
      rcases hb with rfl | rfl
      · exact this.1
      · exact this.2
    · have h2 : 14 ≤ q := by
        by_contra h
        rw [hf q (by omega) (by omega)] at hfq
        exact Bool.false_ne_true hfq
      have := List.all_eq_true.mp (show ecCheckAnc p = true by cases p <;> decide +kernel) q
        (List.mem_range'_1.mpr ⟨h2, by omega⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [offW, Nat.zero_le, true_and, Nat.zero_add, h1, ↓reduceIte]
      rcases hb with rfl | rfl
      · exact this.1
      · exact this.2

/-! ### The gadgets of the locations -/

/-- The preparation gadget of `|0̄⟩` (`|+̄⟩` for `b`) with its switch locations. -/
def prepOps (b : Bool) : List Op :=
  OneBlock.prepGadget b ++ tr switchOp

/-- The transversal `CNOT` gadget from the block `0` to the block `1`. -/
def cnotOps : List Op :=
  tr fun i => Op.cnot i (7 + i)

/-- The transversal measurement gadget of `Z` (of `X` for `b`). -/
def measOps (b : Bool) : List Op :=
  tr fun i => if b then Op.measX i else Op.measZ i

/-- The transversal wait gadget. -/
def waitOps : List Op :=
  tr Op.restG

theorem gadOps_prep {Q : Type} (b : Bool) (q : Q) : gadOps b (.prep q) = prepOps b := rfl

theorem gadOps_cnot {Q : Type} (b : Bool) (a c : Q) (h : a ≠ c) :
    gadOps b (.cnot a c h) = cnotOps := rfl

theorem gadOps_meas {Q : Type} (b : Bool) (q : Q) : gadOps b (.meas q) = measOps b := rfl

theorem gadOps_wait {Q : Type} (b : Bool) (q : Q) : gadOps b (.wait q) = waitOps := rfl

/-- The frame steps of a gadget in the picture `p`, its tape bits made faults. -/
def gSteps (os : List Op) (p : Pic) : List Step :=
  stepsFrom p 0 (os.map (Op.tapeOp p))

/-- The check that the input bits `q < n` reach the word at `b` as `E q`. -/
def inCheck (os : List Op) (p : Pic) (n b : ℕ) (E : ℕ → CSSTower.W7) : Bool :=
  (List.range n).all fun q => decide (wd (run (fun _ => 0) (gSteps os p) (2 ^ q)) b = E q)

/-- The check that every single tape bit adds a codeword to the word at `0`, of even parity when
`ev`. -/
def tapeCheck (os : List Op) (p : Pic) (ev : Bool) : Bool :=
  (List.range os.length).all fun t => !(os.getD t (.restG 0)).isTape p ||
    (decide (CSSTower.syn (wd (run (single t) (gSteps os p) 0) 0) = 0) &&
      (!ev || !CSSTower.par (wd (run (single t) (gSteps os p) 0) 0)))

/-- The check that no location has a tape bit in the picture. -/
def noTape (os : List Op) (p : Pic) : Bool :=
  os.all fun o => !o.isTape p

theorem prep_in (b : Bool) (p : Pic) : inCheck (prepOps b) p 14 0 (fun _ => 0) = true := by
  cases b <;> cases p <;> decide +kernel

theorem prep_tape (b : Bool) (p : Pic) : tapeCheck (prepOps b) p (!p.basis b) = true := by
  cases b <;> cases p <;> decide +kernel

theorem cnot_in0 (p : Pic) :
    inCheck cnotOps p 14 0 (fun q => offW 0 q + if p = .Z then offW 7 q else 0) = true := by
  cases p <;> decide +kernel

theorem cnot_in7 (p : Pic) :
    inCheck cnotOps p 14 7 (fun q => offW 7 q + if p = .X then offW 0 q else 0) = true := by
  cases p <;> decide +kernel

theorem cnot_noTape (p : Pic) : noTape cnotOps p = true := by
  cases p <;> decide +kernel

theorem meas_in (b : Bool) (p : Pic) : inCheck (measOps b) p 7 0 (offW 0) = true := by
  cases b <;> cases p <;> decide +kernel

theorem meas_noTape (b : Bool) (p : Pic) (h : p.basis b = false) :
    noTape (measOps b) p = true := by
  cases b <;> cases p <;> first | decide +kernel | exact absurd h (by decide)

theorem wait_in (p : Pic) : inCheck waitOps p 7 0 (offW 0) = true := by
  cases p <;> decide +kernel

theorem wait_noTape (p : Pic) : noTape waitOps p = true := by
  cases p <;> decide +kernel

/-! ### The gadgets on words -/

/-- **The tape of a gadget** in the picture `p`: its frame run from the zero state. -/
def gTape (os : List Op) (p : Pic) (ω : ℕ → Bool) : ℕ :=
  run (tapeVec os p ω) (gSteps os p) 0

/-- A gadget without tape bits in the picture has the zero tape. -/
theorem wd_gTape_eq_zero {os : List Op} {p : Pic} (h : noTape os p = true) (ω : ℕ → Bool)
    (b : ℕ) : wd (gTape os p ω) b = 0 := by
  rw [gTape, tapeVec_eq_zero h, run_zero_zero]
  funext i
  simp only [wd, Nat.zero_testBit]
  rfl

/-- The value of a passed input check at one input bit. -/
theorem wd_of_inCheck {os : List Op} {p : Pic} {n b : ℕ} {E : ℕ → CSSTower.W7}
    (h : inCheck os p n b E = true) {q : ℕ} (hq : q < n) :
    wd (run (fun _ => 0) (gSteps os p) (2 ^ q)) b = E q := by
  have := List.all_eq_true.mp h q (List.mem_range.mpr hq)
  simpa using this

/-- **The preparation gadget puts the word of its tape on its data block**, whatever its bits
before. -/
theorem wd_prep (b : Bool) (p : Pic) (ω f : ℕ → Bool) :
    wd (pieceRun (prepOps b) p ω (ofBits f 14)) 0 = wd (gTape (prepOps b) p ω) 0 := by
  rw [wd_pieceRun, ← gSteps, ← gTape,
    wd_run_ofBits _ f 14 0 (fun _ => 0) fun q hq _ => wd_of_inCheck (prep_in b p) hq]
  simp

/-- **The tape of the preparation gadget is a codeword**, of even parity in the picture that sees
the basis of the preparation. -/
theorem prepTape_codeword (b : Bool) (p : Pic) (ω : ℕ → Bool) :
    CSSTower.syn (wd (gTape (prepOps b) p ω) 0) = 0 ∧
      (p.basis b = false → CSSTower.par (wd (gTape (prepOps b) p ω) 0) = false) := by
  have hT : ∀ a < (prepOps b).length, ((prepOps b).getD a (.restG 0)).isTape p = true →
      CSSTower.syn (wd (run (single a) (gSteps (prepOps b) p) 0) 0) = 0 ∧
        (p.basis b = false →
          CSSTower.par (wd (run (single a) (gSteps (prepOps b) p) 0) 0) = false) := by
    intro a ha ht
    have := List.all_eq_true.mp (prep_tape b p) a (List.mem_range.mpr ha)
    simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
    refine ⟨this.1, fun hb => ?_⟩
    rcases this.2 with h | h
    · rw [hb] at h
      exact absurd h (by decide)
    · exact h
  refine ⟨eq_zero_of_tape (fun y => CSSTower.syn (wd y 0)) (fun y z => syn_wd_xor 0 y z) _ p ω
    fun a ha ht => (hT a ha ht).1, fun hb => ?_⟩
  exact eq_zero_of_tape (fun y => CSSTower.par (wd y 0)) (fun y z => par_wd_xor 0 y z) _ p ω
    fun a ha ht => (hT a ha ht).2 hb

/-- **The `CNOT` gadget on its control block**: in the `Z` picture the target block is added. -/
theorem wd_cnot0 (p : Pic) (ω f : ℕ → Bool) :
    wd (pieceRun cnotOps p ω (ofBits f 14)) 0 =
      (fun i : Fin 7 => f i) + if p = .Z then (fun i : Fin 7 => f (7 + i)) else 0 := by
  rw [wd_pieceRun, ← gSteps, ← gTape, wd_gTape_eq_zero (cnot_noTape p), add_zero,
    wd_run_ofBits _ f 14 0 _ fun q hq _ => wd_of_inCheck (cnot_in0 p) hq, sum_ite_add,
    sum_offW f 0 (by omega)]
  simp only [Nat.zero_add]
  congr 1
  cases p
  · simp
  · exact sum_offW f 7 (by omega)

/-- **The `CNOT` gadget on its target block**: in the `X` picture the control block is added. -/
theorem wd_cnot7 (p : Pic) (ω f : ℕ → Bool) :
    wd (pieceRun cnotOps p ω (ofBits f 14)) 7 =
      (fun i : Fin 7 => f (7 + i)) + if p = .X then (fun i : Fin 7 => f i) else 0 := by
  rw [wd_pieceRun, ← gSteps, ← gTape, wd_gTape_eq_zero (cnot_noTape p), add_zero,
    wd_run_ofBits _ f 14 7 _ fun q hq _ => wd_of_inCheck (cnot_in7 p) hq, sum_ite_add,
    sum_offW f 7 (by omega)]
  congr 1
  cases p
  · have := sum_offW f 0 (N := 14) (by omega)
    simp only [Nat.zero_add] at this
    simpa using this
  · simp

/-- **The measurement gadget on its block**, in the picture that sees its basis. -/
theorem wd_meas (b : Bool) (p : Pic) (hb : p.basis b = false) (ω f : ℕ → Bool) :
    wd (pieceRun (measOps b) p ω (ofBits f 7)) 0 = fun i : Fin 7 => f i := by
  rw [wd_pieceRun, ← gSteps, ← gTape, wd_gTape_eq_zero (meas_noTape b p hb), add_zero,
    wd_run_ofBits _ f 7 0 _ fun q hq _ => wd_of_inCheck (meas_in b p) hq,
    sum_offW f 0 (by omega)]
  simp only [Nat.zero_add]

/-- **The wait gadget keeps its block.** -/
theorem wd_wait (p : Pic) (ω f : ℕ → Bool) :
    wd (pieceRun waitOps p ω (ofBits f 7)) 0 = fun i : Fin 7 => f i := by
  rw [wd_pieceRun, ← gSteps, ← gTape, wd_gTape_eq_zero (wait_noTape p), add_zero,
    wd_run_ofBits _ f 7 0 _ fun q hq _ => wd_of_inCheck (wait_in p) hq,
    sum_offW f 0 (by omega)]
  simp only [Nat.zero_add]

/-! ### The measurements read by the decoder -/

/-- The syndrome measurement of the EC gadget read in the picture `p` measures the ancilla block
from `synPos p`. -/
theorem measuredIn_ecS (p : Pic) : ∀ i < 7,
    ((ecS 0 0 true).getD (synBase p + i) (.restG 0)).measuredIn p = some (synPos p + i) := by
  cases p <;> decide +kernel

/-- No location of the EC gadget acts on a qubit after measuring it. -/
theorem isMeasuredLast_ecS : IsMeasuredLast (ecS 0 0 true) := by
  decide +kernel

/-- The measurement gadget, in the picture that sees its basis, measures its block. -/
theorem measuredIn_measOps (b : Bool) (p : Pic) (hb : p.basis b = false) : ∀ i < 7,
    ((measOps b).getD i (.restG 0)).measuredIn p = some i := by
  cases b <;> cases p <;> first | decide +kernel | exact absurd hb (by decide)

/-- No location of the measurement gadget acts on a qubit after measuring it. -/
theorem isMeasuredLast_measOps (b : Bool) : IsMeasuredLast (measOps b) := by
  cases b <;> decide +kernel

/-- The locations of the EC gadget act on qubits below `42`. -/
theorem isCSSOn_ecS : ∀ o ∈ ecS 0 0 true, o.IsCSSOn 42 := by
  decide +kernel

/-- The locations of the preparation gadget act on qubits below `14`. -/
theorem isCSSOn_prepOps (b : Bool) : ∀ o ∈ prepOps b, o.IsCSSOn 14 := by
  cases b <;> decide +kernel

/-- The locations of the `CNOT` gadget act on qubits below `14`. -/
theorem isCSSOn_cnotOps : ∀ o ∈ cnotOps, o.IsCSSOn 14 := by
  decide +kernel

/-- The locations of the measurement gadget act on qubits below `7`. -/
theorem isCSSOn_measOps (b : Bool) : ∀ o ∈ measOps b, o.IsCSSOn 7 := by
  cases b <;> decide +kernel

/-- The locations of the wait gadget act on qubits below `7`. -/
theorem isCSSOn_waitOps : ∀ o ∈ waitOps, o.IsCSSOn 7 := by
  decide +kernel

end Compile

end AGP
