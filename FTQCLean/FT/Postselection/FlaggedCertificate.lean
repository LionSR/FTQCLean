/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Circuit
import FTQCLean.Stabilizer.ColorCode

/-!
# The fault certificate of the `Z`-flagged `d = 3` check

The Clifford part of the `Z`-flagged distance-3 double check of Chan, Strikis, Sun, Cai
(arXiv:2609.17706, Section 6, Figure 8; gate list from the Crumble circuit linked in the caption,
transcription and cross-check in `docs/research/cultivation_coherent_circuit.md`, §11), on
15 qubits:
* data `dq = ![6, 3, 10, 0, 12, 8, 13]`, labelled so that the faces of `tri7` are the
  plaquettes of the circuit; the root `6`;
* partners `1, 2, 5, 7, 11, 14` (prepared in `|+⟩`, measured in `X`), flags `4, 9` (prepared in
  `|0⟩`, measured in `Z`);
* the forward half `gA` (six CNOT layers, 16 gates), the root measurement `MX 6` with reset,
  and the backward half `gB = gA.reverse`. In the figure the last layer lists its disjoint CNOTs
  in another order, which is the same operator.

A Pauli fault at a position is moved to the end (`frame`): the root syndrome (a `Z` on the root
at `MX 6`) and the final Pauli. `frameM` does the same on bit masks; `frame_eq` checks that they
agree on every fault of `faults` (912 terms: `X`, `Y`, `Z` on every live qubit after every
layer, the nine two-qubit Paulis on every CNOT after its layer; the flags are live from the first
layer on).

`accept r x z`: the frame is rejected (root syndrome, `Z` on a partner, `X` on a flag), or its
data part `X^a Z^b` passes `fineM a b` or `fineM (a + 1) b`: every component
`X^a Z^{b + c}`, `c ⊆ a`, of `T^{⊗7} X^a Z^b T^{†⊗7}` that commutes with the stabilizers is a
stabilizer. Every single fault is accepted (`singles_ok`, kernel `decide`); every pair of
distinct faults is accepted in `FlaggedPairs.pair_ok`.

**The `T` convention.** The modules on this circuit use the uniform layers `T^{⊗7}` and
`T^{†⊗7}` (`CheckCircuit.tN`, shared with the GSJ circuit, where the layer is uniform). Figure 8
puts `T` on `{3, 10, 12}` and `T†` on `{0, 6, 8, 13}` (and the inverse after). Since `T = S T†`,
the two differ by `S` on `{3, 10, 12}` at both ends. The referee
(`docs/research/referee_flagged_check.md`) found that this changes nothing proved here: the
ideal check acts on the code as the same logical operator (so `m̄` is the same state), and a
frame `X^a Z^b` has the same set of components `X^a Z^{b ⊕ c}`, `c ⊆ a`, under both conventions
(only phases differ), so the certificates, `flagged_bound` and the witness carry over. That
argument is the referee's; the Lean proofs are for the uniform convention.

Build: about 80 s; peak memory of the `lean` process 4.1 GB (measured, Dec. 2026). The pair
modules `FlaggedPairsA`, `FlaggedPairsB`, `FlaggedPairs` take about 60–80 s each, with peaks of
4.9, 4.5 and 4.7 GB.
-/

open Pauli ColorCode2D

namespace FlaggedCertificate

-- The kernel checks below run one after another, to bound the memory.
set_option Elab.async false

/-- The CNOTs (control, target) of the forward half, layer by layer. -/
def cnots : List (ℕ × ℕ) :=
  [(1, 0), (11, 10), (7, 8), (5, 6), (2, 3), (14, 13), (3, 4), (6, 9), (6, 4), (11, 9), (3, 1),
   (6, 7), (11, 14), (6, 3), (11, 12), (6, 11)]

/-- A CNOT on 15 qubits. -/
def gate (g : ℕ × ℕ) : CliffordGate (Fin 15) :=
  if h : Fin.ofNat 15 g.1 ≠ Fin.ofNat 15 g.2 then .CNOT _ _ h else .pauli 1

/-- The forward half. -/
def gA : CliffordCircuit (Fin 15) := cnots.map gate

/-- The backward half: the forward half reversed. -/
def gB : CliffordCircuit (Fin 15) := gA.reverse

/-- The data qubits, in the labels of `tri7`. -/
def dq : Fin 7 → Fin 15 := ![6, 3, 10, 0, 12, 8, 13]

/-- The vector of a bit mask. -/
def vec {n : ℕ} (m : ℕ) : Fin n → F2 := fun i => if m.testBit i then 1 else 0

theorem vec_xor {n : ℕ} (m m' : ℕ) : (vec (m ^^^ m') : Fin n → F2) = vec m + vec m' := by
  funext i; simp only [vec, Nat.testBit_xor, Pi.add_apply]
  cases m.testBit i <;> cases m'.testBit i <;> decide

/-- The Pauli with the masks `x`, `z`. -/
def ofMasks (x z : ℕ) : Pauli (Fin 15) := ⟨vec x, vec z, 0⟩

/-- The root measurement absorbs the root. -/
def clr (P : Pauli (Fin 15)) : Pauli (Fin 15) :=
  ⟨Function.update P.x 6 0, Function.update P.z 6 0, P.phase⟩

/-- **The frame of a fault**: the root syndrome and the Pauli at the end. -/
def frame : Bool × ℕ → Pauli (Fin 15) → F2 × Pauli (Fin 15)
  | (true, i), E => ((CliffordCircuit.apply (gA.drop i) E).z 6,
      CliffordCircuit.apply gB (clr (CliffordCircuit.apply (gA.drop i) E)))
  | (false, j), E => (0, CliffordCircuit.apply (gB.drop j) E)

/-- A CNOT on masks. -/
def cxM (e : ℕ × ℕ) (g : ℕ × ℕ) : ℕ × ℕ :=
  (if e.1.testBit g.1 then e.1 ^^^ (1 <<< g.2) else e.1,
   if e.2.testBit g.2 then e.2 ^^^ (1 <<< g.1) else e.2)

/-- The frame on masks. -/
def frameM : Bool × ℕ → ℕ × ℕ → Bool × ℕ × ℕ
  | (true, i), e => let e' := (cnots.drop i).foldl cxM e
      (e'.2.testBit 6, cnots.reverse.foldl cxM (e'.1 &&& 32703, e'.2 &&& 32703))
  | (false, j), e => (false, (cnots.reverse.drop j).foldl cxM e)

/-- The fault positions and the CNOTs of the layer just before each. -/
def layout : List ((Bool × ℕ) × List (ℕ × ℕ)) :=
  [((true, 0), []), ((true, 6), cnots.take 6), ((true, 8), [(3, 4), (6, 9)]),
   ((true, 10), [(6, 4), (11, 9)]), ((true, 13), [(3, 1), (6, 7), (11, 14)]),
   ((true, 15), [(6, 3), (11, 12)]), ((true, 16), [(6, 11)]), ((false, 0), []),
   ((false, 1), [(6, 11)]), ((false, 3), [(11, 12), (6, 3)]),
   ((false, 6), [(11, 14), (6, 7), (3, 1)]), ((false, 8), [(11, 9), (6, 4)]),
   ((false, 10), [(6, 9), (3, 4)]), ((false, 16), (cnots.take 6).reverse)]

/-- The fault terms, as masks. Positions: after `0, 6, 8, 10, 13, 15, 16` gates of the forward
half, after `0, 1, 3, 6, 8, 10, 16` of the backward half (`(false, 0)`: after the reset). -/
def faults : List ((Bool × ℕ) × ℕ × ℕ) :=
  let P : List (ℕ × ℕ) := [(1, 0), (1, 1), (0, 1)]
  layout.flatMap fun (k, l) =>
    (((List.range 15).filter fun q => k ≠ (true, 0) ∨ (q ≠ 4 ∧ q ≠ 9)).flatMap fun q =>
      P.map fun ab => (k, ab.1 <<< q, ab.2 <<< q)) ++
    l.flatMap fun g => P.flatMap fun a => P.map fun b =>
      (k, (a.1 <<< g.1) ^^^ (b.1 <<< g.2), (a.2 <<< g.1) ^^^ (b.2 <<< g.2))

theorem faults_length : faults.length = 912 := by decide +kernel

/-- The masks compute the frame of the fault `f`. -/
def FrameOK (f : (Bool × ℕ) × ℕ × ℕ) : Prop :=
  (frame f.1 (ofMasks f.2.1 f.2.2)).1 = (if (frameM f.1 f.2).1 then 1 else 0) ∧
    (frame f.1 (ofMasks f.2.1 f.2.2)).2.x = vec (frameM f.1 f.2).2.1 ∧
    (frame f.1 (ofMasks f.2.1 f.2.2)).2.z = vec (frameM f.1 f.2).2.2

instance (f : (Bool × ℕ) × ℕ × ℕ) : Decidable (FrameOK f) := by unfold FrameOK; infer_instance

theorem frame_eq0 : ∀ f ∈ faults.take 228, FrameOK f := by decide +kernel
theorem frame_eq1 : ∀ f ∈ (faults.drop 228).take 228, FrameOK f := by decide +kernel
theorem frame_eq2 : ∀ f ∈ (faults.drop 456).take 228, FrameOK f := by decide +kernel
theorem frame_eq3 : ∀ f ∈ faults.drop 684, FrameOK f := by decide +kernel

/-- **The masks compute the frames.** -/
theorem frame_eq : ∀ f ∈ faults, FrameOK f := fun f hf => by
  have e : ∀ n (l : List ((Bool × ℕ) × ℕ × ℕ)), f ∈ l → f ∈ l.take n ∨ f ∈ l.drop n :=
    fun n l h => List.mem_append.1 (by rwa [List.take_append_drop])
  rcases e 228 _ hf with h | h; · exact frame_eq0 f h
  rcases e 228 _ h with h | h; · exact frame_eq1 f h
  rw [List.drop_drop] at h
  rcases e 228 _ h with h | h; · exact frame_eq2 f h
  rw [List.drop_drop] at h
  exact frame_eq3 f h

/-! ### The test on the data part (masks in the labels of `tri7`) -/

/-- The bits of a list, the first one lowest. -/
def bits (l : List Bool) : ℕ := l.foldr (fun b n => (if b then 1 else 0) + 2 * n) 0

theorem testBit_bits (l : List Bool) (i : ℕ) : (bits l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [bits]
  | cons b l ih =>
    rcases i with _ | i
    · cases b <;> simp [bits, Nat.testBit_zero, Nat.mul_mod_right]
    · rw [Nat.testBit_succ, show bits (b :: l) / 2 = bits l by
        cases b <;> simp only [bits, List.foldr_cons, Bool.false_eq_true, ↓reduceIte] <;> omega,
        ih]; rfl

/-- The data part of a 15-qubit mask. -/
def gat (m : ℕ) : ℕ := bits ([6, 3, 10, 0, 12, 8, 13].map m.testBit)

theorem vec_gat (m : ℕ) : (vec (gat m) : Fin 7 → F2) = vec m ∘ dq := by
  funext i; fin_cases i <;> simp only [vec, gat, testBit_bits, Function.comp_apply] <;> rfl

/-- The faces of `tri7`, as masks. -/
def faces : List ℕ := [15, 51, 85]

/-- In the kernel of the Hamming check matrix. -/
def K (m : ℕ) : Bool := faces.all fun f => ((List.range 7).countP (m &&& f).testBit) % 2 == 0

/-- The stabilizer vectors: the span of the faces. -/
def stab : List ℕ := faces.foldl (fun s h => s ++ s.map (· ^^^ h)) [0]

/-- The nonzero Hamming codewords. -/
def ker : List ℕ := (List.range 128).filter fun v => v != 0 && K v

/-- No nonzero Hamming codeword on the support `S`. -/
def okS (S : ℕ) : Bool := ker.all fun v => v &&& S != v

/-- **The finer test**: every component `X^a Z^{b+c}` (`c ⊆ a`) in the normalizer is a
stabilizer. -/
def fineM (a b : ℕ) : Bool :=
  !K a || (stab.contains a && (List.range 128).all fun c =>
    c &&& a != c || !K (b ^^^ c) || stab.contains (b ^^^ c))

/-- The data test, with the support test first (it is faster). -/
def goodD (a b : ℕ) : Bool :=
  okS (a ||| b) || okS ((a ^^^ 127) ||| b) || fineM a b || fineM (a ^^^ 127) b

/-- The support test implies the finer test, for the first data mask `a`. -/
def goodFine (a : ℕ) : Bool :=
  (List.range 128).all fun b => !goodD a b || fineM a b || fineM (a ^^^ 127) b

theorem goodFine0 : ∀ a < 32, goodFine a = true := by decide +kernel
theorem goodFine1 : ∀ a < 32, goodFine (a + 32) = true := by decide +kernel
theorem goodFine2 : ∀ a < 32, goodFine (a + 64) = true := by decide +kernel
theorem goodFine3 : ∀ a < 32, goodFine (a + 96) = true := by decide +kernel

theorem goodD_fine : ∀ a < 128, ∀ b < 128, goodD a b = true →
    (fineM a b || fineM (a ^^^ 127) b) = true := fun a ha b hb h => by
  have hg : goodFine a = true := by
    by_cases h0 : a < 32; · exact goodFine0 a h0
    by_cases h1 : a < 64
    · simpa [Nat.sub_add_cancel (not_lt.1 h0)] using goodFine1 (a - 32) (by omega)
    by_cases h2 : a < 96
    · simpa [Nat.sub_add_cancel (not_lt.1 h1)] using goodFine2 (a - 64) (by omega)
    simpa [Nat.sub_add_cancel (not_lt.1 h2)] using goodFine3 (a - 96) (by omega)
  have := List.all_eq_true.1 hg b (List.mem_range.2 hb)
  simp only [h, Bool.not_true, Bool.false_or] at this
  exact this

/-- A frame is accepted. -/
def accept (r : Bool) (x z : ℕ) : Bool :=
  r || z &&& 18598 != 0 || x &&& 528 != 0 || goodD (gat x) (gat z)

/-- The frames of the faults, as masks. -/
def frs : List (Bool × ℕ × ℕ) := faults.map fun f => frameM f.1 f.2

theorem singles_ok : ∀ f ∈ frs, accept f.1 f.2.1 f.2.2 = true := by decide +kernel

/-- The pairs of the first fault with the later ones. -/
def rowOK : List (Bool × ℕ × ℕ) → Bool
  | [] => true
  | f :: l => l.all fun g => accept (f.1 ^^ g.1) (f.2.1 ^^^ g.2.1) (f.2.2 ^^^ g.2.2)

/-- The first `n` rows of a list of frames. -/
def rowsL : List (Bool × ℕ × ℕ) → ℕ → Bool
  | _, 0 => true
  | [], _ => true
  | f :: l, n + 1 => rowOK (f :: l) && rowsL l n

theorem rowsL_spec : ∀ (l : List (Bool × ℕ × ℕ)) (n : ℕ), rowsL l n = true →
    ∀ i < n, rowOK (l.drop i) = true
  | _, 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | [], _ + 1, _, i, _ => by simp [rowOK]
  | f :: l, n + 1, h, i, hi => by
    simp only [rowsL, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact h.1
    · exact rowsL_spec l n h.2 i (by omega)

/-- The rows `lo, …, lo + n - 1`. -/
def rows (lo n : ℕ) : Bool := rowsL (frs.drop lo) n

theorem frs_length : frs.length = 912 := by rw [frs, List.length_map, faults_length]

attribute [irreducible] frs

/-- The frame of the fault `i`, as masks. -/
def fm (i : ℕ) : Bool × ℕ × ℕ := frs.getD i (false, 0, 0)

end FlaggedCertificate
