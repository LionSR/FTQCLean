/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.IdealSym
import FTQCLean.FT.Hamiltonian.UniformDecoder.Ideal
import FTQCLean.FT.Hamiltonian.UniformDecoder.Deviation.Commutation
/-!
# Lemma 15.7: one lift of a spacetime stabilizer through the blocks of the \*-decoder

The gadget content of the decoder `𝒟` of Gottesman's Lemma 15.7, eq. (15.67), for the runs of
the simulation with Pauli faults: a spacetime stabilizer `V` of `E` avoiding `Ω` lifts, on
every run of the simulation `QHam.ftW E σ` whose faults are Pauli operators with flips of the
cells on a fault path with bad locations in `Ω`, to the flips of the blocks of the \*-decoder
(`QHam.starFam`) that `V` flips, by representatives of the logical operator, with the phase of
`V` at the decoded configuration and the signs of the frames of the blocks
(`QHam.exists_lift_gpM`). The run is read in the basis of the decoder (`QHam.decB`).

The file assembles the lift from four statements:

* the run with Pauli faults is the ideal run moved by its Pauli frame
  (`QHam.exists_runB_eq`), whose words at the blocks are the frames `f`;
* the ideal run is invariant under the stabilizers of the code on the blocks that `V` flips
  (`QHam.runB0_fl_exact`);
* the lift on the ideal run (`QHam.exists_lift_runB0`);
* Lemma 14.5 on the frames: the phase of `V` at the decoded configuration does not see the
  faults (`QHam.mono_dCfg_sh`).

## Main statements

* `QHam.exists_lift_gpM`: the lift, on the runs with Pauli faults.
* `QHam.fix_gpM`: the logical image of `V` fixes these runs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2; Lemma 14.5.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### Flips of a list of blocks against a frame -/

/-- The flips of a list of blocks by representatives commute with the shift of a frame. -/
theorem BFr.sh_flL (E : STower.Circuit Out) (σ : E.L → ℕ) (W : BFr (ftW E σ).L (ftW E σ).Q)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    W.sh ((starFam E σ).flL o is p) = (starFam E σ).flL o is (W.sh p) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change W.sh ((starFam E σ).fl i _ ((starFam E σ).flL o is p)) =
      (starFam E σ).fl i _ ((starFam E σ).flL o is (W.sh p))
    rw [BFr.sh_fl, ih]

/-- The product of the signs of the pairings of the representatives of a list of blocks with
the frame at the blocks. -/
noncomputable def BFr.prL (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) : ℂ :=
  (is.map fun i => (pairing (oddRep (o i)) (W.word E σ i) : ℂ)).prod

/-- The square of the product of the signs of the pairings is `1`. -/
theorem BFr.prL_mul_self (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) : W.prL E σ o is * W.prL E σ o is = 1 := by
  induction is with
  | nil => simp [BFr.prL]
  | cons i is ih =>
    have h := congrArg (Int.cast : ℤ → ℂ) (pairing_mul_self (oddRep (o i)) (W.word E σ i))
    push_cast at h
    simp only [BFr.prL, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_mul_mul_comm, h, ih, one_mul]

/-- The flips of a list of blocks by representatives multiply the sign of a frame by the signs
of the pairings of the representatives with the frame at the blocks. -/
theorem BFr.sgn_flL (E : STower.Circuit Out) (σ : E.L → ℕ) (W : BFr (ftW E σ).L (ftW E σ).Q)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    W.sgn ((starFam E σ).flL o is p) = W.prL E σ o is * W.sgn p := by
  induction is with
  | nil => simp [BFr.prL, BlockFam.flL]
  | cons i is ih =>
    change W.sgn ((starFam E σ).fl i _ ((starFam E σ).flL o is p)) = _
    rw [BFr.sgn_fl, ih]
    simp only [BFr.prL, List.map_cons, List.prod_cons, mul_assoc]

/-- The sign of the flips of a list of blocks in constant frames is the sign of the decoded
frames times the signs of the pairings. -/
theorem sgL_word (E : STower.Circuit Out) (σ : E.L → ℕ) (W : BFr (ftW E σ).L (ftW E σ).Q)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).sgL (fun i _ => W.word E σ i) o is p =
      (starFam E σ).sgE (W.word E σ) is p * W.prL E σ o is := by
  induction is with
  | nil => simp [BlockFam.sgL, BlockFam.sgE, BFr.prL]
  | cons i is ih =>
    simp only [BlockFam.sgL, BlockFam.sgE, BFr.prL, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    ring

/-- The sign of the decoded frames of a list of blocks is not zero. -/
theorem sgE_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (f : {l : E.L // IsLive E l} ⊕ E.Q → W7) (is : List ({l : E.L // IsLive E l} ⊕ E.Q))
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : (starFam E σ).sgE f is p ≠ 0 := by
  refine List.prod_ne_zero fun h => ?_
  obtain ⟨i, -, hi⟩ := List.mem_map.mp h
  split_ifs at hi <;> norm_num at hi

/-! ### The lift -/

/-- **One lift of a spacetime stabilizer through the blocks of the \*-decoder** (Lemma 15.7,
eq. (15.63); Lemma 14.5): for a spacetime stabilizer `V` of `E` avoiding `Ω` and a pattern of
Pauli faults of the simulation on a fault path with bad locations in `Ω`, there are frames `f`
of the blocks, which no flip of a block changes, and representatives `o` such that

* for every block that `V` flips, the flips of the block by the stabilizers of the code
  multiply the run, in the basis of the decoder, by the signs of their pairing with its frame;
* the run is its value at the configuration with the blocks that `V` flips flipped by the
  representatives, times the phase of `V` at the decoded configuration and the signs of the
  flips in the frames `f`.

The frames are those of the Pauli frame of the run at the blocks (`QHam.BFr.word` of
`QHam.bfr`). Every location of `E`, waits included, acts on prepared qubits (`hW`). -/
theorem exists_lift_gpM (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) {Φ : Finset (ftW E σ).L} (hΦ : badW E σ Φ ⊆ Ω)
    {G : (ftW E σ).L → GFault (ftW E σ).Q} (hG : GSupp (ftW E σ) Φ G) :
    ∃ (f : {l : E.L // IsLive E l} ⊕ E.Q → Cfg (ftW E σ).L (ftW E σ).Q → W7)
      (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7)),
      (∀ i j u p, f i ((starFam E σ).fl j u p) = f i p) ∧
      (∀ i ∈ flipped E (V.flip, V.pauli.x), ∀ d : W7, Exact d false → ∀ p,
        (pairing d (f i p) : ℂ) * runB E σ G ((starFam E σ).fl i d p) = runB E σ G p) ∧
      ∀ p, runB E σ G p = V.mono ((starFam E σ).dCfg (IsLive E) p) *
        ((starFam E σ).sgL f o (flipped E (V.flip, V.pauli.x)) p *
          runB E σ G ((starFam E σ).flL o (flipped E (V.flip, V.pauli.x)) p)) := by
  obtain ⟨ε, -, hrun⟩ := exists_runB_eq E σ G
  obtain ⟨o, hlift⟩ := exists_lift_runB0 E σ hW hσ hV
  refine ⟨fun i _ => (bfr E σ G).word E σ i, o, fun _ _ _ _ => rfl, fun i hi d hd p => ?_,
    fun p => ?_⟩
  · have h := congrArg (Int.cast : ℤ → ℂ) (pairing_mul_self d ((bfr E σ G).word E σ i))
    push_cast at h
    rw [hrun, hrun, BFr.sgn_fl, BFr.sh_fl,
      runB0_fl_exact E σ (QLocal.prepFirstH_of_prepFirstS hW) hσ hV i hi d hd]
    linear_combination (ε * (bfr E σ G).sgn p * runB0 E σ ((bfr E σ G).sh p)) * h
  · have hpr := BFr.prL_mul_self E σ (bfr E σ G) o (flipped E (V.flip, V.pauli.x))
    rw [hrun, hrun, BFr.sgn_flL, BFr.sh_flL, sgL_word, hlift ((bfr E σ G).sh p)]
    by_cases h0 : runB0 E σ
        ((starFam E σ).flL o (flipped E (V.flip, V.pauli.x)) ((bfr E σ G).sh p)) = 0
    · rw [h0]
      ring
    · have hne : runB0 E σ ((bfr E σ G).sh p) ≠ 0 := by
        rw [hlift ((bfr E σ G).sh p)]
        refine mul_ne_zero (fun hm => ?_) (mul_ne_zero (sgE_ne_zero E σ _ _ _) h0)
        have := PFrame.star_mul_self_mono hV.cph_unit
          ((starFam E σ).dCfg (IsLive E) ((bfr E σ G).sh p))
        rw [hm, mul_zero] at this
        exact zero_ne_one this
      have hB := mono_dCfg_sh E σ hW hσ hV hΦ hG ((bfr E σ G).sh p) hne
      rw [BFr.sh_sh] at hB
      linear_combination (ε * (bfr E σ G).sgn p * runB0 E σ
        ((starFam E σ).flL o (flipped E (V.flip, V.pauli.x)) ((bfr E σ G).sh p))) * hB -
        (ε * (bfr E σ G).sgn p * V.mono ((starFam E σ).dCfg (IsLive E) p) *
          (starFam E σ).sgE ((bfr E σ G).word E σ) (flipped E (V.flip, V.pauli.x)) p *
          runB0 E σ ((starFam E σ).flL o (flipped E (V.flip, V.pauli.x))
            ((bfr E σ G).sh p))) * hpr

/-- **The logical image of a spacetime stabilizer fixes the runs with Pauli faults** (Lemma
15.7, eq. (15.63), in Heisenberg form): for a spacetime stabilizer `V` of `E` avoiding `Ω` and
a pattern of Pauli faults of the simulation on a fault path with bad locations in `Ω`, the run
in the basis of the decoder is fixed by the logical shift of `V` times its phase at the
decoded configuration. Every location of `E`, waits included, acts on prepared qubits
(`hW`). -/
theorem fix_gpM (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) {Φ : Finset (ftW E σ).L} (hΦ : badW E σ Φ ⊆ Ω)
    {G : (ftW E σ).L → GFault (ftW E σ).Q} (hG : GSupp (ftW E σ) Φ G)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    V.mono ((starFam E σ).dCfg (IsLive E) p) *
        (starFam E σ).shCfg (IsLive E) (V.flip, V.pauli.x) (runB E σ G) p = runB E σ G p := by
  obtain ⟨f, o, hf, hη, hl⟩ := exists_lift_gpM E σ hW hσ hV hΦ hG
  have h := BlockFam.shL_eq_lift (starFam_isOk E σ) hf o (flipped E (V.flip, V.pauli.x)) hη p
  exact (congrArg (V.mono ((starFam E σ).dCfg (IsLive E) p) * ·) h).trans (hl p).symm

end QHam
