/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentReadoutCode

/-!
# Theorem 15.5 beyond stabilizer states: the readout of encoded magic states under coherent noise

The coherent threshold of `FTQCLean.FT.Tower.CoherentCliffordLiftLines`
(`QCoh.exists_level_statDist_le_clifford`) covers Clifford circuits on `|0…0⟩`: its proof of
Lemma 15.7 (the Gram form `QCoh.GramDecodes`) runs through the periods of the ideal record
distribution, which a non-stabilizer input does not have. This file proves Theorem 15.5 as a
statistical distance, with Lemma 15.7 in **operator form for arbitrary inputs**, for the first
non-Clifford situation: the fault-tolerant readout of encoded states that are not stabilizer
states (magic states, entangled states), under coherent non-Markovian noise with a shared bath.

## The model

* **The computer**: `n` logical qubits, each encoded in a level-`m` block of the concatenated
  Steane code (`7 ^ m` physical qubits; `QRead.IsCw`, `QRead.lg` of
  `FTQCLean.FT.Tower.CoherentReadoutCode`). The input is any state `ψ` of the `n` logical qubits,
  supplied noiselessly encoded (`QRead.encA`: the uniform superposition of the codewords of every
  logical basis state, extended linearly), as in `MTower.encode`; the bath starts in `h₀`.
* **The circuit** `QRead.rdC n β m`: an `STower.Circuit` measuring every physical qubit of block
  `j` in the basis `β j` (`Z` or `X`), in any order, read out by the recursive decoder
  `QRead.decW` block by block. Its ideal outcome distribution is the Born rule of `ψ` in the
  product basis `β` (`QRead.bornR`).
* **The noise** is `QCoh.QNoise` of `FTQCLean.FT.Tower.CoherentClifford`: every location is a
  contraction `V l = G l + (V l - G l)` with `G l` the ideal measurement (with any bath dynamics)
  and the faulty part any operator on the qubit, its cell and the bath of norm at most `q`;
  isometric (`QNoise.IsIsometric`) and with outcome-independent ideal bath dynamics
  (`QNoise.BathIndep`), as in the Clifford theorem.

## The argument

1. **Amplitude level reduction** (`QRead.isLocallyBounded_badTop`): the fault-path operators,
   summed along the level map of a block (bad when two of its seven sub-blocks are), are locally
   bounded with the rates `q ↦ 512 q ^ 2`, by the amplitude representations of
   `AmplitudeRep.hasRep_indicator` (Claim 15.8); the bad part has norm at most
   `(1 + (512 q) ^ (2 ^ m) / 512) ^ n - 1` (`QRead.norm_badR_le`).
2. **Spacetime Pauli frames** (`QCoh.PFrame`, `QCoh.foldl_slotC_act`): a codeword `w` of block `j`
   avoiding the faults, applied as the Pauli diagonal in the readout basis, is consumed by the
   ideal measurements into the phase `(-1) ^ (w · s)` of the record; on the encoded input it is
   the logical operator `Z^{lg w}` (or `X^{lg w}`) (`QRead.toMatrix_sP_encA`). On a readout basis
   state `b_a` this gives `w · s = a_j ∧ lg w` for every such `w` on the support of every good fault
   run, hence `decW s = a_j` by decoding by duality (`QRead.decW_of_dual`): **Lemma 14.5 for the
   readout, with arbitrary coherent faults** (`QRead.readQ_of_run_ne_zero`).
3. **The junk is independent of the logical state** (`QRead.gram_flip`): a logical
   representative avoiding the faults of *both* good fault paths (`QRead.exists_rep`), applied
   as the Pauli flipping the readout basis, maps both good runs on `b_a` to the good runs on the
   flipped basis state and shifts the decoded record (`QCoh.gramQ_symm`). So the Gram form of two
   good runs on `b_o` does not depend on `o`.
4. **Lemma 15.7 in operator form** (`QRead.gram_runs`): for any input `ψ`, the Gram form of two
   good runs is `κ |⟨b_o, ψ⟩| ^ 2`, `κ` independent of `ψ` and `o` (expand `ψ` in the readout
   basis; the cross terms vanish by 2, the diagonal is constant by 3); then
   `QCoh.factor_of_gram` and `QCoh.statDist_outDistQ_le_of_factor`.

## Main statements

* `QRead.statDist_readout_le` (**Theorem 15.5 for the readout of encoded states, any input**):
  for `q ≤ 1 / 512`, the outcome distribution is within statistical distance `ε (2 + 3 ε)` of the
  Born rule of `ψ`, `ε = (1 + (512 q) ^ (2 ^ m) / 512) ^ n - 1`.
* `QRead.exists_level_statDist_readout_le` (**the threshold**): for `q < 1 / 512` and every
  `ε > 0`, from some level on, every such noise gives a distance at most `ε`, for every input.
* `QRead.bornR_magic`, `QRead.bornR_magic_one`, `QRead.exists_level_magic_rot` (**a magic
  state**): the `X` readout of `|A⟩ = T |+⟩` has the non-stabilizer statistics
  `((2 + √2) / 4, (2 - √2) / 4)`, reproduced to any accuracy at high enough level under the
  coherent over-rotations `QCoh.rotNoise` of every angle `|θ| < 1 / 512`.

## Restrictions, and what remains of Theorem 15.5 for non-Clifford circuits

* The circuit is a transversal readout: no gates act on the encoded magic states. Gates
  (transversal `CNOT`, `H`, `S` with Steane error correction, `QCoh`'s `towerS`), the injection
  of `T` with the feed-forward `S` on the decoded record, and distillation (`DistillTower`) are not
  covered: they need Lemma 15.7 in operator form for the Clifford tower on arbitrary inputs, i.e.
  the frame push of step 3 through the Steane gadgets of `towerS` (the lifting of
  `QCoh.LiftSymp`, which today starts only from preparations) and register-controlled locations
  for the feed-forward.
* The input is noiselessly encoded (as in `MTower`); preparing it is not modelled.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7, Claim 15.8, eq. (15.67)), Section 13.2 (magic states),
Lemma 14.5, Procedure 14.1, Sections 11.3 and 12.3.
-/

open Matrix Finset

namespace QRead

open CSSTower HTower STower QCoh CoherentTower

/-! ### The readout circuit -/

section Circuit

/-- The physical qubits (and locations) of `n` level-`m` blocks. -/
abbrev RQ (n m : ℕ) : Type := Fin n × Pos m

/-- The program: every physical qubit measured once. -/
noncomputable def rdProg (n m : ℕ) : List (RQ n m × Op (RQ n m)) :=
  (univ : Finset (RQ n m)).toList.map fun q => (q, Op.meas q)

theorem map_fst_rdProg (n m : ℕ) : (rdProg n m).map Prod.fst = (univ : Finset (RQ n m)).toList := by
  simp [rdProg, Function.comp_def]

theorem mem_rdProg {n m : ℕ} {x : RQ n m × Op (RQ n m)} :
    x ∈ rdProg n m ↔ x = (x.1, .meas x.1) := by
  constructor
  · intro h
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp h
    rfl
  · intro h
    rw [h]
    exact List.mem_map.mpr ⟨x.1, mem_toList.mpr (mem_univ _), rfl⟩

/-- The word of the block `j` of a register. -/
def blkR {n m : ℕ} (s : RQ n m → Bool) (j : Fin n) : Wd m := fun p => s (j, p)

/-- **The readout circuit**: every physical qubit of the block `j` measured in the basis `β j`,
the outcome of `j` decoded by `decW`. -/
noncomputable abbrev rdC (n : ℕ) (β : Fin n → Bool) (m : ℕ) : STower.Circuit (Fin n → Bool) where
  Q := RQ n m
  L := RQ n m
  prog := rdProg n m
  nodup := by rw [map_fst_rdProg]; exact nodup_toList _
  complete l := by rw [map_fst_rdProg]; exact mem_toList.mpr (mem_univ l)
  basis q := β q.1
  readout r j := decW m (blkR r j)
  had _ := false
  ph _ := false
  dg _ := false

variable {n : ℕ} {β : Fin n → Bool} {m : ℕ}

theorem foldl_qupd (s : RQ n m → Bool) :
    ∀ (P : List (RQ n m × Op (RQ n m))), (∀ x ∈ P, x = (x.1, .meas x.1)) →
      ∀ r : RQ n m → Bool, P.foldl (fun r x => qupd x.1 x.2 (s x.1) r) r =
        fun l => if l ∈ P.map Prod.fst then s l else r l
  | [], _, r => by funext l; simp
  | x :: P, hP, r => by
    simp only [List.foldl_cons]
    rw [foldl_qupd s P (fun y hy => hP y (List.mem_cons_of_mem _ hy))]
    rw [hP x List.mem_cons_self]
    funext l
    simp only [qupd, List.map_cons, List.mem_cons]
    by_cases h1 : l ∈ P.map Prod.fst
    · simp [h1]
    · by_cases h2 : l = x.1
      · subst h2; simp [h1]
      · simp [h1, h2]

/-- The record of the readout circuit is its register. -/
theorem regRec_rd (s : RQ n m → Bool) : regRec (rdC n β m).prog s = s := by
  change (rdProg n m).foldl (fun r x => qupd x.1 x.2 (s x.1) r) 0 = s
  rw [foldl_qupd s _ fun x hx => mem_rdProg.mp hx]
  funext l
  have : l ∈ (rdProg n m).map Prod.fst := by
    rw [map_fst_rdProg]; exact mem_toList.mpr (mem_univ l)
  simp only [this, ite_true]

theorem readQ_rd (p : Cfg (rdC n β m).L (rdC n β m).Q) :
    readQ (rdC n β m) p = fun j => decW m (blkR (p.1 : RQ n m → Bool) j) := by
  exact congrArg (fun r : RQ n m → Bool => fun j => decW m (blkR r j)) (regRec_rd (β := β) p.1)

/-- The ideal operator of a location of the readout: the projector on the outcome in the basis of
its block. -/
theorem idealK_rd (l : RQ n m) (b : Bool) :
    idealK (rdC n β m) (l, .meas l) b =
      if β l.1 then prj (xq l) (bf b) else prj (zq l) (bf b) := by
  simp only [idealK, skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, pmat_zero_zero,
    Matrix.one_mul, baseH, baseKraus]
  split_ifs
  · exact measProj_X_eq_prj l _
  · exact measProj_Z_eq_prj l _

theorem isLocalMat_idealK_rd (l : RQ n m) (b : Bool) :
    IsLocalMat ({l} : Finset (RQ n m)) (idealK (rdC n β m) (l, .meas l) b) :=
  isLocalMat_skraus _ _ _ _ (.meas l) b

end Circuit

/-! ### The level reduction of the faults of `n` blocks -/

section Levels

/-- The locations of the level-`k` blocks. -/
abbrev BLoc (n k : ℕ) : Type := Fin n × Pos k

variable {n : ℕ}

/-- The sub-blocks of a level-`k` location, at level `k + 1`. -/
def kids {k : ℕ} (x : BLoc n k) : Finset (BLoc n (k + 1)) :=
  univ.image fun i : Fin 7 => (x.1, Fin.snoc x.2 i)

/-- **The level map of the faults of `n` blocks.** -/
def badStepB {k : ℕ} (Φ : Finset (BLoc n (k + 1))) : Finset (BLoc n k) :=
  univ.filter fun x => 2 ≤ (Φ ∩ kids x).card

/-- **The top-level bad blocks.** -/
def badTopB : (k : ℕ) → Finset (BLoc n k) → Finset (BLoc n 0)
  | 0, Φ => Φ
  | k + 1, Φ => badTopB k (badStepB Φ)

/-- The faults of the block `j`. -/
def blkF {k : ℕ} (Φ : Finset (BLoc n k)) (j : Fin n) : Finset (Pos k) :=
  univ.filter fun p => (j, p) ∈ Φ

theorem card_inter_kids {k : ℕ} (Φ : Finset (BLoc n (k + 1))) (x : BLoc n k) :
    (Φ ∩ kids x).card = (faults (blkF Φ x.1) x.2).card := by
  refine card_bij (fun y _ => y.2 (Fin.last k)) (fun y hy => ?_) (fun y hy y' hy' h => ?_)
    (fun i hi => ?_)
  · obtain ⟨hyΦ, hy⟩ := mem_inter.mp hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    simp only [snoc_last']
    simpa [mem_faults, blkF] using hyΦ
  · obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_inter.mp hy).2
    obtain ⟨i', -, rfl⟩ := mem_image.mp (mem_inter.mp hy').2
    simp only [snoc_last'] at h
    rw [h]
  · refine ⟨(x.1, Fin.snoc x.2 i), mem_inter.mpr ⟨?_, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩, ?_⟩
    · simpa [mem_faults, blkF] using hi
    · exact snoc_last' _ _

theorem blkF_badStepB {k : ℕ} (Φ : Finset (BLoc n (k + 1))) (j : Fin n) :
    blkF (badStepB Φ) j = badStep (blkF Φ j) := by
  ext p
  rw [blkF, mem_filter, badStep, mem_filter, badStepB, mem_filter, card_inter_kids]
  simp

theorem blkF_badTopB : ∀ (k : ℕ) (Φ : Finset (BLoc n k)) (j : Fin n),
    blkF (badTopB k Φ) j = badTop k (blkF Φ j)
  | 0, _, _ => rfl
  | k + 1, Φ, j => by
    simp only [badTopB, badTop]
    rw [blkF_badTopB k, blkF_badStepB]

theorem badTop_blkF_of_good {k : ℕ} {Φ : Finset (BLoc n k)} (h : badTopB k Φ = ∅) (j : Fin n) :
    badTop k (blkF Φ j) = ∅ := by
  rw [← blkF_badTopB, h]
  ext p
  simp [blkF]

theorem disjoint_kids {k : ℕ} {x y : BLoc n k} (h : x ≠ y) : Disjoint (kids x) (kids y) := by
  rw [disjoint_left]
  intro z hx hy
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  obtain ⟨i', -, e⟩ := mem_image.mp hy
  apply h
  have e1 := congrArg Prod.fst e
  have e2 := congrArg (fun z : BLoc n (k + 1) => Fin.init z.2) e
  simp only [init_snoc'] at e2
  exact Prod.ext e1.symm e2.symm

theorem card_kids_le {k : ℕ} (x : BLoc n k) : (kids x).card ≤ 7 :=
  card_image_le.trans (by simp)

/-- **The cost of one bad block**: the indicator of `x ∈ badStepB Φ` has an amplitude
representation on the sub-blocks of `x` of cost at most `512 q ^ 2`. -/
theorem hasRep_bad {k : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq2 : 2 * q ≤ 1) (x : BLoc n k) :
    AmplitudeRep.HasRep q (kids x) (fun Φ => if x ∈ badStepB Φ then 1 else 0) (512 * q ^ 2) := by
  have h := AmplitudeRep.hasRep_indicator (q := q) hq (E := fun Φ => x ∈ badStepB Φ)
    (U := fun Υ => 2 ≤ Υ.card) (kids x) (fun Φ => by
      simp only [badStepB, mem_filter, mem_univ, true_and]
      rw [inter_assoc, inter_self])
    (fun Ξ hΞ => by
      simp only [badStepB, mem_filter, mem_univ, true_and] at hΞ
      exact hΞ.trans (card_le_card inter_subset_left))
    (fun Ξ Υ h h2 => h2.trans (card_le_card h))
  refine h.mono subset_rfl ?_
  calc ∑ Υ ∈ (kids x).powerset with 2 ≤ Υ.card, (2 * q) ^ Υ.card
      ≤ ∑ Υ ∈ (kids x).powerset with 2 ≤ Υ.card, (2 * q) ^ 2 :=
        sum_le_sum fun Υ hΥ => pow_le_pow_of_le_one (by positivity) hq2 (mem_filter.mp hΥ).2
    _ ≤ ∑ Υ ∈ (kids x).powerset, (2 * q) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (2 ^ (kids x).card : ℕ) * (4 * q ^ 2) := by
        rw [sum_const, card_powerset, nsmul_eq_mul]; ring
    _ ≤ (2 ^ 7 : ℕ) * (4 * q ^ 2) := by
        have h7 : (2 ^ (kids x).card : ℕ) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num)
          (card_kids_le x)
        gcongr
    _ = 512 * q ^ 2 := by norm_num; ring

/-- The cost of all the blocks of `T` being bad. -/
theorem hasRep_allBad {k : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq2 : 2 * q ≤ 1) :
    ∀ T : Finset (BLoc n k), AmplitudeRep.HasRep q (T.biUnion kids)
      (fun Φ => if T ⊆ badStepB Φ then 1 else 0) ((512 * q ^ 2) ^ T.card) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact (AmplitudeRep.hasRep_one (q := q)).congr fun Φ => by simp
  | insert x T hx ih =>
    have hd : Disjoint (kids x) (T.biUnion kids) := by
      rw [disjoint_biUnion_right]
      exact fun y hy => disjoint_kids fun h => hx (h ▸ hy)
    have h := (hasRep_bad hq hq2 x).mul ih hd hq
    rw [card_insert_of_notMem hx, pow_succ', biUnion_insert]
    refine h.congr fun Φ => ?_
    simp only [insert_subset_iff]
    split_ifs <;> simp_all

/-- **One level of the amplitude level reduction**: summed along the level map, a locally bounded
weight with rate `q ≤ 1 / 2` becomes locally bounded with rate `512 q ^ 2`. -/
theorem isLocallyBounded_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {q : ℝ} (hq : 0 ≤ q) (hq2 : 2 * q ≤ 1) {W : Finset (BLoc n (k + 1)) → E}
    (hW : IsLocallyBounded W fun _ => q) :
    IsLocallyBounded (fun Ω => ∑ Φ with badStepB Φ = Ω, W Φ) fun _ => 512 * q ^ 2 := by
  have := NonMarkovianLevel.isLocallyBounded_levelWeight (bad := badStepB) (AddMonoidHom.id E)
    (fun _ => le_rfl) (W := W) (p' := fun _ => 512 * q ^ 2) fun T => by
      have h := AmplitudeRep.norm_sum_smul_le hW (hasRep_allBad hq hq2 T)
      rw [prod_const]
      refine le_trans (le_of_eq ?_) h
      congr 1
      rw [sum_filter]
      refine sum_congr rfl fun Φ _ => ?_
      split_ifs <;> simp
  exact this

/-- The rates of the level reduction: `(512 q) ^ (2 ^ k) / 512`. -/
noncomputable def rrate (k : ℕ) (q : ℝ) : ℝ := (512 * q) ^ (2 ^ k) / 512

theorem rrate_succ (k : ℕ) (q : ℝ) : rrate (k + 1) q = rrate k (512 * q ^ 2) := by
  simp only [rrate]
  rw [show (512 : ℝ) * (512 * q ^ 2) = (512 * q) ^ 2 by ring, ← pow_mul, pow_succ,
    mul_comm (2 ^ k) 2]

theorem rrate_zero (q : ℝ) : rrate 0 q = q := by simp [rrate]

/-- **The amplitude level reduction** to the top-level bad blocks. -/
theorem isLocallyBounded_badTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) {q : ℝ}, 0 ≤ q → q ≤ 1 / 512 → ∀ {W : Finset (BLoc n k) → E},
      IsLocallyBounded W (fun _ => q) →
      IsLocallyBounded (fun Ω => ∑ Φ with badTopB k Φ = Ω, W Φ) fun _ => rrate k q
  | 0, q, _, _, W, hW => by
    rw [rrate_zero]
    intro S
    refine le_trans (le_of_eq ?_) (hW S)
    congr 1
    refine sum_congr rfl fun Ω _ => ?_
    change ∑ Φ with Φ = Ω, W Φ = W Ω
    rw [sum_filter, sum_ite_eq']
    simp
  | k + 1, q, hq, hq1, W, hW => by
    have h1 := isLocallyBounded_step hq (by linarith) hW
    have hq' : 0 ≤ 512 * q ^ 2 := by positivity
    have hq1' : 512 * q ^ 2 ≤ 1 / 512 := by nlinarith
    have h2 := isLocallyBounded_badTop k hq' hq1' h1
    rw [rrate_succ]
    intro S
    refine le_trans (le_of_eq ?_) (h2 S)
    congr 1
    refine sum_congr rfl fun Ω _ => ?_
    change ∑ Φ with badTopB k (badStepB Φ) = Ω, W Φ =
      ∑ Φ' with badTopB k Φ' = Ω, ∑ Φ with badStepB Φ = Φ', W Φ
    rw [sum_filter (fun Φ' => badTopB k Φ' = Ω)]
    have e : ∀ Φ', (if badTopB k Φ' = Ω then ∑ Φ with badStepB Φ = Φ', W Φ else 0) =
        ∑ Φ with badStepB Φ = Φ', (if badTopB k (badStepB Φ) = Ω then W Φ else 0) := by
      intro Φ'
      split_ifs with h
      · refine sum_congr rfl fun Φ hΦ => ?_
        rw [(mem_filter.mp hΦ).2]
        simp [h]
      · symm
        refine sum_eq_zero fun Φ hΦ => ?_
        rw [(mem_filter.mp hΦ).2]
        simp [h]
    simp only [e]
    rw [sum_fiberwise, sum_filter]

end Levels


/-! ### Bits, signs and Pauli matrices -/

section Bits

theorem boolOf_bf (b : Bool) : boolOf (bf b) = b := by cases b <;> rfl

theorem boolOf_add_bf (x : F2) (b : Bool) : boolOf (x + bf b) = boolOf x + b := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> cases b <;> rfl

theorem bf_mul (a b : Bool) : bf (a * b) = bf a * bf b := by cases a <;> cases b <;> rfl

theorem bf_sum {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    bf (∑ i ∈ s, f i) = ∑ i ∈ s, bf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, bf_add, ih]

theorem sg_bf_inj {a b : Bool} (h : sg (bf a) = sg (bf b)) : a = b := by
  rw [sg_bf, sg_bf] at h
  cases a <;> cases b <;> first | rfl | norm_num at h

theorem prod_sg {ι : Type*} (s : Finset ι) (f : ι → F2) :
    ∏ i ∈ s, sg (f i) = sg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, sg_add]

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Splitting `X` on one qubit off an `X`-type Pauli matrix. -/
theorem pmat_x_split {v : Q → F2} {l : Q} (hv : v l = 1) :
    pmat v 0 = pmat (Function.update v l 0) 0 * xq l := by
  ext u w
  have e : w + Pi.single l 1 + Function.update v l 0 = w + v := by
    funext q
    by_cases hq : q = l
    · subst hq; simp [hv]
    · simp [hq]
  rw [mul_pmat_apply, pmat_apply, pmat_apply, e]
  simp

/-- Splitting `Z` on one qubit off a `Z`-type Pauli matrix. -/
theorem pmat_z_split {v : Q → F2} {l : Q} (hv : v l = 1) :
    pmat 0 v = pmat 0 (Function.update v l 0) * zq l := by
  ext u w
  rw [mul_pmat_apply, pmat_apply, pmat_apply, add_zero, add_zero]
  split_ifs
  · rw [← sg_add, ← add_dotProduct]
    congr 2
    funext q
    by_cases hq : q = l
    · subst hq; simp [hv]
    · simp [hq]
  · simp

end Bits

/-! ### The encoded input -/

section Encode

variable {n m : ℕ}

/-- The blocks of a qubit configuration. -/
def blkQ (y : RQ n m → F2) (j : Fin n) : Wd m := fun p => boolOf (y (j, p))

/-- All blocks are codewords. -/
def AllCw (y : RQ n m → F2) : Prop := ∀ j, IsCw m (blkQ y j)

instance : DecidablePred (AllCw (n := n) (m := m)) := fun _ =>
  inferInstanceAs (Decidable (∀ _, _))

/-- The logical values of the blocks. -/
def lgv (y : RQ n m → F2) : Fin n → Bool := fun j => lg m (blkQ y j)

/-- The normalization: one over the square root of the number of codeword tuples of a logical
value. -/
noncomputable def nrm (n m : ℕ) : ℝ := (Real.sqrt (((cws m false).card : ℝ) ^ n))⁻¹

/-- **The encoded input** `Enc ψ`: the uniform superposition of the codewords of every logical
basis state, weighted by `ψ`. -/
noncomputable def encA (m : ℕ) (ψ : (Fin n → Bool) → ℂ) : (RQ n m → F2) → ℂ :=
  fun y => if AllCw y then (nrm n m : ℂ) * ψ (lgv y) else 0

theorem pmat_mulVec_apply' {Q : Type} [Fintype Q] [DecidableEq Q] (a b : Q → F2)
    (v : (Q → F2) → ℂ) (σ : Q → F2) :
    (pmat a b *ᵥ v) σ = sg (b ⬝ᵥ (σ + a)) * v (σ + a) := by
  simp only [mulVec, dotProduct, pmat_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (σ + a)]
  · rw [ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero])]
  · intro t _ ht
    exact ite_eq_right fun h => ht (by rw [h, add_assoc, F2.vec_add_self, add_zero])
  · simp

theorem lgv_eq (y : RQ n m → F2) : lgv y = fun j => lg m (blkQ y j) := rfl

/-- The vector of the word `w` on the block `j`. -/
def xv (j : Fin n) (w : Wd m) : RQ n m → F2 := fun q => if q.1 = j then bf (w q.2) else 0

theorem badd_true (x : Bool) : x + true = !x := by cases x <;> rfl

theorem blkQ_add_xv_self (y : RQ n m → F2) (j : Fin n) (w : Wd m) :
    blkQ (y + xv j w) j = blkQ y j + w := by
  funext p
  simp only [blkQ, xv, Pi.add_apply, ite_true, boolOf_add_bf]

theorem blkQ_add_xv_ne (y : RQ n m → F2) {j i : Fin n} (h : i ≠ j) (w : Wd m) :
    blkQ (y + xv j w) i = blkQ y i := by
  funext p
  simp only [blkQ, xv, Pi.add_apply, h, ite_false, add_zero]

theorem blkQ_add_xv (y : RQ n m → F2) (j i : Fin n) (w : Wd m) :
    blkQ (y + xv j w) i = if i = j then blkQ y i + w else blkQ y i := by
  funext p
  simp only [blkQ, xv, Pi.add_apply]
  split_ifs with h
  · rw [boolOf_add_bf]; rfl
  · rw [add_zero]; rfl

/-- The logical `X` on the input qubit `j`. -/
def lX (j : Fin n) (ψ : (Fin n → Bool) → ℂ) : (Fin n → Bool) → ℂ :=
  fun a => ψ (Function.update a j (!a j))

/-- The logical `Z` on the input qubit `j`. -/
noncomputable def lZ (j : Fin n) (ψ : (Fin n → Bool) → ℂ) : (Fin n → Bool) → ℂ :=
  fun a => (if a j then -1 else 1) * ψ a

theorem allCw_add_xv {y : RQ n m → F2} {j : Fin n} {w : Wd m} (hw : IsCw m w) :
    AllCw (y + xv j w) ↔ AllCw y := by
  have hww : ∀ v : Wd m, v + w + w = v := fun v => by
    funext p; simp only [Pi.add_apply]; cases v p <;> cases w p <;> rfl
  constructor
  · intro h i
    have := h i
    rw [blkQ_add_xv] at this
    split_ifs at this with hi
    · subst hi; rw [← hww (blkQ y i)]; exact isCw_add m this hw
    · exact this
  · intro h i
    rw [blkQ_add_xv]
    split_ifs
    · exact isCw_add m (h i) hw
    · exact h i

theorem lgv_add_xv {j : Fin n} (w : Wd m) (y : RQ n m → F2) :
    lgv (y + xv j w) = if lg m w then Function.update (lgv y) j (!lgv y j) else lgv y := by
  funext i
  simp only [lgv_eq]
  by_cases hi : i = j
  · subst hi
    rw [blkQ_add_xv_self, lg_add]
    cases lg m w
    · simp
    · simp [badd_true]
  · rw [blkQ_add_xv_ne y hi]
    cases lg m w <;> simp [hi]

/-- **An `X`-type codeword on a block is the logical `X`** on the encoded input. -/
theorem pmat_x_encA {j : Fin n} {w : Wd m} (hw : IsCw m w) (ψ : (Fin n → Bool) → ℂ) :
    pmat (xv j w) 0 *ᵥ encA m ψ = encA m (if lg m w then lX j ψ else ψ) := by
  funext y
  rw [pmat_mulVec_apply', zero_dotProduct, sg_zero, one_mul]
  by_cases h1 : AllCw y
  · have h1' : AllCw (y + xv j w) := (allCw_add_xv hw).mpr h1
    simp only [encA, h1, h1', ↓reduceIte, lgv_add_xv]
    cases lg m w <;> rfl
  · have h1' : ¬AllCw (y + xv j w) := fun h => h1 ((allCw_add_xv hw).mp h)
    simp [encA, h1, h1']

theorem xv_dot (j : Fin n) (w : Wd m) (y : RQ n m → F2) :
    xv j w ⬝ᵥ y = bf (w ⬝ᵥ blkQ y j) := by
  rw [dotProduct, dotProduct, bf_sum, Fintype.sum_prod_type, sum_eq_single j]
  · refine sum_congr rfl fun p _ => ?_
    simp only [xv, ite_true, blkQ, bf_mul, bf_boolOf]
  · intro i _ hi
    exact sum_eq_zero fun p _ => by simp [xv, hi]
  · simp

/-- **A `Z`-type codeword on a block is the logical `Z`** on the encoded input. -/
theorem pmat_z_encA {j : Fin n} {w : Wd m} (hw : IsCw m w) (ψ : (Fin n → Bool) → ℂ) :
    pmat 0 (xv j w) *ᵥ encA m ψ = encA m (if lg m w then lZ j ψ else ψ) := by
  funext y
  rw [pmat_mulVec_apply', add_zero, xv_dot]
  by_cases h1 : AllCw y
  · simp only [encA, h1, ↓reduceIte]
    rw [dot_eq_lg m hw (h1 j), sg_bf]
    cases lg m w
    · simp
    · simp only [lZ, lgv_eq, Bool.true_and, ↓reduceIte]
      split_ifs with hh <;> simp [hh]
  · simp [encA, h1]

theorem encA_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Bool) → ℂ) :
    encA m (fun a => ∑ i ∈ s, f i a) = fun y => ∑ i ∈ s, encA m (f i) y := by
  funext y
  simp only [encA]
  split_ifs
  · rw [mul_sum]
  · simp

theorem encA_smul (c : ℂ) (ψ : (Fin n → Bool) → ℂ) : encA m (c • ψ) = c • encA m ψ := by
  funext y
  simp only [encA, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The blocks of a qubit configuration, as an equivalence. -/
def blkEquiv (n m : ℕ) : (RQ n m → F2) ≃ (Fin n → Wd m) where
  toFun y j := blkQ y j
  invFun w q := bf (w q.1 q.2)
  left_inv y := funext fun q => bf_boolOf (y q)
  right_inv w := funext fun j => funext fun p => boolOf_bf (w j p)

/-- **The encoder is an isometry.** -/
theorem sum_norm_encA (ψ : (Fin n → Bool) → ℂ) :
    ∑ y, ‖encA m ψ y‖ ^ 2 = ∑ a, ‖ψ a‖ ^ 2 := by
  set N : ℝ := ((cws m false).card : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (card_cws_pos m)
  have hnrm : nrm n m ^ 2 * N ^ n = 1 := by
    rw [nrm, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  rw [← (blkEquiv n m).symm.sum_comp]
  have e1 : ∀ w : Fin n → Wd m, blkQ ((blkEquiv n m).symm w) = w := fun w =>
    (blkEquiv n m).apply_symm_apply w
  set S : Finset (Fin n → Wd m) := univ.filter fun w => ∀ j, IsCw m (w j)
  have e2 : ∀ w, ‖encA m ψ ((blkEquiv n m).symm w)‖ ^ 2 =
      if w ∈ S then nrm n m ^ 2 * ‖ψ (fun j => lg m (w j))‖ ^ 2 else 0 := fun w => by
    simp only [encA, AllCw, lgv_eq, e1, S, mem_filter, mem_univ, true_and]
    split_ifs
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp
  simp only [e2]
  rw [sum_ite_mem, univ_inter, ← sum_fiberwise S (fun w j => lg m (w j))]
  refine sum_congr rfl fun a _ => ?_
  have e3 : S.filter (fun w => (fun j => lg m (w j)) = a) =
      Fintype.piFinset fun j => cws m (a j) := by
    ext w
    simp only [S, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, cws, funext_iff]
    exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
  rw [sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2], sum_const, e3,
    Fintype.card_piFinset, nsmul_eq_mul]
  have e4 : ∏ j, ((cws m (a j)).card : ℝ) = N ^ n := by
    rw [prod_congr rfl fun j _ => by rw [card_lg_eq m (a j)]]
    simp [N]
  push_cast
  rw [e4, ← mul_assoc, mul_comm (N ^ n), hnrm, one_mul]

end Encode

/-! ### The input space and the readout basis -/

section Basis

variable {n : ℕ}

/-- The readout basis of one qubit: `|o⟩` (`β = false`) or `(|0⟩ + (-1)^o |1⟩) / √2`. -/
noncomputable def bb (β o x : Bool) : ℂ :=
  if β then (if (o && x) then -1 else 1) * (Real.sqrt 2 : ℂ)⁻¹ else if x = o then 1 else 0

/-- **The readout basis**, a product basis. -/
noncomputable def bvec (β : Fin n → Bool) (o : Fin n → Bool) : (Fin n → Bool) → ℂ :=
  fun x => ∏ j, bb (β j) (o j) (x j)

/-- The coefficient of `ψ` on the basis vector `o`. -/
noncomputable def coef (β : Fin n → Bool) (ψ : (Fin n → Bool) → ℂ) (o : Fin n → Bool) : ℂ :=
  ∑ x, star (bvec β o x) * ψ x

/-- **The ideal outcome distribution**: the Born rule of `ψ` in the product basis `β`. -/
noncomputable def bornR (β : Fin n → Bool) (ψ : (Fin n → Bool) → ℂ) (o : Fin n → Bool) : ℝ :=
  Complex.normSq (coef β ψ o)

theorem inv_sqrt_two_mul_self : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem star_inv_sqrt_two : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

theorem sum_bb (β x y : Bool) :
    ∑ o, bb β o x * star (bb β o y) = if x = y then 1 else 0 := by
  have h := inv_sqrt_two_mul_self
  rw [Fintype.sum_bool]
  cases β <;> cases x <;> cases y <;> simp [bb, h] <;> norm_num

/-- **Completeness of the readout basis.** -/
theorem sum_bvec (β : Fin n → Bool) (x y : Fin n → Bool) :
    ∑ o, bvec β o x * star (bvec β o y) = if x = y then 1 else 0 := by
  simp only [bvec, star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun j o => bb (β j) o (x j) * star (bb (β j) o (y j))]
  simp only [sum_bb]
  rw [prod_boole]
  simp [funext_iff]

/-- **Every input is the combination of the basis vectors with its coefficients.** -/
theorem eq_sum_coef (β : Fin n → Bool) (ψ : (Fin n → Bool) → ℂ) :
    ψ = fun x => ∑ o, coef β ψ o * bvec β o x := by
  funext x
  simp only [coef, sum_mul]
  rw [sum_comm]
  have e : ∀ y, ∑ o, star (bvec β o y) * ψ y * bvec β o x = ψ y * if x = y then 1 else 0 :=
    fun y => by rw [← sum_bvec β x y, mul_sum]; exact sum_congr rfl fun o _ => by ring
  simp only [e, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

/-- **Parseval**: the ideal distribution of a normalized input is a probability distribution. -/
theorem isProbDist_bornR (β : Fin n → Bool) {ψ : (Fin n → Bool) → ℂ}
    (hψ : ∑ a, ‖ψ a‖ ^ 2 = 1) : IsProbDist (bornR β ψ) where
  nonneg _ := Complex.normSq_nonneg _
  sum_eq_one := by
    have key : ∑ o, ((bornR β ψ o : ℝ) : ℂ) = ∑ x, star (ψ x) * ψ x := by
      have e1 : ∀ o, ((bornR β ψ o : ℝ) : ℂ) =
          ∑ x, ∑ y, star (ψ x) * ψ y * (bvec β o x * star (bvec β o y)) := by
        intro o
        rw [bornR, Complex.normSq_eq_conj_mul_self, ← Complex.star_def, coef, star_sum,
          sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [star_mul', star_star]
        ring
      simp only [e1]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      simp only [← mul_sum, sum_bvec, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
        ite_true]
    have e2 : ∀ x, star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    simp only [e2] at key
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, hψ] at key
    exact_mod_cast key

/-- The logical operator diagonal in the readout basis of the qubit `j`. -/
noncomputable def dL (β : Fin n → Bool) (j : Fin n) (ψ : (Fin n → Bool) → ℂ) :
    (Fin n → Bool) → ℂ :=
  if β j then lX j ψ else lZ j ψ

/-- The logical operator flipping the readout basis of the qubit `j`. -/
noncomputable def fL (β : Fin n → Bool) (j : Fin n) (ψ : (Fin n → Bool) → ℂ) :
    (Fin n → Bool) → ℂ :=
  if β j then lZ j ψ else lX j ψ

theorem prod_update {M : Type*} [CommMonoid M] (g : Fin n → Bool → M) (x : Fin n → Bool)
    (j : Fin n) (c : Bool) :
    ∏ i, g i (Function.update x j c i) = g j c * ∏ i ∈ univ.erase j, g i (x i) := by
  rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]

theorem dL_bvec (β : Fin n → Bool) (j : Fin n) (o : Fin n → Bool) :
    dL β j (bvec β o) = (if o j then -1 else 1 : ℂ) • bvec β o := by
  funext x
  simp only [Pi.smul_apply]
  by_cases hβ : β j = true
  · have e : dL β j (bvec β o) x = bvec β o (Function.update x j (!x j)) := by
      simp [dL, hβ, lX]
    have hu : ∏ i, bb (β i) (o i) (Function.update x j (!x j) i) =
        bb (β j) (o j) (!x j) * ∏ i ∈ univ.erase j, bb (β i) (o i) (x i) :=
      prod_update (fun i b => bb (β i) (o i) b) x j (!x j)
    rw [e]
    simp only [bvec]
    rw [hu, ← mul_prod_erase univ (fun i => bb (β i) (o i) (x i)) (mem_univ j), smul_eq_mul,
      ← mul_assoc]
    congr 1
    simp only [bb, hβ]
    cases o j <;> cases x j <;> simp
  · have e : dL β j (bvec β o) x = (if x j then -1 else 1) * bvec β o x := by
      simp [dL, hβ, lZ]
    rw [e]
    simp only [bvec]
    rw [← mul_prod_erase univ (fun i => bb (β i) (o i) (x i)) (mem_univ j), ← mul_assoc,
      smul_eq_mul, ← mul_assoc]
    congr 1
    simp only [bb, hβ]
    cases o j <;> cases x j <;> simp

theorem fL_bvec (β : Fin n → Bool) (j : Fin n) (o : Fin n → Bool) :
    fL β j (bvec β o) = bvec β (Function.update o j (!o j)) := by
  funext x
  have hR : bvec β (Function.update o j (!o j)) x =
      bb (β j) (!o j) (x j) * ∏ i ∈ univ.erase j, bb (β i) (o i) (x i) :=
    prod_update (fun i b => bb (β i) b (x i)) o j (!o j)
  rw [hR]
  by_cases hβ : β j = true
  · have e : fL β j (bvec β o) x = (if x j then -1 else 1) * bvec β o x := by
      simp [fL, hβ, lZ]
    rw [e]
    simp only [bvec]
    rw [← mul_prod_erase univ (fun i => bb (β i) (o i) (x i)) (mem_univ j), ← mul_assoc]
    congr 1
    simp only [bb, hβ]
    cases o j <;> cases x j <;> simp
  · have e : fL β j (bvec β o) x = bvec β o (Function.update x j (!x j)) := by
      simp [fL, hβ, lX]
    have hu : ∏ i, bb (β i) (o i) (Function.update x j (!x j) i) =
        bb (β j) (o j) (!x j) * ∏ i ∈ univ.erase j, bb (β i) (o i) (x i) :=
      prod_update (fun i b => bb (β i) (o i) b) x j (!x j)
    rw [e]
    simp only [bvec]
    rw [hu]
    congr 1
    simp only [bb, hβ]
    cases o j <;> cases x j <;> simp

end Basis


/-! ### Fault runs from an arbitrary input -/

section Runs

variable {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- The amplitude vector with a clear register and the qubit amplitudes `φ`. -/
def cfgOf [Fintype L] (φ : (Q → F2) → ℂ) : Cfg L Q → ℂ := fun p => if p.1 = 0 then φ p.2 else 0

/-- **The fault run from the input `ξ₀`** of the program `P` with the location operators `M`. -/
def runF (ξ₀ : Cfg L Q → ℂ) (P : List (L × Op Q))
    (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) : Cfg L Q → ℂ :=
  P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) ξ₀

theorem runF_snoc (ξ₀ : Cfg L Q → ℂ) (P : List (L × Op Q)) (x : L × Op Q)
    (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    runF ξ₀ (P ++ [x]) M = slotC x.1 (M x.1) (runF ξ₀ P M) := by
  simp [runF, List.foldl_append]

theorem runF_congr {ξ₀ : Cfg L Q → ℂ} {P : List (L × Op Q)}
    {M M' : L → Bool → Matrix (Q → F2) (Q → F2) ℂ} (h : ∀ x ∈ P, M x.1 = M' x.1) :
    runF ξ₀ P M = runF ξ₀ P M' :=
  foldl_congr_mem (fun x hx _ => by rw [h x hx]) ξ₀

theorem slotC_comb {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ξ : ι → Cfg L Q → ℂ) (l : L)
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    slotC l K (fun p => ∑ i ∈ s, c i * ξ i p) = fun p => ∑ i ∈ s, c i * slotC l K (ξ i) p := by
  funext p
  simp only [slotC, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

/-- **A fault run is linear in its input.** -/
theorem runF_comb {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ (P : List (L × Op Q)) (ξ : ι → Cfg L Q → ℂ),
      runF (fun p => ∑ i ∈ s, c i * ξ i p) P M = fun p => ∑ i ∈ s, c i * runF (ξ i) P M p
  | [], _ => rfl
  | x :: P, ξ => by
    simp only [runF, List.foldl_cons]
    rw [slotC_comb]
    exact runF_comb s c M P _

theorem runF_smul (c : ℂ) (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) (P : List (L × Op Q))
    (ξ : Cfg L Q → ℂ) : runF (c • ξ) P M = c • runF ξ P M := by
  have h := runF_comb (Finset.univ : Finset Unit) (fun _ => c) M P (fun _ => ξ)
  simp only [univ_unique, sum_singleton] at h
  exact h

end Runs

section CfgOf

variable {L Q : Type} [Fintype L] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem cfgOf_comb {ι : Type*} (s : Finset ι) (c : ι → ℂ) (φ : ι → (Q → F2) → ℂ) :
    cfgOf (L := L) (fun y => ∑ i ∈ s, c i * φ i y) = fun p => ∑ i ∈ s, c i * cfgOf (φ i) p := by
  funext p
  simp only [cfgOf]
  split_ifs <;> simp

theorem cfgOf_smul (c : ℂ) (φ : (Q → F2) → ℂ) : cfgOf (L := L) (c • φ) = c • cfgOf φ := by
  funext p
  simp only [cfgOf, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem vec_eq_tensV (φ : (Q → F2) → ℂ) (h₀ : H) :
    vec (0 : L → Bool) φ h₀ = tensV (cfgOf φ) h₀ := by
  ext p
  rw [vec_apply, tensV_apply, cfgOf]
  split_ifs <;> simp

theorem norm_vec_zero [DecidableEq L] [Fintype Q] [DecidableEq Q] (φ : (Q → F2) → ℂ) (h₀ : H) :
    ‖vec (0 : L → Bool) φ h₀‖ ^ 2 = (∑ y, ‖φ y‖ ^ 2) * ‖h₀‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, sum_eq_single (0 : L → Bool)]
  · rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [vec_apply]
    simp [norm_smul, mul_pow]
  · intro s _ hs
    exact sum_eq_zero fun y _ => by rw [vec_apply]; simp [hs]
  · simp

theorem vec_zero_clearOff (φ : (Q → F2) → ℂ) (h₀ : H) :
    ClearOff (Q := Q) (fun _ : L => False) (vec 0 φ h₀) := by
  intro p l' _ hp
  rw [vec_apply]
  split_ifs with h
  · rw [h] at hp
    exact absurd hp (by simp)
  · rfl

end CfgOf

section NoiseRuns

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Isometric coherent noise preserves the norm of every input with a clear register.** -/
theorem norm_evolution_of_clear {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q)
    (hN : N.IsIsometric) {v : StateSp (Cfg D.L D.Q) H} (hv : ClearOff (fun _ => False) v) :
    ‖N.evolution v‖ = ‖v‖ := by
  have key : ∀ P : List (D.L × Op D.Q), (P.map Prod.fst).Nodup → (∀ x ∈ P, x ∈ D.prog) →
      ClearOff (fun l => l ∈ P.map Prod.fst) ((P.map fun x => N.V x.1).reverse.prod v) ∧
        ‖(P.map fun x => N.V x.1).reverse.prod v‖ = ‖v‖ := by
    intro P
    induction P using List.reverseRecOn with
    | nil =>
      intro _ _
      refine ⟨fun p l' _ hp => hv p l' id hp, ?_⟩
      rw [List.map_nil, List.reverse_nil, List.prod_nil, one_apply_eq_self]
    | append_singleton P x ih =>
      intro hnd hsub
      have hnd' : (P.map Prod.fst).Nodup := by
        rw [List.map_append] at hnd
        exact (List.nodup_append.mp hnd).1
      have hx : x.1 ∉ P.map Prod.fst := by
        rw [List.map_append] at hnd
        intro h
        exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
      obtain ⟨hc, hn⟩ := ih hnd' fun y hy => hsub y (List.mem_append_left _ hy)
      have hxp : x ∈ D.prog := hsub x (List.mem_append_right _ (List.mem_singleton_self _))
      have e : ((P ++ [x]).map fun x => N.V x.1).reverse.prod =
          N.V x.1 * (P.map fun x => N.V x.1).reverse.prod := by simp
      rw [e]
      change ClearOff _ (N.V x.1 _) ∧ ‖N.V x.1 _‖ = _
      refine ⟨fun p l' hl hp => ?_, ?_⟩
      · refine N.clearOff_V hxp hc p l' (fun h => hl ?_) hp
        rcases h with h | h
        · exact List.mem_map.mpr (by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
                                     exact ⟨y, List.mem_append_left _ hy, rfl⟩)
        · exact List.mem_map.mpr ⟨x, List.mem_append_right _ (List.mem_singleton_self _), h.symm⟩
      · exact (hN x.1 _ fun p hp => hc p x.1 hx hp).trans hn
  have h := (key D.prog D.nodup fun _ h => h).2
  rwa [QNoise.evolution, evolS_apply]

/-- The span of the fault runs on `Φ` from the input `ξ₀`, tensored with bath vectors. -/
def runSpanF (D : STower.Circuit Out) (Φ : Finset D.L) (ξ₀ : Cfg D.L D.Q → ℂ)
    (P : List (D.L × Op D.Q)) : Submodule ℂ (StateSp (Cfg D.L D.Q) H) :=
  Submodule.span ℂ {w | ∃ ξ ∈ (fun M => runF ξ₀ P M) '' Frames D Φ, ∃ h : H, w = tensV ξ h}

theorem ideal_step_runF {D : STower.Circuit Out} {Φ : Finset D.L} {ξ₀ : Cfg D.L D.Q → ℂ}
    {P : List (D.L × Op D.Q)} {x : D.L × Op D.Q} (hxp : x ∈ D.prog) (hxΦ : x.1 ∉ Φ)
    (A : H →L[ℂ] H) {v : StateSp (Cfg D.L D.Q) H} (hv : v ∈ runSpanF (H := H) D Φ ξ₀ P) :
    slotOp x.1 (idealK D x) (fun _ => A) v ∈ runSpanF (H := H) D Φ ξ₀ (P ++ [x]) := by
  refine map_mem_span (slotOp x.1 (idealK D x) (fun _ => A) :
    CoherentTower.Op (Cfg D.L D.Q) H).toLinearMap (fun w hw => ?_) hv
  obtain ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩ := hw
  refine Submodule.subset_span ⟨runF ξ₀ (P ++ [x]) M, ⟨M, hM, rfl⟩, A h, ?_⟩
  change slotOp x.1 (idealK D x) (fun _ => A) (tensV (runF ξ₀ P M) h) = _
  rw [slotOp_tensV_const, runF_snoc, (hM x hxp).1 hxΦ]

theorem fault_step_runF {D : STower.Circuit Out} {Φ : Finset D.L} {ξ₀ : Cfg D.L D.Q → ℂ}
    {P : List (D.L × Op D.Q)} {x : D.L × Op D.Q} (hxp : x ∈ D.prog)
    (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∈ Φ)
    (M₁ : Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (hM₁ : ∀ b, IsLocalMat (opSupp x.2) (M₁ b))
    (E : Bool → H →L[ℂ] H) {v : StateSp (Cfg D.L D.Q) H}
    (hv : v ∈ runSpanF (H := H) D Φ ξ₀ P) :
    slotOp x.1 M₁ E v ∈ runSpanF (H := H) D Φ ξ₀ (P ++ [x]) := by
  refine map_mem_span (slotOp x.1 M₁ E : CoherentTower.Op (Cfg D.L D.Q) H).toLinearMap
    (fun w hw => ?_) hv
  obtain ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩ := hw
  change slotOp x.1 M₁ E (tensV (runF ξ₀ P M) h) ∈ _
  rw [slotOp_tensV]
  refine Submodule.sum_mem _ fun b₀ _ => Submodule.subset_span ?_
  set M' := Function.update M x.1 (fun b => if b = b₀ then M₁ b else 0) with hM'
  refine ⟨runF ξ₀ (P ++ [x]) M', ⟨M', fun y hy => ⟨fun hyΦ => ?_, fun hyΦ b => ?_⟩, rfl⟩,
    E b₀ h, ?_⟩
  · have hne : y.1 ≠ x.1 := fun h => hyΦ (h ▸ hxΦ)
    rw [hM', Function.update_of_ne hne]
    exact (hM y hy).1 hyΦ
  · by_cases hyx : y.1 = x.1
    · have hyx' : y = x := List.inj_on_of_nodup_map D.nodup hy hxp hyx
      subst hyx'
      rw [hM', Function.update_self]
      split_ifs
      · exact hM₁ b
      · exact isLocalMat_zero _
    · rw [hM', Function.update_of_ne hyx]
      exact (hM y hy).2 hyΦ b
  · rw [runF_snoc, hM', Function.update_self,
      runF_congr (M' := M) fun z hz => Function.update_of_ne (ne_of_not_mem_fst hx hz) _ _]

/-- **Lemma 15.6 in operator form from an arbitrary input** (prefix form). -/
theorem prod_mem_runSpanF {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q)
    (hB : N.BathIndep) (Φ : Finset D.L) (ξ₀ : Cfg D.L D.Q → ℂ) (h₀ : H) :
    ∀ P : List (D.L × Op D.Q), (P.map Prod.fst).Nodup → (∀ x ∈ P, x ∈ D.prog) →
      (P.map fun x => Φ.piecewise (fun l => N.V l - N.G l) N.G x.1).reverse.prod
        (tensV ξ₀ h₀) ∈ runSpanF (H := H) D Φ ξ₀ P := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ _
    rw [List.map_nil, List.reverse_nil, List.prod_nil, one_apply_eq_self]
    exact Submodule.subset_span ⟨ξ₀, ⟨idealM D, idealM_mem_frames D Φ, rfl⟩, h₀, rfl⟩
  | append_singleton P x ih =>
    intro hnd hsub
    have hnd' : (P.map Prod.fst).Nodup := by
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have hx : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append] at hnd
      intro h
      exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    have hxp : x ∈ D.prog := hsub x (List.mem_append_right _ (List.mem_singleton_self _))
    have ih' := ih hnd' fun y hy => hsub y (List.mem_append_left _ hy)
    rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
      List.singleton_append, List.prod_cons, mul_apply_eq_comp]
    by_cases hxΦ : x.1 ∈ Φ
    · rw [Finset.piecewise_eq_of_mem _ _ _ hxΦ]
      obtain ⟨n, M, E, hM, hME⟩ := N.local_fault x hxp
      rw [hME, FunLike.coe_sum, Finset.sum_apply]
      exact Submodule.sum_mem _ fun i _ => fault_step_runF hxp hx hxΦ (M i) (hM i) (E i) ih'
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hxΦ]
      obtain ⟨A, hA⟩ := hB x hxp
      rw [hA]
      exact ideal_step_runF hxp hxΦ A ih'

theorem pathOp_mem_runSpanF {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q)
    (hB : N.BathIndep) (Φ : Finset D.L) (ξ₀ : Cfg D.L D.Q → ℂ) (h₀ : H) :
    N.pathOp Φ (tensV ξ₀ h₀) ∈ runSpanF (H := H) D Φ ξ₀ D.prog := by
  rw [QNoise.pathOp, evolS_apply]
  exact prod_mem_runSpanF N hB Φ ξ₀ h₀ D.prog D.nodup fun _ h => h

end NoiseRuns


/-! ### Spacetime Pauli frames on the readout circuit -/

section Frames

variable {n : ℕ} {β : Fin n → Bool} {m : ℕ}

/-- The measured Pauli operator of the location `l`. -/
noncomputable def gD (β : Fin n → Bool) (l : RQ n m) : Matrix (RQ n m → F2) (RQ n m → F2) ℂ :=
  if β l.1 then xq l else zq l

/-- The Pauli operator flipping the outcome of the location `l`. -/
noncomputable def gF (β : Fin n → Bool) (l : RQ n m) : Matrix (RQ n m → F2) (RQ n m → F2) ℂ :=
  if β l.1 then zq l else xq l

theorem gD_mul_self (l : RQ n m) : gD β l * gD β l = 1 := by
  unfold gD
  split_ifs
  · exact pmatX_mul_self l
  · exact pmatZ_mul_self l

theorem gF_mul_gD (l : RQ n m) : gF β l * gD β l = -(gD β l * gF β l) := by
  unfold gD gF
  split_ifs
  · exact zq_mul_xq l
  · exact xq_mul_zq l

/-- The location operators of a fault run of the readout: local, and ideal off the faults. -/
theorem frames_rd {Φ : Finset (RQ n m)} {M : RQ n m → Bool → Matrix (RQ n m → F2) (RQ n m → F2) ℂ}
    (hM : M ∈ Frames (rdC n β m) Φ) (l : RQ n m) :
    (∀ b, IsLocalMat ({l} : Finset (RQ n m)) (M l b)) ∧
      (l ∉ Φ → ∀ b, M l b = prj (gD β l) (bf b)) := by
  have hx : ((l, Op.meas l) : RQ n m × Op (RQ n m)) ∈ (rdC n β m).prog := mem_rdProg.mpr rfl
  obtain ⟨h1, h2⟩ := hM _ hx
  refine ⟨fun b => ?_, fun hl b => ?_⟩
  · by_cases hl : l ∈ Φ
    · exact h2 hl b
    · rw [show M l = _ from h1 hl]
      exact isLocalMat_idealK_rd l b
  · rw [show M l = _ from h1 hl]
    exact (idealK_rd l b).trans (by unfold gD; split_ifs <;> rfl)

/-- A chain of frames along a list of distinct locations, from one step per location. -/
theorem chain_list {M : RQ n m → Bool → Matrix (RQ n m → F2) (RQ n m → F2) ℂ}
    (Fr : Finset (RQ n m) → PFrame (RQ n m) (RQ n m))
    (hstep : ∀ A l, l ∉ A → FStep l (M l) (Fr A) (Fr (insert l A))) :
    ∀ (P : List (RQ n m × Op (RQ n m))) (A : Finset (RQ n m)), (P.map Prod.fst).Nodup →
      (∀ x ∈ P, x.1 ∉ A) → Chain M P (Fr A) (Fr (A ∪ (P.map Prod.fst).toFinset))
  | [], A, _, _ => by simp [Chain]
  | x :: P, A, hnd, hA => by
    refine ⟨Fr (insert x.1 A), hstep A x.1 (hA x List.mem_cons_self), ?_⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    have e : insert x.1 A ∪ (P.map Prod.fst).toFinset =
        A ∪ ((x :: P).map Prod.fst).toFinset := by
      ext l
      simp only [mem_union, mem_insert, List.mem_toFinset, List.map_cons, List.mem_cons]
      tauto
    rw [← e]
    refine chain_list Fr hstep P _ hnd.2 fun y hy => ?_
    rw [mem_insert, not_or]
    exact ⟨fun h => hnd.1 (h ▸ List.mem_map_of_mem hy), hA y (List.mem_cons_of_mem _ hy)⟩

/-- A chain of frames along the whole readout program. -/
theorem chain_rd {M : RQ n m → Bool → Matrix (RQ n m → F2) (RQ n m → F2) ℂ}
    (Fr : Finset (RQ n m) → PFrame (RQ n m) (RQ n m))
    (hstep : ∀ A l, l ∉ A → FStep l (M l) (Fr A) (Fr (insert l A))) :
    Chain M (rdC n β m).prog (Fr ∅) (Fr univ) := by
  have h := chain_list Fr hstep (rdProg n m) ∅
    (by rw [map_fst_rdProg]; exact nodup_toList _) (fun _ _ => Finset.notMem_empty _)
  rwa [map_fst_rdProg, toList_toFinset, empty_union] at h

/-- The word `w` on the block `j`, cleared on the processed locations `A`. -/
def xvA (j : Fin n) (w : Wd m) (A : Finset (RQ n m)) : RQ n m → F2 :=
  fun q => if q ∈ A then 0 else xv j w q

/-- The Pauli operator diagonal in the readout basis of the block `j`, on the word `v`. -/
def sP (β : Fin n → Bool) (j : Fin n) (v : RQ n m → F2) : Pauli (RQ n m) :=
  if β j then ⟨v, 0, 0⟩ else ⟨0, v, 0⟩

/-- The Pauli operator flipping the readout basis of the block `j`, on the word `v`. -/
def fPa (β : Fin n → Bool) (j : Fin n) (v : RQ n m → F2) : Pauli (RQ n m) :=
  if β j then ⟨0, v, 0⟩ else ⟨v, 0, 0⟩

theorem toMatrix_sP (j : Fin n) (v : RQ n m → F2) :
    Pauli.toMatrix (sP β j v) = if β j then pmat v 0 else pmat 0 v := by
  unfold sP
  split_ifs <;> rfl

theorem toMatrix_fPa (j : Fin n) (v : RQ n m → F2) :
    Pauli.toMatrix (fPa β j v) = if β j then pmat 0 v else pmat v 0 := by
  unfold fPa
  split_ifs <;> rfl

theorem pTriv_sP (j : Fin n) {v : RQ n m → F2} {l : RQ n m} (hv : v l = 0) :
    PTriv (sP β j v) {l} := by
  intro q hq
  rw [mem_singleton] at hq
  subst hq
  unfold sP
  split_ifs <;> simp [hv]

theorem pTriv_fPa (j : Fin n) {v : RQ n m → F2} {l : RQ n m} (hv : v l = 0) :
    PTriv (fPa β j v) {l} := by
  intro q hq
  rw [mem_singleton] at hq
  subst hq
  unfold fPa
  split_ifs <;> simp [hv]

theorem toMatrix_sP_split {j : Fin n} {v : RQ n m → F2} {l : RQ n m} (hl : l.1 = j)
    (hv : v l = 1) :
    Pauli.toMatrix (sP β j v) = Pauli.toMatrix (sP β j (Function.update v l 0)) * gD β l := by
  rw [toMatrix_sP, toMatrix_sP, gD, hl]
  split_ifs
  · exact pmat_x_split hv
  · exact pmat_z_split hv

theorem toMatrix_fPa_split {j : Fin n} {v : RQ n m → F2} {l : RQ n m} (hl : l.1 = j)
    (hv : v l = 1) :
    Pauli.toMatrix (fPa β j v) = Pauli.toMatrix (fPa β j (Function.update v l 0)) * gF β l := by
  rw [toMatrix_fPa, toMatrix_fPa, gF, hl]
  split_ifs
  · exact pmat_z_split hv
  · exact pmat_x_split hv

theorem absorb_step {Q : Type} [Fintype Q] [DecidableEq Q] {K G : Matrix (Q → F2) (Q → F2) ℂ}
    {π : Pauli Q} {l : Q} (hK : IsLocalMat {l} K) (hπ : PTriv π {l}) {ε : ℂ}
    (hKG : K * G = ε • K) : K * (Pauli.toMatrix π * G) = ε • (Pauli.toMatrix π * K) := by
  rw [← Matrix.mul_assoc, isLocalMat_mul_toMatrix hK hπ, Matrix.mul_assoc, hKG, Matrix.mul_smul]

theorem pass_step {Q : Type} [Fintype Q] [DecidableEq Q] {K K' G : Matrix (Q → F2) (Q → F2) ℂ}
    {π : Pauli Q} {l : Q} (hK : IsLocalMat {l} K) (hπ : PTriv π {l}) (hKG : K * G = G * K') :
    K * (Pauli.toMatrix π * G) = Pauli.toMatrix π * G * K' := by
  rw [← Matrix.mul_assoc, isLocalMat_mul_toMatrix hK hπ, Matrix.mul_assoc, hKG, Matrix.mul_assoc]

theorem xv_apply_of_not {j : Fin n} {w : Wd m} {l : RQ n m} (h : ¬(l.1 = j ∧ w l.2 = true)) :
    xv j w l = 0 := by
  simp only [xv]
  split_ifs with h1
  · have : w l.2 = false := by simpa [h1] using h
    simp [this]
  · rfl

/-- **The phase frame of a codeword `w` of the block `j`** after the locations `A`: the Pauli
diagonal in the readout basis on the unprocessed part of `w`, and the phase `(-1) ^ b` of the
processed cells of `w`. -/
noncomputable def dFr (β : Fin n → Bool) (j : Fin n) (w : Wd m) (A : Finset (RQ n m)) :
    PFrame (RQ n m) (RQ n m) :=
  ⟨0, fun l b => if l ∈ A ∧ l.1 = j ∧ w l.2 = true then sg (bf b) else 1, sP β j (xvA j w A)⟩

/-- **The flip frame of a codeword `u` of the block `j`** after the locations `A`: the Pauli
flipping the readout basis on `u`, and the flips of the processed cells of `u`. -/
noncomputable def fFr (β : Fin n → Bool) (j : Fin n) (u : Wd m) (A : Finset (RQ n m)) :
    PFrame (RQ n m) (RQ n m) :=
  ⟨fun l => decide (l ∈ A ∧ l.1 = j ∧ u l.2 = true), fun _ _ => 1, fPa β j (xv j u)⟩

theorem fstep_dFr {Φ : Finset (RQ n m)}
    {M : RQ n m → Bool → Matrix (RQ n m → F2) (RQ n m → F2) ℂ}
    (hM : M ∈ Frames (rdC n β m) Φ) {j : Fin n} {w : Wd m}
    (hav : ∀ p, w p = true → (j, p) ∉ Φ) (A : Finset (RQ n m)) (l : RQ n m) (hl : l ∉ A) :
    FStep l (M l) (dFr β j w A) (dFr β j w (insert l A)) := by
  obtain ⟨hloc, hid⟩ := frames_rd hM l
  have hclean : (dFr β j w A).Clean l := ⟨rfl, funext fun b => by simp [dFr, hl]⟩
  by_cases hS : l.1 = j ∧ w l.2 = true
  · have hlΦ : l ∉ Φ := by
      have := hav l.2 hS.2
      rwa [← hS.1] at this
    have hv : xvA j w A l = 1 := by simp [xvA, xv, hl, hS.1, hS.2]
    have hupd : Function.update (xvA j w A) l 0 = xvA j w (insert l A) := by
      funext q
      by_cases hq : q = l
      · subst hq; simp [xvA]
      · simp [xvA, hq]
    refine ⟨false, fun b => sg (bf b), sP β j (xvA j w (insert l A)), hclean,
      fun b => star_mul_self_sg _, fun b => ?_, ?_⟩
    · change M l b * Pauli.toMatrix (sP β j (xvA j w A)) = _
      rw [toMatrix_sP_split hS.1 hv, hupd, QCoh.bool_add_false]
      refine absorb_step (hloc b) (pTriv_sP j (by simp [xvA])) ?_
      rw [hid hlΦ b]
      exact prj_mul_self (gD_mul_self l) _
    · simp only [dFr, PFrame.next]
      congr 1
      · exact (Function.update_eq_self_iff.mpr rfl).symm
      · funext q b
        by_cases hq : q = l
        · subst hq; simp [hS]
        · simp [hq]
  · have hxv : xv j w l = 0 := xv_apply_of_not hS
    have hv0 : xvA j w A l = 0 := by simp [xvA, hl, hxv]
    have hsame : xvA j w (insert l A) = xvA j w A := by
      funext q
      by_cases hq : q = l
      · subst hq; simp [xvA, hl, hxv]
      · simp [xvA, hq]
    refine ⟨false, fun _ => 1, sP β j (xvA j w A), hclean, fun _ => by simp, fun b => ?_, ?_⟩
    · change M l b * Pauli.toMatrix (sP β j (xvA j w A)) = _
      rw [QCoh.bool_add_false, one_smul]
      exact isLocalMat_mul_toMatrix (hloc b) (pTriv_sP j hv0)
    · simp only [dFr, PFrame.next, hsame]
      congr 1
      · exact (Function.update_eq_self_iff.mpr rfl).symm
      · funext q b
        by_cases hq : q = l
        · subst hq; simp [hS]
        · simp [hq]

theorem fstep_fFr {Φ : Finset (RQ n m)}
    {M : RQ n m → Bool → Matrix (RQ n m → F2) (RQ n m → F2) ℂ}
    (hM : M ∈ Frames (rdC n β m) Φ) {j : Fin n} {u : Wd m}
    (hav : ∀ p, u p = true → (j, p) ∉ Φ) (A : Finset (RQ n m)) (l : RQ n m) (hl : l ∉ A) :
    FStep l (M l) (fFr β j u A) (fFr β j u (insert l A)) := by
  obtain ⟨hloc, hid⟩ := frames_rd hM l
  have hclean : (fFr β j u A).Clean l := ⟨by simp [fFr, hl], rfl⟩
  by_cases hS : l.1 = j ∧ u l.2 = true
  · have hlΦ : l ∉ Φ := by
      have := hav l.2 hS.2
      rwa [← hS.1] at this
    have hv : xv j u l = 1 := by simp [xv, hS.1, hS.2]
    refine ⟨true, fun _ => 1, fPa β j (xv j u), hclean, fun _ => by simp, fun b => ?_, ?_⟩
    · change M l b * Pauli.toMatrix (fPa β j (xv j u)) = _
      rw [one_smul, toMatrix_fPa_split hS.1 hv]
      refine pass_step (hloc b) (pTriv_fPa j (by simp)) ?_
      rw [hid hlΦ b, hid hlΦ, bf_add, bf_true]
      exact prj_mul_anti (gF_mul_gD l) _
    · simp only [fFr, PFrame.next]
      congr 1
      · funext q
        by_cases hq : q = l
        · subst hq; simp [hS]
        · simp [hq]
      · funext q b
        by_cases hq : q = l
        · subst hq; simp
        · simp [hq]
  · refine ⟨false, fun _ => 1, fPa β j (xv j u), hclean, fun _ => by simp, fun b => ?_, ?_⟩
    · change M l b * Pauli.toMatrix (fPa β j (xv j u)) = _
      rw [QCoh.bool_add_false, one_smul]
      exact isLocalMat_mul_toMatrix (hloc b) (pTriv_fPa j (xv_apply_of_not hS))
    · simp only [fFr, PFrame.next]
      congr 1
      · funext q
        by_cases hq : q = l
        · subst hq; simp [hS]
        · simp [hq]
      · funext q b
        by_cases hq : q = l
        · subst hq; simp
        · simp [hq]

theorem act_cfgOf (U : PFrame (RQ n m) (RQ n m)) (hf : U.flip = 0) (hc : ∀ l b, U.cph l b = 1)
    (φ : (RQ n m → F2) → ℂ) :
    U.act (cfgOf φ) = cfgOf (Pauli.toMatrix U.pauli *ᵥ φ) := by
  funext p
  simp only [PFrame.act, PFrame.ph, hc, prod_const_one, one_mul, hf, add_zero, cfgOf]
  by_cases h : p.1 = 0
  · simp [h]
  · simp only [h, ite_false]
    exact congrFun (Matrix.mulVec_zero _) p.2

theorem toMatrix_sP_encA {j : Fin n} {w : Wd m} (hw : IsCw m w) (ψ : (Fin n → Bool) → ℂ) :
    Pauli.toMatrix (sP β j (xv j w)) *ᵥ encA m ψ = encA m (if lg m w then dL β j ψ else ψ) := by
  rw [toMatrix_sP]
  by_cases hβ : β j = true
  · simp only [hβ, ↓reduceIte]
    rw [pmat_x_encA hw]
    simp only [dL, hβ, ↓reduceIte]
  · simp only [hβ, Bool.false_eq_true, ↓reduceIte]
    rw [pmat_z_encA hw]
    simp only [dL, hβ, Bool.false_eq_true, ↓reduceIte]

theorem toMatrix_fPa_encA {j : Fin n} {w : Wd m} (hw : IsCw m w) (ψ : (Fin n → Bool) → ℂ) :
    Pauli.toMatrix (fPa β j (xv j w)) *ᵥ encA m ψ = encA m (if lg m w then fL β j ψ else ψ) := by
  rw [toMatrix_fPa]
  by_cases hβ : β j = true
  · simp only [hβ, ↓reduceIte]
    rw [pmat_z_encA hw]
    simp only [fL, hβ, ↓reduceIte]
  · simp only [hβ, Bool.false_eq_true, ↓reduceIte]
    rw [pmat_x_encA hw]
    simp only [fL, hβ, Bool.false_eq_true, ↓reduceIte]

/-- The phase frame on an encoded basis state: the sign of the logical operator. -/
theorem dFr_start {j : Fin n} {w : Wd m} (hw : IsCw m w) (a : Fin n → Bool) :
    (dFr β j w ∅).act (cfgOf (encA m (bvec β a))) =
      (if (a j && lg m w) then -1 else 1 : ℂ) • cfgOf (encA m (bvec β a)) := by
  rw [act_cfgOf _ rfl (fun l b => by simp [dFr])]
  have e : xvA j w ∅ = xv j w := funext fun q => by simp [xvA]
  change cfgOf (Pauli.toMatrix (sP β j (xvA j w ∅)) *ᵥ _) = _
  rw [e, toMatrix_sP_encA hw]
  cases lg m w
  · simp
  · simp only [ite_true, dL_bvec, encA_smul, cfgOf_smul, Bool.and_true]

/-- The flip frame on an encoded basis state: the flipped basis state. -/
theorem fFr_start {j : Fin n} {u : Wd m} (hu : IsCw m u) (hlg : lg m u = true)
    (o : Fin n → Bool) :
    (fFr β j u ∅).act (cfgOf (encA m (bvec β o))) =
      cfgOf (encA m (bvec β (Function.update o j (!o j)))) := by
  rw [act_cfgOf _ (funext fun l => by simp [fFr]; rfl) (fun l b => rfl)]
  change cfgOf (Pauli.toMatrix (fPa β j (xv j u)) *ᵥ _) = _
  rw [toMatrix_fPa_encA hu, hlg]
  simp only [↓reduceIte, fL_bvec]

theorem ph_dFr_univ (j : Fin n) (w : Wd m) (s : RQ n m → Bool) :
    (dFr β j w univ).ph s = sg (bf (blkR s j ⬝ᵥ w)) := by
  have e : ∀ l : RQ n m, (dFr β j w univ).cph l (s l) =
      if l.1 = j then sg (bf (s l * w l.2)) else 1 := fun l => by
    simp only [dFr, mem_univ, true_and]
    by_cases h : l.1 = j <;> cases w l.2 <;> simp [h]
  rw [PFrame.ph]
  simp only [e]
  rw [Fintype.prod_prod_type, prod_eq_single j (fun i _ hi => prod_eq_one fun p _ => by simp [hi])
    (by simp)]
  simp only [ite_true]
  rw [prod_sg, ← bf_sum]
  rfl

/-- The phase frame at the end: the phase `(-1) ^ (w · s)` of the record of the block. -/
theorem act_dFr_univ (j : Fin n) (w : Wd m) (ξ : Cfg (RQ n m) (RQ n m) → ℂ)
    (p : Cfg (RQ n m) (RQ n m)) :
    (dFr β j w univ).act ξ p = sg (bf (blkR p.1 j ⬝ᵥ w)) * ξ p := by
  have e : xvA j w univ = 0 := funext fun q => by simp [xvA]
  have hP : Pauli.toMatrix (sP β j (xvA j w univ)) = 1 := by
    rw [e, toMatrix_sP]
    split_ifs <;> exact pmat_zero_zero
  rw [PFrame.act, ph_dFr_univ]
  change _ * (Pauli.toMatrix (sP β j (xvA j w univ)) *ᵥ fun y => ξ (p.1 + 0, y)) p.2 = _
  rw [hP, one_mulVec, add_zero]

end Frames


/-! ### Lemma 14.5 and Lemma 15.7 for the readout -/

section Gram

variable {n : ℕ} {β : Fin n → Bool} {m : ℕ}

/-- The fault run of the readout from the encoded basis state `o`. -/
noncomputable abbrev Rn (β : Fin n → Bool) (m : ℕ)
    (M : RQ n m → Bool → Matrix (RQ n m → F2) (RQ n m → F2) ℂ) (o : Fin n → Bool) :
    Cfg (RQ n m) (RQ n m) → ℂ :=
  runF (cfgOf (encA m (bvec β o))) (rdC n β m).prog M

theorem avoid_of_blkF {k : ℕ} {Φ : Finset (BLoc n k)} {j : Fin n} {w : Wd k}
    (h : ∀ p, w p = true → p ∉ blkF Φ j) (p : Pos k) (hp : w p = true) : (j, p) ∉ Φ := by
  have := h p hp
  simpa [blkF] using this

/-- **Lemma 14.5 for the readout, with arbitrary coherent faults**: a good fault run from an
encoded readout basis state `a` has no amplitude on records that decode to anything else. -/
theorem readQ_of_run_ne_zero {Φ : Finset (RQ n m)} (hΦ : badTopB m Φ = ∅)
    {M : RQ n m → Bool → Matrix (RQ n m → F2) (RQ n m → F2) ℂ}
    (hM : M ∈ Frames (rdC n β m) Φ) (a : Fin n → Bool) {p : Cfg (RQ n m) (RQ n m)}
    (hp : Rn β m M a p ≠ 0) : readQ (rdC n β m) p = a := by
  refine (readQ_rd (β := β) p).trans ?_
  funext j
  refine decW_of_dual m (badTop_blkF_of_good hΦ j) fun w hw hav => ?_
  have hc := chain_rd (β := β) (dFr β j w) fun A l hl =>
    fstep_dFr hM (avoid_of_blkF hav) A l hl
  have hpush := foldl_slotC_act M _ _ _ (cfgOf (encA m (bvec β a))) hc
  rw [dFr_start hw a] at hpush
  have h1 := congrFun hpush p
  change runF (_ • _) _ M p = _ at h1
  rw [runF_smul, Pi.smul_apply, smul_eq_mul, act_dFr_univ] at h1
  have h2 : (if (a j && lg m w) then -1 else 1 : ℂ) = sg (bf (blkR p.1 j ⬝ᵥ w)) :=
    mul_right_cancel₀ hp h1
  rw [← sg_bf] at h2
  exact (sg_bf_inj h2).symm

/-- **The junk does not depend on the logical state**: a logical representative avoiding the
faults of both good fault paths flips the readout basis state and shifts the decoded record. -/
theorem gram_flip {Φ Φ' : Finset (RQ n m)} (hΦ : badTopB m Φ = ∅) (hΦ' : badTopB m Φ' = ∅)
    {M M' : RQ n m → Bool → Matrix (RQ n m → F2) (RQ n m → F2) ℂ}
    (hM : M ∈ Frames (rdC n β m) Φ) (hM' : M' ∈ Frames (rdC n β m) Φ') (j : Fin n)
    (o r : Fin n → Bool) :
    gramQ (readQ (rdC n β m)) (Rn β m M (Function.update o j (!o j)))
        (Rn β m M' (Function.update o j (!o j))) r =
      gramQ (readQ (rdC n β m)) (Rn β m M o) (Rn β m M' o) (r + Pi.single j true) := by
  obtain ⟨u, hu, hlg, hav⟩ := exists_rep m (blkF Φ j) (blkF Φ' j) (badTop_blkF_of_good hΦ j)
    (badTop_blkF_of_good hΦ' j)
  have hav1 : ∀ p, u p = true → (j, p) ∉ Φ := avoid_of_blkF fun p hp => (hav p hp).1
  have hav2 : ∀ p, u p = true → (j, p) ∉ Φ' := avoid_of_blkF fun p hp => (hav p hp).2
  have hR : ∀ {Ψ : Finset (RQ n m)} {N : RQ n m → Bool → Matrix (RQ n m → F2) (RQ n m → F2) ℂ},
      N ∈ Frames (rdC n β m) Ψ → (∀ p, u p = true → (j, p) ∉ Ψ) →
        Rn β m N (Function.update o j (!o j)) = (fFr β j u univ).act (Rn β m N o) := by
    intro Ψ N hN hΨ
    have hc := chain_rd (β := β) (fFr β j u) fun A l hl => fstep_fFr hN hΨ A l hl
    have hpush := foldl_slotC_act N _ _ _ (cfgOf (encA m (bvec β o))) hc
    rw [fFr_start hu hlg o] at hpush
    exact hpush
  rw [hR hM hav1, hR hM' hav2, PFrame.act_eq_mono, PFrame.act_eq_mono]
  refine gramQ_symm (readQ (rdC n β m)) (fFr β j u univ).shiftE (fFr β j u univ).mono
    (PFrame.star_mul_self_mono fun l b => by simp [fFr]) (Pi.single j true) (fun p => ?_) _ _ r
  rw [readQ_rd, readQ_rd]
  funext i
  simp only [PFrame.shiftE, Equiv.coe_addRight, Prod.fst_add]
  by_cases hi : i = j
  · subst hi
    have e : blkR (p.1 + (fFr β i u univ).flip) i = u + blkR p.1 i := by
      funext q
      simp only [blkR, fFr, Pi.add_apply, mem_univ, true_and]
      cases u q <;> simp [add_comm]
    rw [e, decW_add_of_isCw m hu, hlg, Pi.add_apply, Pi.single_eq_same, add_comm]
  · have e : blkR (p.1 + (fFr β j u univ).flip) i = blkR p.1 i := by
      funext q
      simp [blkR, fFr, hi]
    rw [e, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]

theorem gramQ_comb {X : Type} [Fintype X] {Out : Type} [DecidableEq Out] (f : X → Out)
    {ι : Type} [Fintype ι] (c : ι → ℂ) (ξ ξ' : ι → X → ℂ) (o : Out) :
    gramQ f (fun p => ∑ i, c i * ξ i p) (fun p => ∑ i, c i * ξ' i p) o =
      ∑ i, ∑ k, star (c i) * c k * gramQ f (ξ i) (ξ' k) o := by
  unfold gramQ
  simp_rw [star_sum, star_mul', sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by ring

theorem run_eq_comb (M : RQ n m → Bool → Matrix (RQ n m → F2) (RQ n m → F2) ℂ)
    (ψ : (Fin n → Bool) → ℂ) :
    runF (cfgOf (encA m ψ)) (rdC n β m).prog M = fun p => ∑ o, coef β ψ o * Rn β m M o p := by
  have h1 : encA m ψ = fun y => ∑ o, coef β ψ o * encA m (bvec β o) y := by
    conv_lhs => rw [eq_sum_coef β ψ]
    rw [encA_sum]
    funext y
    exact sum_congr rfl fun o _ => congrFun (encA_smul (m := m) (coef β ψ o) (bvec β o)) y
  rw [h1, cfgOf_comb, runF_comb]

/-- **Lemma 15.7 in operator form for the readout, any input**: the Gram form of two good fault
runs from `Enc ψ` is `κ |⟨b_o, ψ⟩| ^ 2`, `κ` independent of the outcome. -/
theorem gram_runs {Φ Φ' : Finset (RQ n m)} (hΦ : badTopB m Φ = ∅) (hΦ' : badTopB m Φ' = ∅)
    {M M' : RQ n m → Bool → Matrix (RQ n m → F2) (RQ n m → F2) ℂ}
    (hM : M ∈ Frames (rdC n β m) Φ) (hM' : M' ∈ Frames (rdC n β m) Φ')
    (ψ : (Fin n → Bool) → ℂ) :
    ∃ c : ℂ, ∀ o, gramQ (readQ (rdC n β m)) (runF (cfgOf (encA m ψ)) (rdC n β m).prog M)
      (runF (cfgOf (encA m ψ)) (rdC n β m).prog M') o = c * bornR β ψ o := by
  set f := readQ (rdC n β m)
  set G : (Fin n → Bool) → ℂ := fun o => gramQ f (Rn β m M o) (Rn β m M' o) o
  -- the cross terms vanish
  have hz : ∀ r a b, gramQ f (Rn β m M a) (Rn β m M' b) r ≠ 0 → a = r ∧ b = r := by
    intro r a b h
    obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero h
    have hpr : f p = r := (mem_filter.mp hp).2
    have h1 : Rn β m M a p ≠ 0 := fun h0 => hne (by rw [h0, star_zero, zero_mul])
    have h2 : Rn β m M' b p ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    exact ⟨(readQ_of_run_ne_zero hΦ hM a h1).symm.trans hpr,
      (readQ_of_run_ne_zero hΦ' hM' b h2).symm.trans hpr⟩
  -- the diagonal is constant
  have hflip : ∀ j o, G (Function.update o j (!o j)) = G o := by
    intro j o
    simp only [G]
    rw [gram_flip hΦ hΦ' hM hM' j o]
    congr 1
    funext i
    by_cases hi : i = j
    · subst hi
      rw [Pi.add_apply, Function.update_self, Pi.single_eq_same]
      cases o i <;> rfl
    · simp [hi]
  have hconst : ∀ o, G o = G 0 := by
    have key : ∀ (S : Finset (Fin n)) (o : Fin n → Bool), (∀ j ∉ S, o j = false) → G o = G 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro o ho
        congr 1
        funext j
        exact ho j (Finset.notMem_empty j)
      | insert j S hj ih =>
        intro o ho
        by_cases hoj : o j = true
        · have e := hflip j o
          rw [← e]
          refine ih _ fun i hi => ?_
          by_cases hij : i = j
          · subst hij; simp [hoj]
          · rw [Function.update_of_ne hij]
            exact ho i (by simp [hij, hi])
        · refine ih o fun i hi => ?_
          by_cases hij : i = j
          · subst hij; simpa using hoj
          · exact ho i (by simp [hij, hi])
    exact fun o => key univ o fun j hj => absurd (mem_univ j) hj
  refine ⟨G 0, fun o => ?_⟩
  rw [run_eq_comb, run_eq_comb, gramQ_comb]
  rw [sum_eq_single o (fun a _ ha => sum_eq_zero fun b _ => by
      by_contra h
      have := hz o a b (right_ne_zero_of_mul h)
      exact ha this.1) (by simp)]
  rw [sum_eq_single o (fun b _ hb => by
      by_contra h
      have := hz o o b (right_ne_zero_of_mul h)
      exact hb this.2) (by simp)]
  rw [show gramQ f (Rn β m M o) (Rn β m M' o) o = G o from rfl, hconst, bornR,
    Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  ring

end Gram

/-! ### Theorem 15.5 for the readout of encoded states -/

section Main

variable {n : ℕ} {β : Fin n → Bool} {m : ℕ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- The good part of the fault-path expansion: the fault paths with no bad block. -/
noncomputable def goodR {q : ℝ} (N : QNoise (rdC n β m) H q) :
    CoherentTower.Op (Cfg (RQ n m) (RQ n m)) H :=
  ∑ Φ with badTopB m Φ = ∅, N.pathOp Φ

/-- The bad part of the fault-path expansion. -/
noncomputable def badR {q : ℝ} (N : QNoise (rdC n β m) H q) :
    CoherentTower.Op (Cfg (RQ n m) (RQ n m)) H :=
  ∑ Φ with ¬ badTopB m Φ = ∅, N.pathOp Φ

variable [Nontrivial H]

theorem evolution_eq_goodR_add_badR {q : ℝ} (N : QNoise (rdC n β m) H q) :
    N.evolution = goodR N + badR N := by
  rw [← N.sum_pathOp_and_isLocallyBounded.1]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- **The bad part is small** (Lemma 15.7 and eqs. (15.97)-(15.102) for the readout):
`‖bad‖ ≤ (1 + (512 q) ^ (2 ^ m) / 512) ^ n - 1`. -/
theorem norm_badR_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 512) (N : QNoise (rdC n β m) H q) :
    ‖badR N‖ ≤ (1 + rrate m q) ^ n - 1 := by
  have hW : IsLocallyBounded (E := CoherentTower.Op (Cfg (RQ n m) (RQ n m)) H)
      (Loc := BLoc n m) N.pathOp fun _ => q := N.sum_pathOp_and_isLocallyBounded.2
  have h := NonMarkovianThreshold.norm_sum_nonempty_le (isLocallyBounded_badTop m hq0 hq hW)
  have hcard : Fintype.card (BLoc n 0) = n := by simp
  rw [prod_const, card_univ, hcard] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [badR]
  rw [sum_filter, sum_filter]
  have e : ∀ Φ : Finset (BLoc n m), (if ¬badTopB m Φ = ∅ then N.pathOp Φ else 0) =
      ∑ Ω : Finset (BLoc n 0), if badTopB m Φ = Ω then (if Ω.Nonempty then N.pathOp Φ else 0)
        else 0 := fun Φ => by
    rw [sum_ite_eq]
    simp [← ne_empty_iff_nonempty]
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun Ω _ => ?_
  split_ifs with hΩ
  · rw [sum_filter]
  · exact sum_eq_zero fun Φ _ => by split_ifs <;> rfl

/-- **Theorem 15.5 for the readout of encoded states** (any input, magic states included): for
isometric coherent non-Markovian noise with outcome-independent ideal bath dynamics, of
amplitude `q ≤ 1 / 512` per location, the outcome distribution of the level-`m` readout of the
noiselessly encoded state `ψ` is within statistical distance `ε (2 + 3 ε)` of the Born rule of
`ψ` in the readout basis, `ε = (1 + (512 q) ^ (2 ^ m) / 512) ^ n - 1`. -/
theorem statDist_readout_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 512)
    (N : QNoise (rdC n β m) H q) (hN : N.IsIsometric) (hB : N.BathIndep)
    {ψ : (Fin n → Bool) → ℂ} (hψ : ∑ a, ‖ψ a‖ ^ 2 = 1) (h₀ : H) (hn₀ : ‖h₀‖ = 1) :
    totalVariationDistance (outDistQ (readQ (rdC n β m)) (N.evolution (vec 0 (encA m ψ) h₀)))
        (bornR β ψ) ≤
      ((1 + rrate m q) ^ n - 1) * (2 + 3 * ((1 + rrate m q) ^ n - 1)) := by
  set v : StateSp (Cfg (rdC n β m).L (rdC n β m).Q) H := vec 0 (encA m ψ) h₀
  have hv1 : ‖v‖ = 1 := by
    have h := norm_vec_zero (L := RQ n m) (encA m ψ) h₀
    rw [sum_norm_encA, hψ, hn₀, one_pow, one_mul] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)
  have hev : N.evolution v = goodR N v + badR N v := by
    rw [evolution_eq_goodR_add_badR]
    rfl
  have hn : ‖goodR N v + badR N v‖ = 1 := by
    rw [← hev, norm_evolution_of_clear N hN (vec_zero_clearOff _ _), hv1]
  have hb : ‖badR N v‖ ≤ (1 + rrate m q) ^ n - 1 := by
    refine ((badR N).le_opNorm v).trans ?_
    rw [hv1, mul_one]
    exact norm_badR_le hq0 hq N
  set S : Set (Cfg (RQ n m) (RQ n m) → ℂ) := {ξ | ∃ Φ : Finset (RQ n m), badTopB m Φ = ∅ ∧
    ∃ M ∈ Frames (rdC n β m) Φ, ξ = runF (cfgOf (encA m ψ)) (rdC n β m).prog M}
  have hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ o, gramQ (readQ (rdC n β m)) ξ ξ' o =
      c * bornR β ψ o := by
    rintro _ ⟨Φ, hΦ, M, hM, rfl⟩ _ ⟨Φ', hΦ', M', hM', rfl⟩
    exact gram_runs hΦ hΦ' hM hM' ψ
  have hspan : goodR N v ∈ Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
    rw [goodR, FunLike.coe_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun Φ hΦ => ?_
    have h := pathOp_mem_runSpanF N hB Φ (cfgOf (encA m ψ)) h₀
    rw [← vec_eq_tensV] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Φ, (mem_filter.mp hΦ).2, M, hM, rfl⟩, h, rfl⟩
  obtain ⟨κ, hκ⟩ := factor_of_gram (readQ (rdC n β m)) hS hspan
  rw [hev]
  exact statDist_outDistQ_le_of_factor _ hn hb (isProbDist_bornR β hψ) hκ

theorem tendsto_rrate {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1 / 512) :
    Filter.Tendsto (fun m => rrate m q) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun m : ℕ => (512 * q) ^ (2 ^ m)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  simpa [rrate] using h1.div_const 512

/-- **Theorem 15.5 for the readout of encoded states, the threshold**: for every coherent
amplitude `q < 1 / 512` and every `ε > 0`, from some level on, the readout of every noiselessly
encoded input under every isometric coherent noise of amplitude `q` with outcome-independent
ideal bath dynamics is within statistical distance `ε` of the Born rule of the input. -/
theorem exists_level_statDist_readout_le (β : Fin n → Bool) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q < 1 / 512) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀, ∀ m ≥ m₀, ∀ (N : QNoise (rdC n β m) H q), N.IsIsometric → N.BathIndep →
      ∀ ψ : (Fin n → Bool) → ℂ, ∑ a, ‖ψ a‖ ^ 2 = 1 → ∀ h₀ : H, ‖h₀‖ = 1 →
        totalVariationDistance (outDistQ (readQ (rdC n β m)) (N.evolution (vec 0 (encA m ψ) h₀)))
          (bornR β ψ) ≤ ε := by
  set g : ℝ → ℝ := fun r => ((1 + r) ^ n - 1) * (2 + 3 * ((1 + r) ^ n - 1))
  have hg : Continuous g := by fun_prop
  have h := (hg.tendsto 0).comp (tendsto_rrate hq0 hq)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (h.eventually (ge_mem_nhds hε))
  exact ⟨m₀, fun m hm N hN hB ψ hψ h₀ hn₀ =>
    (statDist_readout_le hq0 hq.le N hN hB hψ h₀ hn₀).trans (hm₀ m hm)⟩

end Main

/-! ### A magic state -/

section Magic

/-- **The magic state** `|A⟩ = T |+⟩ = (|0⟩ + e^{iπ/4} |1⟩) / √2` of one logical qubit. -/
noncomputable def psiA : (Fin 1 → Bool) → ℂ :=
  fun a => if a 0 then (1 + Complex.I) / 2 else (Real.sqrt 2 : ℂ)⁻¹

theorem sum_fin_one {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    ∑ a, f a = f (fun _ => false) + f (fun _ => true) := by
  refine Fintype.sum_eq_add _ _ (fun h => by simpa using congrFun h 0) fun x hx => ?_
  exfalso
  have hx0 : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
  cases h : x 0
  · exact hx.1 (hx0.trans (by rw [h]))
  · exact hx.2 (hx0.trans (by rw [h]))

theorem sum_norm_psiA : ∑ a, ‖psiA a‖ ^ 2 = 1 := by
  rw [sum_fin_one]
  simp only [psiA, Bool.false_eq_true, ↓reduceIte]
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
    inv_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  simp
  norm_num

/-- **The non-stabilizer statistics of the magic state**: measured in the `X` basis, `|A⟩` gives
`0` with probability `(2 + √2) / 4`. -/
theorem bornR_magic : bornR (fun _ => true) psiA (fun _ => false) = (2 + Real.sqrt 2) / 4 := by
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 2 := by positivity
  have hc : coef (fun _ => true) psiA (fun _ => false) =
      ⟨1 / 2 + 1 / (2 * Real.sqrt 2), 1 / (2 * Real.sqrt 2)⟩ := by
    rw [coef, sum_fin_one]
    simp only [bvec, bb, psiA, Bool.false_and, Fin.prod_univ_one, ↓reduceIte, one_mul,
      Bool.false_eq_true, star_inv_sqrt_two]
    rw [inv_sqrt_two_mul_self]
    apply Complex.ext
    · simp
      field_simp
      linarith
    · simp
      field_simp
      linarith
  rw [bornR, hc, Complex.normSq_mk]
  field_simp
  nlinarith

/-- **The other outcome**: `1` with probability `(2 - √2) / 4`. -/
theorem bornR_magic_one : bornR (fun _ => true) psiA (fun _ => true) = (2 - Real.sqrt 2) / 4 := by
  have h := (isProbDist_bornR (fun _ => true) sum_norm_psiA).sum_eq_one
  rw [sum_fin_one, bornR_magic] at h
  linarith

/-- **Theorem 15.5 for the readout of an encoded magic state under coherent over-rotations**
(concrete instance, `QCoh.rotNoise`): for every angle `|θ| < 1 / 512` and every `ε > 0`, from
some level on, the `X` readout of the encoded `|A⟩` under the over-rotations `exp(-i θ Z)` after
every location is within statistical distance `ε` of the non-stabilizer distribution
`((2 + √2) / 4, (2 - √2) / 4)` (`QRead.bornR_magic`, `QRead.bornR_magic_one`). -/
theorem exists_level_magic_rot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {θ : ℝ} (hθ : |θ| < 1 / 512) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀, ∀ m ≥ m₀, ∀ h₀ : H, ‖h₀‖ = 1 →
      totalVariationDistance (outDistQ (readQ (rdC 1 (fun _ => true) m))
        ((rotNoise (H := H) (rdC 1 (fun _ => true) m) θ).evolution (vec 0 (encA m psiA) h₀)))
        (bornR (fun _ => true) psiA) ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := exists_level_statDist_readout_le (H := H) (fun _ : Fin 1 => true)
    (Real.sqrt_nonneg (2 - 2 * Real.cos θ)) ((sqrt_two_sub_two_cos_le θ).trans_lt hθ) hε
  exact ⟨m₀, fun m hm h₀ hn₀ => hm₀ m hm _ (rotNoise_isIsometric _ θ) (rotNoise_bathIndep _ θ)
    psiA sum_norm_psiA h₀ hn₀⟩

end Magic

end QRead
