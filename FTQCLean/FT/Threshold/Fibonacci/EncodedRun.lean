/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.Track

/-!
# The encoded circuit and its simulation

A CSS circuit `D` is encoded with the Bell pairs of level `j` prepared by a circuit `B`
(`FibonacciScheme.encode`): the Bell pairs are prepared off line in several attempts, every location
of `D` becomes the transversal circuit on blocks of `FibonacciScheme.encoded`, and the decoder reads
the word of every test, corrected by the frames of the Bell pairs, and tracks a frame of `D` with
the decoded values (`FibonacciScheme.decoder`).

For fixed faults the outcome has the law of the outcome of `D` with the faults made by the errors
of the tests (`FibonacciScheme.lawOf_encode`). The error of a test is found by the decoder on the
sum of the errors of its blocks and of the errors made by its three locations
(`FibonacciScheme.errAt`).

## Main definitions

* `FibonacciScheme.testWord`, `FibonacciScheme.decoded`, `FibonacciScheme.decoder`: the decoder.
* `FibonacciScheme.encode`: the encoded circuit.
* `FibonacciScheme.errAt`: the errors of the tests.

## Main statements

* `FibonacciScheme.outcome_encode`: the outcome of the encoded circuit.
* `FibonacciScheme.lawOf_encode`: its law.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1 and Lemma 14.5.
-/

open Finset CSSTower

namespace FibonacciScheme

/-- Sums of codewords with errors. -/
theorem Carries.list {m : Bool} {j : ℕ} {U : Type} {w : U → Addr j → Bool} {n : U → Noise j}
    {v : U → Bool} : ∀ us : List U, (∀ u ∈ us, Carries m (w u) (n u) (v u)) →
      Carries m (fun a => (us.map fun u => w u a).sum) (us.map n).sum (us.map v).sum
  | [], _ => Carries.zero
  | u :: us, h => (h u List.mem_cons_self).add
      (Carries.list us fun u' hu' => h u' (List.mem_cons_of_mem _ hu'))

section Encode

variable {Out : Type} (D : Circuit Out) {j : ℕ}

/-! ### The decoder -/

/-- The Pauli frame of a block: the one of its Bell pair. -/
def blkFrame (o : D.L × Bool → Bool × Frame j) (m : Bool) (a : Addr j) : Blk D.Q D.L → Bool
  | .inl _ => 0
  | .inr (i, h) => (o i).2 h m a

/-- **The word of a test**: the records of its label, corrected by the frames of its blocks. -/
noncomputable def testWord (r : Addr j × (D.L × Fin 7) → Bool) (o : D.L × Bool → Bool × Frame j)
    (m : Bool) (l : D.L) (t : Bool) (a : Addr j) : Bool :=
  r (a, (l, slotR (cellAt D l).2.1 m t)) +
    ((testBlk (cellAt D l) (D.basis l ^^ m) t).map (blkFrame D o m a)).sum

/-- **The decoded values** of the tests, and zero for a test that is not recorded. -/
noncomputable def decoded (r : Addr j × (D.L × Fin 7) → Bool) (o : D.L × Bool → Bool × Frame j)
    (m : Bool) (l : D.L) (t : Bool) : Bool :=
  if active (cellAt D l).2.1 (D.basis l ^^ m) t then (dec m (testWord D r o m l t)).2 else 0

/-- **The decoder**: the frame of `D` is tracked by the run of `D` with the decoded values as
faults. -/
noncomputable def decoder (r : Addr j × (D.L × Fin 7) → Bool) (o : D.L × Bool → Bool × Frame j) :
    Out :=
  D.outcome (trackF D (decoded D r o)) 0

/-- The place of a qubit of a Bell pair: a half is a block of the circuit on blocks. -/
def bellSlot (x : Σ _ : D.L × Bool, Bool × Addr j) : Addr j × Blk D.Q D.L :=
  (x.2.2, Sum.inr (x.1, x.2.1))

theorem bellSlot_injective : Function.Injective (bellSlot D (j := j)) := by
  rintro ⟨i, h, a⟩ ⟨i', h', a'⟩ he
  simp only [bellSlot, Prod.mk.injEq, Sum.inr.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rfl

variable (B : SelectCircuit (Bool × Frame j)) (out : Bool × Addr j → B.Q) (M : ℕ)

/-- **The encoded circuit**: two Bell pairs of level `j` for every location of `D`, each prepared
by `B` in `M + 1` attempts, the circuit on blocks of `D`, and the decoder. -/
noncomputable abbrev encode : SelectCircuit Out :=
  SelectCircuit.compose (fun _ : D.L × Bool => B) (fun _ => out) (fun _ o => o.1)
    ((encoded D).transversal (Addr j) (decoder D)) (bellSlot D) M

/-- The locations of the encoded circuit. -/
abbrev EncL : Type := (Σ _ : D.L × Bool, Fin (M + 1) × B.L) ⊕ (Addr j × (D.L × Fin 7))

variable {B out M}

/-! ### Errors and values -/

/-- A function of the Bell pairs, their pictures and halves, read on the blocks. -/
def onBlk {X : Type} [Zero X] (N : D.L × Bool → Bool → X) : Blk D.Q D.L → X
  | .inl _ => 0
  | .inr (i, h) => N i h

/-- **The errors made by the three locations of a test** on the qubits of a block. -/
noncomputable def leafErr (F : Addr j × (D.L × Fin 7) → Fault) (m t : Bool) (l : D.L) (k : Fin 3)
    (a : Addr j) : Bool :=
  leafBit (cellAt D l).2.1 m t k (pic m (F (a, (l, leafLoc (cellAt D l).2.1 m t k))))

/-- **The errors that the decoder sees at a test**: the sum of the errors of its blocks and of the
errors made by its three locations. -/
noncomputable def noiseAt (N : D.L × Bool → Bool → Bool → Noise j)
    (F : Addr j × (D.L × Fin 7) → Fault) (m : Bool) (l : D.L) (t : Bool) : Noise j :=
  ((testBlk (cellAt D l) (D.basis l ^^ m) t).map (onBlk D fun i => N i m)).sum +
    ∑ k, leafN (leafErr D F m t l k)

/-- **The error of a test**: the value that the decoder finds for its errors. -/
noncomputable def errAt (N : D.L × Bool → Bool → Bool → Noise j)
    (F : Addr j × (D.L × Fin 7) → Fault) (m : Bool) (l : D.L) (t : Bool) : Bool :=
  if active (cellAt D l).2.1 (D.basis l ^^ m) t then (decN m (noiseAt D N F m l t)).2 else 0

variable {acc : (B.L → Fault) → Bool} {n : (B.L → Fault) → Bool → Bool → Noise j}
  {cb : (B.L → Fault) → (B.L → Bool) → Bool → Bool}

/-- The value of the block `u` in the picture `m`: the common value of its Bell pair. -/
def blkVal (cb : (B.L → Fault) → (B.L → Bool) → Bool → Bool) (acc : (B.L → Fault) → Bool)
    (F : EncL D B M → Fault) (ω : EncL D B M → Bool) (m : Bool) : Blk D.Q D.L → Bool :=
  onBlk D fun i _ => cb (partGot (fun _ => acc) F F i) (partGot (fun _ => acc) F ω i) m

/-- **The decoded values are the values of the blocks and the errors of the tests.** -/
theorem outcome_encode (hB : IsBell B out acc n cb) (F : EncL D B M → Fault)
    (ω : EncL D B M → Bool) :
    (encode D B out M).outcome F ω =
      D.outcome (trackF D (errAt D (fun i => n (partGot (fun _ => acc) F F i))
        fun x => F (Sum.inr x))) (tapeAt D (blkVal D cb acc F ω)) := by
  obtain ⟨X, h1, h2, -, h4⟩ := stage_spec (S := fun _ : D.L × Bool => B) (out := fun _ => out)
    (ok := fun _ o => o.1) (C := encoded D) (rd := decoder D) (bellSlot_injective D)
    (fun _ => hB.ne_nil) (fun _ => acc) (fun _ => hB.accept) F ω
  rw [h4, decoder, ← outcome_track D (fun _ _ _ => rfl) (fun _ _ => rfl)]
  refine congrArg (fun d => D.outcome (trackF D d) 0) (funext fun m => funext fun l =>
    funext fun t => ?_)
  rw [decoded, errAt, valAt, testVal]
  by_cases ha : active (cellAt D l).2.1 (D.basis l ^^ m) t = true
  swap
  · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha, add_zero]
  rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha]
  have h5 : ∀ u, Carries m (fun a => X m (a, u) + blkFrame D (fun i =>
      B.outcome (partGot (fun _ => acc) F F i) (partGot (fun _ => acc) F ω i)) m a u)
      (onBlk D (fun i => n (partGot (fun _ => acc) F F i) m) u) (blkVal D cb acc F ω m u) := by
    rintro (q | ⟨i, h⟩)
    · refine Carries.zero.congr (fun a => ?_) rfl rfl
      have h6 := h2 m (a, Sum.inl q) fun p hp => Sum.inr_ne_inl (Prod.ext_iff.mp hp).2
      rw [h6]
      rfl
    · refine (hB.carries (partGot (fun _ => acc) F F i) (partGot (fun _ => acc) F ω i) m h).congr
        (fun a => ?_) rfl rfl
      exact congrArg (· + _) (h1 m i (h, a))
  have h7 := (Carries.list (testBlk (cellAt D l) (D.basis l ^^ m) t) fun u _ => h5 u).add
    ((Carries.leaf (m := m) (leafErr D (fun x => F (Sum.inr x)) m t l 0)).add
      ((Carries.leaf (leafErr D (fun x => F (Sum.inr x)) m t l 1)).add
        (Carries.leaf (leafErr D (fun x => F (Sum.inr x)) m t l 2))))
  have h8 : cellBasis (D.basis l) (cellAt D l).2.1 (slotR (cellAt D l).2.1 m t) = m :=
    cellBasis_slotR _ ha
  have h9 := Carries.dec (h7.congr (w' := testWord D (fun x => (picRun (encoded D)
    ((encoded D).basis x.2) (fun l => F (Sum.inr (x.1, l))) (fun l => ω (Sum.inr (x.1, l)))
      fun q => X ((encoded D).basis x.2) (x.1, q)).r x.2) (fun i =>
        B.outcome (partGot (fun _ => acc) F F i) (partGot (fun _ => acc) F ω i)) m l t)
    (n' := noiseAt D (fun i => n (partGot (fun _ => acc) F F i)) (fun x => F (Sum.inr x)) m l t)
    (fun a => ?_) ?_ rfl)
  · refine (congrArg Prod.snd h9).trans ?_
    simp only [add_zero]
  · rw [testWord]
    simp only [h8]
    rw [record_encoded D l ha, List.sum_map_add, Fin.sum_univ_three]
    simp only [leafErr]
    ring
  · rw [noiseAt, Fin.sum_univ_three, add_assoc]

/-! ### The law of the outcome -/

/-- The shift of the tape that flips the value of the first Bell pair of the location `l`. -/
noncomputable def pairShift (hB : IsBell B out acc n cb) (F : EncL D B M → Fault) (l : D.L) :
    EncL D B M → Bool
  | .inl ⟨i, _, b⟩ => if i = (l, false) then
      Classical.choose (hB.flip (partGot (fun _ => acc) F F (l, false)) !D.basis l) b else 0
  | .inr _ => 0

theorem partGot_pairShift (hB : IsBell B out acc n cb) (F : EncL D B M → Fault)
    (ω : EncL D B M → Bool) (l : D.L) (i : D.L × Bool) (b : B.L) :
    partGot (fun _ => acc) F (ω + pairShift D hB F l) i b = partGot (fun _ => acc) F ω i b +
      if i = (l, false) then
        Classical.choose (hB.flip (partGot (fun _ => acc) F F (l, false)) !D.basis l) b else 0 :=
  rfl

theorem blkVal_pairShift (hB : IsBell B out acc n cb) (F : EncL D B M → Fault)
    (ω : EncL D B M → Bool) (m : Bool) (l : D.L) {u : Blk D.Q D.L}
    (hu : ∀ p h, u ≠ half l p h) :
    blkVal D cb acc F (ω + pairShift D hB F l) m u = blkVal D cb acc F ω m u := by
  rcases u with q | ⟨i, h⟩
  · rfl
  · refine congrArg (fun ω => cb _ ω m) (funext fun b => ?_)
    have h1 : i ≠ (l, false) := fun h1 => hu false h (by rw [h1])
    rw [partGot_pairShift, ite_eq_right h1, add_zero]

theorem blkVal_pairShift_self (hB : IsBell B out acc n cb) (F : EncL D B M → Fault)
    (ω : EncL D B M → Bool) (l : D.L) (h : Bool) :
    blkVal D cb acc F (ω + pairShift D hB F l) (!D.basis l) (half l false h) =
      blkVal D cb acc F ω (!D.basis l) (half l false h) + 1 := by
  refine Eq.trans (congrArg (fun ω => cb _ ω _) (funext fun b => ?_))
    (Classical.choose_spec (hB.flip (partGot (fun _ => acc) F F (l, false)) !D.basis l) _)
  rw [partGot_pairShift, ite_eq_left rfl]
  rfl

/-- **The law of the outcome of the encoded circuit** for fixed faults is the law of the outcome of
`D` with the faults made by the errors of the tests. -/
theorem lawOf_encode [DecidableEq Out] (hB : IsBell B out acc n cb) (F : EncL D B M → Fault) :
    lawOf ((encode D B out M).outcome F) =
      lawOf (D.outcome (trackF D (errAt D (fun i => n (partGot (fun _ => acc) F F i))
        fun x => F (Sum.inr x)))) := by
  have h : (encode D B out M).outcome F = fun ω => D.outcome (trackF D (errAt D (fun i =>
      n (partGot (fun _ => acc) F F i)) fun x => F (Sum.inr x)))
        (tapeAt D (blkVal D cb acc F ω)) := funext (outcome_encode D hB F)
  rw [h]
  have hp : (D.prog.map Prod.fst).Pairwise fun a a' => ∀ ω, tapeAt D (blkVal D cb acc F
      (ω + pairShift D hB F a')) a = tapeAt D (blkVal D cb acc F ω) a := by
    rw [← map_fst_cells Sum.inl D.prog, List.pairwise_map]
    refine (cells_pairwise (valid_inl D.prog) D.nodup).imp_of_mem fun {c c'} hc _ h ω => ?_
    rw [tapeAt, tapeAt, cellAt_eq D hc]
    refine (tapeVal_congr (x := 0) ?_ fun q _ => ?_).trans (add_zero _)
    · rw [add_zero]
      exact blkVal_pairShift D hB F ω _ c'.1 fun p k he =>
        h.1 (congrArg (fun u : (D.L × Bool) × Bool => u.1.1) (Sum.inr.inj he))
    · exact blkVal_pairShift D hB F ω _ c'.1 fun p k he => h.2.2 q _ _ _ he rfl
  refine lawOf_comp_of_triangular (fun ω => tapeAt D (blkVal D cb acc F ω)) (pairShift D hB F)
    (fun ω l => ?_) (D.prog.map Prod.fst) D.complete hp _
  have hv := circCells_valid D _ (cellAt_mem D l)
  have hl := cellAt_fst D l
  rw [tapeAt, tapeAt]
  refine tapeVal_congr ?_ fun q _ => ?_
  · rw [hl]
    exact blkVal_pairShift_self D hB F ω l true
  · refine blkVal_pairShift D hB F ω _ l fun p k he => (hv.2 _ _ _ _ he).2 ?_
    rw [hl]
    exact List.mem_singleton_self l

end Encode

end FibonacciScheme
