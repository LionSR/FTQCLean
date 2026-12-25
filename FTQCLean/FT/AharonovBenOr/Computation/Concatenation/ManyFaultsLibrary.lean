/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Existence
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ManyFaultsReadout
import FTQCLean.FT.AharonovBenOr.Computation.Run.Loader

/-!
# Libraries that tolerate any number of faults

From a library that tolerates one fault we obtain, for every `k`, a code and procedures for all
gates, SWAP, readout and loading that tolerate `k` faults in each procedure. The base code must in
addition have words that differ in at least two sites for different letters, and the shifts that are
used for loading must act on it transversally. The polynomial code on 13 sites over the field with
17 elements has these properties. These are the procedures to which the general threshold theorem
is applied in Section 8 of D. Aharonov and M. Ben-Or, SIAM J. Comput. 38 (2008).
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H : Alphabet Q} {e j k n l m N t r : ℕ}

open Target

/-- A library over the gate set `W` with waits, on blocks `S`, that tolerates `k` faults in each
procedure: every symbol except the discard, SWAP included, a readout by majority vote, and the
loading of repeated letters. -/
def Tolerates (W : SetUp Q) (k : ℕ) (S : Ports) (c : Coding Q S) : Prop :=
  Nonempty S ∧ c.Margin ∧ LinearWrites c ∧
  (∀ g : (alphabet W).clocked.withSwap.Symbol, g ≠ .inl (some Instruction.discard) →
    ∃ u : Script (alphabet W).clocked (grid ((alphabet W).clocked.withSwap.input g) S)
        (grid ((alphabet W).clocked.withSwap.output g) S),
      u.Timed ∧ ∀ n ≤ k, ∀ M, Branch u n M →
        blocks M ∈ c.cut.through (Clean _) (Clean _)
          (alphabetSpace (alphabet W).clocked.withSwap g)) ∧
  (∃ (d : Script (alphabet W).clocked S S) (vote : Wire S Q → Q), d.Timed ∧
    ∀ (n : ℕ) (s : Finset S), s.card + n ≤ k → ∀ T, Branch d n T →
      ∀ E : Matrix (Wire S Q) Q ℂ, c.cut.write E → ∀ x a, (T * E) x a ≠ 0 →
        ∀ y : Wire S Q, (∀ i ∉ s, x i = y i) → vote y = a) ∧
  ∃ l : Script (alphabet W).clocked S S, l.Timed ∧ Reader.Supplies c k l

/-- From one-level data that tolerate one fault to a library that tolerates `k` faults. -/
theorem Level.exists_library [Nonempty S] {W : SetUp Q} {c : Code Q S}
    (L : Level (alphabet W).clocked c m) (hW : W.Valid) (hG : Letters (alphabet W) W)
    {fresh : Script (alphabet W).clocked start one} (hf : fresh.Timed)
    (hf' : Performs fresh (1 : Act Q start start) (loadWord (A := one) fun _ => W.blank))
    {d : Script (alphabet W).clocked S S} (hd : d.Timed)
    (hd' : Performs d c.embed (Code.repeat Q S))
    {play : W.letters → Script (alphabet W).clocked W.arity W.arity} (hp : ∀ g, (play g).Timed)
    (hp' : ∀ g, Performs (play g) (1 : Act Q W.arity W.arity) g.val.val)
    (hs : Separates c.embed 2) (D : Control (alphabet W).clocked)
    (hD : ∀ a, bank (fun _ : S => (D.shift a).val) * c.embed =
      c.embed * bank fun _ : one => (D.shift a).val)
    (ho : ∀ a, ∃ z : ℂ, bank (fun _ : one => (D.shift a).val) *
      loadWord (A := one) (fun _ => W.blank) = z • loadWord (A := one) fun _ => a) (k : ℕ) :
    ∃ (S' : Ports) (c' : Coding Q S'), Tolerates W k S' c' := by
  let _ : Nonempty Q := ⟨W.blank⟩
  let _ : Nontrivial Q := hW.alphabet_size
  let t := k + 1
  let ℓ := spreadSize S (k + 1) t
  let r := Fintype.card W.arity * (k + 1) + ((k + 1) * ℓ + k)
  have hr : r < 2 ^ (r + 1) := (Nat.lt_succ_self r).trans Nat.lt_two_pow_self
  have hk' : k + 1 < 2 ^ (t + 1) := (Nat.lt_succ_self (k + 1)).trans Nat.lt_two_pow_self
  have hk : k < 2 ^ (t + 1) := (Nat.lt_succ_self k).trans hk'
  have hl : spreadSize S k t ≤ (k + 1) * ℓ :=
    (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  have h₁ : Fintype.card W.arity * (k + 1) < 2 ^ (r + 1) := (Nat.le_add_right _ _).trans_lt hr
  have h₂ : (k + 1) * ℓ + k < 2 ^ (r + 1) := (Nat.le_add_left _ _).trans_lt hr
  have hN : spreadSize S k t + k < 2 ^ (r + 1) := by omega
  have hX := L.towerRecovery_tolerant (r := r) hk hN
  have he : 2 * (spreadSize S k t + k + 1) < 2 ^ (t + 1) * 2 ^ (r + 1) := by
    have h₃ : 2 ^ 2 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h₄ := Nat.mul_le_mul_right (2 ^ (r + 1)) h₃
    omega
  let h := L.towerCode hW hG hf hf' hd hd' hp hp' (Nat.succ_pos k) hk' h₁
    ((Nat.le_add_right ((k + 1) * ℓ) k).trans_lt h₂)
  let _ : Nonempty (region S (t + 1) (block S r)) := region_nonempty _
  have hd₁ : (L.towerDecode d t r).Timed :=
    ⟨L.decodeFront_timed hd t r, L.decodeBack_timed hd t r⟩
  have hl₁ : ((h.loader D).thenDo (L.towerRecovery t r)).Timed :=
    ⟨h.loader_time D, L.towerRecovery_timed t r⟩
  refine ⟨region S (t + 1) (block S r), nearCoding hX (separates_tower hs (t + 1) r) he W.blank,
    region_nonempty _, nearCoding_margin _ _ _ _, nearCoding_linear _ _ _ _,
    fun g hg => L.exists_recipe hW hf hf' hp hp' hk hN g hg,
    ⟨L.towerDecode d t r, Reader.voteRow _ W.blank, hd₁,
      fun n s hn T hT E hE x a hx y hy => L.towerDecode_vote hk hN hd' W.blank hn hT hE hx hy⟩,
    _, hl₁, ?_⟩
  rintro n s hn _ ⟨a, b, M, R, rfl, hM, hR, rfl⟩ x o hx
  have hb := h.loader_scaled D (tower_acts hD ho (t + 1) r) (k := k * ℓ)
    (Nat.mul_le_mul_right _ (Nat.le_succ k)) (Nat.mul_le_mul_right _ (by omega)) hM hx
  obtain ⟨U, hU, hu⟩ := blanks_factor hb
  have hc : k * ℓ + b < 2 ^ (r + 1) := by
    have := Nat.mul_le_mul_right ℓ (Nat.le_succ k)
    simp only [Nat.succ_eq_add_one] at this
    omega
  have hw := near_mono (show b ≤ k by omega) (L.towerRecovery_sector hc (by omega) hR hU)
  refine ⟨outputBlock (R * U), ⟨_, hw, rfl⟩, fun y => ?_⟩
  let w : Wire start Q := fun i => Empty.elim i
  have h₅ := Entrance.mul_word (R * M) x y w
  rw [Matrix.mul_assoc, hu, ← Matrix.mul_assoc] at h₅
  exact h₅.symm.trans (Entrance.mul_word (R * U) (fun _ => o) y w)

namespace PolynomialBase

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame ReversibleArithmetic GateDensity

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

/-- Words of the polynomial code for different letters differ in at least two sites. -/
theorem polynomial_separates (f : PolynomialFrame I p) (hd : 0 < f.degree) :
    Separates (polynomialCode f hd).embed 2 := by
  classical
  intro x y a b hx hy
  rw [hamming_lone]
  split_ifs with h
  swap
  · exact Nat.zero_le _
  by_contra hlt
  obtain ⟨g, hg⟩ := f.fiber_of_nonzero (x := x) (a := FieldGate.letter (a ())) hx
  obtain ⟨u, hu⟩ := f.fiber_of_nonzero (x := y) (a := FieldGate.letter (b ())) hy
  let s : Finset I := univ.filter fun i => FieldGate.letter (x i) = FieldGate.letter (y i)
  have hs : f.degree < s.card := by
    have h₁ : s.card +
        (univ.filter fun i : I => ¬FieldGate.letter (x i) = FieldGate.letter (y i)).card =
        (univ : Finset I).card := card_filter_add_card_filter_not _
    have h₂ : (univ.filter fun i : I => ¬FieldGate.letter (x i) = FieldGate.letter (y i)).card =
      hammingDist x y := rfl
    have h₃ := f.length
    rw [card_univ] at h₁
    omega
  have h₀ : g.poly - u.poly = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (s.image f.points) ?_ ?_
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      rw [Polynomial.eval_sub, hg, hu]
      exact sub_eq_zero.mpr (mem_filter.mp hi).2
    rw [card_image_of_injective _ f.inj]
    exact ((Polynomial.natDegree_sub_le _ _).trans
      (max_le g.natDegree_le u.natDegree_le)).trans_lt hs
  apply h
  have h₁ := g.eval_zero
  rw [sub_eq_zero.mp h₀, u.eval_zero] at h₁
  exact h₁.symm

/-- A shift of every site is a shift of the encoded letter. -/
theorem polynomial_shift (f : PolynomialFrame I p) (hd : 0 < f.degree) (a : fieldPorts p) :
    bank (fun _ : positionsOf I => (PrimeInput.shift p a).val) * (polynomialCode f hd).embed =
      (polynomialCode f hd).embed * bank fun _ : one => (PrimeInput.shift p a).val := by
  ext x y
  let z : Wire one (fieldPorts p) :=
    fun _ => show ZMod p from FieldGate.letter (y ()) + FieldGate.letter a
  have e := PolynomialMachine.perm_pull (fun _ : I => Equiv.addRight (FieldGate.letter a))
    (show Matrix (I → ZMod p) (Wire one (fieldPorts p)) ℂ from (polynomialCode f hd).embed) x y
  have h := f.shift_fiber (FieldGate.letter (y ())) (FieldGate.letter a) x
  refine (e.trans h).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_eq_single z]
  · have h₁ : bank (fun _ : one => (PrimeInput.shift p a).val) z y = 1 := by
      rw [Network.bank, Matrix.piKronecker_apply]
      refine (Fintype.prod_unique (ι := Unit) _).trans ?_
      exact (PolynomialMachine.fwd _ _ _).trans (ite_eq_left rfl)
    rw [h₁, mul_one]
    rfl
  · intro w hw
    have h₁ : bank (fun _ : one => (PrimeInput.shift p a).val) w y = 0 := by
      rw [Network.bank, Matrix.piKronecker_apply]
      refine (Fintype.prod_unique (ι := Unit) _).trans ?_
      refine (PolynomialMachine.fwd _ _ _).trans (ite_eq_right fun hh => hw ?_)
      exact funext fun _ => hh
    rw [h₁, mul_zero]

theorem shift_blank (a : fieldPorts p) :
    bank (fun _ : one => (PrimeInput.shift p a).val) *
      loadWord (A := one) (fun _ => (primeSetUp p).blank) = loadWord (A := one) fun _ => a := by
  ext x i
  refine (Entrance.mul_word _ _ _ _).trans ?_
  rw [Network.bank, Matrix.piKronecker_apply]
  refine (Fintype.prod_unique (ι := Unit) _).trans ?_
  refine (PolynomialMachine.fwd (Equiv.addRight (FieldGate.letter a)) (FieldGate.letter (x ()))
    0).trans ?_
  have h : (0 : ZMod p) + FieldGate.letter a = FieldGate.letter a := zero_add _
  change _ = if x = fun _ => a then (1 : ℂ) else 0
  by_cases hx : x = fun _ => a
  · rw [ite_eq_left hx]
    exact ite_eq_left ((congrFun hx ()).trans h.symm)
  · rw [ite_eq_right hx]
    exact ite_eq_right fun hh => hx (funext fun _ => hh.trans h)

/-- The controlled shift over the target hardware. -/
def adding (p : ℕ) [Fact p.Prime] : Control (hardware p) where
  shift := PrimeInput.shift p
  circuit := (physical p).script (Net.gate (G := polynomialAlphabet p) () (.inl ⟨true, .plus⟩))
  timed := (physical_fits p).script_timed trivial
  channel M := by
    refine (LinearMap.congr_fun ((physical_exact p).script_ideal _) _).trans ?_
    change (KrausFamily.single (forwardMatrix (FieldGate.adder p))).map
      (1 * M * (1 : Act (fieldPorts p) two two)ᴴ) = _
    rw [KrausFamily.map_single, PrimeInput.sum_matrix, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]

namespace Thirteen

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local instance] prime

/-- For every `k` there is a library over a finite universal set of gates on letters of dimension
17 that tolerates `k` faults in each procedure. -/
theorem exists_library (k : ℕ) :
    ∃ (S : Ports) (c : Coding (fieldPorts 17) S), Tolerates (primeSetUp 17) k S c := by
  have hk : 0 < frame.budget := Thirteen.single ▸ Nat.one_pos
  let K := hardwareCircuits frame positive (q := 1) (by have := frame.room; omega)
  let L : Level (hardware 17) (polynomialCode frame positive) _ :=
    { book := hardwareBook frame positive hk Thirteen.single
      rule := hardwareBook_rule frame positive hk Thirteen.single
      time := _
      width := _
      schedule := hardwareBook_schedule frame positive hk Thirteen.single
      recovery := K.recovery
      timed := K.recovery_timed
      corrects := K.corrects
      range := K.range }
  let _ : Nonempty (positionsOf (Fin 13)) := ⟨(0 : Fin 13)⟩
  refine L.exists_library setUp_valid primeSetUp_letters (fresh_timed 17) (fun M => ?_)
    K.copy_timed K.copy_performs
    (play := play) (fun g => play_timed g) (fun g M => ?_) (polynomial_separates frame positive)
    (adding 17) (polynomial_shift frame positive)
    (fun a => ⟨1, (shift_blank a).trans (one_smul ℂ _).symm⟩) k
  · rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    exact fresh_ideal 17 M
  rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  exact play_ideal g M

end Thirteen

end PolynomialBase

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
