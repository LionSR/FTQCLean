/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.BitPrimitives
import FTQCLean.Stabilizer.CheckBudget

/-!
# Certificates for distance-three check matrices

The input has two packed binary columns per site. A single pass marks
the three nonzero syndromes of each site in a bit set. A separate XOR
accumulator checks a whole Gram row at once. These routines produce
short kernel proofs even when the list has thousands of syndromes.
-/

open Finset Function Symp.Checks

namespace FTQCLean.Cert.SyndromeColumns

/-- A pair of binary columns, least significant bit first. -/
abbrev Pair := ℕ × ℕ

/-- The three syndrome masks on a site. -/
def value (p : Pair) : Fin 3 → ℕ := ![p.1, p.2, p.1 ^^^ p.2]

def unused (r used a : ℕ) : Bool :=
  decide (a < 2 ^ r) && (a != 0) && !(used.testBit a)

def fresh (r used : ℕ) (p : Pair) : Bool :=
  let c := p.1 ^^^ p.2
  unused r used p.1 && unused r used p.2 && unused r used c &&
    p.1 != p.2 && p.1 != c && p.2 != c

def mark (used : ℕ) (p : Pair) : ℕ :=
  used ||| (1 <<< p.1) ||| (1 <<< p.2) ||| (1 <<< (p.1 ^^^ p.2))

/-- Check the range, nonvanishing and uniqueness of every syndrome. -/
def scan (r : ℕ) : ℕ → List Pair → Bool
  | _, [] => true
  | used, p :: L => fresh r used p && scan r (mark used p) L

/-- Row `i` of the commutation matrix, packed into one natural number. -/
def gram (i : ℕ) : List Pair → ℕ
  | [] => 0
  | p :: L => (if p.1.testBit i then p.2 else 0) ^^^
      (if p.2.testBit i then p.1 else 0) ^^^ gram i L

/-- Number of sites touched by row `i`. -/
def touches (i : ℕ) : List Pair → ℕ
  | [] => 0
  | p :: L => (if (p.1 ||| p.2).testBit i then 1 else 0) + touches i L

/-- An executable check for a pure distance-three presentation on
`L.length` qubits using at most `r` independent checks. -/
def check (r : ℕ) (L : List Pair) : Bool :=
  scan r 0 L && (List.range r).all (fun j => gram j L == 0)

/-- The symplectic rows which the certificate describes. -/
def matrix (r : ℕ) (L : List Pair) : Fin r → Symp (Fin L.length) F2 :=
  rows (fun i => vecOfMask r (L.get i).1) (fun i => vecOfMask r (L.get i).2)

/-- The single-error syndromes, before decoding to vectors. -/
def entry (L : List Pair) (p : Fin L.length × Fin 3) : ℕ :=
  value (L.get p.1) p.2

variable {r used : ℕ} {p : Pair} {L : List Pair}

theorem fresh_spec (h : fresh r used p = true) :
    (∀ a, unused r used (value p a) = true) ∧ Injective (value p) := by
  simp only [fresh, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h1⟩, h2⟩, h3⟩ := h
  constructor
  · intro a
    fin_cases a
    · exact ha
    · exact hb
    · exact hc
  intro a b he
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact (h1 he).elim
    | exact (h1 he.symm).elim
    | exact (h2 he).elim
    | exact (h2 he.symm).elim
    | exact (h3 he).elim
    | exact (h3 he.symm).elim

theorem unused_mark {x : ℕ} (h : unused r (mark used p) x = true) :
    unused r used x = true ∧ ∀ a, value p a ≠ x := by
  simp only [unused, Bool.and_eq_true, Bool.not_eq_true', mark, Nat.testBit_or,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_false_iff,
    decide_eq_false_iff_not] at h
  obtain ⟨h1, ⟨⟨⟨h2, ha⟩, hb⟩, hc⟩⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [unused, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨h1, h2⟩
  intro a
  fin_cases a
  · exact ha
  · exact hb
  · exact hc

theorem scan_spec (h : scan r used L = true) :
    (∀ q, unused r used (entry L q) = true) ∧ Injective (entry L) := by
  induction L generalizing used with
  | nil =>
    exact ⟨fun q => Fin.elim0 q.1, fun q => Fin.elim0 q.1⟩
  | cons p L ih =>
    obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hp1, hp2⟩ := fresh_spec hp
    obtain ⟨ht1, ht2⟩ := ih ht
    have h' := fun i a => unused_mark (p := p) (ht1 (i, a))
    constructor
    · rintro ⟨i, a⟩
      cases i using Fin.cases with
      | zero => exact hp1 a
      | succ i => exact (h' i a).1
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact Prod.ext rfl (hp2 he)
    · exact ((h' _ b).2 a he).elim
    · exact ((h' _ a).2 b he.symm).elim
    · exact congrArg (fun q : Fin L.length × Fin 3 => (q.1.succ, q.2))
        (ht2 (a₁ := (_, a)) (a₂ := (_, b)) he)

theorem columns_matrix (r : ℕ) (L : List Pair) (p : Fin L.length × Fin 3) :
    columns (matrix r L) p = vecOfMask r (entry L p) := by
  rcases p with ⟨i, a⟩
  fin_cases a
  · rfl
  · rfl
  · exact (vecOfMask_xor r _ _).symm

theorem separate_of_scan (h : scan r 0 L = true) : Separate (matrix r L) := by
  obtain ⟨h1, h2⟩ := scan_spec h
  simp only [unused, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
  constructor
  · intro p
    rw [columns_matrix]
    exact mt (vecOfMask_eq_zero_iff (h1 p).1.1).mp (h1 p).1.2
  intro p q he
  rw [columns_matrix, columns_matrix] at he
  exact h2 (vecOfMask_inj (h1 p).1.1 (h1 q).1.1 he)

private theorem gate (a b i j : ℕ) :
    bitAt (if a.testBit i then b else 0) j = bitAt a i * bitAt b j := by
  by_cases h : a.testBit i = true <;> simp [bitAt, h]

/-- A bit of the packed Gram row is precisely the commutator of
two check rows. -/
theorem gram_bit (L : List Pair) (i j : Fin r) :
    bitAt (gram i.val L) j.val = Symp.form (matrix r L i) (matrix r L j) := by
  rw [Symp.form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
  simp only [matrix, rows, Symp.x_mk, Symp.z_mk, vecOfMask]
  induction L with
  | nil => simp [gram]
  | cons p L ih =>
    rw [gram, bitAt_xor, bitAt_xor, gate, gate, ih]
    erw [Fin.sum_univ_succ]
    simp [mul_comm]

/-- The cost computed by the checker equals the actual Pauli weight. -/
theorem touches_eq (L : List Pair) (i : Fin r) :
    touches i L = Symp.weight (matrix r L i) := by
  rw [Symp.weight_eq_sum]
  simp only [matrix, rows, Symp.mk_inl, Symp.mk_inr, vecOfMask, bitAt_ne_zero_iff]
  induction L with
  | nil => simp [touches]
  | cons p L ih =>
    rw [touches, ih]
    erw [Fin.sum_univ_succ]
    simp
    split <;> simp_all

/-- A successful check establishes the two algebraic conditions
directly on the presented rows. -/
theorem check_sound (h : check r L = true) :
    Separate (matrix r L) ∧ ∀ i j, Symp.form (matrix r L i) (matrix r L j) = 0 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨separate_of_scan h1, ?_⟩
  intro i j
  have he := beq_iff_eq.mp (List.all_eq_true.mp h2 i.val (List.mem_range.mpr i.isLt))
  rw [← gram_bit, he, bitAt_zero]

/-- The check rows realize the presented binary matrix. -/
theorem exists_matrix_code (h : check r L = true) :
    ∃ (S : StabCode (Fin L.length)) (M : Fin r → Pauli (Fin L.length)),
      S.IsGeneratedBy M ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 ∧
      ∀ j, (M j).toSymp = matrix r L j := by
  obtain ⟨hsep, horth⟩ := check_sound h
  obtain ⟨S, M, hM, hm⟩ := exists_generated horth
  have hS : S.hat = Submodule.span F2 (Set.range (matrix r L)) := by
    rw [hM.hat_eq, funext hm]
  have hp := separate_iff.mp hsep
  rw [← hS] at hp
  refine ⟨S, M, hM, StabCode.distGE_iff_symp.mpr ?_, ?_, hm⟩
  · intro v hv hw
    rw [hp v hv hw]
    exact S.hat.zero_mem
  · intro hd
    obtain ⟨i, hi, hit, hcount⟩ := StabCode.isDegenerateFor_iff_exists_weightCount_pos.mp hd
    obtain ⟨v, hv, rfl⟩ := StabCode.weightCount_pos_iff.mp hcount
    rw [hp v (S.hat_le_dual hv) (by omega), Symp.weight_zero] at hi
    omega

/-- **Soundness, including measurement cost.** The table produces a
genuine stabilizer on the given sites, with pure distance at least
three and a generating family realizing the advertised weights. -/
theorem exists_code (h : check r L = true) :
    ∃ (S : StabCode (Fin L.length)) (M : Fin r → Pauli (Fin L.length)),
      S.IsGeneratedBy M ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 ∧
      ∀ j, (M j).weight = touches j L := by
  obtain ⟨S, M, hM, hd, hp, hm⟩ := exists_matrix_code h
  exact ⟨S, M, hM, hd, hp, fun j => by rw [GenPauli.weight_def, hm, touches_eq]⟩

/-- The site degree is a population count on two packed masks. -/
theorem site_degree {M : Fin r → Pauli (Fin L.length)}
    (hm : ∀ j, (M j).toSymp = matrix r L j) (i : Fin L.length) :
    #(univ.filter fun j => i ∈ (M j).support) =
      popcountNat r ((L.get i).1 ||| (L.get i).2) := by
  rw [popcountNat_eq_hammingNorm]
  simp only [GenPauli.support_def, hm, Symp.mem_support, matrix, rows, Symp.mk_inl, Symp.mk_inr,
    vecOfMask, hammingNorm, bitAt_ne_zero_iff, Nat.testBit_or, Bool.or_eq_true]

end FTQCLean.Cert.SyndromeColumns
