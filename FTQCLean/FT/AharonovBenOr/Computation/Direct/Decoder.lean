/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Direct.Programs

/-!
# A coherent decoder whose single faults damage a fixed site

The circuit sends the encoded letter `a` of a polynomial code to `|a, a, …, a⟩`, also on
superpositions of letters. Every site copies its letter to all lanes. Lane `i` then holds a blank,
the letter `x i` and a copy `c` of the whole word `x`. It adds the decoded label `d c` to the blank
and subtracts the result from the letter and from the copy, which leaves a register that does not
depend on the label and is discarded.

A fault in the program of a site changes one letter of the word received by every other lane, and
these lanes still decode the label. A fault in a lane changes its own output. So the damaged site is
a function of the faulty gate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type}

local notation "κ" => ZMod p
local notation "G₁" => polynomialAlphabet p
local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

/-- The state `|a, a, …, a⟩` for every letter `a`. -/
def repeatedLetter [Fintype I] : Matrix Wd κ ℂ :=
  Matrix.of fun x a => if x = fun _ => a then 1 else 0

/-- Add the label of the word `c` to the blank, and subtract the result from the letter `r` and from
every letter of `c`. -/
def splitLabel (d : Wd → κ) : Equiv.Perm (κ × Bundle I κ) where
  toFun u := (u.1 + d u.2.2, u.2.1 - (u.1 + d u.2.2), u.2.2 - fun _ => u.1 + d u.2.2)
  invFun u := (u.1 - d (u.2.2 + fun _ => u.1), u.2.1 + u.1, u.2.2 + fun _ => u.1)
  left_inv u := by simp
  right_inv u := by simp

variable [Fintype I] [DecidableEq I]

theorem repeated_sandwich (X : Matrix Wd Wd ℂ) (a b : κ) :
    (repeatedLetterᴴ * X * repeatedLetter : Matrix κ κ ℂ) a b = X (fun _ => a) fun _ => b := by
  simp [Matrix.mul_apply, repeatedLetter, apply_ite]

/-- Operators whose outputs show the letter away from `j`, and determine it from the output at `j`,
act on the observables with value one at `j` as the coherent copy of the letter does. -/
theorem sum_repeated {ι : Type} [Fintype ι] {O : ι → Matrix Wd κ ℂ} {j : I}
    (h₁ : ∀ i o a, O i o a ≠ 0 → ∀ k ≠ j, o k = a)
    (h₂ : ∀ i o o' a b, O i o a ≠ 0 → O i o' b ≠ 0 → o j = o' j → a = b)
    (h : ∑ i, (O i)ᴴ * O i = 1) {x : I → Matrix κ κ ℂ} (hx : x j = 1) :
    ∑ i, (O i)ᴴ * Matrix.piKron x * O i = repeatedLetterᴴ * Matrix.piKron x * repeatedLetter := by
  ext a b
  have ht (i : ι) : ((O i)ᴴ * Matrix.piKron x * O i) a b = (∏ k, x k a b) * ((O i)ᴴ * O i) a b := by
    rw [← Matrix.mul_one (O i)ᴴ, Matrix.mul_apply, Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun o' _ => ?_
    rw [Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply, sum_mul]
    rw [sum_eq_single o']
    · by_cases ha : O i o' a = 0
      · simp [ha]
      by_cases hb : O i o' b = 0
      · simp [hb]
      obtain rfl := h₂ i _ _ _ _ ha hb rfl
      have : ∏ k, x k (o' k) (o' k) = ∏ k, x k a a := prod_congr rfl fun k _ => by
        by_cases hk : k = j
        · rw [hk, hx, Matrix.one_apply_eq, Matrix.one_apply_eq]
        rw [h₁ i _ _ ha k hk]
      rw [Matrix.conjTranspose_apply, Matrix.piKron_apply, this]
      ring
    · intro o _ ho
      by_contra hn
      have hb := right_ne_zero_of_mul hn
      have ha : O i o a ≠ 0 := by simpa using left_ne_zero_of_mul (left_ne_zero_of_mul hn)
      have hj := prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hn)) j (mem_univ _)
      replace hj : o j = o' j := by
        by_contra he
        exact hj (by rw [hx, Matrix.one_apply_ne he])
      obtain rfl := h₂ i _ _ _ _ ha hb hj
      refine ho (funext fun k => ?_)
      by_cases hk : k = j
      · rw [hk, hj]
      rw [h₁ i _ _ ha k hk, h₁ i _ _ hb k hk]
    simp
  rw [Matrix.sum_apply, repeated_sandwich, Matrix.piKron_apply, sum_congr rfl fun i _ => ht i,
    ← mul_sum, ← Matrix.sum_apply, h]
  by_cases hab : a = b
  · rw [hab, Matrix.one_apply_eq, mul_one]
  rw [Matrix.one_apply_ne hab, mul_zero, eq_comm]
  exact prod_eq_zero (mem_univ j) (by rw [hx, Matrix.one_apply_ne hab])

/-- A lane splits off the label of its word, and discards the rest. -/
def decodeLane (d : Wd → κ) : Program G₁ (privateLayout (cell p) (cell p) I) (cell p) :=
  (reversible (privateLayout (cell p) (cell p) I) (splitLabel d)).seq
    (release (cell p) (copies (cell p) I))

theorem decodeLane_clean {d : Wd → κ} {B : Matrix κ (κ × Bundle I κ) ℂ}
    (h : (decodeLane d).act 0 B) :
    ∃ (y : Bundle I κ) (c : ℂ), ∀ a u, B a u = if splitLabel d u = (a, y) then c else 0 := by
  obtain ⟨A, D, ha, hd, rfl⟩ := Program.seq_clean h
  obtain ⟨c, rfl⟩ := reversible_line _ (splitLabel d) A ha
  obtain ⟨y, rfl⟩ := release_matrix _ _ hd
  refine ⟨y, c, fun a u => ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_apply, post_perm]
  simp [selectRow, Prod.ext_iff, eq_comm]

variable [Nonempty I]

/-- A site prepares a blank and copies its letter for every lane. -/
def letterColumn (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p : ℕ) [Fact p.Prime] :
    Program (polynomialAlphabet p) (cell p) (privateLayout (cell p) (cell p) I) :=
  (readPair p).seq (forkColumn (cell p) (cell p) I)

theorem letterColumn_line :
    (letterColumn I p).Line (columnsOf fun x => ((0 : κ), identical I x)) := by
  have he : ((Matrix.of fun (i : κ) (_ : Unit) => if i = 0 then (1 : ℂ) else 0) ⊗ₖ
      (1 : Matrix κ κ ℂ)).submatrix (Wiring.refl ((cell p).pair (cell p))).basis
        (Wiring.addLeft (cell p)).basis = columnsOf fun x => ((0 : κ), x) := by
    ext t x
    change (if t.1 = 0 then (1 : ℂ) else 0) * (1 : Matrix κ κ ℂ) t.2 x = _
    by_cases h : t.1 = 0 <;> simp [columnsOf, Matrix.one_apply, Prod.ext_iff, h]
  have h := ((blank_matrix.par idle_matrix rfl).route (Wiring.addLeft (cell p))
    (Wiring.refl _)).line.seq (fork_line (cell p) (cell p) I)
  rw [he, show columnsOf (fun z : κ × κ => (z.1, identical I z.2)) *
    columnsOf (fun x : κ => ((0 : κ), x)) = columnsOf fun x => ((0 : κ), identical I x) from
      Matrix.ext fun t x => post_map _ _ _ _] at h
  exact h


/-- Decode a block coherently into every site: the sites copy their letters to all lanes, and every
lane decodes the word it receives. -/
def coherentDecoder (d : Wd → κ) : Program G₁ Letters Letters :=
  (Program.Batch.assemble (fun _ : I => letterColumn I p) fun _ => rfl).program.seq
    ((Program.Batch.assemble (fun _ : I => decodeLane d) fun _ => rfl).program.route
      (crossWires (cell p) (cell p) I) (Wiring.refl _))

section

variable {d : (I → ZMod p) → ZMod p} {E : Matrix (I → ZMod p) (ZMod p) ℂ}

omit [Nonempty I] in
/-- A nonzero entry of an operator of the decoder comes from a word `x` of the code and registers
`u` such that all lanes split off their outputs. -/
theorem decoder_support {A : I → Matrix (κ × Bundle I κ) κ ℂ}
    {B : I → Matrix κ (κ × Bundle I κ) ℂ} {y : I → Bundle I κ} {c : I → ℂ}
    (hb : ∀ k a u, B k a u = if splitLabel d u = (a, y k) then c k else 0) {o : Wd} {a : κ}
    (h : ((Matrix.piKron B).submatrix id handed * Matrix.piKron A * E) o a ≠ 0) :
    ∃ x u, E x a ≠ 0 ∧ (∀ k, A k (u k) (x k) ≠ 0) ∧
      ∀ k, splitLabel d (handed u k) = (o k, y k) := by
  rw [Matrix.mul_apply] at h
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  have hm := left_ne_zero_of_mul hx
  rw [Matrix.mul_apply] at hm
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero hm
  refine ⟨x, u, right_ne_zero_of_mul hx, fun k =>
    prod_ne_zero_iff.mp (right_ne_zero_of_mul hu) k (mem_univ _), fun k => ?_⟩
  have hk : B k (o k) (handed u k) ≠ 0 :=
    prod_ne_zero_iff.mp (left_ne_zero_of_mul hu) k (mem_univ _)
  rw [hb] at hk
  by_contra hn
  exact hk (ite_eq_right hn)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem splitLabel_translate {x : Wd} {a : κ} (h₀ : d x = 0) (ha : d (x + fun _ => a) = a)
    (r : κ) (y : Bundle I κ) :
    splitLabel d (0, r + a, x + fun _ => a) = (a, y) ↔ splitLabel d (0, r, x) = (0, y) := by
  simp [splitLabel, h₀, ha, ← Pi.zero_def]

/-- Without faults the decoder writes the letter into every site, with an amplitude which does not
depend on the letter. -/
theorem decoder_clean (hd : ∀ x a, E x a ≠ 0 → d x = a)
    (he : ∀ x a, E (x + fun _ => a) a = E x 0) {A : Matrix Wd Wd ℂ}
    (ha : (coherentDecoder d).act 0 A) : ∃ z : ℂ, A * E = z • repeatedLetter := by
  obtain ⟨A, B, hA, hB, rfl⟩ := Program.seq_clean ha
  obtain ⟨_, hD, rfl⟩ := Program.route_act hB
  obtain ⟨w, rfl⟩ := Program.Batch.line_all _ (fun _ => letterColumn_line) A hA
  obtain ⟨B, hB', rfl⟩ := Program.Batch.quiet _ hD
  choose y c hb using fun i => decodeLane_clean (hB' i)
  let C : Matrix Wd Wd ℂ :=
    (Matrix.piKron B).submatrix id handed *
      Matrix.piKron fun _ : I => columnsOf fun x => ((0 : κ), identical I x)
  have hC (o x : Wd) : C o x = ∏ k, B k (o k) (0, x k, x) := by
    have : (Matrix.piKron fun _ : I => columnsOf fun x => ((0 : κ), identical I x)) =
        columnsOf fun (x : Wd) k => ((0 : κ), identical I (x k)) := by
      ext u x
      exact delta_product u fun k => ((0 : κ), identical I (x k))
    rw [show C = (Matrix.piKron B).submatrix id handed * _ from
      congrArg ((Matrix.piKron B).submatrix id handed * ·) this, post_map]
    rfl
  refine ⟨w * (C * E) (fun _ => 0) 0, ?_⟩
  change (Matrix.piKron B).submatrix id handed * (w • _) * E = _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_smul]
  refine congrArg (w • ·) (Matrix.ext fun o a => ?_)
  change (C * E) o a = _
  by_cases ho : o = fun _ => a
  · rw [Matrix.smul_apply, repeatedLetter, Matrix.of_apply, ite_eq_left ho, smul_eq_mul, mul_one,
      ho, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addRight fun _ : I => a)]
    refine sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight, he]
    by_cases hx : E x 0 = 0
    · rw [hx, mul_zero, mul_zero]
    rw [hC, hC]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    rw [hb, hb]
    exact ite_congr (propext (splitLabel_translate (hd _ _ hx)
      (hd _ _ (by rwa [he])) _ _)) (fun _ => rfl) fun _ => rfl
  rw [Matrix.smul_apply, repeatedLetter, Matrix.of_apply, ite_eq_right ho, smul_zero]
  by_contra hn
  obtain ⟨x, u, hx, hu, hs⟩ := decoder_support hb hn
  have hu' (k : I) : u k = (0, identical I (x k)) := by
    by_contra h
    exact hu k (ite_eq_right h)
  refine ho (funext fun k => ?_)
  rw [← hd _ _ hx]
  refine (congrArg Prod.fst (hs k)).symm.trans ?_
  simp [splitLabel, handed, hu', identical]

/-- Suppose that the label is decoded correctly from words with one wrong letter. Then a run of the
decoder with one faulty gate agrees with the coherent copy of the letter on all observables away
from one site. -/
theorem decoder_hit (hd : ∀ x a, E x a ≠ 0 → ∀ j c, (∀ k ≠ j, c k = x k) → d c = a)
    (he : ∀ x a, E (x + fun _ => a) a = E x 0) (hi : Eᴴ * E = 1)
    {K : Matrix Wd Wd ℂ →ₗ[ℂ] Matrix Wd Wd ℂ} (hk : (coherentDecoder d).Hit K) :
    ∃ j : I, ∀ x : I → Matrix κ κ ℂ, x j = 1 →
      Eᴴ * K (Matrix.piKron x) * E = repeatedLetterᴴ * Matrix.piKron x * repeatedLetter := by
  have hc (x a) (h : E x a ≠ 0) : d x = a := hd x a h (Classical.arbitrary I) x fun _ _ => rfl
  have h₁ := hk.one
  rcases hk.seq with ⟨F, hf, hF⟩ | ⟨F, hf, hF⟩
  · obtain ⟨S, hS, ι, _, A, hA, hr, -⟩ := hf.ops
    obtain ⟨j, S', -, hj⟩ := (Program.Batch.assemble_local _ _).spot _ hS
    obtain ⟨μ, _, B, hB, hq, -⟩ := Program.pull_ops
      ((Program.Batch.assemble (fun _ : I => decodeLane d) fun _ => rfl).program.route
        (crossWires (cell p) (cell p) I) (Wiring.refl _))
    let O (i : ι × μ) : Matrix Wd κ ℂ := B i.2 * A i.1 * E
    have hO (R : Matrix Wd Wd ℂ) : Eᴴ * K R * E = ∑ i, (O i)ᴴ * R * O i := by
      rw [hF, hr, hq, Fintype.sum_prod_type]
      simp only [O, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    refine ⟨j, fun x hx => ?_⟩
    have hs (i : ι × μ) : ∃ y : I → Bundle I κ, ∀ o a, O i o a ≠ 0 → ∃ x u, E x a ≠ 0 ∧
        (∀ k ≠ j, u k = (0, identical I (x k))) ∧
          ∀ k, splitLabel d (handed u k) = (o k, y k) := by
      obtain ⟨a, ha, -, hA'⟩ := hj _ (hA i.1)
      obtain ⟨_, hB', hb⟩ := Program.route_act (hB i.2)
      obtain ⟨b, hb', rfl⟩ := Program.Batch.quiet _ hB'
      choose y c hy using fun i => decodeLane_clean (hb' i)
      refine ⟨y, fun o e h => ?_⟩
      change (B i.2 * A i.1 * E) o e ≠ 0 at h
      rw [hb, hA'] at h
      obtain ⟨x, u, hx, hu, hs⟩ := decoder_support hy h
      refine ⟨x, u, hx, fun k hk => ?_, hs⟩
      obtain ⟨z, hz⟩ := letterColumn_line _ (ha k hk)
      by_contra hn
      refine hu k ?_
      rw [hz, Matrix.smul_apply]
      exact (congrArg (z • ·) (ite_eq_right hn)).trans (smul_zero _)
    rw [hO]
    refine sum_repeated (j := j) (fun i o a h k hk => ?_) (fun i o o' a b h h' hj => ?_) ?_ hx
    · obtain ⟨y, hy⟩ := hs i
      obtain ⟨x, u, hx, hu, hs⟩ := hy o a h
      rw [← hd _ _ hx j (fun l => (u l).2.2 k) fun l hl => by rw [hu l hl]; rfl]
      refine (congrArg Prod.fst (hs k)).symm.trans ?_
      simp [splitLabel, handed, hu k hk]
    · obtain ⟨y, hy⟩ := hs i
      obtain ⟨x, u, hx, hu, hs⟩ := hy o a h
      obtain ⟨x', u', hx', hu', hs'⟩ := hy o' b h'
      have hh := (splitLabel d).injective ((hs j).trans ((congrArg (·, y j) hj).trans (hs' j).symm))
      rw [← hc _ _ hx']
      refine (hd _ _ hx j x' fun l hl => ?_).symm
      have := congrFun (congrArg (fun v : κ × Bundle I κ => v.2.2) hh) l
      change (u l).2.2 j = (u' l).2.2 j at this
      rw [hu l hl, hu' l hl] at this
      exact this.symm
    have := hO 1
    simp only [Matrix.mul_one] at this
    rw [← this, h₁, Matrix.mul_one, hi]
  obtain ⟨F', hf', hF'⟩ := hf.route
  obtain ⟨j, D, hD, hj⟩ := (Program.Batch.assemble_local _ _).hit _ hf'
  refine ⟨j, fun x hx => ?_⟩
  have hp : K (Matrix.piKron x) = (coherentDecoder d).pull (Matrix.piKron x) := by
    rw [hF, coherentDecoder, Program.pull_seq, hF', Program.pull_route]
    refine congrArg (fun R => Program.pull _ (Matrix.submatrix R _ _)) ?_
    refine (hj x).trans (Eq.trans ?_ ((Program.Batch.assemble_local _ _).pull x).symm)
    refine congrArg _ (funext fun i => ?_)
    by_cases h : i = j
    · rw [ite_eq_left h, h, hx, hD.one, Program.pull_one]
    exact ite_eq_right h
  obtain ⟨ι, _, A, hA, hr, -⟩ := (coherentDecoder d).pull_ops
  choose z hz using fun i => decoder_clean hc he (hA i)
  have hO (R : Matrix Wd Wd ℂ) : Eᴴ * (coherentDecoder d).pull R * E =
      ∑ i, (z i • repeatedLetter)ᴴ * R * z i • repeatedLetter := by
    rw [hr]
    simp only [← hz, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have ho {i} {o : Wd} {a} (h : (z i • repeatedLetter) o a ≠ 0) : o = fun _ => a := by
    by_contra hn
    refine h ?_
    rw [Matrix.smul_apply, repeatedLetter, Matrix.of_apply, ite_eq_right hn, smul_zero]
  rw [hp, hO]
  refine sum_repeated (j := j) (fun i o a h k _ => ?_) (fun i o o' a b h h' hj => ?_) ?_ hx
  · rw [ho h]
  · rwa [ho h, ho h'] at hj
  have := hO 1
  simp only [Matrix.mul_one] at this
  rw [← this, Program.pull_one, Matrix.mul_one, hi]

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "κ" => ZMod p
local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

omit [DecidableEq I] in
theorem encodeWord_translate (x : Wd) (a : κ) :
    f.encodeWord (x + fun _ => a) a = f.encodeWord x 0 := by
  classical
  have hd : f.degree < Fintype.card I := by rw [f.length]; omega
  change polynomialLabelKet f.points f.nz f.degree a _ =
    polynomialLabelKet f.points f.nz f.degree 0 x
  rw [f.label_entry hd, f.label_entry hd]
  refine ite_congr (propext (and_congr (Submodule.add_mem_iff_left _ (f.const_rs _ _)) ?_))
    (fun _ => rfl) fun _ => rfl
  rw [f.eval_add, f.eval_const, add_eq_right]

/-- The decoder reads the letter `a` from every word close to the support of the encoded `a`. -/
theorem reportWord_near {x c : Wd} {a : κ} (hx : f.encodeWord x a ≠ 0) {s : Finset I}
    (hs : 2 * s.card ≤ 2 * f.degree) (h : ∀ k ∉ s, c k = x k) : f.reportWord c = a := by
  have hd : f.degree < Fintype.card I := by rw [f.length]; omega
  have hr := readoutDistance_of_support f.points f.inj hd (D := s) (e := c - x) (fun k hk => by
    by_contra hn
    exact (mem_wordSupport _ _).mp hk (sub_eq_zero.mpr (h k hn))) (by rw [f.length]; omega)
  have := polynomialReadLabel_of_error f.points f.inj f.nz hd hx hr
  rwa [add_sub_cancel] at this

variable [Nonempty I]

/-- The coherent decoder of the polynomial code, with a Reed–Solomon decoder in every lane. -/
def coherentRead : LevelReduction.Program (polynomialAlphabet p) Letters Letters :=
  coherentDecoder f.reportWord

/-- Without faults the encoded letter `a` becomes `|a, a, …, a⟩`, with an amplitude which does not
depend on `a`. -/
theorem coherentRead_clean {A : Matrix Wd Wd ℂ} (ha : f.coherentRead.act 0 A) :
    ∃ z : ℂ, A * f.encodeWord = z • repeatedLetter :=
  decoder_clean (fun _ _ hx => f.reportWord_near hx (s := ∅) (by simp) fun _ _ => rfl)
    f.encodeWord_translate ha

/-- With one faulty gate the decoder still sends the encoded letter `a` to `|a, a, …, a⟩`
coherently, as seen by all observables away from one site which depends only on the fault. -/
theorem coherentRead_hit (hd : 0 < f.degree) {K : Matrix Wd Wd ℂ →ₗ[ℂ] Matrix Wd Wd ℂ}
    (hk : f.coherentRead.Hit K) :
    ∃ s : Finset I, s.card ≤ 1 ∧ ∀ x : I → Matrix κ κ ℂ, (∀ i ∈ s, x i = 1) →
      f.encodeWordᴴ * K (Matrix.piKron x) * f.encodeWord =
        repeatedLetterᴴ * Matrix.piKron x * repeatedLetter := by
  obtain ⟨j, hj⟩ := decoder_hit (fun x a hx j c h => f.reportWord_near hx (s := {j})
    (by rw [card_singleton]; omega) fun k hk => h k (by simpa using hk))
      f.encodeWord_translate f.encodeWord_gram hk
  exact ⟨{j}, by simp, fun x hx => hj x (hx j (mem_singleton_self j))⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
