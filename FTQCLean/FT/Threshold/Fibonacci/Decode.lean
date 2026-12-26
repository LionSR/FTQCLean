/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.NoiseTree

/-!
# Decoding concatenated blocks of the `[[4, 1, 2]]` code with flags

The Fibonacci scheme uses the `[[4, 2, 2]]` code with one of its two logical qubits as a gauge
qubit: the checks are `Z ⊗ Z ⊗ Z ⊗ Z` and `X ⊗ X ⊗ X ⊗ X`, the logical operators `Z₁ Z₃` and
`X₁ X₂`. In one picture a word of four bits has a parity (the check) and a logical value
(`FibonacciScheme.lg`: the bits `1, 3` in the X picture, `1, 2` in the Z picture).

The decoder reads the bits and *flags* of the four subblocks, level by level. The rule
(`FibonacciScheme.ruleF`, `FibonacciScheme.ruleV`) is the one of the source: without flags, the
block is flagged when the parity is odd; when the flagged subblocks all have the same effect on the
logical value (in particular with one flag), the error is assumed there and the block is not
flagged; when two flagged subblocks have different effects, the block is flagged.

## Main definitions

* `FibonacciScheme.lvec`, `FibonacciScheme.vec`: the bits flipped by a logical error of a block and
  by a tree of errors.
* `FibonacciScheme.IsCw m c u`: the word `c` is a codeword of value `u`, of every level.
* `FibonacciScheme.dec`: the decoder, with the flag and the value of a block.
* `FibonacciScheme.decN`: the decoder on a tree of errors.
* `FibonacciScheme.decW`: the recursion of the strengths of flags and errors.

## Main statements

* `FibonacciScheme.dec_vec_add`: on a codeword of value `u` with errors `n`, the decoder gives the
  flag of `n` and the value of `n` plus `u`.
* `FibonacciScheme.decN_test`: for quasi-independent errors, the flag, the flagged errors and the
  errors without flag have the weights of `FibonacciScheme.decW`. The coefficient of the flagged
  errors is smaller than in the source, because a block with two flagged subblocks of different
  effects keeps its bits.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section II (the code and the rules for flags) and Section IV.
-/

open Finset WeightedCover
open scoped ENNReal

namespace FibonacciScheme

/-! ### The code of four bits -/

/-- **The logical value** of four bits: `Z₁ Z₃` in the X picture (`m = false`), `X₁ X₂` in the Z
picture. -/
def lg (m : Bool) (y : Fin 4 → Bool) : Bool := y 0 + y (if m then 1 else 2)

/-- The parity of four bits: the check of the picture. -/
def par (y : Fin 4 → Bool) : Bool := y 0 + y 1 + y 2 + y 3

/-- The subblocks flipped by a logical error: `X₁ X₂` in the X picture, `Z₁ Z₃` in the Z
picture. -/
def lv (m : Bool) (k : Fin 4) : Bool := k == 0 || k == if m then 2 else 1

/-- Some subblock whose error changes the logical value is flagged. -/
def flagIn (m : Bool) (f : Fin 4 → Bool) : Bool := f 0 || f (if m then 1 else 2)

/-- Some subblock whose error does not change the logical value is flagged. -/
def flagOut (m : Bool) (f : Fin 4 → Bool) : Bool := f 3 || f (if m then 2 else 1)

/-- **The rule for the flag** of a block, from the flags `f` and values `v` of its subblocks. -/
def ruleF (m : Bool) (f v : Fin 4 → Bool) : Bool :=
  (flagIn m f && flagOut m f) || (!flagIn m f && !flagOut m f && par v)

/-- **The rule for the value** of a block, from the flags and values of its subblocks. -/
def ruleV (m : Bool) (f v : Fin 4 → Bool) : Bool :=
  lg m v + (par v && flagIn m f && !flagOut m f)

theorem lg_add (m : Bool) (y y' : Fin 4 → Bool) : lg m (y + y') = lg m y + lg m y' := by
  simp only [lg, Pi.add_apply]
  ring

theorem par_add (y y' : Fin 4 → Bool) : par (y + y') = par y + par y' := by
  simp only [par, Pi.add_apply]
  ring

theorem lg_lv (m : Bool) : lg m (lv m) = 1 := by cases m <;> decide

theorem par_lv (m : Bool) : par (lv m) = 0 := by cases m <;> decide

theorem ruleF_add (m : Bool) (f v y : Fin 4 → Bool) (hy : par y = 0) :
    ruleF m f (v + y) = ruleF m f v := by
  simp only [ruleF, par_add, hy, add_zero]

theorem ruleV_add (m : Bool) (f v y : Fin 4 → Bool) (hy : par y = 0) :
    ruleV m f (v + y) = ruleV m f v + lg m y := by
  simp only [ruleV, par_add, hy, add_zero, lg_add]
  ring

/-! ### Words of a block -/

/-- The qubits flipped by a logical error of a block of level `j`. -/
def lvec (m : Bool) : ∀ {j : ℕ}, Addr j → Bool
  | 0, _ => 1
  | _ + 1, a => lv m a.fst * lvec m a.snd

/-- **The qubits flipped by a tree of errors.** -/
def vec (m : Bool) : ∀ {j : ℕ}, Noise j → Addr j → Bool
  | 0, n, _ => n.top
  | _ + 1, n, a => vec m (n.sub a.fst) a.snd + n.top * lvec m a

theorem vec_add (m : Bool) : ∀ {j : ℕ} (n n' : Noise j) (a : Addr j),
    vec m (n + n') a = vec m n a + vec m n' a
  | 0, n, n', _ => Noise.top_add n n'
  | _ + 1, n, n', a => by
    simp only [vec, Noise.sub_add, Noise.top_add, vec_add m (n.sub a.fst)]
    ring

theorem vec_node_true (m : Bool) {j : ℕ} (c : Fin 4 → Noise j) (t : Bool) (a : Addr (j + 1)) :
    vec m (Noise.node t c) a = vec m (c a.fst) a.snd + t * lvec m a := rfl

theorem vec_leafN (m : Bool) : ∀ {j : ℕ} (v : Addr j → Bool), vec m (leafN v) = v
  | 0, _ => rfl
  | j + 1, v => by
    funext a
    change vec m (leafN fun b => v (Addr.cons a.fst b)) a.snd + 0 * _ = _
    rw [vec_leafN m, zero_mul, add_zero, Addr.cons_eta]

theorem vec_zero (m : Bool) {j : ℕ} (a : Addr j) : vec m (0 : Noise j) a = 0 := by
  have h := vec_add m (0 : Noise j) 0 a
  rw [add_zero] at h
  grind

theorem vec_sum (m : Bool) {j : ℕ} {σ : Type*} (s : Finset σ) (N : σ → Noise j) (a : Addr j) :
    vec m (∑ i ∈ s, N i) a = ∑ i ∈ s, vec m (N i) a :=
  map_sum (⟨⟨fun n => vec m n a, vec_zero m a⟩, fun n n' => vec_add m n n' a⟩ : Noise j →+ Bool) N s

/-- **Codewords**: `c` is a word of value `u` when the words of its subblocks are codewords whose
values have even parity and logical value `u`. -/
def IsCw (m : Bool) : ∀ {j : ℕ}, (Addr j → Bool) → Bool → Prop
  | 0, c, u => c () = u
  | _ + 1, c, u => ∃ y : Fin 4 → Bool, par y = 0 ∧ lg m y = u ∧
      ∀ k, IsCw m (fun a => c (Addr.cons k a)) (y k)

theorem IsCw.add {m : Bool} : ∀ {j : ℕ} {c c' : Addr j → Bool} {u u' : Bool}, IsCw m c u →
    IsCw m c' u' → IsCw m (c + c') (u + u')
  | 0, _, _, _, _, h, h' => congrArg₂ (· + ·) h h'
  | _ + 1, _, _, _, _, ⟨y, hy, hu, h⟩, ⟨y', hy', hu', h'⟩ =>
    ⟨y + y', by rw [par_add, hy, hy', add_zero], by rw [lg_add, hu, hu'], fun k =>
      (h k).add (h' k)⟩

theorem isCw_zero (m : Bool) : ∀ {j : ℕ}, IsCw m (0 : Addr j → Bool) 0
  | 0 => rfl
  | _ + 1 => ⟨0, rfl, by simp [lg], fun _ => isCw_zero m⟩

theorem isCw_mul_lvec (m : Bool) : ∀ {j : ℕ} (t : Bool),
    IsCw m (fun a : Addr j => t * lvec m a) t
  | 0, t => mul_one t
  | j + 1, t => ⟨fun k => t * lv m k, by cases m <;> cases t <;> decide,
      by cases m <;> cases t <;> decide, fun k => by
        have := isCw_mul_lvec m (j := j) (t * lv m k)
        simpa only [lvec, Addr.fst_cons, Addr.snd_cons, mul_assoc] using this⟩

theorem IsCw.congr {m : Bool} {j : ℕ} {c c' : Addr j → Bool} {u u' : Bool} (h : IsCw m c u)
    (hc : ∀ a, c' a = c a) (hu : u' = u) : IsCw m c' u' := by
  rw [show c' = c from funext hc, hu]
  exact h

/-! ### The decoder -/

/-- **The decoder**: the flag and the value of a block of level `j`. -/
def dec (m : Bool) : ∀ {j : ℕ}, (Addr j → Bool) → Bool × Bool
  | 0, c => (false, c ())
  | _ + 1, c =>
    (ruleF m (fun k => (dec m fun a => c (Addr.cons k a)).1)
        fun k => (dec m fun a => c (Addr.cons k a)).2,
      ruleV m (fun k => (dec m fun a => c (Addr.cons k a)).1)
        fun k => (dec m fun a => c (Addr.cons k a)).2)

/-- The decoder on a tree of errors. -/
def decN (m : Bool) : ∀ {j : ℕ}, Noise j → Bool × Bool
  | 0, n => (false, n.top)
  | _ + 1, n =>
    (ruleF m (fun k => (decN m (n.sub k)).1) fun k => (decN m (n.sub k)).2,
      ruleV m (fun k => (decN m (n.sub k)).1) (fun k => (decN m (n.sub k)).2) + n.top)

/-- **The decoder on a codeword with errors**: the flag is that of the errors, and the value is
that of the errors plus that of the codeword. -/
theorem dec_vec_add (m : Bool) : ∀ {j : ℕ} (n : Noise j) {c : Addr j → Bool} {u : Bool},
    IsCw m c u → dec m (fun a => vec m n a + c a) = ((decN m n).1, (decN m n).2 + u)
  | 0, n, c, u, h => by
    have h : c () = u := h
    simp only [dec, decN, vec, h]
  | j + 1, n, c, u, ⟨y, hy, hu, h⟩ => by
    have h1 : ∀ k, dec m (fun a => vec m n (Addr.cons k a) + c (Addr.cons k a)) =
        ((decN m (n.sub k)).1, (decN m (n.sub k)).2 + (n.top * lv m k + y k)) := fun k => by
      rw [← dec_vec_add m (n.sub k) ((isCw_mul_lvec m (n.top * lv m k)).add (h k))]
      congr 1
      funext a
      simp only [vec, lvec, Addr.fst_cons, Addr.snd_cons, Pi.add_apply]
      ring
    have hp : par (fun k => n.top * lv m k + y k) = 0 := by
      have : par (fun k => n.top * lv m k + y k) = n.top * par (lv m) + par y := by
        simp only [par]
        ring
      rw [this, par_lv, hy]
      ring
    have hl : lg m (fun k => n.top * lv m k + y k) = n.top + u := by
      have : lg m (fun k => n.top * lv m k + y k) = n.top * lg m (lv m) + lg m y := by
        simp only [lg]
        ring
      rw [this, lg_lv, hu, mul_one]
    simp only [dec, decN, h1]
    have e : (fun k => (decN m (n.sub k)).2 + (n.top * lv m k + y k)) =
        (fun k => (decN m (n.sub k)).2) + fun k => n.top * lv m k + y k := rfl
    rw [e, ruleF_add m _ _ _ hp, ruleV_add m _ _ _ hp, hl, add_assoc]

/-! ### The strengths of flags and errors -/

/-- **The recursion of the decoder**: the strengths of a flag, of an error with a flag, and of an
error without flag, of a block of level `j` whose errors have the strengths `y`. -/
def decW {R : Type*} [CommSemiring R] (y : ℕ → R) : ℕ → R × R × R
  | 0 => (0, 0, y 0)
  | j + 1 => (4 * (decW y j).2.2 + 4 * (decW y j).1 ^ 2,
      2 * (decW y j).2.2 + 4 * ((decW y j).1 * (decW y j).2.1) + y (j + 1),
      4 * (decW y j).2.2 ^ 2 + 8 * ((decW y j).1 * (decW y j).2.2) + y (j + 1))

/-- What is asked of the flag and the error of a subblock. -/
inductive Ask where
  /-- Nothing. -/
  | any
  /-- A flag. -/
  | flag
  /-- A flag and an error. -/
  | flagErr
  /-- An error without flag. -/
  | err
  deriving DecidableEq

/-- The flag and the error have what is asked. -/
def Ask.ok : Ask → Bool × Bool → Bool
  | .any, _ => true
  | .flag, s => s.1
  | .flagErr, s => s.1 && s.2
  | .err, s => !s.1 && s.2

/-- The strength of what is asked. -/
def Ask.str {R : Type*} [CommSemiring R] (d : R × R × R) : Ask → R
  | .any => 1
  | .flag => d.1
  | .flagErr => d.2.1
  | .err => d.2.2

/-- The causes of a flag. -/
def causeF (m : Bool) : List (Fin 4 → Ask) :=
  [![.err, .any, .any, .any], ![.any, .err, .any, .any], ![.any, .any, .err, .any],
    ![.any, .any, .any, .err], ![.flag, .any, .any, .flag],
    if m then ![.flag, .any, .flag, .any] else ![.flag, .flag, .any, .any],
    if m then ![.any, .flag, .flag, .any] else ![.any, .flag, .flag, .any],
    if m then ![.any, .flag, .any, .flag] else ![.any, .any, .flag, .flag]]

/-- The causes of an error with a flag. -/
def causeFE (m : Bool) : List (Fin 4 → Ask) :=
  [![.err, .any, .any, .any], if m then ![.any, .err, .any, .any] else ![.any, .any, .err, .any],
    ![.flagErr, .any, .any, .flag],
    if m then ![.flagErr, .any, .flag, .any] else ![.flagErr, .flag, .any, .any],
    if m then ![.any, .flagErr, .flag, .any] else ![.any, .flag, .flagErr, .any],
    if m then ![.any, .flagErr, .any, .flag] else ![.any, .any, .flagErr, .flag]]

/-- The causes of an error without flag. -/
def causeE (m : Bool) : List (Fin 4 → Ask) :=
  [![.err, .any, .any, .err], if m then ![.err, .any, .err, .any] else ![.err, .err, .any, .any],
    ![.any, .err, .err, .any], if m then ![.any, .err, .any, .err] else ![.any, .any, .err, .err],
    ![.flag, .any, .any, .err],
    if m then ![.flag, .any, .err, .any] else ![.flag, .err, .any, .any],
    ![.err, .any, .any, .flag],
    if m then ![.err, .any, .flag, .any] else ![.err, .flag, .any, .any],
    ![.any, .flag, .err, .any], ![.any, .err, .flag, .any],
    if m then ![.any, .flag, .any, .err] else ![.any, .any, .flag, .err],
    if m then ![.any, .err, .any, .flag] else ![.any, .any, .err, .flag]]

theorem exists_causeF : ∀ (m : Bool) (s : Fin 4 → Bool × Bool),
    ruleF m (fun k => (s k).1) (fun k => (s k).2) = true →
      ∃ c ∈ causeF m, ∀ k, (c k).ok (s k) = true := by
  decide +kernel

theorem exists_causeFE : ∀ (m : Bool) (s : Fin 4 → Bool × Bool),
    ruleF m (fun k => (s k).1) (fun k => (s k).2) = true →
      ruleV m (fun k => (s k).1) (fun k => (s k).2) = true →
      ∃ c ∈ causeFE m, ∀ k, (c k).ok (s k) = true := by
  decide +kernel

theorem exists_causeE : ∀ (m : Bool) (s : Fin 4 → Bool × Bool),
    ruleF m (fun k => (s k).1) (fun k => (s k).2) = false →
      ruleV m (fun k => (s k).1) (fun k => (s k).2) = true →
      ∃ c ∈ causeE m, ∀ k, (c k).ok (s k) = true := by
  decide +kernel

theorem sum_causeF {R : Type*} [CommSemiring R] (m : Bool) (d : R × R × R) :
    ((causeF m).map fun c => ∏ k, (c k).str d).sum = 4 * d.2.2 + 4 * d.1 ^ 2 := by
  cases m <;> simp [causeF, Fin.prod_univ_four, Ask.str] <;> ring

theorem sum_causeFE {R : Type*} [CommSemiring R] (m : Bool) (d : R × R × R) :
    ((causeFE m).map fun c => ∏ k, (c k).str d).sum = 2 * d.2.2 + 4 * (d.1 * d.2.1) := by
  cases m <;> simp [causeFE, Fin.prod_univ_four, Ask.str] <;> ring

theorem sum_causeE {R : Type*} [CommSemiring R] (m : Bool) (d : R × R × R) :
    ((causeE m).map fun c => ∏ k, (c k).str d).sum = 4 * d.2.2 ^ 2 + 8 * (d.1 * d.2.2) := by
  cases m <;> simp [causeE, Fin.prod_univ_four, Ask.str] <;> ring

/-! ### Tests on one block -/

/-- **The set `E` of errors of one block has weight `v`** for the strengths `y`. -/
def Test1 {j : ℕ} (y : ℕ → ℝ≥0∞) (E : Set (Noise j)) (v : ℝ≥0∞) : Prop :=
  Dom (fun p : Pat j => {n | p.Match n}) (Pat.wt y) E v

/-- A test on a block that is a function of a family of errors. -/
theorem Test1.comap {ι : Type*} [Fintype ι] {i j : ℕ} {x : ι → ℕ → ℝ≥0∞} {y : ℕ → ℝ≥0∞}
    {E : Set (Noise j)} {v : ℝ≥0∞} (hE : Test1 y E v) (f : (ι → Noise i) → Noise j)
    (hf : ∀ p : Pat j, Test x {N | p.Match (f N)} (p.wt y)) : Test x {N | f N ∈ E} v :=
  Dom.comap' f hf hE

theorem test1_top {j : ℕ} (y : ℕ → ℝ≥0∞) : Test1 y {n : Noise j | n.top = true} (y j) :=
  (Dom.base (B := fun p : Pat j => {n | p.Match n}) (w := Pat.wt y) (Pat.full j)).mono
    (fun n hn => (Pat.match_full n).mpr hn) (by rw [Pat.wt_full])

theorem test1_univ {j : ℕ} (y : ℕ → ℝ≥0∞) : Test1 y (Set.univ : Set (Noise j)) 1 :=
  (Dom.base (B := fun p : Pat j => {n | p.Match n}) (w := Pat.wt y) (Pat.triv j)).mono
    (fun n _ => Pat.match_triv n) (by rw [Pat.wt_triv])

/-- Tests on the four subblocks have the product of the weights. -/
theorem test1_node {j : ℕ} (y : ℕ → ℝ≥0∞) {E : Fin 4 → Set (Noise j)} {v : Fin 4 → ℝ≥0∞}
    (h : ∀ k, Test1 y (E k) (v k)) :
    Test1 y {n : Noise (j + 1) | ∀ k, n.sub k ∈ E k} (∏ k, v k) := by
  have h1 : ∀ k, Dom (fun p : Pat j => {n : Noise (j + 1) | p.Match (n.sub k)}) (Pat.wt y)
      {n | n.sub k ∈ E k} (v k) := fun k =>
    Dom.comap' (fun n : Noise (j + 1) => n.sub k)
      (fun p => Dom.base (B := fun p : Pat j => {n : Noise (j + 1) | p.Match (n.sub k)}) p) (h k)
  refine Dom.mono (Dom.trans (fun b => ?_) (Dom.iInter h1)) (fun n hn => by simpa using hn) le_rfl
  exact Dom.mono (Dom.base (B := fun p : Pat (j + 1) => {n | p.Match n}) (w := Pat.wt y)
    (show Pat (j + 1) from some b)) (fun n hn => by simpa [Pat.match_some] using hn) le_rfl

/-- **The strengths of flags and errors of quasi-independent errors**: a flag, an error with a
flag and an error without flag have the weights of the recursion. -/
theorem decN_test (m : Bool) (y : ℕ → ℝ≥0∞) : ∀ j : ℕ,
    Test1 y {n : Noise j | (decN m n).1 = true} (decW y j).1 ∧
    Test1 y {n : Noise j | (decN m n).1 = true ∧ (decN m n).2 = true} (decW y j).2.1 ∧
    Test1 y {n : Noise j | (decN m n).1 = false ∧ (decN m n).2 = true} (decW y j).2.2
  | 0 => ⟨Dom.empty.mono (fun n hn => Bool.false_ne_true hn) le_rfl,
      Dom.empty.mono (fun n hn => Bool.false_ne_true hn.1) le_rfl,
      (test1_top y).mono (fun n hn => hn.2) le_rfl⟩
  | j + 1 => by
    obtain ⟨h1, h2, h3⟩ := decN_test m y j
    have hask : ∀ c : Ask, Test1 y {n : Noise j | c.ok (decN m n) = true} (c.str (decW y j)) := by
      intro c
      cases c
      · exact (test1_univ y).mono (Set.subset_univ _) le_rfl
      · exact h1
      · exact h2.mono (fun n hn => by simpa [Ask.ok] using hn) le_rfl
      · exact h3.mono (fun n hn => by simpa [Ask.ok] using hn) le_rfl
    have hc : ∀ c : Fin 4 → Ask,
        Test1 y {n : Noise (j + 1) | ∀ k, (c k).ok (decN m (n.sub k)) = true}
        (∏ k, (c k).str (decW y j)) := fun c => test1_node y fun k => hask (c k)
    refine ⟨?_, ?_, ?_⟩
    · refine (Dom.list (causeF m) (fun c _ => hc c) fun n hn => ?_).mono subset_rfl
        (le_of_eq (sum_causeF m _))
      exact exists_causeF m (fun k => decN m (n.sub k)) hn
    · refine ((Dom.list (E := {n : Noise (j + 1) | (decN m n).1 = true ∧
        ruleV m (fun k => (decN m (n.sub k)).1) (fun k => (decN m (n.sub k)).2) = true})
        (causeFE m) (fun c _ => hc c) fun n hn => ?_).union (test1_top y)).mono (fun n hn => ?_)
        (le_of_eq (congrArg (· + _) (sum_causeFE m _)))
      · exact exists_causeFE m (fun k => decN m (n.sub k)) hn.1 hn.2
      · by_cases ht : n.top = true
        · exact Or.inr ht
        · refine Or.inl ⟨hn.1, ?_⟩
          have h := hn.2
          simp only [decN, Bool.not_eq_true] at h ht
          rwa [ht, ← CSSTower.bool_zero_eq, add_zero] at h
    · refine ((Dom.list (E := {n : Noise (j + 1) | (decN m n).1 = false ∧
        ruleV m (fun k => (decN m (n.sub k)).1) (fun k => (decN m (n.sub k)).2) = true})
        (causeE m) (fun c _ => hc c) fun n hn => ?_).union (test1_top y)).mono (fun n hn => ?_)
        (le_of_eq (congrArg (· + _) (sum_causeE m _)))
      · exact exists_causeE m (fun k => decN m (n.sub k)) hn.1 hn.2
      · by_cases ht : n.top = true
        · exact Or.inr ht
        · refine Or.inl ⟨hn.1, ?_⟩
          have h := hn.2
          simp only [decN, Bool.not_eq_true] at h ht
          rwa [ht, ← CSSTower.bool_zero_eq, add_zero] at h

/-- The recursion is monotone in the strengths. -/
theorem decW_mono {y y' : ℕ → ℝ≥0∞} : ∀ {j : ℕ}, (∀ i ≤ j, y i ≤ y' i) →
    (decW y j).1 ≤ (decW y' j).1 ∧ (decW y j).2.1 ≤ (decW y' j).2.1 ∧
      (decW y j).2.2 ≤ (decW y' j).2.2
  | 0, h => ⟨le_rfl, le_rfl, h 0 le_rfl⟩
  | j + 1, h => by
    obtain ⟨h1, h2, h3⟩ := decW_mono (y := y) (y' := y') (j := j) fun i hi =>
      h i (Nat.le_succ_of_le hi)
    have h4 := h (j + 1) le_rfl
    simp only [decW]
    refine ⟨?_, ?_, ?_⟩ <;> gcongr

/-- The recursion commutes with homomorphisms. -/
theorem decW_map {R R' : Type*} [CommSemiring R] [CommSemiring R'] (φ : R →+* R') (y : ℕ → R) :
    ∀ j, decW (fun i => φ (y i)) j =
      (φ (decW y j).1, φ (decW y j).2.1, φ (decW y j).2.2)
  | 0 => by simp [decW]
  | j + 1 => by simp only [decW, decW_map φ y j, map_add, map_mul, map_pow, map_ofNat]

end FibonacciScheme
