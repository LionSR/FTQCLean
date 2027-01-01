/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.Cover
import FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit

/-!
# Quasi-independent errors on concatenated blocks of four

A block of level `j` consists of four blocks of level `j - 1`, down to single qubits. An error of
one picture on it is described by a tree (`FibonacciScheme.Noise j`): a logical error bit at every
subblock of every level. A *pattern* (`FibonacciScheme.Pat j`) asks for errors at some subblocks,
none inside another; its weight is the product of the *strengths* `x i` of the levels `i` of these
subblocks. Errors are *quasi-independent* with strengths `x` when every pattern has probability at
most its weight (`FibonacciScheme.QI`). The sum of quasi-independent errors of jointly independent
sources is quasi-independent, and the strengths add (`FibonacciScheme.test_sum`).

## Main definitions

* `FibonacciScheme.Addr j`, `FibonacciScheme.Noise j`, `FibonacciScheme.Pat j`.
* `FibonacciScheme.Pat.Match`, `FibonacciScheme.Pat.wt`.
* `FibonacciScheme.Test x T v`: the set `T` of families of errors has weight `v` for the strengths
  `x`.
* `FibonacciScheme.QI`: quasi-independence of a family of errors, on an event.
* `FibonacciScheme.leafN`: the error of faults on the single qubits.

## Main statements

* `FibonacciScheme.QI.test`: an event of weight `v` for the strengths of the errors has
  probability at most `v`.
* `FibonacciScheme.test_iInter`, `FibonacciScheme.test_sum`, `FibonacciScheme.test_sums`.
* `FibonacciScheme.leaf_cases`: the patterns of an error on single qubits.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III and Section IV (error strengths of the subblocks of every level).
-/

open Finset WeightedCover
open scoped ENNReal

namespace FibonacciScheme

/-! ### Addresses, errors and patterns -/

/-- The qubits of a block of level `j`: `4 ^ j` of them. -/
def Addr : ℕ → Type
  | 0 => Unit
  | j + 1 => Fin 4 × Addr j

instance Addr.fintype : ∀ j, Fintype (Addr j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j + 1 => letI := Addr.fintype j; inferInstanceAs (Fintype (Fin 4 × Addr j))

instance Addr.decidableEq : ∀ j, DecidableEq (Addr j)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | j + 1 => letI := Addr.decidableEq j; inferInstanceAs (DecidableEq (Fin 4 × Addr j))

instance Addr.nonempty : ∀ j, Nonempty (Addr j)
  | 0 => inferInstanceAs (Nonempty Unit)
  | j + 1 => letI := Addr.nonempty j; inferInstanceAs (Nonempty (Fin 4 × Addr j))

/-- The qubit `a` of the subblock `k`. -/
def Addr.cons {j : ℕ} (k : Fin 4) : Addr j ↪ Addr (j + 1) :=
  ⟨fun a => (k, a), fun _ _ h => (Prod.ext_iff.mp h).2⟩

/-- The subblock of a qubit. -/
def Addr.fst {j : ℕ} (a : Addr (j + 1)) : Fin 4 := Prod.fst (α := Fin 4) (β := Addr j) a

/-- The place of a qubit in its subblock. -/
def Addr.snd {j : ℕ} (a : Addr (j + 1)) : Addr j := Prod.snd (α := Fin 4) (β := Addr j) a

@[simp]
theorem Addr.fst_cons {j : ℕ} (k : Fin 4) (a : Addr j) : (Addr.cons k a).fst = k := rfl

@[simp]
theorem Addr.snd_cons {j : ℕ} (k : Fin 4) (a : Addr j) : (Addr.cons k a).snd = a := rfl

theorem Addr.cons_eta {j : ℕ} (a : Addr (j + 1)) : Addr.cons a.fst a.snd = a := rfl

theorem Addr.cons_inj {j : ℕ} {k l : Fin 4} {a b : Addr j} (h : Addr.cons k a = Addr.cons l b) :
    k = l := (Prod.ext_iff.mp h).1

theorem Addr.card : ∀ j, Fintype.card (Addr j) = 4 ^ j
  | 0 => Fintype.card_unit
  | j + 1 => (Fintype.card_prod (Fin 4) (Addr j)).trans (by
      rw [Addr.card j, Fintype.card_fin, pow_succ, mul_comm])

/-- **The errors of one picture on a block of level `j`**: a logical error bit for the block and,
above level zero, the errors on its four subblocks. -/
def Noise : ℕ → Type
  | 0 => Bool
  | j + 1 => Bool × (Fin 4 → Noise j)

instance Noise.addCommGroup : ∀ j, AddCommGroup (Noise j)
  | 0 => inferInstanceAs (AddCommGroup Bool)
  | j + 1 => letI := Noise.addCommGroup j; inferInstanceAs (AddCommGroup (Bool × (Fin 4 → Noise j)))

/-- The logical error bit of the block. -/
def Noise.top : ∀ {j : ℕ}, Noise j → Bool
  | 0, n => n
  | _ + 1, n => n.1

/-- The errors on the subblock `k`. -/
def Noise.sub {j : ℕ} (n : Noise (j + 1)) (k : Fin 4) : Noise j := n.2 k

/-- The errors with the given logical error bit and errors on the subblocks. -/
def Noise.node {j : ℕ} (t : Bool) (c : Fin 4 → Noise j) : Noise (j + 1) := (t, c)

@[simp]
theorem Noise.top_node {j : ℕ} (t : Bool) (c : Fin 4 → Noise j) : (Noise.node t c).top = t := rfl

@[simp]
theorem Noise.sub_node {j : ℕ} (t : Bool) (c : Fin 4 → Noise j) : (Noise.node t c).sub = c := rfl

/-- The logical error bit is additive. -/
def Noise.topHom : ∀ j, Noise j →+ Bool
  | 0 => AddMonoidHom.id Bool
  | _ + 1 => AddMonoidHom.fst Bool _

/-- The errors on a subblock are additive. -/
def Noise.subHom (j : ℕ) (k : Fin 4) : Noise (j + 1) →+ Noise j where
  toFun n := n.sub k
  map_zero' := rfl
  map_add' _ _ := rfl

theorem Noise.topHom_apply {j : ℕ} (n : Noise j) : Noise.topHom j n = n.top := by
  cases j <;> rfl

theorem Noise.top_sum {j : ℕ} {σ : Type*} (s : Finset σ) (N : σ → Noise j) :
    (∑ i ∈ s, N i).top = ∑ i ∈ s, (N i).top := by
  simp only [← Noise.topHom_apply, map_sum]

theorem Noise.sub_sum {j : ℕ} {σ : Type*} (s : Finset σ) (N : σ → Noise (j + 1)) (k : Fin 4) :
    (∑ i ∈ s, N i).sub k = ∑ i ∈ s, (N i).sub k :=
  map_sum (Noise.subHom j k) N s

@[simp]
theorem Noise.top_add {j : ℕ} (n n' : Noise j) : (n + n').top = n.top + n'.top := by
  simp only [← Noise.topHom_apply, map_add]

@[simp]
theorem Noise.sub_add {j : ℕ} (n n' : Noise (j + 1)) (k : Fin 4) :
    (n + n').sub k = n.sub k + n'.sub k := rfl

/-- **A pattern of errors** on a block of level `j`: an error of the block itself, or a pattern
on every subblock; at level zero, an error or nothing. -/
def Pat : ℕ → Type
  | 0 => Bool
  | j + 1 => Option (Fin 4 → Pat j)

namespace Pat

/-- The pattern without errors. -/
def triv : ∀ j, Pat j
  | 0 => false
  | j + 1 => some fun _ => triv j

/-- The pattern of an error of the block itself. -/
def full : ∀ j, Pat j
  | 0 => true
  | _ + 1 => none

instance (j : ℕ) : Nonempty (Pat j) := ⟨triv j⟩

/-- The errors `n` contain the pattern. -/
def Match : ∀ {j : ℕ}, Pat j → Noise j → Prop
  | 0, p, n => p = true → Noise.top (j := 0) n = true
  | _ + 1, none, n => n.top = true
  | _ + 1, some f, n => ∀ k, Match (f k) (n.sub k)

/-- **The weight of a pattern**: the product of the strengths of the levels of its errors. -/
def wt {R : Type*} [CommSemiring R] (x : ℕ → R) : ∀ {j : ℕ}, Pat j → R
  | 0, p => bif p then x 0 else 1
  | j + 1, none => x (j + 1)
  | _ + 1, some f => ∏ k, wt x (f k)

theorem match_triv : ∀ {j : ℕ} (n : Noise j), (triv j).Match n
  | 0, _ => fun h => absurd h (by simp [triv])
  | _ + 1, n => fun k => match_triv (n.sub k)

theorem match_full : ∀ {j : ℕ} (n : Noise j), (full j).Match n ↔ n.top = true
  | 0, _ => ⟨fun h => h rfl, fun h _ => h⟩
  | _ + 1, _ => Iff.rfl

theorem match_some {j : ℕ} (f : Fin 4 → Pat j) (n : Noise (j + 1)) :
    Match (j := j + 1) (some f) n ↔ ∀ k, (f k).Match (n.sub k) := Iff.rfl

variable {R : Type*} [CommSemiring R]

@[simp]
theorem wt_triv (x : ℕ → R) : ∀ j, wt x (triv j) = 1
  | 0 => rfl
  | j + 1 => by
    change ∏ k : Fin 4, wt x (triv j) = 1
    simp [wt_triv x j]

@[simp]
theorem wt_full (x : ℕ → R) (j : ℕ) : wt x (full j) = x j := by
  cases j <;> rfl

theorem wt_some (x : ℕ → R) {j : ℕ} (f : Fin 4 → Pat j) :
    wt (j := j + 1) x (some f) = ∏ k, wt x (f k) := rfl

/-- The weight is monotone in the strengths. -/
theorem wt_mono {x y : ℕ → ℝ≥0∞} : ∀ {j : ℕ} (_ : ∀ i ≤ j, x i ≤ y i) (p : Pat j),
    wt x p ≤ wt y p
  | 0, h, p => by
    cases p
    · exact le_rfl
    · exact h 0 le_rfl
  | j + 1, h, none => h (j + 1) le_rfl
  | j + 1, h, some f => prod_le_prod fun k _ =>
    wt_mono (fun i hi => h i (Nat.le_succ_of_le hi)) (f k)

end Pat

/-! ### Tests on families of errors -/

section Test

variable {ι : Type*} [Fintype ι] {j : ℕ} {x y : ι → ℕ → ℝ≥0∞} {T T' : Set (ι → Noise j)}
  {v v' : ℝ≥0∞}

/-- The families of errors that contain the patterns `p`. -/
def matchSet (p : ι → Pat j) : Set (ι → Noise j) := {N | ∀ i, (p i).Match (N i)}

/-- The weight of a family of patterns. -/
noncomputable def famWt (x : ι → ℕ → ℝ≥0∞) (p : ι → Pat j) : ℝ≥0∞ := ∏ i, (p i).wt (x i)

/-- **The set `T` of families of errors has weight `v`** for the strengths `x`: it is dominated by
the patterns. -/
def Test (x : ι → ℕ → ℝ≥0∞) (T : Set (ι → Noise j)) (v : ℝ≥0∞) : Prop :=
  Dom matchSet (famWt x) T v

theorem test_univ : Test x (Set.univ : Set (ι → Noise j)) 1 := by
  refine Dom.mono (Dom.base (B := matchSet) (w := famWt x) fun _ => Pat.triv j)
    (fun N _ i => Pat.match_triv (N i)) (by simp [famWt])

omit [Fintype ι] in
theorem matchSet_mem {p : ι → Pat j} {N : ι → Noise j} :
    N ∈ matchSet p ↔ ∀ i, (p i).Match (N i) := Iff.rfl

/-- A pattern on the errors `i` alone. -/
theorem test_single (i : ι) (p : Pat j) :
    Test x {N | p.Match (N i)} (p.wt (x i)) := by
  classical
  refine Dom.mono (Dom.base (B := matchSet) (w := famWt x)
    (Function.update (fun _ => Pat.triv j) i p)) (fun N hN i' => ?_) (le_of_eq ?_)
  · by_cases h : i' = i
    · subst h
      simpa using hN
    · rw [Function.update_of_ne h]
      exact Pat.match_triv _
  · rw [famWt, prod_eq_single i]
    · simp
    · intro b _ hb
      rw [Function.update_of_ne hb, Pat.wt_triv]
    · exact fun h => absurd (mem_univ i) h

/-- **Tests on disjoint sets of errors** have the product of the weights. -/
theorem test_iInter {κ : Type*} [Fintype κ] (I : κ → Finset ι)
    (hI : ∀ a b, a ≠ b → Disjoint (I a) (I b)) {E : ∀ a, Set (I a → Noise j)} {v : κ → ℝ≥0∞}
    (h : ∀ a, Test (fun i : I a => x i) (E a) (v a)) :
    Test x {N | ∀ a, (fun i : I a => N i) ∈ E a} (∏ a, v a) := by
  classical
  have h1 : ∀ a, Dom (fun p : I a → Pat j => {N : ι → Noise j | ∀ i, (p i).Match (N i)})
      (famWt fun i : I a => x i) {N | (fun i : I a => N i) ∈ E a} (v a) := fun a =>
    Dom.comap' (fun (N : ι → Noise j) (i : I a) => N i)
      (fun p => Dom.base (B := fun p : I a → Pat j =>
        {N : ι → Noise j | ∀ i, (p i).Match (N i)}) p) (h a)
  refine Dom.mono (Dom.trans (fun b => ?_) (Dom.iInter h1)) (fun N hN => by simpa using hN) le_rfl
  let p : ι → Pat j := fun i => if hi : ∃ a, i ∈ I a then b hi.choose ⟨i, hi.choose_spec⟩ else
    Pat.triv j
  have hp : ∀ a (i : I a), p i = b a i := fun a i => by
    have hi : ∃ a, (i : ι) ∈ I a := ⟨a, i.property⟩
    have ha : hi.choose = a := by
      by_contra hne
      exact disjoint_left.mp (hI _ _ hne) hi.choose_spec i.property
    simp only [p, hi, dite_true]
    congr!
  refine Dom.mono (Dom.base (B := matchSet) (w := famWt x) p) (fun N hN i => ?_) (le_of_eq ?_)
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hN
    by_cases hi : ∃ a, i ∈ I a
    · obtain ⟨a, ha⟩ := hi
      rw [hp a ⟨i, ha⟩]
      exact hN a ⟨i, ha⟩
    · simp only [p, hi, dite_false]
      exact Pat.match_triv _
  · have h2 : famWt x p = ∏ i ∈ univ.biUnion I, (p i).wt (x i) := by
      refine (prod_subset (subset_univ _) fun i _ hi => ?_).symm
      have hi' : ¬ ∃ a, i ∈ I a := by simpa using hi
      simp only [p, hi', dite_false, Pat.wt_triv]
    rw [h2, prod_biUnion fun a _ b _ hab => hI a b hab]
    refine prod_congr rfl fun a _ => ?_
    rw [← prod_coe_sort (I a), famWt]
    exact prod_congr rfl fun i _ => by rw [hp a i]

/-- **The strengths of independent sources add**: a pattern on the sum of the errors. -/
theorem test_sum : ∀ {j : ℕ} {x : ι → ℕ → ℝ≥0∞} (p : Pat j),
    Test x {N | p.Match (∑ i, N i)} (p.wt fun l => ∑ i, x i l) := by
  classical
  have top : ∀ {j : ℕ} {x : ι → ℕ → ℝ≥0∞}, Test x {N : ι → Noise j | (∑ i, N i).top = true}
      (∑ i, x i j) := by
    intro j x
    refine Dom.mono (Dom.iUnion fun i => test_single (j := j) i (Pat.full j)) (fun N hN => ?_)
      (le_of_eq (by simp))
    simp only [Set.mem_ofPred_eq, Noise.top_sum] at hN
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Pat.match_full]
    by_contra hne
    simp only [not_exists, Bool.not_eq_true] at hne
    rw [sum_eq_zero fun i _ => hne i] at hN
    exact Bool.false_ne_true hN
  intro j
  induction j with
  | zero =>
    intro x p
    cases p
    · refine Dom.mono test_univ (Set.subset_univ _) le_rfl
    · exact Dom.mono top (fun N hN => hN rfl) le_rfl
  | succ j ih =>
    intro x p
    cases p with
    | none => exact top
    | some f =>
      have h1 : ∀ k, Dom (fun p : ι → Pat j => {N : ι → Noise (j + 1) |
          ∀ i, (p i).Match ((N i).sub k)}) (famWt x)
          {N | (f k).Match (∑ i, (N i).sub k)} ((f k).wt fun l => ∑ i, x i l) := fun k =>
        Dom.comap' (fun (N : ι → Noise (j + 1)) i => (N i).sub k)
          (fun p => Dom.base (B := fun p : ι → Pat j => {N : ι → Noise (j + 1) |
            ∀ i, (p i).Match ((N i).sub k)}) p) (ih (x := x) (f k))
      refine Dom.mono (Dom.trans (fun b => ?_) (Dom.iInter h1)) (fun N hN => ?_) le_rfl
      · refine Dom.mono (Dom.base (B := matchSet) (w := famWt x)
          fun i => (show Pat (j + 1) from some fun k => b k i)) (fun N hN i => ?_) (le_of_eq ?_)
        · simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hN
          exact fun k => hN k i
        · simp only [famWt, Pat.wt_some]
          exact prod_comm
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro k
        rw [← Noise.sub_sum]
        exact hN k

/-- **Sums over disjoint sets of sources** are quasi-independent, with the sums of the
strengths. -/
theorem test_sums {κ : Type*} [Fintype κ] (I : κ → Finset ι)
    (hI : ∀ a b, a ≠ b → Disjoint (I a) (I b)) (p : κ → Pat j) :
    Test x {N | ∀ a, (p a).Match (∑ i ∈ I a, N i)}
      (∏ a, (p a).wt fun l => ∑ i ∈ I a, x i l) := by
  refine Dom.mono (test_iInter (x := x) I hI fun a => test_sum (x := fun i : I a => x i) (p a))
    (fun N hN a => ?_) (le_of_eq (prod_congr rfl fun a _ => ?_))
  · have := hN a
    rwa [← sum_coe_sort] at this
  · congr 1
    funext l
    exact sum_coe_sort (I a) fun i => x i l

end Test

/-! ### Quasi-independence -/

section QI

variable {Ω β ι : Type*} [Fintype ι] {B : β → Set Ω} {w : β → ℝ≥0∞} {j : ℕ} {a : ℝ≥0∞}
  {A : Set Ω} {N : Ω → ι → Noise j} {x y : ι → ℕ → ℝ≥0∞}

/-- **Quasi-independence** of the family of errors `N`, on the event `A` of weight `a`: every
family of patterns has, together with `A`, at most `a` times its weight. -/
def QI (B : β → Set Ω) (w : β → ℝ≥0∞) (a : ℝ≥0∞) (A : Set Ω) (N : Ω → ι → Noise j)
    (x : ι → ℕ → ℝ≥0∞) : Prop :=
  ∀ p : ι → Pat j, Dom B w (A ∩ {ω | ∀ i, (p i).Match (N ω i)}) (a * famWt x p)

/-- **An event of weight `v` for the strengths of quasi-independent errors is dominated with
weight `v`.** -/
theorem QI.test (h : QI B w a A N x) {T : Set (ι → Noise j)} {v : ℝ≥0∞} (hT : Test x T v) :
    Dom B w (A ∩ {ω | N ω ∈ T}) (a * v) :=
  Dom.comap (B' := matchSet) (w' := famWt x) N A a h hT

/-- A function of quasi-independent errors is quasi-independent, when the patterns of its values
have the right weights. -/
theorem QI.map {κ : Type*} [Fintype κ] {j' : ℕ} (h : QI B w a A N x)
    (f : (ι → Noise j) → κ → Noise j') {x' : κ → ℕ → ℝ≥0∞}
    (hf : ∀ p : κ → Pat j', Test x {N | ∀ k, (p k).Match (f N k)} (famWt x' p)) :
    QI B w a A (fun ω => f (N ω)) x' := fun p => h.test (hf p)

theorem QI.mono (h : QI B w a A N x) {A' : Set Ω} (hA : A' ⊆ A) (hx : ∀ i, ∀ l ≤ j, x i l ≤ y i l) :
    QI B w a A' N y := fun p =>
  (h p).mono (Set.inter_subset_inter_left _ hA)
    (mul_le_mul_right (prod_le_prod fun i _ => Pat.wt_mono (hx i) (p i)) a)

end QI

/-! ### Errors on single qubits -/

/-- The errors on single qubits given by the vector `v`. -/
def leafN : ∀ {j : ℕ}, (Addr j → Bool) → Noise j
  | 0, v => v ()
  | _ + 1, v => Noise.node false fun k => leafN fun a => v (Addr.cons k a)

/-- The strengths of errors on single qubits: `q` at level zero. -/
def leafStr {R : Type*} [Zero R] (q : R) (i : ℕ) : R := if i = 0 then q else 0

/-- **The patterns of errors on single qubits**: a set `S` of qubits in error, of weight
`q ^ |S|`, or impossible. -/
theorem leaf_cases (q : ℝ≥0∞) : ∀ {j : ℕ} (p : Pat j),
    (∃ S : Finset (Addr j), p.wt (leafStr q) = q ^ #S ∧
      ∀ v, p.Match (leafN v) → ∀ a ∈ S, v a = true) ∨ ∀ v, ¬ p.Match (leafN v)
  | 0, p => by
    left
    cases p
    · exact ⟨∅, by simp [Pat.wt], fun _ _ a ha => absurd ha (notMem_empty a)⟩
    · exact ⟨univ, by
        have : #(univ : Finset (Addr 0)) = 1 := rfl
        simp [Pat.wt, leafStr, this], fun v h a _ => h rfl⟩
  | j + 1, none => Or.inr fun v h => by
      change false = true at h
      exact Bool.false_ne_true h
  | j + 1, some f => by
    by_cases h : ∃ k, ∀ v, ¬ (f k).Match (leafN v)
    · obtain ⟨k, hk⟩ := h
      exact Or.inr fun v hv => hk _ (hv k)
    · left
      have h' : ∀ k, ∃ S : Finset (Addr j), (f k).wt (leafStr q) = q ^ #S ∧
          ∀ v, (f k).Match (leafN v) → ∀ a ∈ S, v a = true := fun k =>
        (leaf_cases q (f k)).resolve_right fun hk => h ⟨k, hk⟩
      choose S hS using h'
      refine ⟨univ.biUnion fun k => (S k).map (Addr.cons k), ?_, fun v hv a ha => ?_⟩
      · rw [Pat.wt_some, card_biUnion, prod_congr rfl fun k _ => (hS k).1, prod_pow_eq_pow_sum]
        · simp
        · intro k _ l _ hkl
          refine disjoint_left.mpr fun a ha hb => hkl ?_
          obtain ⟨_, _, rfl⟩ := mem_map.mp ha
          obtain ⟨_, _, hb⟩ := mem_map.mp hb
          exact (Addr.cons_inj hb).symm
      · obtain ⟨k, -, ha⟩ := mem_biUnion.mp ha
        obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
        exact (hS k).2 _ (hv k) b hb

end FibonacciScheme
