/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.Steiner
import FTQCLean.Clifford.TCount.DegreeTwo

/-!
# Two full pencils of blocks obstruct the sharing floor

Let `a ≠ b` be qubits of a linear pattern of `CCZ` blocks and `P` a set of qubits, not
containing `a` or `b`, that the blocks through `a` and the blocks through `b` each pair up
(`σ_a`, `σ_b`). If `|P| ≡ 2 (mod 4)`, the quartic lifting system is unsolvable
(`TCount.not_liftable_of_two_pencils`, new), so every Hadamard-free circuit with clean ancillas
needs `≥ 2n + 3` `T` gates (`TCount.Circuit.tCount_ge_of_two_pencils`).

The certificate sums three families of lifting equations, each over the pairs of a
fixed-point-free involution of `P`: `σ_a`, `σ_b` and `τ = σ_a σ_b σ_a`. All unknowns cancel and
`|P| / 2` remains.

The main case is a Steiner triple system, in which every pair of qubits lies in a block. Then
`P` is everything but `a`, `b` and the third qubit of their block, and `|P| = n − 3`.
`TCount.Circuit.steiner_tCount_ge`: a Steiner triple system on `n ≡ 1 (mod 4)` qubits
(`n ≡ 1, 9 (mod 12)`, e.g. `AG(2,3)`, `STS(13)`, `STS(21)`, `STS(25)`) needs `≥ 2n + 3`. For
`n ≡ 3 (mod 4)` the same sum gives `0 = 0`. The Fano plane, and every pattern containing it, is
handled separately in `Steiner.lean`. Steiner systems on `n ≡ 3 (mod 4)` qubits without a Fano
subsystem (for example some `STS(15)` and `STS(19)`) remain open here.
-/

namespace TCount

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D] {blocks : Finset (Finset D)}

omit [Fintype D] [DecidableEq D] in
/-- Summing over the pairs of a fixed-point-free involution. -/
lemma sum_pairs {P : Finset D} {ι : D → D}
    (hι : ∀ y ∈ P, ι y ∈ P ∧ ι y ≠ y ∧ ι (ι y) = y) {f : D → ZMod 2} {c : ZMod 2}
    (hf : ∀ y ∈ P, f y + f (ι y) = c) : ∑ y ∈ P, f y = ((P.card / 2 : ℕ) : ZMod 2) * c := by
  classical
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    rcases P.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · rw [card_empty] at hn; subst hn; simp only [sum_empty, Nat.zero_div, Nat.cast_zero, zero_mul]
    obtain ⟨hιy, hne, hιι⟩ := hι y hy
    set P₁ := (P.erase y).erase (ι y) with hP₁
    have hmem₁ : ι y ∈ P.erase y := mem_erase.mpr ⟨hne, hιy⟩
    have hcard : P₁.card = n - 2 := by
      rw [hP₁, card_erase_of_mem hmem₁, card_erase_of_mem hy, hn]; omega
    have hn2 : 2 ≤ n := by
      have := card_le_card (show ({y, ι y} : Finset D) ⊆ P from by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      rw [card_pair (Ne.symm hne)] at this; omega
    have hι₁ : ∀ z ∈ P₁, ι z ∈ P₁ ∧ ι z ≠ z ∧ ι (ι z) = z := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_erase.mp hz
      obtain ⟨hz3, hz4⟩ := mem_erase.mp hz2
      obtain ⟨h1, h2, h3⟩ := hι z hz4
      refine ⟨mem_erase.mpr ⟨fun h => hz3 ?_, mem_erase.mpr ⟨fun h => hz1 ?_, h1⟩⟩, h2, h3⟩
      · rw [← h3, h, hιι]
      · rw [← h3, h]
    have := ih (n - 2) (by omega) hι₁ (fun z hz => hf z (mem_of_mem_erase (mem_of_mem_erase hz)))
      hcard
    rw [← add_sum_erase _ _ hy, ← add_sum_erase _ _ hmem₁, ← hP₁, this, ← add_assoc, hf y hy]
    have h2 : n / 2 = (n - 2) / 2 + 1 := by omega
    rw [h2]; push_cast; ring

/-- **Two full pencils obstruct the quartic lifting system** (new). Let `a ≠ b` be qubits of a
linear pattern and `P` a set of qubits not containing `a, b`, paired by involutions `σ_a, σ_b`
without fixed points such that `{a, y, σ_a y}` and `{b, y, σ_b y}` are blocks for every
`y ∈ P`. If `|P| ≡ 2 (mod 4)`, the lifting system has no solution.

With `X y = α^{a y}_{σ_b σ_a y}` and `Y y = α^{b y}_y`, the equations at
`(a, b, y, σ_a y)` give `X y + Y y = X (σ_a y) + Y (σ_a y)`, those at `(b, b, y, σ_b y)` give
`Y y + Y (σ_b y) = 1`, and those at `(a, a, y, τ y)` with `τ = σ_a σ_b σ_a` give
`X y = X (τ y)`. Summing over the pairs of the three involutions gives `0 = |P| / 2`. -/
theorem not_liftable_of_two_pencils
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    {a b : D} (hab : a ≠ b) (P : Finset D) (ha : a ∉ P) (hb : b ∉ P) (σa σb : D → D)
    (hσa : ∀ y ∈ P, σa y ∈ P ∧ σa y ≠ y ∧ σa (σa y) = y ∧ ({a, y, σa y} : Finset D) ∈ blocks)
    (hσb : ∀ y ∈ P, σb y ∈ P ∧ σb y ≠ y ∧ σb (σb y) = y ∧ ({b, y, σb y} : Finset D) ∈ blocks)
    (hcard : P.card % 4 = 2) :
    ¬ QuarticLiftable (cubicForm (blockForm blocks)) := by
  rintro ⟨α, hdiag, hα, hsym⟩
  have L : LiftData blocks α := ⟨hdiag, hα, hsym⟩
  have hPa : ∀ y ∈ P, y ≠ a := fun y hy h => ha (h ▸ hy)
  have hPb : ∀ y ∈ P, y ≠ b := fun y hy h => hb (h ▸ hy)
  -- the blocks in the orders used by `liftForm_mem`
  have Ba : ∀ y ∈ P, ({σa y, a, y} : Finset D) ∈ blocks := fun y hy => by
    rw [← (triple_perm a y (σa y)).2.2]; exact (hσa y hy).2.2.2
  have Ba' : ∀ y ∈ P, ({y, a, σa y} : Finset D) ∈ blocks := fun y hy => by
    have := Ba (σa y) (hσa y hy).1; rwa [(hσa y hy).2.2.1] at this
  have Bb : ∀ y ∈ P, ({σb y, b, y} : Finset D) ∈ blocks := fun y hy => by
    rw [← (triple_perm b y (σb y)).2.2]; exact (hσb y hy).2.2.2
  let τ : D → D := fun y => σa (σb (σa y))
  have hτ : ∀ y ∈ P, τ y ∈ P ∧ τ y ≠ y ∧ τ (τ y) = y := by
    intro y hy
    obtain ⟨h1, h2, h3, -⟩ := hσa y hy
    obtain ⟨h4, h5, h6, -⟩ := hσb (σa y) h1
    obtain ⟨h7, -, h9, -⟩ := hσa _ h4
    refine ⟨h7, fun h => h5 ?_, ?_⟩
    · have := congrArg σa h; rw [h9] at this; exact this
    · simp only [τ]; rw [h9, h6, h3]
  -- the three families of equations
  let X : D → ZMod 2 := fun y => α a y (σb (σa y))
  let Y : D → ZMod 2 := fun y => α b y y
  have EX : ∀ y ∈ P, (X y + Y y) + (X (σa y) + Y (σa y)) = 0 := by
    intro y hy
    obtain ⟨h1, h2, h3, -⟩ := hσa y hy
    obtain ⟨h4, h5, -, -⟩ := hσb (σa y) h1
    obtain ⟨h7, h8, -, -⟩ := hσb y hy
    have E := (L.sym a b y (σa y)).symm.trans (L.p13 a b y (σa y))
    rw [liftForm_mem hlin a y b (σa y) (σb (σa y)) (σa y)
        ⟨Bb _ h1, fun h => hb (h ▸ h4), h5, Ne.symm (hPb _ h1), Ba y hy, hPa _ h1,
          h2, Ne.symm (hPa y hy)⟩,
      liftForm_mem hlin a (σa y) b y (σb y) y
        ⟨Bb y hy, fun h => hb (h ▸ h7), h8, Ne.symm (hPb y hy), Ba' y hy, hPa y hy,
          Ne.symm h2, Ne.symm (hPa _ h1)⟩] at E
    simp only [X, Y, h3]
    have key : ∀ u v w z : ZMod 2, u + v = w + z → u + z + (w + v) = 0 := by decide
    exact key _ _ _ _ E
  have EY : ∀ y ∈ P, Y y + Y (σb y) = 1 := by
    intro y hy
    obtain ⟨h1, h2, h3, hB⟩ := hσb y hy
    have E := L.sym b b y (σb y)
    have hBb' : ({y, b, σb y} : Finset D) ∈ blocks := by
      have := Bb (σb y) h1; rwa [h3] at this
    rw [liftForm_diag_left hdiag, cubicForm_eq_one_of_mem hB (Ne.symm (hPb y hy))
        (Ne.symm (hPb _ h1)) (Ne.symm h2),
      liftForm_mem hlin b y b (σb y) y (σb y)
        ⟨hBb', hPb y hy, Ne.symm h2, Ne.symm (hPb _ h1), Bb y hy,
          fun h => hb (h ▸ h1), h2, Ne.symm (hPb y hy)⟩] at E
    exact E.symm
  have EXτ : ∀ y ∈ P, X y + X (τ y) = 0 := by
    intro y hy
    obtain ⟨h1, h2, h3, hB⟩ := hσa y hy
    obtain ⟨hτP, hτne, hττ⟩ := hτ y hy
    obtain ⟨h4, h5, h6, -⟩ := hσb (σa y) h1
    have hσt : σa (τ y) = σb (σa y) := (hσa _ h4).2.2.1
    have hσt' : σb (σa (τ y)) = σa y := by rw [hσt, h6]
    have hts : τ y ≠ σa y := by
      intro h
      have hyb : σb (σa y) = y := by rw [← hσt, h, h3]
      have hB2 := (hσb (σa y) h1).2.2.2
      rw [hyb] at hB2
      have := eq_of_two_mem hlin hB hB2 h2.symm (by simp) (by simp) (by simp) (by simp)
      have hb' : b ∈ ({a, y, σa y} : Finset D) := this ▸ by simp
      simp only [mem_insert, mem_singleton] at hb'
      rcases hb' with h' | h' | h'
      · exact hab h'.symm
      · exact hPb y hy h'.symm
      · exact hPb _ h1 h'.symm
    have E := L.sym a a y (τ y)
    have hzero : cubicForm (blockForm blocks) a y (τ y) = 0 := by
      rw [cubicForm_blockForm_rot]
      exact cubicForm_eq_zero_of_mem hlin hB (Ne.symm (hPa y hy)) (hPa _ hτP) hτne hts
    rw [liftForm_diag_left hdiag, hzero,
      liftForm_mem hlin a y a (τ y) (σa (τ y)) (σa y)
        ⟨Ba _ hτP, hPa _ (hσa _ hτP).1, (hσa _ hτP).2.1, Ne.symm (hPa _ hτP),
          Ba y hy, hPa _ h1, h2, Ne.symm (hPa y hy)⟩] at E
    simp only [X]
    rw [hσt', ← hσt]
    linear_combination E.symm
  -- summing over the pairs
  have S1 := sum_pairs (fun y hy => ⟨(hσa y hy).1, (hσa y hy).2.1, (hσa y hy).2.2.1⟩) EX
  have S2 := sum_pairs (fun y hy => ⟨(hσb y hy).1, (hσb y hy).2.1, (hσb y hy).2.2.1⟩) EY
  have S3 := sum_pairs hτ EXτ
  rw [sum_add_distrib, S2, S3, mul_zero, zero_add, mul_one] at S1
  have hodd : (P.card / 2) % 2 = 1 := by omega
  have : ((P.card / 2 : ℕ) : ZMod 2) = 1 := by
    rw [← Nat.mod_add_div (P.card / 2) 2, hodd]; push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  rw [this] at S1
  exact one_ne_zero S1

omit [Fintype D] in
/-- In a linear pattern in which every pair of qubits lies in a block, the blocks through `a`
pair up the other qubits. -/
lemma exists_pencil (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hst : ∀ p q : D, p ≠ q → ∃ B ∈ blocks, p ∈ B ∧ q ∈ B) (a : D) :
    ∃ σ : D → D, ∀ y, y ≠ a →
      σ y ≠ a ∧ σ y ≠ y ∧ σ (σ y) = y ∧ ({a, y, σ y} : Finset D) ∈ blocks := by
  classical
  have hex : ∀ y, y ≠ a → ∃ z, z ≠ a ∧ z ≠ y ∧ ({a, y, z} : Finset D) ∈ blocks := by
    intro y hy
    obtain ⟨B, hB, haB, hyB⟩ := hst a y (Ne.symm hy)
    obtain ⟨z, hzB, hza, hzy⟩ := exists_third (h3 B hB) a y
    exact ⟨z, hza, hzy, eq_triple (h3 B hB) haB hyB hzB (Ne.symm hy) (Ne.symm hza)
      (Ne.symm hzy) ▸ hB⟩
  let σ : D → D := fun y => if h : y = a then a else (hex y h).choose
  have hσ : ∀ y, y ≠ a → σ y ≠ a ∧ σ y ≠ y ∧ ({a, y, σ y} : Finset D) ∈ blocks := by
    intro y hy
    simp only [σ, dite_eq_right hy]
    exact (hex y hy).choose_spec
  refine ⟨σ, fun y hy => ⟨(hσ y hy).1, (hσ y hy).2.1, ?_, (hσ y hy).2.2⟩⟩
  obtain ⟨h1, h2, hB⟩ := hσ y hy
  obtain ⟨h4, h5, hB'⟩ := hσ (σ y) h1
  have e := eq_of_two_mem hlin hB hB' (Ne.symm h1) (by simp) (by simp) (by simp) (by simp)
  have hw : σ (σ y) ∈ ({a, y, σ y} : Finset D) := e ▸ by simp
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with hw | hw | hw
  · exact absurd hw h4
  · exact hw
  · exact absurd hw h5

/-- **Steiner triple systems on `n ≡ 1 (mod 4)` points obstruct the quartic lifting system**
(new). If every pair of qubits lies in exactly one block (a linear 3-uniform pattern covering
all pairs, i.e. a Steiner triple system), and `n ≡ 1 (mod 4)`, the lifting system has no
solution. Take any `a ≠ b`, the third qubit `x` of their block, and `P` the other `n - 3`
qubits, so `|P| ≡ 2 (mod 4)`. -/
theorem not_liftable_of_steiner (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hst : ∀ p q : D, p ≠ q → ∃ B ∈ blocks, p ∈ B ∧ q ∈ B)
    (hn : Fintype.card D % 4 = 1) (hn2 : 2 ≤ Fintype.card D) :
    ¬ QuarticLiftable (cubicForm (blockForm blocks)) := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := D) (by omega)
  obtain ⟨σa, hσa⟩ := exists_pencil h3 hlin hst a
  obtain ⟨σb, hσb⟩ := exists_pencil h3 hlin hst b
  set x := σa b with hx
  obtain ⟨hxa, hxb, -, habx⟩ := hσa b (Ne.symm hab)
  set P : Finset D := univ \ {a, b, x} with hP
  have hmemP : ∀ y, y ∈ P ↔ y ≠ a ∧ y ≠ b ∧ y ≠ x := fun y => by
    simp [hP, not_or]
  -- the block through `a` and `y ∈ P` avoids `b` and `x`
  have avoid : ∀ c d : D, ∀ {σ : D → D}, c ≠ d → (∀ y, y ≠ c → σ y ≠ c ∧ σ y ≠ y ∧
      σ (σ y) = y ∧ ({c, y, σ y} : Finset D) ∈ blocks) →
      ({c, d, σ d} : Finset D) ∈ blocks → ∀ y, y ≠ c → y ≠ d → y ≠ σ d → σ y ≠ d ∧ σ y ≠ σ d := by
    intro c d σ hcd hσ hBd y hyc hyd hyσ
    obtain ⟨h1, h2, h3', hBy⟩ := hσ y hyc
    constructor
    · intro h
      have := eq_of_two_mem hlin hBy hBd hcd (by simp) (by simp) (by simp [h]) (by simp)
      have hy' : y ∈ ({c, d, σ d} : Finset D) := this ▸ by simp
      simp only [mem_insert, mem_singleton] at hy'
      rcases hy' with h' | h' | h' <;> contradiction
    · intro h
      have hσd := (hσ d (Ne.symm hcd)).2.1
      have := eq_of_two_mem hlin hBy hBd (hσ d (Ne.symm hcd)).1.symm (by simp) (by simp)
        (by simp [h]) (by simp)
      have hy' : y ∈ ({c, d, σ d} : Finset D) := this ▸ by simp
      simp only [mem_insert, mem_singleton] at hy'
      rcases hy' with h' | h' | h' <;> contradiction
  have hxb' : σb a = x := by
    obtain ⟨h1, h2, -, hB⟩ := hσb a hab
    have e := eq_of_two_mem hlin hB habx (Ne.symm hab) (by simp) (by simp) (by simp) (by simp)
    have hw : σb a ∈ ({a, b, x} : Finset D) := e ▸ by simp
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with hw | hw | hw
    · exact absurd hw h2
    · exact absurd hw h1
    · exact hw
  have hBba : ({b, a, σb a} : Finset D) ∈ blocks := (hσb a hab).2.2.2
  refine not_liftable_of_two_pencils hlin hab P (fun h => ((hmemP a).mp h).1 rfl)
    (fun h => ((hmemP b).mp h).2.1 rfl) σa σb (fun y hy => ?_) (fun y hy => ?_) ?_
  · obtain ⟨hya, hyb, hyx⟩ := (hmemP y).mp hy
    obtain ⟨h1, h2, h3', hB⟩ := hσa y hya
    obtain ⟨h4, h5⟩ := avoid a b hab hσa habx y hya hyb hyx
    exact ⟨(hmemP _).mpr ⟨h1, h4, h5⟩, h2, h3', hB⟩
  · obtain ⟨hya, hyb, hyx⟩ := (hmemP y).mp hy
    obtain ⟨h1, h2, h3', hB⟩ := hσb y hyb
    obtain ⟨h4, h5⟩ := avoid b a (Ne.symm hab) hσb hBba y hyb hya (by rw [hxb']; exact hyx)
    rw [hxb'] at h5
    exact ⟨(hmemP _).mpr ⟨h4, h1, h5⟩, h2, h3', hB⟩
  · have h3card : ({a, b, x} : Finset D).card = 3 :=
      card_eq_three.mpr ⟨a, b, x, hab, Ne.symm hxa, Ne.symm hxb, rfl⟩
    rw [hP, card_sdiff, inter_univ, card_univ, h3card]
    omega

namespace Circuit

variable {A : Type*} [DecidableEq A] [Nonempty D] {C : List (Gate (D ⊕ A))}

/-- **Two full pencils: the sharing floor is missed by at least two** (new). -/
theorem tCount_ge_of_two_pencils (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ p : D, ∃ B ∈ blocks, p ∈ B) (hC : Implements C (cczPhase blocks))
    {a b : D} (hab : a ≠ b) (P : Finset D) (ha : a ∉ P) (hb : b ∉ P) (σa σb : D → D)
    (hσa : ∀ y ∈ P, σa y ∈ P ∧ σa y ≠ y ∧ σa (σa y) = y ∧ ({a, y, σa y} : Finset D) ∈ blocks)
    (hσb : ∀ y ∈ P, σb y ∈ P ∧ σb y ≠ y ∧ σb (σb y) = y ∧ ({b, y, σb y} : Finset D) ∈ blocks)
    (hcard : P.card % 4 = 2) :
    2 * Fintype.card D + 3 ≤ tCount C :=
  tCount_ge_of_not_liftable hC (cczPhase_isPureCubic h3) (nondegenerate_of_linear h3 hlin hcov)
    (not_liftable_of_two_pencils hlin hab P ha hb σa σb hσa hσb hcard)

/-- **Steiner triple systems on `n ≡ 1 (mod 4)` qubits miss the sharing floor** (new). If the
blocks form a Steiner triple system on the `n` data qubits (three-element blocks, every pair of
qubits in exactly one block) with `n ≡ 1 (mod 4)`, every Hadamard-free `{CNOT, X, T}` circuit
with clean ancillas implementing `∏_B CCZ_B` exactly needs at least `2n + 3` `T` gates. -/
theorem steiner_tCount_ge (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hst : ∀ p q : D, p ≠ q → ∃ B ∈ blocks, p ∈ B ∧ q ∈ B) (hn : Fintype.card D % 4 = 1)
    (hn2 : 2 ≤ Fintype.card D) (hC : Implements C (cczPhase blocks)) :
    2 * Fintype.card D + 3 ≤ tCount C := by
  classical
  have hcov : ∀ p : D, ∃ B ∈ blocks, p ∈ B := by
    intro p
    obtain ⟨q, hq⟩ := Fintype.exists_ne_of_one_lt_card (by omega) p
    obtain ⟨B, hB, hpB, -⟩ := hst p q (Ne.symm hq)
    exact ⟨B, hB, hpB⟩
  exact tCount_ge_of_not_liftable hC (cczPhase_isPureCubic h3)
    (nondegenerate_of_linear h3 hlin hcov) (not_liftable_of_steiner h3 hlin hst hn hn2)

end Circuit

end TCount
