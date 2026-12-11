/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillTower
import FTQCLean.FT.Assumptions.NoiseModels

/-!
# Post-selected towers with a location type per level

`FTQCLean.FT.KnillTower` builds Knill's post-selected tower with the same location type `L` at
every level, as in a `C4`-only scheme. Knill's `C4/C6` scheme is not homogeneous: the level-`1`
gadget is a `C4` gadget on four qubits, and every higher level is a `C6` gadget on three *pairs*
of qubits, each pair being one block of the level below (Gottesman, Section 16.1, titled only;
book lines L8921, L13867, L15313). This file generalizes the tower to a location type `Lev n` for
the top gadget of level `n + 1`.

## Model

* `KnillHTower.Path Lev n`: the physical locations of a level-`n` tower: `Path Lev 0` is a single
  location, `Path Lev (n + 1) = Lev n × Path Lev n` (a location of the top gadget, then a physical
  location of the level-`n` tower implementing it).
* `KnillHTower.Rules Lev d n`: a post-selection rule (`KnillTower.Rule`) at every node of the
  tower.
* `KnillHTower.outcome n R Φ`: the outcome on the physical fault set `Φ`, with the recursion of
  `KnillTower.outcome`: a level-`(n + 1)` run is rejected if a sub-tower is rejected, and otherwise
  its top rule sees as faulty exactly the locations whose sub-tower was accepted with an error.
  `FTQCLean.FT.KnillConcatSemantics` proves that the hierarchical decoder of concatenated `C4/C6`
  error-detecting teleportation satisfies this recursion.
* `KnillHTower.step n k F`: the witness sets of level `n + 1` obtained by choosing `k` locations of
  the top gadget and a member of `F` below each of them; `KnillHTower.mal` iterates it.

## Main results

* `KnillHTower.exists_step`: `k` sub-towers each containing a witness give a witness of
  `step n k F`; `KnillHTower.sum_step_le`: its weight is at most `(|Lev n|.choose k) b ^ k`.
* `KnillHTower.exists_mal_of_bad`, `KnillHTower.nonempty_of_ne_good`: an accepted error contains
  a malignant set; a run that is not accepted and correct has a faulty location.
* `KnillHTower.sum_mal_le`: the malignant sets weigh at most `hbound`, `B_0 = q`,
  `B_{n+1} = (|Lev n|.choose d) B_n ^ d`.
* `KnillHTower.prob_le_of_witness`: the union bound for faults on physical locations mapped to
  positions (`pos`), with the total rate at a position at most `P`.

## Restrictions

The tower is post-selected and abstract (rules on sets of locations); its link to circuit
semantics is in `FTQCLean.FT.KnillConcatSemantics`.
-/

open Finset

universe u

namespace KnillHTower

/-! ### Paths and towers of rules -/

/-- The physical locations of a level-`n` tower whose top gadget at level `k + 1` has the location
type `Lev k`. -/
def Path (Lev : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Lev n × Path Lev n

variable {Lev : ℕ → Type u}

instance instFintypePath [∀ n, Fintype (Lev n)] : ∀ n, Fintype (Path Lev n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => letI := instFintypePath n
    inferInstanceAs (Fintype (Lev n × Path Lev n))

instance instDecidableEqPath [∀ n, DecidableEq (Lev n)] : ∀ n, DecidableEq (Path Lev n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 => letI := instDecidableEqPath n
    inferInstanceAs (DecidableEq (Lev n × Path Lev n))

instance : Unique (Path Lev 0) := inferInstanceAs (Unique PUnit)

/-- The path through the location `x` of the top gadget, then the path `π` below it. -/
def cons {n : ℕ} (x : Lev n) (π : Path Lev n) : Path Lev (n + 1) := (x, π)

/-- The top location of a path. -/
def head {n : ℕ} (π : Path Lev (n + 1)) : Lev n := π.1

/-- The path below the top location. -/
def tail {n : ℕ} (π : Path Lev (n + 1)) : Path Lev n := π.2

@[simp] theorem head_cons {n : ℕ} (x : Lev n) (π : Path Lev n) : head (cons x π) = x := rfl

@[simp] theorem tail_cons {n : ℕ} (x : Lev n) (π : Path Lev n) : tail (cons x π) = π := rfl

@[simp] theorem cons_head_tail {n : ℕ} (π : Path Lev (n + 1)) : cons (head π) (tail π) = π := rfl

theorem cons_injective {n : ℕ} (x : Lev n) : Function.Injective (cons (Lev := Lev) x) :=
  fun _ _ h => congrArg tail h

/-- The embedding of the paths below `x`. -/
def consEmb {n : ℕ} (x : Lev n) : Path Lev n ↪ Path Lev (n + 1) :=
  ⟨cons x, cons_injective x⟩

/-- **The rules of a tower of level `n`**: at level `n + 1`, the post-selection rule of the top
gadget (on the locations `Lev n`) and, for each of its locations, the rules of the level-`n` tower
implementing it. -/
def Rules (Lev : ℕ → Type u) (d : ℕ) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => KnillTower.Rule (Lev n) d × (Lev n → Rules Lev d n)

variable [∀ n, Fintype (Lev n)] [∀ n, DecidableEq (Lev n)] {d : ℕ}

/-- The physical fault set below the location `x` of the top gadget. -/
def sub {n : ℕ} (x : Lev n) (Φ : Finset (Path Lev (n + 1))) : Finset (Path Lev n) :=
  univ.filter fun π => cons x π ∈ Φ

theorem mem_sub {n : ℕ} {x : Lev n} {Φ : Finset (Path Lev (n + 1))} {π : Path Lev n} :
    π ∈ sub x Φ ↔ cons x π ∈ Φ := by
  simp [sub]

/-- **The outcome of the level-`n` tower** on the physical fault set `Φ`: a physical location is
bad when faulty; a level-`(n + 1)` run is rejected when a sub-tower is rejected, and otherwise the
top rule decides on the set of its locations whose sub-tower was accepted with an error. -/
def outcome : (n : ℕ) → Rules Lev d n → Finset (Path Lev n) → AncillaFactory.Outcome
  | 0, _, Φ => if Φ.Nonempty then some false else some true
  | n + 1, R, Φ =>
    if ∃ x, outcome n (R.2 x) (sub x Φ) = none then none
    else R.1.decide (univ.filter fun x => outcome n (R.2 x) (sub x Φ) = some false)

theorem outcome_zero (R : Rules Lev d 0) (Φ : Finset (Path Lev 0)) :
    outcome 0 R Φ = if Φ.Nonempty then some false else some true := rfl

theorem outcome_succ {n : ℕ} (R : Rules Lev d (n + 1)) (Φ : Finset (Path Lev (n + 1))) :
    outcome (n + 1) R Φ = if ∃ x, outcome n (R.2 x) (sub x Φ) = none then none
      else R.1.decide (univ.filter fun x => outcome n (R.2 x) (sub x Φ) = some false) := rfl

/-! ### Witness sets -/

/-- Glue witness sets chosen below the locations of `S` into a set of physical locations. -/
def glue {n : ℕ} (S : Finset (Lev n)) (f : (x : Lev n) → x ∈ S → Finset (Path Lev n)) :
    Finset (Path Lev (n + 1)) :=
  S.attach.biUnion fun x => (f x.val x.property).map (consEmb x.val)

/-- **The witness sets of level `n + 1` from those of level `n`**: choose `k` locations of the top
gadget and a member of `F` below each of them. -/
def step (n k : ℕ) (F : Finset (Finset (Path Lev n))) : Finset (Finset (Path Lev (n + 1))) :=
  (univ.powersetCard k).biUnion fun S => (S.pi fun _ => F).image (glue S)

/-- **Witnesses below `k` locations give a witness of `step n k F`.** -/
theorem exists_step {n k : ℕ} {F : Finset (Finset (Path Lev n))} {Φ : Finset (Path Lev (n + 1))}
    {T : Finset (Lev n)} (hT : k ≤ #T) (hw : ∀ x ∈ T, ∃ W ∈ F, W ⊆ sub x Φ) :
    ∃ W ∈ step n k F, W ⊆ Φ := by
  obtain ⟨S, hST, hS⟩ := exists_subset_card_eq hT
  have hx : ∀ x ∈ S, ∃ W ∈ F, W ⊆ sub x Φ := fun x hx => hw x (hST hx)
  choose f hf hfΦ using hx
  refine ⟨glue S f, ?_, ?_⟩
  · simp only [step, mem_biUnion, mem_powersetCard, mem_image]
    exact ⟨S, ⟨subset_univ _, hS⟩, f, mem_pi.2 fun x hx => hf x hx, rfl⟩
  · intro π hπ
    simp only [glue, mem_biUnion, mem_attach, true_and, mem_map] at hπ
    obtain ⟨⟨x, hx⟩, π', hπ', rfl⟩ := hπ
    exact mem_sub.1 (hfΦ x hx hπ')

/-- **The weight of `step n k F`**: if the members of `F` weigh at most `b` below every location,
then the members of `step n k F` weigh at most `(|Lev n|.choose k) b ^ k`. -/
theorem sum_step_le {n k : ℕ} {F : Finset (Finset (Path Lev n))} (p : Path Lev (n + 1) → ℝ)
    (hp0 : ∀ π, 0 ≤ p π) {b : ℝ}
    (hb : ∀ x : Lev n, ∑ W ∈ F, ∏ π ∈ W, p (cons x π) ≤ b) :
    ∑ W ∈ step n k F, ∏ π ∈ W, p π ≤ (Fintype.card (Lev n)).choose k * b ^ k := by
  have hdisj : ∀ (S : Finset (Lev n)) (f : (x : Lev n) → x ∈ S → Finset (Path Lev n)),
      (S.attach : Set {x // x ∈ S}).PairwiseDisjoint
        fun x => (f x.val x.property).map (consEmb x.val) := by
    intro S f x _ y _ hxy
    refine disjoint_left.2 fun π hπx hπy => hxy ?_
    obtain ⟨π₁, -, rfl⟩ := mem_map.1 hπx
    obtain ⟨π₂, -, h⟩ := mem_map.1 hπy
    exact Subtype.ext (congrArg head h).symm
  have hS : ∀ S ∈ univ.powersetCard k, ∑ W ∈ (S.pi fun _ => F).image (glue S),
      ∏ π ∈ W, p π ≤ b ^ k := by
    intro S hS
    rw [mem_powersetCard] at hS
    refine (sum_image_le_sum_of_nonneg _ _ _ fun W => prod_nonneg fun π _ => hp0 π).trans ?_
    simp_rw [glue, prod_biUnion (hdisj S _), prod_map]
    rw [← prod_sum (s := S) (t := fun _ => F) (f := fun x W => ∏ π ∈ W, p (consEmb x π))]
    calc ∏ x ∈ S, ∑ W ∈ F, ∏ π ∈ W, p (consEmb x π) ≤ ∏ _x ∈ S, b :=
          prod_le_prod₀ (fun x _ => sum_nonneg fun W _ => prod_nonneg fun π _ => hp0 _)
            fun x _ => hb x
      _ = b ^ k := by rw [prod_const, hS.2]
  calc ∑ W ∈ step n k F, ∏ π ∈ W, p π
      ≤ ∑ S ∈ univ.powersetCard k, ∑ W ∈ (S.pi fun _ => F).image (glue S), ∏ π ∈ W, p π :=
        sum_biUnion_le_sum_of_nonneg _ _ _ fun W => prod_nonneg fun π _ => hp0 π
    _ ≤ ∑ _S ∈ univ.powersetCard k, b ^ k := sum_le_sum hS
    _ = (Fintype.card (Lev n)).choose k * b ^ k := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

/-- The weight of a union of witness families is at most the sum of their weights. -/
theorem sum_union_le_add {α : Type*} [DecidableEq α] {s t : Finset (Finset α)} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) :
    ∑ W ∈ s ∪ t, ∏ a ∈ W, f a ≤ ∑ W ∈ s, ∏ a ∈ W, f a + ∑ W ∈ t, ∏ a ∈ W, f a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun W _ => prod_nonneg fun a _ => hf a)

omit [∀ n, DecidableEq (Lev n)] in
/-- The single witness set of a level-`0` tower: its location. -/
theorem exists_univ_of_nonempty {Φ : Finset (Path Lev 0)} (hΦ : Φ.Nonempty) :
    ∃ W ∈ ({univ} : Finset (Finset (Path Lev 0))), W ⊆ Φ := by
  refine ⟨univ, mem_singleton_self _, fun π _ => ?_⟩
  obtain ⟨π', hπ'⟩ := hΦ
  rwa [Subsingleton.elim π π']

omit [∀ n, DecidableEq (Lev n)] in
/-- The weight of the single witness set of a level-`0` tower. -/
theorem sum_univ_le (p : Path Lev 0 → ℝ) {q : ℝ} (hpq : ∀ π, p π ≤ q) :
    ∑ W ∈ ({univ} : Finset (Finset (Path Lev 0))), ∏ π ∈ W, p π ≤ q := by
  rw [sum_singleton, Fintype.prod_eq_single (default : Path Lev 0)
    fun π hπ => absurd (Subsingleton.elim _ _) hπ]
  exact hpq _

/-! ### Malignant sets -/

/-- **The malignant sets of a level-`n` tower**: the single location at level `0`; at level
`n + 1`, `d` locations of the top gadget with a malignant set below each. -/
def mal (Lev : ℕ → Type u) [∀ n, Fintype (Lev n)] [∀ n, DecidableEq (Lev n)] (d : ℕ) :
    (n : ℕ) → Finset (Finset (Path Lev n))
  | 0 => {univ}
  | n + 1 => step n d (mal Lev d n)

/-- **An accepted error of the level-`n` tower contains a malignant set.** -/
theorem exists_mal_of_bad : ∀ (n : ℕ) (R : Rules Lev d n) (Φ : Finset (Path Lev n)),
    outcome n R Φ = some false → ∃ W ∈ mal Lev d n, W ⊆ Φ
  | 0, _, Φ, h => by
    by_cases hΦ : Φ.Nonempty
    · exact exists_univ_of_nonempty hΦ
    · simp [outcome, hΦ] at h
  | n + 1, R, Φ, h => by
    rw [outcome_succ] at h
    split_ifs at h with hrej
    exact exists_step ((R.1).bad _ h) fun x hx =>
      exists_mal_of_bad n (R.2 x) (sub x Φ) (by simpa using hx)

/-- **A run of the tower that is not accepted and correct has a faulty physical location.** -/
theorem nonempty_of_ne_good (hd : 0 < d) : ∀ (n : ℕ) (R : Rules Lev d n)
    (Φ : Finset (Path Lev n)), outcome n R Φ ≠ some true → Φ.Nonempty
  | 0, _, Φ, h => by
    by_contra hΦ
    simp [outcome, hΦ] at h
  | n + 1, R, Φ, h => by
    have hsub : ∀ x, outcome n (R.2 x) (sub x Φ) ≠ some true → Φ.Nonempty := by
      intro x hx
      obtain ⟨π, hπ⟩ := nonempty_of_ne_good hd n (R.2 x) (sub x Φ) hx
      exact ⟨_, mem_sub.1 hπ⟩
    rw [outcome_succ] at h
    split_ifs at h with hrej
    · obtain ⟨x, hx⟩ := hrej
      exact hsub x (by rw [hx]; simp)
    · set B := univ.filter fun x => outcome n (R.2 x) (sub x Φ) = some false
      have hBne : B.Nonempty := by
        cases hdec : (R.1).decide B with
        | none => exact (R.1).rej B hdec
        | some b =>
          cases b with
          | false =>
            have := (R.1).bad B hdec
            exact card_pos.1 (by omega)
          | true => exact absurd hdec h
      obtain ⟨x, hx⟩ := hBne
      exact hsub x (by rw [(mem_filter.1 hx).2]; simp)

/-- The bound on the weight of the malignant sets: `B_0 = q`,
`B_{n+1} = (|Lev n|.choose d) B_n ^ d`. -/
def hbound (Lev : ℕ → Type u) [∀ n, Fintype (Lev n)] (d : ℕ) (q : ℝ) : ℕ → ℝ
  | 0 => q
  | n + 1 => (Fintype.card (Lev n)).choose d * hbound Lev d q n ^ d

omit [∀ n, DecidableEq (Lev n)] in
theorem hbound_nonneg {q : ℝ} (hq : 0 ≤ q) : ∀ n, 0 ≤ hbound Lev d q n
  | 0 => hq
  | n + 1 => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hbound_nonneg hq n) d)

/-- **The weight of the malignant sets**: with rates between `0` and `q`, the malignant sets of a
level-`n` tower weigh at most `B_n`. -/
theorem sum_mal_le {q : ℝ} : ∀ (n : ℕ) (p : Path Lev n → ℝ), (∀ π, 0 ≤ p π) → (∀ π, p π ≤ q) →
    ∑ W ∈ mal Lev d n, ∏ π ∈ W, p π ≤ hbound Lev d q n
  | 0, p, _, hpq => sum_univ_le p hpq
  | n + 1, p, hp0, hpq =>
    sum_step_le p hp0 fun x =>
      sum_mal_le n (fun π => p (cons x π)) (fun _ => hp0 _) fun _ => hpq _

/-! ### Faults on physical locations mapped to positions -/

section Witness

variable {Ev Pos : Type*} [Fintype Ev] [DecidableEq Ev] [DecidableEq Pos]

/-- **The union bound for faults at positions.** The physical locations `Ev` sit at positions
`pos e`, the faults are local stochastic with rates `π`, and the locations at any one position
have total rate at most `P`. If every fault path of the event `E` hits all positions of a member of
`𝒲`, then `E` has probability at most `∑ W ∈ 𝒲, P ^ #W`. -/
theorem prob_le_of_witness {w : Finset Ev → ℝ} {π : Ev → ℝ} (hw : IsLocalStochastic w π)
    (pos : Ev → Pos) {P : ℝ} (hP0 : 0 ≤ P) (hP : ∀ x, ∑ e with pos e = x, π e ≤ P)
    (𝒲 : Finset (Finset Pos)) (E : Finset Ev → Prop) [DecidablePred E]
    (hE : ∀ Ψ, E Ψ → ∃ W ∈ 𝒲, W ⊆ Ψ.image pos) :
    ∑ Ψ with E Ψ, w Ψ ≤ ∑ W ∈ 𝒲, P ^ #W := by
  have himg : ∀ Ψ : Finset Ev, eventFaultPath (fun e => {pos e}) Ψ = Ψ.image pos := by
    intro Ψ
    ext x
    simp [eventFaultPath, mem_biUnion, eq_comm]
  calc ∑ Ψ with E Ψ, w Ψ
      ≤ ∑ Ψ ∈ 𝒲.biUnion (fun W => univ.filter fun Ψ => W ⊆ Ψ.image pos), w Ψ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Ψ hΨ => ?_) fun Ψ _ _ => hw.nonneg Ψ
        obtain ⟨W, hW, hWΨ⟩ := hE Ψ (mem_filter.1 hΨ).2
        exact mem_biUnion.2 ⟨W, hW, mem_filter.2 ⟨mem_univ _, hWΨ⟩⟩
    _ ≤ ∑ W ∈ 𝒲, ∑ Ψ with W ⊆ Ψ.image pos, w Ψ :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hw.nonneg
    _ ≤ ∑ W ∈ 𝒲, P ^ #W := by
        refine sum_le_sum fun W _ => ?_
        have h := hw.sum_superset_eventFaultPath_le (fun e => {pos e}) (m := 1)
          (fun e => by simp) hP0 (fun x => by simpa [eq_comm] using hP x) W (j := #W)
          (by omega)
        simpa only [himg] using h

end Witness

end KnillHTower
