/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Direct.Programs

/-!
# Observables pulled back through private decisions

Each lane receives the whole measured word, acts on its own letter and drops the word. If the lanes
do nothing for all words that agree with the measured one outside a set `s`, then observables that
are trivial on `s` pull back to themselves, also if the lanes and the copying columns in `s` are
faulty.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open Network ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y : Type}

local notation "G₁" => polynomialAlphabet p

section

variable [Finite X] [DecidableEq Y]
  {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y} [Occupied L] [Occupied M]

/-- Observables on the first register pull back unchanged through the release of the second. -/
theorem release_pull (R : Matrix X X ℂ) : (release L M).pull R = R ⊗ₖ (1 : Matrix Y Y ℂ) := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨ι, _, K, hk, hr, h1⟩ := (release L M).pull_ops
  choose y hK using fun i => release_matrix L M (hk i)
  rw [hr]
  have hs (S : Matrix X X ℂ) : ∑ i, (K i)ᴴ * S * K i =
      S ⊗ₖ ∑ i, Matrix.single (y i) (y i) (1 : ℂ) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hK i, Matrix.mul_apply, Finset.sum_eq_single a']
    · rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · by_cases h : y i = b <;> by_cases h' : y i = b' <;>
          simp [selectRow, Matrix.single_apply, h, h']
      · intro c _ hc
        simp [selectRow, hc]
      simp
    · intro c _ hc
      simp [selectRow, hc]
    simp
  rw [hs]
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
  · ext a
    exact isEmptyElim a.1
  congr 1
  have h2 := hs 1
  simp only [Matrix.mul_one] at h2
  rw [h1] at h2
  ext b b'
  have h3 := congrFun (congrFun h2 (x, b)) (x, b')
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul] at h3
  rw [← h3, Matrix.one_apply, Matrix.one_apply]
  simp

end

section

variable [Fintype I] [DecidableEq I] [Nonempty I] [DecidableEq X] [DecidableEq Y]
  (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y) [Occupied L] [Occupied M]
  (f : Decision I X Y)

omit [Nonempty I] [DecidableEq X] in
theorem lane_pull [Finite X] [Finite Y] (i : I) (R : Matrix X X ℂ) (a b : X × Bundle I Y) :
    (decisionLane L M f i).pull R a b =
      if a.2 = b.2 then R (f i a.2.2 a.1) (f i a.2.2 b.1) else 0 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [decisionLane, Program.pull_seq, release_pull,
    (wait_line (applyPrivate L M f i) (reversible_line _ (moveData f i)) _).pull
      (forward_gram _)]
  rw [post_perm, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, fwd]
  rw [Finset.sum_eq_single (moveData f i a)]
  · simp only [ite_true, star_one, one_mul, Matrix.kroneckerMap_apply, Matrix.one_apply]
    change R (f i a.2.2 a.1) (f i b.2.2 b.1) * (if a.2 = b.2 then 1 else 0) = _
    by_cases h : a.2 = b.2 <;> simp [h]
  · intro c _ hc
    simp [hc]
  simp

/-- The records for which the lanes outside `s` do nothing, whatever the letters in `s` are. -/
def Idle (s : Finset I) (r : I → Y) : Prop :=
  ∀ w, Agrees s r w → ∀ i ∉ s, f i w = Equiv.refl _

/-- Pullbacks of observables trivial on `s` do not depend on lanes in `s`. -/
def LaneRule (s : Finset I) (K : Matrix (I → X) (I → X) ℂ →ₗ[ℂ]
    Matrix (I → X × Bundle I Y) (I → X × Bundle I Y) ℂ) : Prop :=
  ∀ x : I → Matrix X X ℂ, (∀ i ∈ s, x i = 1) →
    K (Matrix.piKronecker x) = Matrix.piKronecker fun i => (decisionLane L M f i).pull (x i)

/-- Columns outside `s` copy their letters; the others are arbitrary unital maps. -/
def ForkRule (s : Finset I) (K : Matrix (I → X × Bundle I Y) (I → X × Bundle I Y) ℂ →ₗ[ℂ]
    Matrix (I → X × Y) (I → X × Y) ℂ) : Prop :=
  ∃ E : I → Matrix (X × Bundle I Y) (X × Bundle I Y) ℂ →ₗ[ℂ] Matrix (X × Y) (X × Y) ℂ,
    (∀ i, E i 1 = 1) ∧ (∀ i ∉ s, ∀ z a b, E i z a b = z (a.1, identical I a.2)
      (b.1, identical I b.2)) ∧ ∀ z, K (Matrix.piKronecker z) = Matrix.piKronecker fun i => E i (z
          i)

omit [DecidableEq Y] in
theorem laneRule_pull (s : Finset I) : LaneRule L M f s (privateBank L M f).program.pull :=
  fun x _ => (Program.Batch.assemble_local _ (decision_time L M f)).pull x

omit [DecidableEq Y] in
theorem laneRule_hit {K} (h : (privateBank L M f).program.Hit K) :
    ∃ j, LaneRule L M f {j} K := by
  classical
  obtain ⟨j, F, hf, hK⟩ := (Program.Batch.assemble_local _ (decision_time L M f)).hit K h
  refine ⟨j, fun x hx => (hK x).trans ?_⟩
  congr 1
  funext i
  by_cases hi : i = j
  · rw [ite_eq_left hi, hi, hx j (mem_singleton_self j), hf.one, Program.pull_one]
  rw [ite_eq_right hi]

omit [DecidableEq X] in
theorem fork_pull [Finite X] [Finite Y] (z : Matrix (X × Bundle I Y) (X × Bundle I Y) ℂ)
    (a b : X × Y) :
    (forkColumn L M I).pull z a b = z (a.1, identical I a.2) (b.1, identical I b.2) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hg : (columnsOf fun z : X × Y => (z.1, identical I z.2))ᴴ *
      (columnsOf fun z : X × Y => (z.1, identical I z.2)) = 1 := by
    ext a b
    rw [post_map, Matrix.conjTranspose_apply, columnsOf, Matrix.of_apply, Matrix.one_apply]
    have : ((b.1, identical I b.2) = (a.1, identical I a.2)) ↔ a = b := by
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      have h2 := congrArg Prod.snd h
      exact Prod.ext (congrArg Prod.fst h).symm (congrArg Prod.fst h2).symm
    simp only [this]
    split <;> simp
  rw [(fork_line L M I).pull hg, post_map, Matrix.mul_apply,
    Finset.sum_eq_single (a.1, identical I a.2)]
  · simp [columnsOf]
  · intro c _ hc
    simp [columnsOf, hc]
  simp

theorem forkRule_pull [Finite X] [Finite Y] (s : Finset I) :
    ForkRule (X := X) (Y := Y) s (forkBank L M I).program.pull :=
  ⟨fun _ => (forkColumn L M I).pull, fun _ => Program.pull_one _,
    fun _ _ => fork_pull L M,
    (Program.Batch.assemble_local (fun _ : I => forkColumn L M I) fun _ => rfl).pull⟩

theorem forkRule_hit [Finite X] [Finite Y] {K} (h : (forkBank L M I).program.Hit K) :
    ∃ j, ForkRule (X := X) (Y := Y) {j} K := by
  obtain ⟨j, F, hf, hK⟩ := (Program.Batch.assemble_local (fun _ : I => forkColumn L M I)
    fun _ => rfl).hit K h
  refine ⟨j, fun i => if i = j then F else (forkColumn L M I).pull, fun i => ?_, ?_, fun z => ?_⟩
  · dsimp only
    split
    · exact hf.one
    exact Program.pull_one _
  · intro i hi z a b
    dsimp only
    rw [ite_eq_right (fun h => hi (mem_singleton.mpr h)), fork_pull]
  rw [hK]
  congr 1
  funext i
  by_cases hi : i = j
  · simp only [hi, ite_true]
  simp only [hi, ite_false]

end

section

variable [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] {f : Decision I X Y}

/-- One summand of a bank of lane observables, for one value of all records. -/
def cutLane (x : I → Matrix X X ℂ) (T : I → Bundle I Y) (i : I) : Matrix X X ℂ :=
  (x i).submatrix (f i (exchange T i).2) (f i (exchange T i).2)

theorem lanes_split (k : I → Matrix (X × Bundle I Y) (X × Bundle I Y) ℂ) (x : I → Matrix X X ℂ)
    (hk : ∀ i a b, k i a b = if a.2 = b.2 then x i (f i a.2.2 a.1) (f i a.2.2 b.1) else 0) :
    (Matrix.piKronecker k).submatrix handed handed =
      ∑ T : I → Bundle I Y, Matrix.piKronecker fun i =>
        cutLane (f := f) x T i ⊗ₖ Matrix.single (T i) (T i) (1 : ℂ) := by
  ext u v
  rw [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.piKronecker_apply]
  by_cases h : ∀ i, (u i).2 = (v i).2
  · rw [Finset.sum_eq_single fun i => (u i).2]
    · rw [Matrix.piKronecker_apply]
      refine prod_congr rfl fun i _ => ?_
      have h' : (handed u i).2 = (handed v i).2 := by
        refine Prod.ext ?_ (funext fun j => ?_)
        · have := congrArg Prod.fst (h i)
          exact this
        have := congrFun (congrArg Prod.snd (h j)) i
        exact this
      rw [hk, ite_eq_left h', Matrix.kroneckerMap_apply, ← h i, Matrix.single_apply_same, mul_one]
      rfl
    · intro T _ hT
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hT
      rw [Matrix.piKronecker_apply]
      refine prod_eq_zero (mem_univ i) ?_
      rw [Matrix.kroneckerMap_apply, Matrix.single_apply, ite_eq_right (fun h => hi h.1), mul_zero]
    simp
  rw [Finset.sum_eq_zero]
  · have : ∃ i, (handed u i).2 ≠ (handed v i).2 := by
      by_contra! hn
      refine h fun i => Prod.ext ?_ (funext fun j => ?_)
      · have := congrArg Prod.fst (hn i)
        exact this
      have := congrFun (congrArg Prod.snd (hn j)) i
      exact this
    obtain ⟨i, hi⟩ := this
    refine prod_eq_zero (mem_univ i) ?_
    rw [hk, ite_eq_right hi]
  intro T _
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [Matrix.piKronecker_apply]
  refine prod_eq_zero (mem_univ i) ?_
  rw [Matrix.kroneckerMap_apply, Matrix.single_apply,
    ite_eq_right (fun h => hi (h.1.symm.trans h.2)), mul_zero]

omit [Fintype Y] [DecidableEq Y] in
theorem tensor_total {Z W : Type} [Fintype Z] (g : I → Z → Matrix W W ℂ) :
    ∑ T : I → Z, Matrix.piKronecker (fun i => g i (T i)) = Matrix.piKronecker fun i => ∑ t, g i t :=
        by
  ext u v
  simp only [Matrix.sum_apply, Matrix.piKronecker_apply, Fintype.prod_sum]

variable [Fintype X] [DecidableEq X] [Nonempty I] {L : Layout (fieldPorts p) X}
  {M : Layout (fieldPorts p) Y} [Occupied L] [Occupied M] {s : Finset I}

/-- Private decisions that do nothing on the records of `B` leave the observables outside `s`
unchanged. -/
theorem feed_rule {F : Matrix (I → X) (I → X) ℂ →ₗ[ℂ]
      Matrix (I → X × Bundle I Y) (I → X × Bundle I Y) ℂ}
    {K : Matrix (I → X × Bundle I Y) (I → X × Bundle I Y) ℂ →ₗ[ℂ] Matrix (I → X × Y) (I → X × Y) ℂ}
    (hF : LaneRule L M f s F) (hK : ForkRule s K) {x : I → Matrix X X ℂ}
    (hx : ∀ i ∈ s, x i = 1) {B : Matrix (I → X × Y) J ℂ}
    (hB : ∀ u j, B u j ≠ 0 → Idle f s fun i => (u i).2) :
    K ((F (Matrix.piKronecker x)).submatrix handed handed) * B =
      Matrix.piKronecker (fun i => x i ⊗ₖ (1 : Matrix Y Y ℂ)) * B := by
  obtain ⟨E, h1, hc, hE⟩ := hK
  rw [hF x hx, lanes_split _ x fun i a b => lane_pull L M f i (x i) a b, map_sum]
  have hT : ∀ T : I → Bundle I Y, K (Matrix.piKronecker fun i =>
      cutLane (f := f) x T i ⊗ₖ Matrix.single (T i) (T i) (1 : ℂ)) * B =
        Matrix.piKronecker (fun i => E i (x i ⊗ₖ Matrix.single (T i) (T i) (1 : ℂ))) * B := by
    intro T
    rw [hE]
    ext u j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun v _ => ?_
    by_cases hb : B v j = 0
    · rw [hb, mul_zero, mul_zero]
    congr 1
    rw [Matrix.piKronecker_apply, Matrix.piKronecker_apply]
    by_cases ht : ∀ i ∉ s, T i = identical I (v i).2
    · refine prod_congr rfl fun i _ => ?_
      suffices h : cutLane (f := f) x T i = x i by rw [h]
      by_cases hi : i ∈ s
      · rw [cutLane, hx i hi, Matrix.submatrix_one_equiv]
      have : f i (exchange T i).2 = Equiv.refl _ := by
        refine hB v j hb _ (fun k hk => ?_) i hi
        change (v k).2 = (T k).2 i
        rw [ht k hk]
        rfl
      rw [cutLane, this]
      rfl
    push Not at ht
    obtain ⟨i, hi, hne⟩ := ht
    rw [prod_eq_zero (mem_univ i), prod_eq_zero (mem_univ i)]
    all_goals
      rw [hc i hi, Matrix.kroneckerMap_apply, Matrix.single_apply,
        ite_eq_right (fun h => hne h.2), mul_zero]
  rw [Matrix.sum_mul, sum_congr rfl fun T _ => hT T, ← Matrix.sum_mul,
    tensor_total fun i t => E i (x i ⊗ₖ Matrix.single t t (1 : ℂ))]
  congr 2
  funext i
  rw [← map_sum]
  have hs : ∑ t : Bundle I Y, x i ⊗ₖ Matrix.single t t (1 : ℂ) =
      x i ⊗ₖ (1 : Matrix (Bundle I Y) (Bundle I Y) ℂ) := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    congr 1
    rw [Matrix.one_apply]
    by_cases h : a.2 = b.2 <;> simp [Matrix.single_apply, h, ite_and]
  rw [hs]
  by_cases hi : i ∈ s
  · rw [hx i hi, Matrix.one_kronecker_one, h1, Matrix.one_kronecker_one]
  ext a b
  rw [hc i hi, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.one_apply]
  simp [identical, Prod.ext_iff, funext_iff]

variable (f)

/-- The rule for a whole feed-forward step. -/
def FeedRule (s : Finset I) (K : Matrix (I → X) (I → X) ℂ →ₗ[ℂ]
    Matrix (I → X × Y) (I → X × Y) ℂ) : Prop :=
  ∀ x : I → Matrix X X ℂ, (∀ i ∈ s, x i = 1) → ∀ B : Matrix (I → X × Y) J ℂ,
    (∀ u j, B u j ≠ 0 → Idle f s fun i => (u i).2) →
      K (Matrix.piKronecker x) * B = Matrix.piKronecker (fun i => x i ⊗ₖ (1 : Matrix Y Y ℂ)) * B

variable (L M)

theorem feed_pull_rule (s : Finset I) : FeedRule (J := J) f s (feed L M f).pull := by
  intro x hx B hB
  rw [feed, Program.pull_seq, Program.pull_route]
  exact feed_rule (laneRule_pull L M f s) (forkRule_pull L M s) hx hB

theorem feed_hit_rule {K} (h : (feed L M f).Hit K) : ∃ j, FeedRule (J := J) f {j} K := by
  rcases h.seq with ⟨F, hf, hK⟩ | ⟨F, hf, hK⟩
  · obtain ⟨j, hj⟩ := forkRule_hit L M hf
    refine ⟨j, fun x hx B hB => ?_⟩
    rw [hK, Program.pull_route]
    exact feed_rule (laneRule_pull L M f {j}) hj hx hB
  obtain ⟨F', hf', hr⟩ := hf.route
  obtain ⟨j, hj⟩ := laneRule_hit L M f hf'
  refine ⟨j, fun x hx B hB => ?_⟩
  rw [hK, hr]
  exact feed_rule hj (forkRule_pull L M {j}) hx hB

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine
