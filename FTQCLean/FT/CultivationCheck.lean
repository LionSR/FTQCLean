/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Distance
import FTQCLean.Stabilizer.Hilbert.GaugeFixing

/-!
# Checking a magic state with a transversal logical Clifford

Magic state cultivation (Gidney, Shutty and Jones) prepares a magic state in a small code and
then *checks* it: it measures a logical Clifford `M̄` of which the magic state is the `+1`
eigenstate (for `|T⟩ = T |+⟩` this is `H_XY = (X + Y)/√2`) and keeps the state only if the
outcome is `+1`. When `M̄` is implemented transversally by a Hermitian involution `M` (a product
of single-site unitaries), the check is compatible with the code distance: conjugation by `M`
does not enlarge the support of an operator.

We prove the fault-distance statement behind cultivation, for arbitrary (also coherent,
non-Pauli) faults. Run any sequence of checks, with any true outcomes, and of faults, all
supported on a set `S` of fewer than `d` sites, on a code state `ψ` of a code of distance `d`
which `M` preserves. If the true outcome of the last check is `+1`, the projection of the final
state onto the code space is a multiple of `P ψ`, `P = (1 + M)/2` (`Cultivation.run_postselect`):
postselecting on the trivial syndrome leaves exactly the checked logical state, with no logical
error. Faults that also flip reported outcomes are covered by repeating the last check: if the
last block of checks is fault free and not every outcome in it is misreported, the same holds
(`Cultivation.run_append_checks`), and with weight-one faults it suffices that the number of
faults and misreports is less than `d` and the last block has `d` checks
(`Cultivation.fault_distance`).

The proof keeps the operators of the run in the span of `A` and `A M` with `A` supported on
`S` (`Cultivation.checkSpan`), which is closed under products with operators on `S` and with
`M`. On code states such operators act as multiples of `1` and of `M`, by the definition of
the distance.

Source: C. Gidney, N. Shutty and C. Jones, *Magic state cultivation: growing T states as cheap
as CNOT gates*, arXiv:2409.17595 (2024), Sections 2 and 3; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World*, Definition 2.3.

## Main definitions

* `Cultivation.IsTransversalCheck`: a Hermitian involution whose conjugation preserves supports.
* `Cultivation.checkSpan`: the span of `A` and `A M` for `A` supported on `S`.
* `Cultivation.FaultsOn`, `Cultivation.FaultsIn`: faults supported on `S`, or in the check span.
* `Cultivation.Step`, `Cultivation.run`: a sequence of checks and faults and its operator.

## Main statements

* `Cultivation.run_mem_checkSpan`: the operator of a run lies in the check span.
* `Cultivation.run_postselect`: a run ending with a check of true outcome `+1` leaves `P ψ`.
* `Cultivation.run_append_checks`, `Cultivation.fault_distance`: misreported outcomes.
-/

open Matrix

namespace Cultivation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- A transversal check: a Hermitian involution `M` whose conjugation `A ↦ M A M` does not
enlarge supports (for instance a product of single-site Hermitian involutions). -/
structure IsTransversalCheck [∀ i, DecidableEq (X i)] (M : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Prop where
  herm : Mᴴ = M
  sq : M * M = 1
  conj_supp : ∀ (S : Finset ι) (A : Matrix (∀ i, X i) (∀ i, X i) ℂ), ManyBody.IsSupportedOn A S →
    ManyBody.IsSupportedOn (M * A * M) S

/-- The span of the operators `A` and `A M` with `A` supported on `S`. -/
noncomputable def checkSpan (M : Matrix (∀ i, X i) (∀ i, X i) ℂ) (S : Finset ι) :
    Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
  Submodule.span ℂ {B | ∃ A : Matrix (∀ i, X i) (∀ i, X i) ℂ, ManyBody.IsSupportedOn A S ∧
    (B = A ∨ B = A * M)}

variable {M : Matrix (∀ i, X i) (∀ i, X i) ℂ} {S : Finset ι}

theorem mem_checkSpan_of_isSupportedOn {A : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hA : ManyBody.IsSupportedOn A S) : A ∈ checkSpan M S :=
  Submodule.subset_span ⟨A, hA, Or.inl rfl⟩

theorem mul_mem_checkSpan_of_isSupportedOn {A : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hA : ManyBody.IsSupportedOn A S) : A * M ∈ checkSpan M S :=
  Submodule.subset_span ⟨A, hA, Or.inr rfl⟩

theorem self_mem_checkSpan : M ∈ checkSpan M S := by
  classical
  have h := mul_mem_checkSpan_of_isSupportedOn (M := M) (ManyBody.isSupportedOn_one S)
  rwa [Matrix.one_mul] at h

/-- The check span is closed under left multiplication by operators on `S`. -/
theorem isSupportedOn_mul_mem {A W : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hA : ManyBody.IsSupportedOn A
    S)
    (hW : W ∈ checkSpan M S) : A * W ∈ checkSpan M S := by
  induction hW using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨B', hB', rfl | rfl⟩ := hB
    · exact mem_checkSpan_of_isSupportedOn (hA.mul hB')
    · rw [← Matrix.mul_assoc]
      exact mul_mem_checkSpan_of_isSupportedOn (hA.mul hB')
  | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx

variable [∀ i, DecidableEq (X i)]

theorem one_mem_checkSpan : (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ) ∈ checkSpan M S :=
  mem_checkSpan_of_isSupportedOn (ManyBody.isSupportedOn_one S)

/-- The check span is closed under left multiplication by the check. -/
theorem check_mul_mem (hM : IsTransversalCheck M) {W : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hW : W ∈ checkSpan M S) : M * W ∈ checkSpan M S := by
  induction hW using Submodule.span_induction with
  | mem B hB =>
    rcases hB with ⟨A, hA, hBA | hBA⟩ <;> rw [hBA]
    · have h : M * A = M * A * M * M := by rw [Matrix.mul_assoc _ M M, hM.sq, Matrix.mul_one]
      rw [h]
      exact mul_mem_checkSpan_of_isSupportedOn (hM.conj_supp S A hA)
    · rw [← Matrix.mul_assoc]
      exact mem_checkSpan_of_isSupportedOn (hM.conj_supp S A hA)
  | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx

theorem proj_mul_mem (hM : IsTransversalCheck M) {W : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hW : W ∈ checkSpan M S) : GaugeFixing.proj M * W ∈ checkSpan M S := by
  rw [GaugeFixing.proj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hW (check_mul_mem hM hW))

theorem projNeg_mul_mem (hM : IsTransversalCheck M) {W : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hW : W ∈ checkSpan M S) : GaugeFixing.projNeg M * W ∈ checkSpan M S := by
  rw [GaugeFixing.projNeg, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hW (check_mul_mem hM hW))

/-- **The check span is an algebra**: it is closed under products. -/
theorem mul_mem (hM : IsTransversalCheck M) {W₁ W₂ : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hW₁ : W₁ ∈ checkSpan M S) (hW₂ : W₂ ∈ checkSpan M S) : W₁ * W₂ ∈ checkSpan M S := by
  induction hW₁ using Submodule.span_induction with
  | mem B hB =>
    rcases hB with ⟨A, hA, hBA | hBA⟩ <;> rw [hBA]
    · exact isSupportedOn_mul_mem hA hW₂
    · rw [Matrix.mul_assoc]
      exact isSupportedOn_mul_mem hA (check_mul_mem hM hW₂)
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

/-! ### Runs of checks and faults -/

/-- A step of a run: a check whose true outcome is `+1` (`true`) or `-1` (`false`), or a fault,
an arbitrary operator. -/
inductive Step (X : ι → Type*) [∀ i, Fintype (X i)]
  | check (b : Bool)
  | fault (A : Matrix (∀ i, X i) (∀ i, X i) ℂ)

/-- The operator of a step: the projector onto the true outcome of a check, or the fault. -/
noncomputable def Step.op (M : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Step X → Matrix (∀ i, X i) (∀ i, X i) ℂ
  | .check true => GaugeFixing.proj M
  | .check false => GaugeFixing.projNeg M
  | .fault A => A

/-- The operator of a run, in time order: the first step acts first. -/
noncomputable def run (M : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    List (Step X) → Matrix (∀ i, X i) (∀ i, X i) ℂ
  | [] => 1
  | s :: l => run M l * s.op M

theorem run_nil : run M ([] : List (Step X)) = 1 := rfl

theorem run_cons (s : Step X) (l : List (Step X)) : run M (s :: l) = run M l * s.op M := rfl

theorem run_append (l₁ l₂ : List (Step X)) : run M (l₁ ++ l₂) = run M l₂ * run M l₁ := by
  induction l₁ with
  | nil => rw [List.nil_append, run_nil, Matrix.mul_one]
  | cons s l ih => rw [List.cons_append, run_cons, run_cons, ih, Matrix.mul_assoc]

/-- All faults of the run are supported on `S`. -/
def FaultsOn (S : Finset ι) (l : List (Step X)) : Prop :=
  ∀ A, Step.fault A ∈ l → ManyBody.IsSupportedOn A S

/-- All faults of the run lie in the check span: an operator on `S`, or an operator on `S`
times the check. The second kind is a hook fault of a transversal check circuit, which applies
only part of `M` (`Cultivation.piKron_ite_mem_checkSpan`). -/
def FaultsIn (M : Matrix (∀ i, X i) (∀ i, X i) ℂ) (S : Finset ι) (l : List (Step X)) : Prop :=
  ∀ A, Step.fault A ∈ l → A ∈ checkSpan M S

omit [∀ i, DecidableEq (X i)] in
theorem FaultsOn.faultsIn {l : List (Step X)} (hl : FaultsOn S l) : FaultsIn M S l :=
  fun A hA => mem_checkSpan_of_isSupportedOn (hl A hA)

/-- The operator of a run with faults in the check span, followed by any `W` of the check span,
stays in the check span. -/
theorem mul_run_mem (hM : IsTransversalCheck M) :
    ∀ {l : List (Step X)}, FaultsIn M S l → ∀ {W : Matrix (∀ i, X i) (∀ i, X i) ℂ},
      W ∈ checkSpan M S → run M l * W ∈ checkSpan M S
  | [], _, W, hW => by rwa [run_nil, Matrix.one_mul]
  | s :: l, hl, W, hW => by
    rw [run_cons, Matrix.mul_assoc]
    refine mul_run_mem hM (fun A hA => hl A (List.mem_cons_of_mem _ hA)) ?_
    match s, hl with
    | .check true, _ => exact proj_mul_mem hM hW
    | .check false, _ => exact projNeg_mul_mem hM hW
    | .fault A, hl => exact mul_mem hM (hl A List.mem_cons_self) hW

/-- **The operator of a run lies in the check span.** -/
theorem run_mem_checkSpan (hM : IsTransversalCheck M) {l : List (Step X)}
    (hl : FaultsIn M S l) : run M l ∈ checkSpan M S := by
  have h := mul_run_mem hM hl (one_mem_checkSpan (M := M) (S := S))
  rwa [Matrix.mul_one] at h

/-! ### Postselection on the code space -/

variable {Q : QCode (∀ i, X i)}

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
private theorem star_mulVec_dotProduct_of_herm {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : Aᴴ = A) (φ χ : n → ℂ) :
    star (A *ᵥ φ) ⬝ᵥ χ = star φ ⬝ᵥ (A *ᵥ χ) := by
  rw [Matrix.star_mulVec, dotProduct_mulVec, hA]

/-- On code states, the operators of the check span followed by the check projector act as
multiples of `P`. -/
theorem proj_mul_postselect (hM : IsTransversalCheck M) (hMQ : ∀ ψ ∈ Q, M *ᵥ ψ ∈ Q)
    (hdet : QCode.Detects Q (ManyBody.supportedOperators X S)) {W : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hW : W ∈ checkSpan M S) {ψ : (∀ i, X i) → ℂ} (hψ : ψ ∈ Q) :
    ∃ c : ℂ, ∀ φ ∈ Q, star φ ⬝ᵥ ((GaugeFixing.proj M * W) *ᵥ ψ) =
      c * (star φ ⬝ᵥ (GaugeFixing.proj M *ᵥ ψ)) := by
  have hPQ : ∀ φ ∈ Q, GaugeFixing.proj M *ᵥ φ ∈ Q := fun φ hφ => by
    rw [GaugeFixing.proj, smul_mulVec, add_mulVec, one_mulVec]
    exact Q.smul_mem _ (Q.add_mem hφ (hMQ φ hφ))
  have hP := GaugeFixing.conjTranspose_proj hM.herm
  -- move `P` to the bra
  have hmove : ∀ (V : Matrix (∀ i, X i) (∀ i, X i) ℂ) (φ χ : (∀ i, X i) → ℂ),
      star φ ⬝ᵥ ((GaugeFixing.proj M * V) *ᵥ χ) =
        star (GaugeFixing.proj M *ᵥ φ) ⬝ᵥ (V *ᵥ χ) := fun V φ χ => by
    rw [← mulVec_mulVec, ← star_dotProduct_conjTranspose_mulVec_eq, hP]
  induction hW using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨A, hA, rfl | rfl⟩ := hB
    · obtain ⟨c, hc⟩ := hdet hA
      refine ⟨c, fun φ hφ => ?_⟩
      rw [hmove, hc _ (hPQ φ hφ) ψ hψ, star_mulVec_dotProduct_of_herm hP]
    · obtain ⟨c, hc⟩ := hdet hA
      refine ⟨c, fun φ hφ => ?_⟩
      rw [hmove, ← mulVec_mulVec, hc _ (hPQ φ hφ) _ (hMQ ψ hψ),
        ← star_mulVec_dotProduct_of_herm hM.herm, mulVec_mulVec, GaugeFixing.mul_proj hM.sq,
        star_mulVec_dotProduct_of_herm hP]
  | zero => exact ⟨0, fun φ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    refine ⟨c + c', fun φ hφ => ?_⟩
    rw [Matrix.mul_add, add_mulVec, dotProduct_add, hc φ hφ, hc' φ hφ, add_mul]
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨a * c, fun φ hφ => ?_⟩
    rw [Matrix.mul_smul, smul_mulVec, dotProduct_smul, hc φ hφ, smul_eq_mul, mul_assoc]

/-- **Cultivation checks have fault distance `d`.** Let `M` be a transversal check preserving a
code `Q` of distance at least `d`, and run any sequence of checks (with any true outcomes) and
faults supported on fewer than `d` sites (or such operators times `M`, hook faults) on a code
state `ψ`. If the true outcome of a final check is `+1`, the projection of the final state onto
the code space is a multiple of `P ψ`: postselecting on the trivial syndrome leaves the checked
logical state exactly. -/
theorem run_postselect {d : ℕ} (hM : IsTransversalCheck M) (hMQ : ∀ ψ ∈ Q, M *ᵥ ψ ∈ Q)
    (hQ : QCode.DistGE Q d) (hS : S.card < d) {l : List (Step X)} (hl : FaultsIn M S l)
    {ψ : (∀ i, X i) → ℂ} (hψ : ψ ∈ Q) :
    ∃ c : ℂ, ∀ φ ∈ Q, star φ ⬝ᵥ (run M (l ++ [.check true]) *ᵥ ψ) =
      c * (star φ ⬝ᵥ (GaugeFixing.proj M *ᵥ ψ)) := by
  rw [run_append, run_cons, run_nil, Matrix.one_mul]
  exact proj_mul_postselect hM hMQ (hQ S hS) (run_mem_checkSpan hM hl) hψ

/-! ### Misreported outcomes -/

theorem proj_mul_projNeg (hM : IsTransversalCheck M) :
    GaugeFixing.proj M * GaugeFixing.projNeg M = 0 := by
  rw [GaugeFixing.proj, GaugeFixing.projNeg, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hM.sq]
  simp

theorem projNeg_mul_proj (hM : IsTransversalCheck M) :
    GaugeFixing.projNeg M * GaugeFixing.proj M = 0 := by
  rw [GaugeFixing.proj, GaugeFixing.projNeg, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hM.sq]
  simp [add_comm]

theorem projNeg_mul_self (hM : IsTransversalCheck M) :
    GaugeFixing.projNeg M * GaugeFixing.projNeg M = GaugeFixing.projNeg M := by
  have h := GaugeFixing.proj_mul_self (g := -M) (by rw [neg_mul_neg, hM.sq])
  simpa [GaugeFixing.proj, GaugeFixing.projNeg, sub_eq_add_neg] using h

/-- Checks whose true outcomes are all `-1` multiply to `1` or to `1 - P`. -/
theorem run_checks_of_forall_false (hM : IsTransversalCheck M) :
    ∀ {bs : List Bool}, true ∉ bs →
      run M (bs.map (Step.check (X := X))) = 1 ∨
        run M (bs.map (Step.check (X := X))) = GaugeFixing.projNeg M
  | [], _ => Or.inl rfl
  | b :: bs, h => by
    have hb : b = false := by simpa using fun hb : b = true => h (hb ▸ List.mem_cons_self)
    subst hb
    rw [List.map_cons, run_cons]
    rcases run_checks_of_forall_false hM (bs := bs) (fun h' => h (List.mem_cons_of_mem _ h'))
      with h1 | h1
    · rw [h1, Matrix.one_mul]
      exact Or.inr rfl
    · rw [h1]
      exact Or.inr (projNeg_mul_self hM)

/-- **A block of fault-free checks with one true outcome `+1`** multiplies to `P` or to `0`:
mixed true outcomes have probability zero. -/
theorem run_checks_of_mem (hM : IsTransversalCheck M) :
    ∀ {bs : List Bool}, true ∈ bs →
      run M (bs.map (Step.check (X := X))) = GaugeFixing.proj M ∨
        run M (bs.map (Step.check (X := X))) = 0
  | [], h => absurd h List.not_mem_nil
  | b :: bs, h => by
    rw [List.map_cons, run_cons]
    by_cases hbs : true ∈ bs
    · rcases run_checks_of_mem hM hbs with h1 | h1 <;> rw [h1]
      · cases b
        · exact Or.inr (proj_mul_projNeg hM)
        · exact Or.inl (GaugeFixing.proj_mul_self hM.sq)
      · exact Or.inr (Matrix.zero_mul _)
    · have hb : b = true := by
        rcases List.mem_cons.1 h with h | h
        · exact h.symm
        · exact absurd h hbs
      subst hb
      rcases run_checks_of_forall_false hM hbs with h1 | h1 <;> rw [h1]
      · exact Or.inl (Matrix.one_mul _)
      · exact Or.inr (projNeg_mul_proj hM)

/-- **Postselection after a final block of checks**: if the last block of checks is fault free
and the true outcome of at least one of them is `+1` (not all are misreported), the projection
of the final state onto the code space is a multiple of `P ψ`. -/
theorem run_append_checks {d : ℕ} (hM : IsTransversalCheck M) (hMQ : ∀ ψ ∈ Q, M *ᵥ ψ ∈ Q)
    (hQ : QCode.DistGE Q d) (hS : S.card < d) {l : List (Step X)} (hl : FaultsIn M S l)
    {bs : List Bool} (hbs : true ∈ bs) {ψ : (∀ i, X i) → ℂ} (hψ : ψ ∈ Q) :
    ∃ c : ℂ, ∀ φ ∈ Q, star φ ⬝ᵥ (run M (l ++ bs.map Step.check) *ᵥ ψ) =
      c * (star φ ⬝ᵥ (GaugeFixing.proj M *ᵥ ψ)) := by
  rw [run_append]
  rcases run_checks_of_mem hM hbs with h | h <;> rw [h]
  · exact proj_mul_postselect hM hMQ (hQ S hS) (run_mem_checkSpan hM hl) hψ
  · exact ⟨0, fun φ _ => by simp⟩

/-- The number of faults of a run: the fault steps. -/
def numFaults : List (Step X) → ℕ
  | [] => 0
  | .check _ :: l => numFaults l
  | .fault _ :: l => numFaults l + 1

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (X i)] in
/-- Weight-one faults of a run lie on a set of at most as many sites as there are faults. -/
theorem exists_faultsOn_card_le :
    ∀ {l : List (Step X)}, (∀ A, Step.fault A ∈ l → ∃ i, ManyBody.IsSupportedOn A {i}) →
      ∃ S : Finset ι, S.card ≤ numFaults l ∧ FaultsOn S l
  | [], _ => ⟨∅, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | .check b :: l, h => by
    obtain ⟨S, hS, hl⟩ := exists_faultsOn_card_le (l := l) fun A hA =>
      h A (List.mem_cons_of_mem _ hA)
    refine ⟨S, hS, fun A hA => ?_⟩
    rcases List.mem_cons.1 hA with h' | h'
    · cases h'
    · exact hl A h'
  | .fault B :: l, h => by
    obtain ⟨S, hS, hl⟩ := exists_faultsOn_card_le (l := l) fun A hA =>
      h A (List.mem_cons_of_mem _ hA)
    classical
    obtain ⟨i, hi⟩ := h B List.mem_cons_self
    refine ⟨insert i S, (Finset.card_insert_le _ _).trans (by simp [numFaults, hS]), ?_⟩
    intro A hA
    rcases List.mem_cons.1 hA with h' | h'
    · cases h'
      exact hi.mono (by simp)
    · exact (hl A h').mono (Finset.subset_insert _ _)

/-- **Fault distance of repeated cultivation checks.** With weight-one faults before a final
block of at least `d` fault-free checks, if the number of faults plus the number of misreported
final outcomes is less than `d`, the projection of the final state onto the code space is a
multiple of `P ψ`. -/
theorem fault_distance {d : ℕ} (hM : IsTransversalCheck M) (hMQ : ∀ ψ ∈ Q, M *ᵥ ψ ∈ Q)
    (hQ : QCode.DistGE Q d) {l : List (Step X)}
    (hl : ∀ A, Step.fault A ∈ l → ∃ i, ManyBody.IsSupportedOn A {i}) {bs : List Bool}
    (hlen : d ≤ bs.length) (hf : numFaults l + bs.count false < d) {ψ : (∀ i, X i) → ℂ}
    (hψ : ψ ∈ Q) :
    ∃ c : ℂ, ∀ φ ∈ Q, star φ ⬝ᵥ (run M (l ++ bs.map Step.check) *ᵥ ψ) =
      c * (star φ ⬝ᵥ (GaugeFixing.proj M *ᵥ ψ)) := by
  obtain ⟨S, hS, hSl⟩ := exists_faultsOn_card_le hl
  have hbs : true ∈ bs := by
    by_contra h
    have hc : bs.count false = bs.length := by
      rw [List.count_eq_length]
      intro b hb
      cases b
      · rfl
      · exact absurd hb h
    omega
  exact run_append_checks hM hMQ hQ (by omega) hSl.faultsIn hbs hψ

end Cultivation
