/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PermutationCat.Pairs
import FTQCLean.FT.Noise.Models.AmplitudeChoice

/-!
# A trace-distance threshold for repeated coherent extraction

The restrictions of the fault amplitudes are in the span of physical
factory and contact responses. The noise hypothesis is an exact local
mask bound in the dilation space. The Pauli witness step only determines
which weights can be nonzero. No absolute sum over Pauli labels or over
the observed transcripts enters the rate.
-/

open Finset Matrix AmplitudeMasks PermutationCat.Syndrome
open ClusterChannels (act act_apply)
open LocationChannels (Contracts traceDistance_le_of_centered_test)

namespace PermutationCat.Quantum

noncomputable section

variable {J K Q V L R A : Type} {r T : ℕ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  [Fintype L] [DecidableEq L] [Fintype R] [Fintype A] [DecidableEq A]
  {C : CSSCode Q} {D : Design C J K V r}

/-- A fault expansion at elementary locations `L`, with orthogonal
record `R`. The operator includes the input code projection, the noisy
rounds and the final recovery. It can be a coherent sum of trajectories
with a common record. -/
structure Execution (D : Design C J K V r) (T : ℕ) (L R : Type) where
  mark : L → Site J K Q V r T
  read : R → Record J K V r T
  last : R → J ⊕ K → F2
  op : Finset L → R → QubitOp Q
  valid : ∀ F y, op F y ∈ D.responses (read y) (last y) (F.image mark)

namespace Execution

variable (P : Execution D T L R) {ψ : (Q → F2) × A → ℂ}
  {H : Matrix ((Q → F2) × A) ((Q → F2) × A) ℂ}

/-- Apply each term with identity on the reference system. -/
def amplitudes (ψ : (Q → F2) × A → ℂ) (F : Finset L) (y : R) :=
  act (P.op F y) ψ

/-- The output on the data and reference after discarding all outcomes. -/
def output (ψ : (Q → F2) × A → ℂ) := state (P.amplitudes ψ)

omit [Fintype L] [DecidableEq L] [Fintype R] in
private theorem supports (ω : Paths L R)
    (hn : weight (P.amplitudes ψ) H ω ≠ 0) :
    D.Possible (P.read ω.2.2) (P.last ω.2.2) (ω.1.image P.mark) ∧
      D.Possible (P.read ω.2.2) (P.last ω.2.2) (ω.2.1.image P.mark) := by
  constructor
  · apply D.possible (P.valid _ _)
    intro he
    exact hn (by simp [weight, amplitudes, he, act])
  · apply D.possible (P.valid _ _)
    intro he
    exact hn (by simp [weight, amplitudes, he, act])

omit [Fintype L] [DecidableEq L] [Fintype R] in
private theorem mismatched (hc : act C.toStabCode.projector ψ = ψ)
    (hz : star ψ ⬝ᵥ H *ᵥ ψ = 0) (ω : Paths L R)
    (hn : weight (P.amplitudes ψ) H ω ≠ 0) :
    D.Mismatch (P.read ω.2.2) (P.last ω.2.2) (ω.1.image P.mark) ∨
      D.Mismatch (P.read ω.2.2) (P.last ω.2.2) (ω.2.1.image P.mark) := by
  have h (F : Finset L) (hg : ¬ D.Mismatch (P.read ω.2.2) (P.last ω.2.2) (F.image P.mark)) :
      ∃ c : ℂ, P.amplitudes ψ F ω.2.2 = c • ψ := by
    obtain ⟨c, he⟩ := D.scalar (P.valid _ _) hg
    refine ⟨c, ?_⟩
    rw [amplitudes, he]
    conv => rhs; rw [← hc]
    funext ⟨q, a⟩
    rw [act_apply, Pi.smul_apply, act_apply, smul_mulVec, Pi.smul_apply]
  by_contra! hh
  obtain ⟨c, hc⟩ := h _ hh.1
  obtain ⟨d, hd⟩ := h _ hh.2
  apply hn
  rw [weight, hc, hd, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, hz,
    smul_zero, smul_zero]

/-- **Coherent memory with exponent equal to the original CSS distance.**
The exact mask hypothesis `hv` and normalization concern the actual noisy
implementation. A reference system of any finite dimension is allowed.
The ideal terminal syndrome is part of the recovery. -/
theorem traceDistance_le {w c k d : ℕ} {η u z b : ℝ} (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hk : ∀ i, #(near P.mark i) ≤ k)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hc : act C.toStabCode.projector ψ = ψ)
    (hn : mass (∑ F, P.amplitudes ψ F) = 1) (hv : Bounded (P.amplitudes ψ) η)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ pairBudget (2 * degree w w c c) k u b * z) :
    traceDistance (vecMulVec ψ (star ψ)) (P.output ψ) ≤
      Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1 := by
  apply traceDistance_le_of_centered_test hψ (hermitian _) ((trace_state _).trans hn)
  intro H hH h0
  rw [← sum_weight]
  exact D.paired_bound P.mark (fun ω : Paths L R => ω.1) (fun ω => ω.2.1)
    (fun ω => P.read ω.2.2) (fun ω => P.last ω.2.2) hd hwA hwB hcA hcB hk
    (hv.cylinder hη hH (near P.mark) (fun y => D.report (P.read y) (P.last y)))
    (P.supports (H := H) (ψ := ψ)) (P.mismatched hc h0) hu hu' hb hz hz' hη ha

end Execution

open scoped ComplexOrder MatrixOrder

variable {Y : Type} [Fintype Y] {η : ℝ}

/-- Mixed choices may lose probability. With the physical operations in
all slots the instrument must preserve it. -/
structure MassBound (full : Prop) (x y : ℂ) : Prop where
  le : x ≤ y
  eq : full → x = y

namespace MassBound
variable {p : Prop} {x y z : ℂ}

theorem trans (h : MassBound p x y) (h' : MassBound p y z) : MassBound p x z :=
  ⟨h.le.trans h'.le, fun hp => (h.eq hp).trans (h'.eq hp)⟩

theorem of_eq (h : x = y) : MassBound p x y := ⟨h.le, fun _ => h⟩

theorem sum {f g : Y → ℂ} (h : ∀ y, MassBound p (f y) (g y)) :
    MassBound p (∑ y, f y) (∑ y, g y) :=
  ⟨sum_le_sum fun i _ => (h i).le, fun hp => sum_congr rfl fun i _ => (h i).eq hp⟩

theorem gram {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}
    (hm : Mᴴ * M ≤ 1) (he : p → Mᴴ * M = 1) (v : I → ℂ) :
    MassBound p (star (M *ᵥ v) ⬝ᵥ M *ᵥ v) (star v ⬝ᵥ v) := by
  refine ⟨dot_le hm _, fun hp => ?_⟩
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, he hp, one_mulVec]

theorem evolve_bound {X : Type} [Fintype X] [DecidableEq X] (U : Fin T → Y → Matrix X X ℂ)
    (h : ∀ t v, MassBound p (mass fun y => (U t y) *ᵥ v) (star v ⬝ᵥ v))
    (v : X → ℂ) :
    MassBound p (mass fun y : Fin T → Y => (evolve fun t => U t (y t)) *ᵥ v)
      (star v ⬝ᵥ v) := by
  induction T generalizing v with
  | zero => exact of_eq (by simp [mass, evolve])
  | succ T ih =>
    rw [mass, ← (Fin.consEquiv fun _ : Fin (T + 1) => Y).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, evolve_succ, Fin.cons_zero, Fin.cons_succ, ← mulVec_mulVec]
    exact (sum (fun y => ih (fun t => U t.succ) (fun t => h t.succ) (U 0 y *ᵥ v))).trans (h 0 v)

theorem reference (U : Y → QubitOp Q)
    (h : ∀ v, MassBound p (mass fun y => U y *ᵥ v) (star v ⬝ᵥ v))
    (ψ : (Q → F2) × A → ℂ) :
    MassBound p (mass fun y => act (U y) ψ) (star ψ ⬝ᵥ ψ) := by
  simp only [mass, dotProduct, Fintype.sum_prod_type, Pi.star_apply, act_apply]
  rw [sum_comm (s := (univ : Finset (Q → F2))) (t := (univ : Finset A))]
  simp_rw [sum_comm (s := (univ : Finset (Q → F2))) (t := (univ : Finset A))]
  rw [sum_comm]
  exact sum fun a => h (fun q => ψ (q, a))

end MassBound

/-- A substitutable instrument for all the noisy rounds. `L` indexes
all elementary locations and `Y` the full orthogonal outcome, including
any final bath index. Only `read y` reaches the classical decoder. -/
structure Process (D : Design C J K V r) (T : ℕ) (L Y : Type) [Fintype L] [DecidableEq L]
    [Fintype Y] (η : ℝ) where
  mark : L → Site J K Q V r T
  read : Y → Record J K V r T
  branch : (L → Mode) → Y → QubitOp Q
  split : ∀ y, Expands (fun a => branch a y) η
  probability : ∀ a v, MassBound (a = fun _ => .actual)
    (AmplitudeMasks.mass fun y => branch a y *ᵥ v) (star v ⬝ᵥ v)
  valid : ∀ F y s, D.recovery (read y) s * branch (pattern univ F) y * C.toStabCode.projector ∈
    D.responses (read y) s (F.image mark)

namespace Process

omit [Fintype L] [DecidableEq L] in
private theorem varies_time {t : Fin T} {i : L} {a : Mode → Fin T × L → Mode}
    (ha : Varies (t, i) a) : Varies i (fun m l => a m (t, l)) :=
  ⟨ha.here, fun j hj => ha.away (t, j) (fun he => hj (congrArg Prod.snd he))⟩

omit [Fintype L] [DecidableEq L] in
theorem evolve_split {B : Type} [Semiring B] [Algebra ℂ B]
    (U : Fin T → (L → Mode) → B) (h : ∀ t, Expands (U t) η) :
    Expands (fun a : Fin T × L → Mode =>
      evolve (fun t => U t fun i => a (t, i))) η := by
  induction T with
  | zero => rintro ⟨t, i⟩; exact Fin.elim0 t
  | succ T ih =>
    rintro ⟨t, i⟩ a ha
    simp_rw [evolve_succ]
    cases t using Fin.cases with
    | zero =>
      have he (m : Mode) (t : Fin T) :
          (fun j => a m (t.succ, j)) = fun j => a .actual (t.succ, j) := by
        funext j
        exact ha.away _ (by simp) _
      simp_rw [he]
      exact (h 0 i _ (varies_time ha)).left _
    | succ t =>
      have he (m : Mode) : (fun j => a m (0, j)) = fun j => a .actual (0, j) := by
        funext j
        exact ha.away _ (fun e => Fin.succ_ne_zero t (congrArg Prod.fst e).symm) _
      let b := fun m (z : Fin T × L) => a m (z.1.succ, z.2)
      have hb : Varies (t, i) b := by
        refine ⟨ha.here, ?_⟩
        rintro ⟨s, j⟩ hj
        exact ha.away _ (by simpa using hj)
      simp_rw [he]
      exact (ih (fun u => U u.succ) (fun u => h u.succ) (t, i) b hb).right _

omit [Fintype L] [DecidableEq L] in
/-- Completeness and contraction for an entire series of instruments
on the data, or on the data together with a memory. -/
theorem series_bound {X : Type} [Fintype X] [DecidableEq X]
    (row : Fin T → (L → Mode) → Y → Matrix X X ℂ)
    (hp : ∀ t a v, MassBound (a = fun _ => .actual)
      (mass fun y => row t a y *ᵥ v) (star v ⬝ᵥ v))
    (a : Fin T × L → Mode) (v : X → ℂ) :
    MassBound (a = fun _ => .actual)
      (mass fun y : Fin T → Y => evolve (fun t => row t (fun i => a (t, i)) (y t)) *ᵥ v)
      (star v ⬝ᵥ v) := by
  apply MassBound.evolve_bound (fun t => row t fun i => a (t, i))
  exact fun t w => ⟨(hp t _ w).le, fun ha => (hp t _ w).eq (by rw [ha])⟩

/-- Construct a process from fresh instruments responding to each
round. A persistent environment is handled by `ofMemory`. -/
def ofRounds (mark : Fin T × L → Site J K Q V r T)
    (read : (Fin T → Y) → Record J K V r T)
    (row : Fin T → (L → Mode) → Y → QubitOp Q)
    (hs : ∀ t y, Expands (fun a => row t a y) η)
    (hp : ∀ t a v, MassBound (a = fun _ => .actual)
      (mass fun y => row t a y *ᵥ v) (star v ⬝ᵥ v))
    (hv : ∀ F y t, ((read y).round (F.image mark) t).allows D.p D.a D.b
      (row t (fun i => pattern univ F (t, i)) (y t))) :
    Process D T (Fin T × L) (Fin T → Y) η where
  mark := mark
  read := read
  branch a y := evolve fun t => row t (fun i => a (t, i)) (y t)
  split y := evolve_split (fun t m => row t m (y t)) (fun t => hs t _)
  probability := series_bound row hp
  valid F y := D.response (hv F y)

abbrev Outcome (J K Y : Type) := Y × (J ⊕ K → F2)

variable (P : Process D T L Y η)

/-- Actual data evolution in a mixed substitution experiment. -/
def corrected (a : L → Mode) (y : Outcome J K Y) : QubitOp Q :=
  D.recovery (P.read y.1) y.2 * P.branch a y.1

def vectors (ψ : (Q → F2) × A → ℂ) (a : L → Mode) (y : Outcome J K Y) :=
  act (P.corrected a y) ψ

theorem expands (ψ : (Q → F2) × A → ℂ) : Expands (P.vectors ψ) η := by
  intro l a ha
  apply split_pi
  intro y
  have h := (P.split y.1 l a ha).left (D.recovery (P.read y.1) y.2)
  rw [Split] at h ⊢
  funext ⟨q, b⟩
  simp only [vectors, corrected, act_apply, Pi.add_apply, Pi.smul_apply, h, add_mulVec,
    smul_mulVec]

/-- Erasing the transcript and the final measured syndrome preserves
the total squared norm for actual gates, and cannot increase it for
the mixed choices. -/
theorem mass_vectors (ψ : (Q → F2) × A → ℂ) (a : L → Mode) :
    MassBound (a = fun _ => .actual) (mass (P.vectors ψ a)) (star ψ ⬝ᵥ ψ) := by
  apply MassBound.reference (P.corrected a)
  intro v
  refine MassBound.trans (MassBound.of_eq ?_) (P.probability a v)
  rw [mass, mass, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  have he (w : (Q → F2) → ℂ) : (∑ s, star (D.recovery (P.read y) s *ᵥ w) ⬝ᵥ
      D.recovery (P.read y) s *ᵥ w) = star w ⬝ᵥ w := by
    simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← dotProduct_sum,
      ← sum_mulVec, D.recovery_complete, one_mulVec]
  simpa only [corrected, ← mulVec_mulVec] using he (P.branch a y *ᵥ v)

/-- Turn the local primitive substitutions into a single fault expansion. -/
def execution : Execution D T L (Outcome J K Y) where
  mark := P.mark
  read y := P.read y.1
  last y := y.2
  op F y := (η : ℂ) ^ #F • (P.corrected (pattern univ F) y * C.toStabCode.projector)
  valid F y := Submodule.smul_mem _ _ (P.valid F y.1 y.2)

variable {ψ : (Q → F2) × A → ℂ}

theorem amplitudes_eq (hc : act C.toStabCode.projector ψ = ψ) :
    P.execution.amplitudes ψ = term (P.vectors ψ) η := by
  have hw (b : A) : C.toStabCode.projector *ᵥ (fun q => ψ (q, b)) = fun q => ψ (q, b) := by
    funext q
    exact (act_apply _ _ q b).symm.trans (congrFun hc _)
  funext F y ⟨q, b⟩
  simp only [Execution.amplitudes, execution, term, vectors, act_apply, smul_mulVec,
    ← mulVec_mulVec, hw, Pi.smul_apply]

/-- Sum of output projectors of the **actual** instrument, without
a fault decomposition, with identity on the reference. -/
def output (ψ : (Q → F2) × A → ℂ) :=
  ∑ y, vecMulVec (P.vectors ψ (fun _ => .actual) y)
    (star (P.vectors ψ (fun _ => .actual) y))

/-- The normalized exact-mask expansion is equal to the actual
output on an encoded input, including the reference. -/
theorem specification (hψ : star ψ ⬝ᵥ ψ = 1) (hc : act C.toStabCode.projector ψ = ψ) :
    P.execution.output ψ = P.output ψ ∧ mass (∑ F, P.execution.amplitudes ψ F) = 1 ∧
      Bounded (P.execution.amplitudes ψ) η := by
  have hx := P.expands ψ
  have he : (∑ F, P.execution.amplitudes ψ F) = P.vectors ψ (fun _ => .actual) := by
    rw [P.amplitudes_eq hc, hx.sum]
  refine ⟨?_, ?_, ?_⟩
  · rw [Execution.output, state, he]
    rfl
  · rw [he, (P.mass_vectors ψ _).eq rfl, hψ]
  · rw [P.amplitudes_eq hc]
    exact hx.bounded fun a => (Complex.le_def.mp ((P.mass_vectors ψ a).le.trans_eq hψ)).1

theorem traceDistance_le {w c k d : ℕ} {u z b : ℝ} (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hk : ∀ i, #(near P.mark i) ≤ k)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hc : act C.toStabCode.projector ψ = ψ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ pairBudget (2 * degree w w c c) k u b * z) :
    traceDistance (vecMulVec ψ (star ψ)) (P.output ψ) ≤
      Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1 := by
  obtain ⟨he, hn, hv⟩ := P.specification hψ hc
  rw [← he]
  exact P.execution.traceDistance_le hd hwA hwB hcA hcB hk hψ hc hn hv hu hu' hb hz hz' hη ha

end Process

end

end PermutationCat.Quantum
