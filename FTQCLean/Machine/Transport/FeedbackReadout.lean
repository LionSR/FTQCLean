/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.FeedbackCharge
import FTQCLean.Machine.Transport.Postselection

/-!
# Feedback and heralded extraction

The Choi test of an adaptive instrument is the sum of the subchannel
scores over its accepted public histories. Each history has its own
carrier map, syndrome report and Pauli frame. A maximally mixed input
bounds the score by the probability of preparing the code space after
correction, including the probability of the heralding event.
-/

open Finset Real Module Pauli KrausFamily

namespace AtomArray.Transport.PhaseNoise.Feedback

open MaskedLayer

variable {A Ω δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {prog : Feedback A Ω} {ok : Ω → Prop}
  {f : Ω → δ ↪ A} {C : StabCode δ} {M : B → Pauli δ} {q : ℝ}

local notation "Test" => Ω → List (Op A) → List (MaskedLayer A) → List F2 → ℝ

theorem collect_sum {I : Type} [Fintype I] (K : κ.Split ν params) (c : Conf A)
    (prog : Feedback A Ω) (T : I → Test) :
    collect K c prog (fun ω σ R r => ∑ i, T i ω σ R r) =
      ∑ i, collect K c prog (T i) := by
  induction prog generalizing c T with
  | stop => rfl
  | act o next ih =>
    simp only [collect]
    rw [sum_comm (γ := I)]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, sum_comm]
    exact congrArg (κ.masks c o j * ·) (sum_congr rfl fun a _ => ih j _ _ _)

/-- Evaluate a test of the corrected subchannel at the actual public
word. Hidden phase kicks are averaged before the controller can use
the result. -/
noncomputable def observe (g : δ ↪ A) (f : Ω → δ ↪ A) (a : A → F2)
    (F : ∀ ω, List F2 → Outside (f ω) → Pauli δ)
    (T : KrausFamily (δ → F2) (δ → F2) → ℝ) : LeafTest A Ω :=
  fun ω R r => mix R fun m => T (atWord m g (f ω) a (F ω) r)

/-- A test dominated by the trace on every input has total accepted
mass at most one, regardless of the stopping rule. -/
theorem observe_le_one (K : κ.Split ν params) (c : Conf A) (prog : Feedback A Ω) (ok : Ω → Prop)
    (g : δ ↪ A) (f : Ω → δ ↪ A) (a : A → F2) (F : ∀ ω, List F2 → Outside (f ω) → Pauli δ)
    (x : δ → F2) (T : KrausFamily (δ → F2) (δ → F2) → ℝ)
    (h : ∀ J, T J ≤ (J.adjoint.map 1 x x).re) :
    accepted K c prog ok (observe g f a F T) ≤ 1 := by
  refine le_trans ?_ (normalized K c prog (fill g a x)).le
  refine collect_le _ _ _ _ _ fun ω σ R r _ => ?_
  split
  · refine le_trans ?_ (atWord_visible R g (f ω) a (F ω) x r).mass.le
    exact mix_le _ _ _ fun _ _ => h _
  exact recordMass_nonneg ..

/-- Probability of the selected word and a successful code-space test
on the indicated basis input. -/
noncomputable def codeTest (C : StabCode δ) (g : δ ↪ A) (f : Ω → δ ↪ A) (a : A → F2)
    (F : ∀ ω, List F2 → Outside (f ω) → Pauli δ) (x : δ → F2) : LeafTest A Ω :=
  observe g f a F fun J => (J.adjoint.map C.projector x x).re

/-- A heralded output passes the code-space test with joint probability
at most `2^(-q)` on every basis input. -/
theorem Deficit.projector (h : Deficit K c prog ok C f q)
    (g : δ ↪ A) (a : A → F2) (F : ∀ ω, List F2 → Outside (f ω) → Pauli δ) (x : δ → F2) :
    accepted K c prog ok (codeTest C g f a F x) ≤ exp (-(q * log 2)) := by
  rw [← zero_sub]
  apply h (log_pos (by norm_num)) le_rfl (fill g a x)
  intro ω R r _ t
  rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2), exp_zero, one_mul]
  exact (atWord_visible R g (f ω) a (F ω) x r).projector C

/-- Framed Choi score at the actual public word. The report and frame
may use the outside basis readout in addition to the whole history. -/
noncomputable def extractionTest (M : B → Pauli δ) (g : δ ↪ A) (f : Ω → δ ↪ A)
    (a : A → F2) (report : ∀ ω, List F2 → Outside (f ω) → B → F2)
    (F : ∀ ω, List F2 → Outside (f ω) → Pauli δ) : LeafTest A Ω :=
  fun ω R r => mix R fun m =>
    (dataFamily m g (f ω) a (univ.filter fun j => List.ofFn j = r)).frameScore M
      (fun i => report ω (List.ofFn i.1.val) i.2) (fun i => F ω (List.ofFn i.1.val) i.2)

/-- **Adaptive syndrome extraction converse.** This bounds the joint
score including the acceptance probability. Redundant checks, public
dephasing flags and arbitrary record-dependent Pauli frames are allowed. -/
theorem Deficit.extraction (h : Deficit K c prog ok C f q) (hM : C.IsGeneratedBy M)
    (g : δ ↪ A) (a : A → F2) (report : ∀ ω, List F2 → Outside (f ω) → B → F2)
    (F : ∀ ω, List F2 → Outside (f ω) → Pauli δ) :
    accepted K c prog ok (extractionTest M g f a report F) ≤ exp (-(q * log 2)) := by
  classical
  let D : ℝ := Fintype.card (δ → F2)
  let H := fun ω r j => F ω r j * syndromeRep M (report ω r j)
  have hp (ω R r) : D * extractionTest M g f a report F ω R r ≤
      ∑ x, codeTest C g f a H x ω R r := by
    unfold extractionTest codeTest observe
    rw [← mix_mul, ← mix_sum]
    refine mix_le _ _ _ fun m _ => ?_
    have hi := hM.frameScore_le_projector
      (dataFamily m g (f ω) a (univ.filter fun j => List.ofFn j = r))
      (fun i => report ω (List.ofFn i.1.val) i.2) (fun i => F ω (List.ofFn i.1.val) i.2)
    dsimp only at hi
    rw [Matrix.trace, Complex.re_sum] at hi
    exact hi
  apply le_of_mul_le_mul_left _ (show 0 < D by unfold D; positivity)
  calc
    _ ≤ ∑ x, accepted K c prog ok (codeTest C g f a H x) := by
      unfold accepted
      rw [← collect_mul, ← collect_sum]
      refine collect_le _ _ _ _ _ fun ω σ R r _ => ?_
      by_cases hok : ok ω
      · simpa only [ite_eq_left hok] using hp ω R r
      simp [hok]
    _ ≤ ∑ _x : δ → F2, exp (-(q * log 2)) := sum_le_sum fun x _ => h.projector g a H x
    _ = _ := by simp [D, nsmul_eq_mul]

end AtomArray.Transport.PhaseNoise.Feedback
