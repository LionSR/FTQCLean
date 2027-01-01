/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.ClockSlide

/-!
# Sitewise dephasing at any temporal cut

The clocks at a cut extend backwards and forwards to each atom's
adjacent basis changes. For any record-based test there is a single
surrounding circuit pair attaining at least its noisy expectation
with this entire product dephasing law still hidden at the cut.
-/

open Finset FlatCircuit KrausFamily

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {F : FlatCircuit A → ℝ}
  {T₂ : ℝ} {τ : Op A → ℕ} {ν : PhaseNoise A}

local notation "H" => A → F2

/-- Charged time since the last specified event on each site. -/
def elapsed (B : Op A → Finset A) (τ : Op A → ℕ) (l : List (Op A)) : A → ℕ :=
  l.foldl (fun d o => carry (B o) d + fun _ => τ o) 0

/-- Charged time before the next specified event on each site. -/
def remaining (B : Op A → Finset A) (τ : Op A → ℕ) (l : List (Op A)) : A → ℕ :=
  l.foldr (fun o d => carry (B o) ((fun _ => τ o) + d)) 0

omit [Fintype A] in
theorem elapsed_snoc (B : Op A → Finset A) (τ : Op A → ℕ) (l : List (Op A)) (o : Op A) :
    elapsed B τ (l ++ [o]) = carry (B o) (elapsed B τ l) + (fun _ => τ o) := by
  rw [elapsed, List.foldl_append]
  rfl

omit [Fintype A] in
theorem remaining_cons (B : Op A → Finset A) (τ : Op A → ℕ) (r : List (Op A)) (o : Op A) :
    remaining B τ (o :: r) = carry (B o) ((fun _ => τ o) + remaining B τ r) := rfl

/-- Time since the last basis change, up to the end of a prefix. -/
def past (τ : Op A → ℕ) := elapsed changes τ

/-- Time until the next basis change, starting at the beginning of a suffix. -/
def future (τ : Op A → ℕ) := remaining changes τ

omit [Fintype A] in
theorem past_snoc (τ : Op A → ℕ) (l : List (Op A)) (o : Op A) :
    past τ (l ++ [o]) = carry (changes o) (past τ l) + (fun _ => τ o) :=
  elapsed_snoc changes τ l o

omit [Fintype A] in
theorem future_cons (τ : Op A → ℕ) (r : List (Op A)) (o : Op A) :
    future τ (o :: r) = carry (changes o) ((fun _ => τ o) + future τ r) :=
  remaining_cons changes τ r o

namespace PhaseNoise

theorem DephasesFor.past_witness (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (params : Params) (c : Conf A) (l : List (Op A)) (hF : Recorded F) :
    ∃ m : FlatCircuit A, m.MeasHermitian ∧
      ν.average params c l F ≤ clockAvg T₂ (past τ l) (fun x => F (m ++ [kick x])) := by
  induction l using List.reverseRecOn generalizing F with
  | nil =>
    refine ⟨[], by trivial, ?_⟩
    change F [] ≤ clockAvg T₂ 0 (fun x => F [kick x])
    rw [clockAvg_zero]
    exact (hF SameRecord.empty).symm.le
  | append_singleton l o ih =>
    let d := past τ l
    let t := fun _ : A => τ o
    let G := fun m => ν.average params c [o] (fun n => F (m ++ n))
    have hG : Recorded G := by
      intro m n h
      exact congrArg (ν.average _ _ _) (funext fun q => hF (h.append (.refl q)))
    obtain ⟨m, hm, h₁⟩ := ih hG
    let J := fun n => clockAvg T₂ d (fun x => F (m ++ [kick x] ++ n))
    have hJ : Recorded J := by
      intro a b h
      exact clockAvg_congr fun x _ => hF ((SameRecord.refl (m ++ [kick x])).append h)
    obtain ⟨E, he, hc, h₂⟩ := hν.layer params c o hJ
    have hv := (hF.clock t T₂ (fun _ => m) (fun y => [kick y])).advance hT d hc
    obtain ⟨z, h₃⟩ := hv
    let q := m ++ [kick z] ++ E
    have hq : q.MeasHermitian := (measHermitian_append_iff _ _).mpr
      ⟨(measHermitian_append_iff _ _).mpr ⟨hm, by trivial⟩, he⟩
    refine ⟨q, hq, ?_⟩
    rw [average_append, past_snoc]
    have h₄ : clockAvg T₂ d (fun x => G (m ++ [kick x])) = ν.average params c [o] J :=
      (ν.average_clock params c [o] d T₂ (fun x n => F (m ++ [kick x] ++ n))).symm
    refine h₁.trans (h₄.le.trans (h₂.trans ?_))
    have h₅ := clockAvg_comm T₂ t d (fun y x => F (m ++ [kick x] ++ (E ++ [kick y])))
    refine h₅.le.trans ?_
    have hf := hF.fuse q [] T₂ (carry (changes o) d) t
    simp only [q, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at h₃ hf ⊢
    exact h₃.trans_eq hf

theorem DephasesFor.future_witness (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (params : Params) (c : Conf A) (r : List (Op A)) (hF : Recorded F) :
    ∃ n : FlatCircuit A, n.MeasHermitian ∧
      ν.average params c r F ≤ clockAvg T₂ (future τ r) (fun x => F ([kick x] ++ n)) := by
  induction r generalizing F with
  | nil =>
    refine ⟨[], by trivial, ?_⟩
    change F [] ≤ clockAvg T₂ 0 (fun x => F [kick x])
    rw [clockAvg_zero]
    exact (hF SameRecord.empty).symm.le
  | cons o r ih =>
    let d := future τ r
    let t := fun _ : A => τ o
    let G := fun n => ν.average params c [o] (fun m => F (m ++ n))
    have hG : Recorded G := by
      intro m n h
      exact congrArg (ν.average _ _ _) (funext fun q => hF ((SameRecord.refl q).append h))
    obtain ⟨n, hn, h₁⟩ := ih hG
    let J := fun m => clockAvg T₂ d (fun x => F (m ++ ([kick x] ++ n)))
    have hJ : Recorded J := by
      intro a b h
      exact clockAvg_congr fun x _ => hF (h.append (.refl ([kick x] ++ n)))
    obtain ⟨E, he, hc, h₂⟩ := hν.layer params c o hJ
    have hp : Recorded (fun m => F (m ++ n)) :=
      fun _ _ h => hF (h.append (.refl n))
    obtain ⟨z, h₃⟩ := hp.retreat hT (t + d) hc
    have hh : MeasHermitian (E ++ [kick z] ++ n) := (measHermitian_append_iff _ _).mpr
      ⟨(measHermitian_append_iff _ _).mpr ⟨he, by trivial⟩, hn⟩
    refine ⟨_, hh, ?_⟩
    rw [average_cons, future_cons]
    have h₄ : clockAvg T₂ d (fun x => G ([kick x] ++ n)) = ν.average params c [o] J :=
      (ν.average_clock params c [o] d T₂ (fun x m => F (m ++ ([kick x] ++ n)))).symm
    refine h₁.trans (h₄.le.trans (h₂.trans ?_))
    have hf := hF.fuse E n T₂ t d
    simp only [J, List.append_assoc, List.cons_append, List.nil_append] at h₃ hf ⊢
    exact hf.le.trans h₃

/-- At any temporal cut, leave a whole product noise pattern hidden at
the cut. All remaining randomness can be fixed with no loss in the score. -/
theorem DephasesFor.cut (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (params : Params) (c : Conf A) (l r : List (Op A)) (hF : Recorded F) :
    ∃ m n : FlatCircuit A, m.MeasHermitian ∧ n.MeasHermitian ∧
      ν.average params c (l ++ r) F ≤
        clockAvg T₂ (past τ l + future τ r) (fun x => F (m ++ kick x :: n)) := by
  let G := fun m => ν.average params c r (fun n => F (m ++ n))
  have hG : Recorded G := by
    intro m n h
    exact congrArg (ν.average _ _ _) (funext fun q => hF (h.append (.refl q)))
  obtain ⟨m, hm, h₁⟩ := hν.past_witness hT params c l hG
  let J := fun n => clockAvg T₂ (past τ l) (fun x => F (m ++ [kick x] ++ n))
  have hJ : Recorded J := by
    intro a b h
    exact clockAvg_congr fun x _ => hF ((SameRecord.refl (m ++ [kick x])).append h)
  obtain ⟨n, hn, h₂⟩ := hν.future_witness hT params c r hJ
  have he : clockAvg T₂ (past τ l) (fun x => G (m ++ [kick x])) = ν.average params c r J :=
    (ν.average_clock params c r (past τ l) T₂ (fun x n => F (m ++ [kick x] ++ n))).symm
  refine ⟨_, _, hm, hn, ?_⟩
  rw [average_append]
  refine h₁.trans (he.le.trans (h₂.trans_eq ?_))
  rw [show clockAvg T₂ (future τ r) (fun y => J ([kick y] ++ n)) = _ from
    clockAvg_comm T₂ (future τ r) (past τ l) (fun y x => F (m ++ [kick x] ++ ([kick y] ++ n)))]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    hF.fuse m n T₂ (past τ l) (future τ r)

end PhaseNoise

end AtomArray.Transport
