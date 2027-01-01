/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.NoiseFold

/-!
# Moving dephasing to a common cut

Factor a product phase pattern at a layer into the sites undergoing
basis changes and the other sites. Only the first factor needs to be
fixed to an individual realization. The second factor can cross the
layer and join the noise at the adjacent cut.
-/

open Finset FlatCircuit KrausFamily

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {F : FlatCircuit A → ℝ}
  {T₂ : ℝ} {B : Finset A} {E : FlatCircuit A}

local notation "H" => A → F2

/-- Keep exactly the intervals that do not encounter a basis change. -/
def carry (B : Finset A) (d : A → ℕ) : A → ℕ :=
  fun i => if i ∈ B then 0 else d i

private theorem split_clock (B : Finset A) (d : A → ℕ) : d = carry Bᶜ d + carry B d := by
  funext i
  by_cases hi : i ∈ B <;> simp [carry, hi]

namespace Recorded

theorem fuse (hF : Recorded F) (l r : FlatCircuit A) (T₂ : ℝ) (d e : A → ℕ) :
    clockAvg T₂ d (fun x => clockAvg T₂ e (fun y => F (l ++ [kick x, kick y] ++ r))) =
      clockAvg T₂ (d + e) (fun z => F (l ++ [kick z] ++ r)) := by
  rw [clockAvg_add]
  exact clockAvg_congr fun x _ => clockAvg_congr fun y _ => hF.replace l r (SameRecord.pair x y)

theorem advance (hF : Recorded F) (hT : 0 < T₂) (d : A → ℕ)
    (hc : ∀ x, (∀ i ∈ B, x i = 0) → SameRecord ([kick x] ++ E) (E ++ [kick x])) :
    ∃ y : H, clockAvg T₂ d (fun x => F ([kick x] ++ E)) ≤
      clockAvg T₂ (carry B d) (fun z => F ([kick y] ++ E ++ [kick z])) := by
  let G := fun y => clockAvg T₂ (carry B d) (fun z => F ([kick (y + z)] ++ E))
  obtain ⟨y, hy⟩ := clockAvg_witness hT (carry Bᶜ d) G
  refine ⟨y, le_trans (le_of_eq ?_) (hy.trans_eq ?_)⟩
  · exact (congrArg (fun a => clockAvg T₂ a (fun x => F ([kick x] ++ E)))
      (split_clock B d)).trans (clockAvg_add _ _ _ _)
  refine clockAvg_congr fun z hz => ?_
  have h : ∀ i ∈ B, z i = 0 := fun i hi =>
    clockLaw_support hz (show carry B d i = 0 from ite_eq_left hi)
  refine (hF ((SameRecord.pair y z).append (.refl E))).symm.trans ?_
  rw [List.append_assoc]
  exact hF ((SameRecord.refl [kick y]).append (hc z h))

theorem retreat (hF : Recorded F) (hT : 0 < T₂) (d : A → ℕ)
    (hc : ∀ x, (∀ i ∈ B, x i = 0) → SameRecord ([kick x] ++ E) (E ++ [kick x])) :
    ∃ y : H, clockAvg T₂ d (fun x => F (E ++ [kick x])) ≤
      clockAvg T₂ (carry B d) (fun z => F ([kick z] ++ E ++ [kick y])) := by
  let G := fun y => clockAvg T₂ (carry B d) (fun z => F (E ++ [kick (y + z)]))
  obtain ⟨y, hy⟩ := clockAvg_witness hT (carry Bᶜ d) G
  refine ⟨y, le_trans (le_of_eq ?_) (hy.trans_eq ?_)⟩
  · exact (congrArg (fun a => clockAvg T₂ a (fun x => F (E ++ [kick x])))
      (split_clock B d)).trans (clockAvg_add _ _ _ _)
  refine clockAvg_congr fun z hz => ?_
  have h : ∀ i ∈ B, z i = 0 := fun i hi =>
    clockLaw_support hz (show carry B d i = 0 from ite_eq_left hi)
  rw [add_comm y z]
  refine (hF ((SameRecord.refl E).append (SameRecord.pair z y))).symm.trans ?_
  have he := hF ((hc z h).append (SameRecord.refl [kick y]))
  rw [List.append_assoc E] at he
  exact he.symm

end Recorded

end AtomArray.Transport
