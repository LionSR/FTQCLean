/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Selector
import FTQCLean.FT.Surface.Factory.Source
import FTQCLean.FT.Surface.Register.Threshold

/-!
# A recursive physical factory and its fault budget

The input supplies physical marks at fixed locations and the faulty
state of each distance-two encoder. The three attempts and their
fifteen child slots form a tree. The external failure predicate is
independent of the sampled private tapes. Their complete distribution
is derived by running the source and the candidates.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


open SurfaceDelivery

variable {Ω Loc : Type} [DecidableEq Loc] {path : Ω → Finset Loc}
  {K m r : ℕ} {p N₀ : ℝ}

abbrev Node (path : Ω → Finset Loc) (m : ℕ) := Addr → Port path m

def hardware (c : Port path m) (ω : Ω) : Device m :=
  ⟨c.merge ω, c.mem ω, c.flips ω⟩

namespace Node

variable (D : Node path m)

def run (ω : Ω) : Addr → Device m := fun j => hardware (D j) ω

def Bad (ω : Ω) : Prop := ∃ j, (run D ω j).Bad

noncomputable def region : Finset Loc := univ.biUnion fun j => (D j).region

private theorem ports {ι : Type} [Fintype ι] (D : ι → Port path (K + 1))
    (hp : 0 ≤ p) (small : p < threshold) :
    Witnessed path (fun _ => p) (univ.biUnion fun j => (D j).region)
      (fun ω => ∃ j, (D j).Bad ω) (Fintype.card ι * cost p (K + 2)) := by
  have W := Witnessed.biUnion (path := path) (ρ := fun _ => p) (fun _ => hp) univ
    (R := fun j => (D j).region) (E := fun j => (D j).Bad) (b := fun _ => cost p (K + 2))
    (fun j _ => (D j).witnessed (d := K + 2) (by omega) hp small)
  refine W.mono subset_rfl (fun ω h => ?_) ?_
  · obtain ⟨j, hj⟩ := h
    exact ⟨j, mem_univ _, hj⟩
  · rw [sum_const, nsmul_eq_mul, card_univ]

theorem witnessed (D : Node path (K + 1)) (hp : 0 ≤ p) (small : p < threshold) :
    Witnessed path (fun _ => p) (region D) (Bad D) (21774 * cost p (K + 2)) := by
  have all := ports D hp small
  rw [addr_card] at all
  push_cast at all
  exact all

end Node

inductive Plant (path : Ω → Finset Loc) (N₀ : ℝ) (K : ℕ) : ℕ → Type
  | leaf (s : Source path N₀ K) : Plant path N₀ K 0
  | step {r : ℕ} (D : Retry → Node path (K + 1)) (C : Retry → QRM15Point → Plant path N₀ K r) :
      Plant path N₀ K (r + 1)

namespace Plant

noncomputable def sample : {r : ℕ} → Plant path N₀ K r → Ω → Draw (Patch (K + 1))
  | _, .leaf s, ω => s.sample ω
  | _, .step D C, ω => retry (fun c => Node.run (D c) ω) (fun c i => sample (C c i) ω)

def Bad : {r : ℕ} → Plant path N₀ K r → Ω → Prop
  | _, .leaf s, ω => s.Bad ω
  | _, .step D C, ω => Unsafe (fun c => Node.Bad (D c) ω) (fun c i => Bad (C c i) ω)

noncomputable def region : {r : ℕ} → Plant path N₀ K r → Finset Loc
  | _, .leaf s => s.region
  | _, .step D C => univ.biUnion fun c =>
      Node.region (D c) ∪ univ.biUnion fun i => region (C c i)

noncomputable def block (D : Node path (K + 1)) (C : QRM15Point → Plant path N₀ K r) :=
  Node.region D ∪ univ.biUnion fun i => (C i).region

/-- Two different children of the same candidate use disjoint regions.
Different candidates have disjoint regions including their own checks. -/
def Separated : {r : ℕ} → Plant path N₀ K r → Prop
  | _, .leaf _ => True
  | _, .step D C =>
    (∀ c i, Separated (C c i)) ∧
    (∀ c i j, i ≠ j → Disjoint (C c i).region (C c j).region) ∧
    (∀ c d, c ≠ d → Disjoint (block (D c) (C c)) (block (D d) (C d)))

omit [DecidableEq Loc] in
theorem delivers (P : Plant path N₀ K r) {ω : Ω} (ok : ¬ P.Bad ω) :
    (P.sample ω).Ensures Patch.Perfect := by
  induction P with
  | leaf s => exact s.delivers ok
  | step D C ih =>
    rw [Bad] at ok
    rw [sample]
    exact retry_perfect ok (fun c i => ih c i)

/-- A single support bound over all possible private histories. -/
theorem witnessed (P : Plant path N₀ K r) (sep : P.Separated) (hp : 0 ≤ p)
    (small : p < threshold) (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) :
    Witnessed path (fun _ => p) P.region P.Bad
      (factoryBound 15 3 3 (injWeight N₀ p) (21774 * cost p (K + 2)) r) := by
  have hρ : ∀ _ : Loc, 0 ≤ p := fun _ => hp
  induction P with
  | leaf s => exact s.witnessed hp hr
  | step D C ih =>
    rw [Separated] at sep
    obtain ⟨sub, kids, cand⟩ := sep
    have w (c : Retry) := Node.witnessed (D c) hp small
    have W1 := Witnessed.biUnion hρ univ fun c _ =>
      (w c).or hρ (Witnessed.atLeast hρ 3 (kids c) fun i => ih c i (sub c i))
    have W2 := Witnessed.biInter hρ univ (fun c _ d _ hcd => cand c d hcd) fun c _ =>
      (w c).or hρ (Witnessed.biUnion hρ univ fun i _ => ih c i (sub c i))
    rw [region]
    refine (W1.or hρ W2).mono ?_ (fun ω h => ?_) ?_
    · simp [block]
    · rw [Bad, Unsafe] at h
      rcases h with ⟨c, hc⟩ | hall
      · exact Or.inl ⟨c, mem_univ _, hc⟩
      · refine Or.inr fun c _ => ?_
        rcases hall c with hc | ⟨i, hi⟩
        · exact Or.inl hc
        · exact Or.inr ⟨i, mem_univ _, hi⟩
    · simp only [sum_const, card_univ, Retry, Fintype.card_fin, nsmul_eq_mul, prod_const,
        QRM15.card, factoryBound]
      norm_num

end Plant

end LatticeSurgery.Seam.Parallel.Register.Factory
