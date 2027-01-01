/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.Round

/-!
# Diagonal circuits: composition, invariants, and the repeated `X̄` measurement

Facts about runs of diagonal circuits used to read the ideal records of the phase-code gadgets:
runs compose over concatenation (`evolve_append`), vanish on the zero vector, and preserve the
support on a parity (`SuppPar`) and the freshness of an ancilla (`Fresh`) through steps not
touching them. With the round lemmas of `FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.Rounds`, two
rounds measuring the same set with different outcomes give a vanishing run
(`evolve_eq_zero_of_rounds`): in the ideal circuit, the records of repeated rounds agree.

## Main statements

* `DiagCirc.evolve_append`, `DiagCirc.flips_append`, `DiagCirc.toF2_accEnd`.
* `DiagCirc.evolve_round`: a round is the projector `projX a b` after the `CZ` phases.
* `DiagCirc.evolve_eq_zero_of_rounds`: two rounds of `S` on fresh ancillas, separated by steps
  that do not touch `S` or the second ancilla, with different outcomes, annihilate the state.
-/

open Finset

namespace DiagCirc

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
theorem zpat_false (ψ : Vec Q) : zpat (fun _ => false) ψ = ψ := by
  funext x; simp [zpat, F2.boolSign]

/-- **Runs compose over concatenation** (fault-free runs). -/
theorem evolve_append : ∀ (ss₁ ss₂ : List (Step Q)) (m : ℕ → Bool) (ψ : Vec Q),
    evolve (ss₁ ++ ss₂) (fun _ _ => false) m ψ =
      evolve ss₂ (fun _ _ => false) (fun k => m (ss₁.length + k))
        (evolve ss₁ (fun _ _ => false) m ψ)
  | [], ss₂, m, ψ => by simp [evolve]
  | s :: ss₁, ss₂, m, ψ => by
    simp only [List.cons_append, evolve, zpat_false, List.length_cons]
    rw [evolve_append ss₁ ss₂]
    congr 2
    funext k
    congr 1
    omega

omit [Fintype Q] in
theorem stepOp_zero (s : Step Q) (b : Bool) : stepOp s b (0 : Vec Q) = 0 := by
  funext x; cases s <;> simp [stepOp, projX]

/-- **A vanishing state stays zero.** -/
theorem evolve_zero : ∀ (ss : List (Step Q)) (m : ℕ → Bool),
    evolve ss (fun _ _ => false) m (0 : Vec Q) = 0
  | [], _ => rfl
  | s :: ss, m => by
    simp only [evolve, zpat_false, stepOp_zero]
    exact evolve_zero ss _

omit [Fintype Q] [DecidableEq Q] in
/-- The flips of the second part of a concatenation. -/
theorem flips_append : ∀ (ss₁ ss₂ : List (Step Q)) (acc : Q → Bool) (f : ℕ → Q → Bool) (j : ℕ),
    flips (ss₁ ++ ss₂) acc f (ss₁.length + j) =
      flips ss₂ (accEnd ss₁ acc f) (fun i => f (ss₁.length + i)) j
  | [], ss₂, acc, f, j => by simp [accEnd]
  | s :: ss₁, ss₂, acc, f, j => by
    rw [List.cons_append, List.length_cons, show ss₁.length + 1 + j = (ss₁.length + j) + 1 by
      omega]
    change flips (ss₁ ++ ss₂) _ _ (ss₁.length + j) = _
    rw [flips_append ss₁ ss₂]
    simp only [accEnd]
    congr 1
    funext i
    congr 1
    omega

omit [Fintype Q] [DecidableEq Q] in
/-- The accumulated faults are the parity of all the faults. -/
theorem toF2_accEnd : ∀ (ss : List (Step Q)) (acc : Q → Bool) (f : ℕ → Q → Bool) (q : Q),
    F2.ofBool (accEnd ss acc f q) = F2.ofBool (acc q) + ∑ j ∈ range ss.length, F2.ofBool (f j q)
  | [], acc, f, q => by simp [accEnd]
  | s :: ss, acc, f, q => by
    simp only [accEnd, List.length_cons]
    rw [toF2_accEnd ss, F2.ofBool_xor, sum_range_succ', add_assoc, add_comm (F2.ofBool (f 0 q))]

/-- **A round is the projector after the `CZ` phases.** -/
theorem evolve_round (qs : List Q) (hnd : qs.Nodup) (a : Q) (m : ℕ → Bool) (ψ : Vec Q) :
    evolve (czList qs a ++ [.measX a]) (fun _ _ => false) m ψ =
      projX a (m qs.length) (fun x => F2.boolSign ℂ (x a && par qs.toFinset x) * ψ x) := by
  rw [evolve_append, czAll_apply qs hnd]
  simp [evolve, zpat_false, stepOp, czList]

/-! ### Invariants through steps not touching a set -/

/-- The step does not touch the qubit `q`. -/
def Avoids (q : Q) : Step Q → Prop
  | .cz a b => a ≠ q ∧ b ≠ q
  | .measX a => a ≠ q

omit [Fintype Q] in
/-- A step not touching the ancilla `a` keeps it fresh. -/
theorem Fresh.stepOp {a : Q} {ψ : Vec Q} (h : Fresh a ψ) {s : Step Q} (hs : Avoids a s)
    (b : Bool) : Fresh a (stepOp s b ψ) := by
  intro x
  cases s with
  | cz c d =>
    obtain ⟨hc, hd⟩ := hs
    simp only [DiagCirc.stepOp, flipAt_of_ne hc, flipAt_of_ne hd, h x]
  | measX c =>
    have hca : c ≠ a := hs
    have hcomm : flipAt c (flipAt a x) = flipAt a (flipAt c x) := by
      funext q'
      simp only [flipAt, Function.update_apply]
      split_ifs <;> simp_all
    simp only [DiagCirc.stepOp, projX, hcomm, h x, h (flipAt c x)]

/-- A fault-free run of steps not touching `a` keeps it fresh. -/
theorem Fresh.evolve {a : Q} : ∀ {ss : List (Step Q)}, (∀ s ∈ ss, Avoids a s) →
    ∀ (m : ℕ → Bool) {ψ : Vec Q}, Fresh a ψ → Fresh a (evolve ss (fun _ _ => false) m ψ)
  | [], _, _, _, h => h
  | s :: ss, hss, m, ψ, h => by
    simp only [DiagCirc.evolve, zpat_false]
    exact Fresh.evolve (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')) _
      (h.stepOp (hss s (List.mem_cons_self ..)) _)

/-- A fault-free run of steps whose measurements avoid `S` keeps the support on a parity of
`S`. -/
theorem SuppPar.evolve {S : Finset Q} {b : Bool} :
    ∀ {ss : List (Step Q)}, (∀ s ∈ ss, ∀ q ∈ S, s ≠ .measX q) →
      ∀ (m : ℕ → Bool) {ψ : Vec Q}, SuppPar S b ψ →
        SuppPar S b (evolve ss (fun _ _ => false) m ψ)
  | [], _, _, _, h => h
  | s :: ss, hss, m, ψ, h => by
    simp only [DiagCirc.evolve, zpat_false]
    refine SuppPar.evolve (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')) _ ?_
    cases s with
    | cz c d => exact h.cz c d _
    | measX c =>
      refine h.projX (fun hc => ?_) _
      exact hss _ (List.mem_cons_self ..) c hc rfl

/-! ### Repeated rounds agree in the ideal circuit -/

/-- **Two rounds of the same set with different outcomes annihilate the state.** Let the first
round measure the parity of `S = qs` on the fresh ancilla `a`, the steps `mid` not measure a qubit
of `S` nor touch the second ancilla `a'`, and the second round measure the same parity on `a'`,
fresh at the start. If the two outcomes differ, the run vanishes, whatever follows. -/
theorem evolve_eq_zero_of_rounds (qs : List Q) (hnd : qs.Nodup) {a a' : Q}
    (ha : a ∉ qs) (ha' : a' ∉ qs) (haa' : a ≠ a') (mid rest : List (Step Q))
    (hmid₁ : ∀ s ∈ mid, ∀ q ∈ qs.toFinset, s ≠ .measX q) (hmid₂ : ∀ s ∈ mid, Avoids a' s)
    {ψ : Vec Q} (hψa : Fresh a ψ) (hψa' : Fresh a' ψ) (m : ℕ → Bool)
    (hm : m qs.length ≠ m (qs.length + 1 + mid.length + qs.length)) :
    evolve ((czList qs a ++ [.measX a]) ++ (mid ++ ((czList qs a' ++ [.measX a']) ++ rest)))
      (fun _ _ => false) m ψ = 0 := by
  have hlen : (czList qs a ++ [Step.measX a]).length = qs.length + 1 := by simp [czList]
  rw [evolve_append, evolve_append, evolve_append, evolve_round qs hnd a]
  set ψ₁ := projX a (m qs.length) (fun x => F2.boolSign ℂ (x a && par qs.toFinset x) * ψ x)
  have haS : a ∉ qs.toFinset := by simpa using ha
  have ha'S : a' ∉ qs.toFinset := by simpa using ha'
  have h1 : SuppPar qs.toFinset (m qs.length) ψ₁ := suppPar_round haS hψa _
  -- the second ancilla is untouched by the first round
  have hfr : Fresh a' ψ₁ := by
    have := Fresh.evolve (a := a') (ss := czList qs a ++ [.measX a]) (fun s hs => by
      simp only [czList, List.mem_append, List.mem_map, List.mem_singleton] at hs
      rcases hs with ⟨q, hq, rfl⟩ | rfl
      · exact ⟨fun h => ha' (h ▸ hq), haa'⟩
      · exact haa') m hψa'
    rwa [evolve_round qs hnd a] at this
  set ψ₂ := evolve mid (fun _ _ => false) (fun k => m ((czList qs a ++ [Step.measX a]).length + k))
    ψ₁
  have h2 : SuppPar qs.toFinset (m qs.length) ψ₂ := SuppPar.evolve hmid₁ _ h1
  have hfr2 : Fresh a' ψ₂ := Fresh.evolve hmid₂ _ hfr
  rw [evolve_round qs hnd a']
  have hb : m ((czList qs a ++ [Step.measX a]).length + (mid.length + qs.length)) =
      !m qs.length := by
    rw [hlen, show qs.length + 1 + (mid.length + qs.length) =
      qs.length + 1 + mid.length + qs.length by omega]
    cases h : m qs.length <;> cases h' : m (qs.length + 1 + mid.length + qs.length) <;>
      simp_all
  simp only [hb]
  rw [projX_czAll_eq_zero ha'S hfr2 h2, evolve_zero]

end DiagCirc
