/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.InjectNoise

/-!
# The simulated noise of the encoded circuit with injection

The encoded circuit with injection (`BiasedDirect.directInject`) simulates the circuit `D` with
faults at its locations. The faults at a set of injections are locally stochastic with the rate of
one injection (`BiasedDirect.covK_injected`), because different injections use different physical
locations. The faults at the other locations have the same weights as without injection
(`BiasedDirect.covK_ordinary`).

## Main definitions

* `BiasedDirect.injK`: the kinds of faults of the encoded circuit with injection.

## Main statements

* `BiasedDirect.covK_injected`, `BiasedDirect.covK_ordinary`: the weights of the simulated faults.
* `BiasedDirect.trackF_injErr_ne_zero`, `BiasedDirect.trackF_injErr_of_notMem`: the simulated
  faults at the two kinds of locations.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V (injection by teleportation); D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Sections 13.4 and 15.5.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace BiasedDirect

open FibonacciScheme

section Track

variable {Out T : Type} {I : Finset T} (D : Circuit Out) {J : Finset D.L} {j M t u : ℕ}
  {B : SelectCircuit (Bool × Frame j)}

/-! ### The kinds of faults -/

/-- **The kinds of faults of the encoded circuit with injection.** -/
def injK (K : B.L → Bool → Set Fault) : DirInjL I j M t u B → Bool → Set Fault :=
  stageK (M := M) (fun i : InjPart I => match i with
    | .inl _ => K
    | .inr _ => fun _ => waitK) fun l => parK cellPar (fun _ => false) (fun _ => true) l.2

theorem injK_offRaw (K : B.L → Bool → Set Fault) :
    (fun x : DirEncL D j M t u B.L => injK (I := J) K (offRaw x)) = encK D K := by
  funext x
  rcases x with ⟨i, k, b⟩ | x <;> rfl

theorem circK_directInject (J : Finset D.L) {out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q} :
    circK (directInject D J B out M u).toCircuit = injK (circK B.toCircuit) := by
  refine circK_compose.trans (congrArg₂ (stageK (M := M)) (funext fun i => ?_)
    (funext fun l => ?_))
  · rcases i with i | i
    · rfl
    · exact funext fun _ => circK_eq (rawPart (2 * t + 1)).toCircuit (x := ((), .wait 0))
        (List.mem_singleton_self _)
  · exact (circK_transversal _ _ l).trans (congrFun (circK_parCirc _ _) l.2)

/-- **The locations of the injection at `l`** in the encoded circuit. -/
def injLoc {l : T} (hl : l ∈ I) : OneL j M t u B.L ⊕ Unit → DirInjL I j M t u B :=
  Sum.elim (Sum.elim (fun x => .inl ⟨.inl (l, false), x.2⟩) fun x => .inr ((x.1, l), x.2))
    fun _ => .inl ⟨.inr ⟨l, hl⟩, 0, ()⟩

/-- The location of `D` that is injected at a physical location. -/
def locOf : DirInjL I j M t u B → T
  | .inl ⟨.inl i, _⟩ => i.1
  | .inl ⟨.inr l, _⟩ => l
  | .inr x => x.1.2

theorem locOf_injLoc {l : T} (hl : l ∈ I) (x : OneL j M t u B.L ⊕ Unit) :
    locOf (injLoc hl x) = l := by
  rcases x with (x | x) | x <;> rfl

theorem injLoc_injective {l : T} (hl : l ∈ I) : Function.Injective
    (injLoc hl : OneL j M t u B.L ⊕ Unit → DirInjL I j M t u B) := by
  rintro ((⟨⟨⟩, k, b⟩ | ⟨a, x⟩) | ⟨⟩) ((⟨⟨⟩, k', b'⟩ | ⟨a', x'⟩) | ⟨⟩) h <;>
    simp only [injLoc, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq,
      reduceCtorEq, Prod.mk.injEq, heq_eq_eq, true_and, and_true, false_and] at h ⊢
  all_goals exact h

theorem injK_injLoc (K : B.L → Bool → Set Fault) {l : T} (hl : l ∈ I) :
    (fun x : OneL j M t u B.L ⊕ Unit => injK K (injLoc hl x)) = injOneK K := by
  funext x
  rcases x with (x | x) | x <;> rfl

/-! ### The weights -/

variable {K : B.L → Bool → Set Fault} {q : Bool → ℝ≥0∞} {x : Bool → ℕ → ℝ≥0∞}
  {β g lam ρ γ : ℝ≥0∞} {acc : (B.L → Fault) → Bool} {n : (B.L → Fault) → Bool → Bool → Noise j}
  {e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)}

/-- **Faults of a set of injections** are locally stochastic with the rate of one injection. -/
theorem covK_injected {η : ℝ≥0∞} (h : RepGood K q x β g lam ρ acc n e) (hg : 1 ≤ g) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (hη : injStr t u M q (fun l => γ * x false l) (γ * β) (γ * g) lam ρ j false +
      injStr t u M q (fun l => γ * x true l) (γ * β) (γ * g) lam ρ j true ≤ η)
    {A : Finset D.L} (hA : A ⊆ J) :
    CovK (injK K) q {F : DirInjL J j M t u B → Fault | ∀ l ∈ A, ∃ m,
      injErr acc n e F m l false = true} (η ^ #A) := by
  set E : Set (OneL j M t u B.L ⊕ Unit → Fault) := {G | ∃ m, injVal (pic m (G (.inr ()))).1.1
    (n (partGot (fun _ => acc) (G ∘ Sum.inl) (G ∘ Sum.inl) ()) m false)
      (fun a => injBit (fun x => G (.inl (.inr (a, x))))
        (e (partGot (fun _ => acc) (G ∘ Sum.inl) (G ∘ Sum.inl) ()) (false, a)) m a) m = true}
  have h1 : CovK (injOneK K) q E η := by
    refine Dom.mono (Dom.union (covK_injVal h hg hγ1 hγ false) (covK_injVal h hg hγ1 hγ true))
      (fun G hG => ?_) hη
    obtain ⟨m, hm⟩ := hG
    cases m
    · exact Or.inl hm
    · exact Or.inr hm
  have h2 := CovK.iInter_regions (V := Fault) (q := q) (L := DirInjL J j M t u B) (ι := A)
    (B := injK K) (R := fun _ => OneL j M t u B.L ⊕ Unit)
    (fun l => injLoc (hA l.property)) (fun l => injLoc_injective _)
    (fun l l' a b hab => Subtype.ext (by
      rw [← locOf_injLoc (hA l.property) a, hab, locOf_injLoc]))
    (E := fun _ => E) (v := fun _ => η) (fun l => by rw [injK_injLoc]; exact h1)
  refine h2.mono (fun F hF l => ?_) (le_of_eq ?_)
  · obtain ⟨m, hm⟩ := hF l l.property
    refine ⟨m, ?_⟩
    rw [injErr, ite_eq_left ⟨hA l.property, rfl⟩, rawFault, dite_eq_left (hA l.property)] at hm
    exact hm
  · rw [prod_const, card_univ, Fintype.card_coe]

/-- **Faults at a set of the other locations** have the weight that they have without
injection. -/
theorem covK_ordinary {v : ℝ≥0∞} {E : Set (DirEncL D j M t u B.L → Fault)}
    (h : CovK (encK D K) q E v) :
    CovK (injK K) q {F : DirInjL J j M t u B → Fault | F ∘ offRaw ∈ E} v :=
  CovK.region offRaw_injective (by rw [injK_offRaw]; exact h)

/-! ### The simulated faults -/

/-- **The simulated fault at an injection** is trivial if the injection has no error. -/
theorem trackF_injErr_ne_zero {F : DirInjL J j M t u B → Fault} {l : D.L}
    (hw : ∃ q, (cellAt D l).2.1 = .wait q) (h : trackF D (injErr acc n e F) l ≠ 0) :
    ∃ m, injErr acc n e F m l false = true := by
  by_contra hc
  obtain ⟨q, hq⟩ := hw
  have h1 : ∀ m, injErr acc n e F m l false = 0 := fun m =>
    Bool.not_eq_true _ ▸ fun h => hc ⟨m, h⟩
  have h2 : ∀ m, injErr acc n e F m l true = 0 := fun m => by
    rw [injErr, ite_eq_right fun h => Bool.noConfusion h.2, dirErr, errAt, hq]
    rfl
  refine h ?_
  rw [trackF, h1, h1, h2, h2, asFault_zero]
  rfl

/-- **The simulated fault at another location** is the one without injection. -/
theorem trackF_injErr_of_notMem (F : DirInjL J j M t u B → Fault) {l : D.L} (hl : l ∉ J) :
    trackF D (injErr acc n e F) l = trackF D (dirErr acc n e (F ∘ offRaw)) l := by
  have h1 : ∀ m s, injErr acc n e F m l s = dirErr acc n e (F ∘ offRaw) m l s := fun m s =>
    ite_eq_right fun h => hl h.1
  rw [trackF, trackF, h1, h1, h1, h1]

end Track

end BiasedDirect
