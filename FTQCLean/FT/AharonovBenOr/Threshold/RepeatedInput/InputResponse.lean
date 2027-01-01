/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.JointReplacement

/-!
# Responses at one basis input

A linear response tested at a single basis input, and the conversion of a classical input at the
first gate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

variable {T X Y Z : Ports}

/-!
## Local replacement masks as a special case of joint responses

Each signed-expansion comparison uses actual trace preserving
channels on the exposed sites. The proof here checks that it
therefore satisfies the same sparse readout criterion.
-/

namespace Net

variable (u : Net G J A B) (h : J → Bool) (d : Hardware G J)

theorem run_supports : u.Supports (G.intact J) h (u.run h d) := by
  refine ⟨u.run_tp h d, ?_⟩
  induction u with
  | gate j g =>
    rw [run, full]
    split
    · exact Submodule.mem_top
    exact Submodule.subset_span rfl
  | thenDo u v hu hv =>
    have he : ((v.run h d).comp (u.run h d)).adjoint.map =
        (u.run h d).adjoint.map.comp (v.run h d).adjoint.map :=
      LinearMap.ext (pull_comp _ _)
    exact he.symm ▸ full_seq hu hv
  | both u v hu hv =>
    rw [run, ← pullPair_pull]
    exact full_both hu hv
  | wires u i o hu =>
    rw [run, ← realign_pull]
    exact full_wires i o hu

theorem run_accounts : u.Accounts (G.intact J) h (u.run h d) := by
  cases u with
  | thenDo u v => exact (u.run_supports h d).seq (v.run_supports h d)
  | _ => exact ⟨run_supports _ h d, True.intro⟩

end Net

/-!
## Classical input conversion at the first occupied transition

A choice of a function on each external port is part of the
symbol. Only the first gate touching the input applies it. A vacant
choice leaves the gate unchanged, including on superpositions.
-/

namespace InputMap

abbrev Plan (Q A : Ports) := Option (A → Q → Q)

def value (v : Plan Q A) (x : Wire A Q) : Wire A Q :=
  match v with
  | none => x
  | some p => fun i => p i (x i)

def along (v : Plan Q A) (f : B → A) : Plan Q B := v.map (· ∘ f)

theorem restrict (v : Plan Q A) (f : B → A) (x : Wire A Q) :
    value (along v f) (x ∘ f) = value v x ∘ f := by
  cases v <;> rfl

def recode (p : A → Q → Q) : Device Q A A where
  Index := Wire A Q
  op x := Matrix.single (value (some p) x) x 1

theorem recode_tp (p : A → Q → Q) : (recode p).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  ext i j
  change (∑ x : Wire A Q, ((recode p).op x)ᴴ * (recode p).op x) i j = _
  simp [Matrix.sum_apply, recode, Matrix.single_apply,
    Matrix.one_apply, ite_and, eq_comm]

theorem recode_pull (p : A → Q → Q) (X : Act Q A A) (x : Wire A Q) :
    (recode p).adjoint.map X x x = X (value (some p) x) (value (some p) x) := by
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  change (∑ y : Wire A Q,
    (((recode p).op y)ᴴ * X * (((recode p).op y)ᴴ)ᴴ) x x) = _
  simp [Matrix.mul_apply, recode, Matrix.single_apply, ite_and]

def first (U : Device Q A B) : Plan Q A → Device Q A B
  | none => U
  | some p => U.comp (recode p)

theorem first_tp {U : Device Q A B} (h : U.IsTP) (v : Plan Q A) : (first U v).IsTP := by
  cases v with
  | none => exact h
  | some p => exact h.comp (recode_tp p)

theorem first_pull (U : Device Q A B) (v : Plan Q A) (X : Act Q B B) (x : Wire A Q) :
    (first U v).adjoint.map X x x = U.adjoint.map X (value v x) (value v x) := by
  cases v with
  | none => rfl
  | some p =>
    rw [first, pull_comp, recode_pull]

def alphabet (G : Alphabet Q) : Alphabet Q where
  Symbol := Σ g : G.Symbol, Plan Q (G.input g)
  input g := G.input g.1
  output g := G.output g.1
  gate g := first (G.gate g.1) g.2
  complete g := first_tp (G.complete _) g.2

theorem bounded (h : G.Bounded b) : (alphabet G).Bounded b := fun g => h g.1

end InputMap

/-!
## An input conversion with no additional occurrence numbers

In a serial composition only the leading circuit sees the external
symbols. Each simultaneous branch gets its own part of the plan.
-/

namespace Net

open InputMap

def primeInputs : {A B : Ports} → Net G J A B → Plan Q A → Net (alphabet G) J A B
  | _, _, .gate j g, p => Net.gate (G := alphabet G) j ⟨g,p⟩
  | _, _, .thenDo u v, p => .thenDo (primeInputs u p) (primeInputs v none)
  | _, _, .both u v, p =>
    .both (primeInputs u (along p Sum.inl)) (primeInputs v (along p Sum.inr))
  | _, _, .wires u i o, p => .wires (primeInputs u (along p i.symm)) i o

theorem prime_events (u : Net G J A B) (p : Plan Q A) :
    (u.primeInputs p).events = u.events := by
  induction u <;> simp_all only [primeInputs, events]

theorem prime_ticks (u : Net G J A B) (p : Plan Q A) :
    (u.primeInputs p).ticks = u.ticks := by
  induction u <;> simp_all only [primeInputs, ticks]

theorem prime_timed (u : Net G J A B) (p : Plan Q A) :
    (u.primeInputs p).Timed ↔ u.Timed := by
  induction u <;> simp_all only [primeInputs, Timed, prime_ticks]

theorem prime_space (u : Net G J A B) (p : Plan Q A) :
    (u.primeInputs p).space = u.space := by
  induction u with
  | gate _ _ => rfl
  | thenDo u v hu hv | both u v hu hv => rw [primeInputs, space, space, hu, hv]
  | wires u _ _ hu => rw [primeInputs, space, space, hu]

theorem prime_none (u : Net G J A B) (h : J → Bool) :
    (u.primeInputs none).full ((alphabet G).intact _) h = u.full (G.intact _) h := by
  induction u with
  | gate _ _ => rfl
  | thenDo u v hu hv | both u v hu hv =>
    simp only [primeInputs, full, along, Option.map_none, hu, hv]
  | wires u _ _ hu => simp only [primeInputs, full, along, Option.map_none, hu]

end Net

/-!
## Testing a linear response at one basis input

A comparison map for a damaged transition need only return the
right evaluation on that input. No positivity of auxiliary summands
in the joint expansion is required.
-/

namespace Point

def Matches (x y : Wire A Q) (L R : Pull Q A B) :=
  ∀ X, L X x x = R X y y

def copies (x y : Wire A Q) (U : PullSpace Q A B) : PullSpace Q A B where
  carrier := {L | ∃ R ∈ U, Matches x y L R}
  zero_mem' := ⟨0, U.zero_mem, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨R, hr, hm⟩ ⟨T, ht, hn⟩
    refine ⟨_, U.add_mem hr ht, fun X => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, Matrix.add_apply, Matrix.add_apply, hm, hn]
  smul_mem' := by
    rintro z _ ⟨R, hr, hm⟩
    refine ⟨_, U.smul_mem z hr, fun X => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Matrix.smul_apply, Matrix.smul_apply, hm]

variable {x y : Wire A Q} {L R : Pull Q A B}

theorem any (x y : Wire A Q) (L : Pull Q A B) : L ∈ copies x y ⊤ := by
  let M : Pull Q A B := {
    toFun X := L X x x • (1 : Act Q A A)
    map_add' X Y := by rw [map_add, Matrix.add_apply, add_smul]
    map_smul' z X := by rw [map_smul, Matrix.smul_apply, smul_smul]; rfl }
  refine ⟨M, Submodule.mem_top, fun X => ?_⟩
  change L X x x = (L X x x • (1 : Act Q A A)) y y
  simp

theorem Matches.both {M N : Pull Q C D} {a b : Wire (side A C) Q}
    (h : Matches (split A C Q a).1 (split A C Q b).1 L R)
    (k : Matches (split A C Q a).2 (split A C Q b).2 M N) :
    Matches a b (pullPair L M) (pullPair R N) := by
  intro X
  simp only [pullPair, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
    beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, h _, k _]

theorem Matches.route (i : C ≃ A) (o : D ≃ B) {a b : Wire C Q}
    (h : Matches (move Q i a) (move Q i b) L R) :
    Matches a b (realign i o L) (realign i o R) :=
  fun X => h (rename o.symm o.symm X)

end Point

namespace Net

open InputMap

/-!
## Joint linear comparison after changing the external alphabet

Clean first gates act on the designated basis symbols. Struck
first gates may act on the entire original input port. Tensor
composition extends this argument to jointly damaged layers.
-/

theorem prime_full (u : Net G J A B) (p : Plan Q A) (h : J → Bool) (x : Wire A Q) :
    (u.primeInputs p).full ((alphabet G).intact _) h ≤
      Point.copies x (value p x) (u.full (G.intact _) h) := by
  induction u with
  | gate j g =>
    change (if h j then ⊤ else Submodule.span ℂ {(first (G.gate g) p).adjoint.map}) ≤
      Point.copies x (value p x) (if h j then ⊤ else Submodule.span ℂ {(G.gate g).adjoint.map})
    split
    · exact fun L _ => Point.any x _ L
    apply Submodule.span_le.mpr
    rintro _ rfl
    exact ⟨_, Submodule.subset_span rfl, fun X => first_pull (G.gate g) p X x⟩
  | thenDo u v hu _ =>
    rw [primeInputs, full, prime_none]
    refine paired_le fun L hl R hr => ?_
    obtain ⟨M, hm, he⟩ := hu p x hl
    exact ⟨_, full_seq hm hr, fun X => he (R X)⟩
  | both u v hu hv =>
    rw [primeInputs, full]
    refine paired_le fun L hl R hr => ?_
    obtain ⟨M, hm, he⟩ := hu _ (x ∘ Sum.inl) hl
    obtain ⟨N, hn, hf⟩ := hv _ (x ∘ Sum.inr) hr
    cases p <;> exact ⟨_, full_both hm hn, Point.Matches.both he hf⟩
  | wires u i o hu =>
    rw [primeInputs, full]
    rintro _ ⟨L, hl, rfl⟩
    obtain ⟨M, hm, he⟩ := hu _ (x ∘ i.symm) hl
    cases p <;> exact ⟨_, full_wires i o hm, Point.Matches.route i o he⟩

/-!
## Retaining the cut before the terminal reader

Only the first part is tested at one basis point.
-/

def ReaderCut (h : J → Bool) :
    {A B : Ports} → Net G J A B → Pull Q A B → Prop
  | _, _, .thenDo u v, L =>
    ∃ X ∈ u.full (G.intact _) h, (X, L) ∈ cutPairs (u.full (G.intact _) h) (v.full (G.intact _) h)
  | _, _, .gate _ _, _ => True
  | _, _, .both _ _, _ => True
  | _, _, .wires _ _ _, _ => True

structure AtInput (u : Net G J A B) (h : J → Bool) (x : Wire A Q) (L : Pull Q A B) :
    Prop where
  mem : L ∈ u.full (G.intact _) h
  norm : L 1 x x = 1
  cut : u.ReaderCut h L

/-- Every pair on a cut agrees at one basis input with a pair for the original first gates. -/
theorem prime_cut (u : Net G J A B) (v : Net G J B C) (p : Plan Q A) (h : J → Bool)
    (x : Wire A Q) {K : Pull Q A B} {M : Pull Q A C}
    (hm : (K, M) ∈ cutPairs ((u.primeInputs p).full ((alphabet G).intact _) h)
      (v.full (G.intact _) h)) :
    ∃ K' M', (K', M') ∈ cutPairs (u.full (G.intact _) h) (v.full (G.intact _) h) ∧
      Point.Matches x (value p x) K K' ∧ Point.Matches x (value p x) M M' := by
  refine Submodule.span_induction (p := fun q _ => ∃ K' M',
    (K', M') ∈ cutPairs (u.full (G.intact _) h) (v.full (G.intact _) h) ∧
      Point.Matches x (value p x) q.1 K' ∧ Point.Matches x (value p x) q.2 M') ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨L, hl, R, hr, h₁, rfl⟩
    obtain ⟨T, ht, he⟩ := prime_full u p h x hl
    exact ⟨T, _, cut_mem ht hr h₁, he, fun X => he (R X)⟩
  · exact ⟨0, 0, Submodule.zero_mem _, fun _ => rfl, fun _ => rfl⟩
  · rintro q q' _ _ ⟨K, M, hm, h₁, h₂⟩ ⟨K', M', hm', h₁', h₂'⟩
    exact ⟨_, _, Submodule.add_mem _ hm hm', fun X => congrArg₂ (· + ·) (h₁ X) (h₁' X),
      fun X => congrArg₂ (· + ·) (h₂ X) (h₂' X)⟩
  · rintro a q _ ⟨K, M, hm, h₁, h₂⟩
    exact ⟨_, _, Submodule.smul_mem _ a hm, fun X => congrArg (a * ·) (h₁ X),
      fun X => congrArg (a * ·) (h₂ X)⟩

theorem at_input (u : Net G J A B) (p : Plan Q A) (x : Wire A Q) {h : J → Bool}
    {M : Device Q A B} (ha : (u.primeInputs p).Accounts ((alphabet G).intact _) h M) :
    ∃ R, u.AtInput h (value p x) R ∧ Point.Matches x (value p x) M.adjoint.map R := by
  have hn (R : Pull Q A B) (he : Point.Matches x (value p x) M.adjoint.map R) :
      R 1 (value p x) (value p x) = 1 := by
    rw [← he, pull_one _ ha.tp, Matrix.one_apply_eq]
  obtain ⟨R, hr, he⟩ := prime_full u p h x ha.mem
  cases u with
  | thenDo u v =>
    obtain ⟨X, hx, hm⟩ := ha.stages
    change _ ∈ cutPairs _ ((v.primeInputs none).full _ h) at hm
    rw [prime_none] at hm
    obtain ⟨K, M', hc, _, eq⟩ := prime_cut u v p h x hm
    exact ⟨M', ⟨(cut_full hc).2, hn _ eq, K, (cut_full hc).1, hc⟩, eq⟩
  | _ => exact ⟨R, ⟨hr, hn R he, True.intro⟩, he⟩

end Net

/-!
## Transporting a tested response through the exact wire ledger

The test point and the observables use opposite directions of the
same digit equivalence. Occurrence numbers do not change.
-/

namespace Net

theorem unroll_point {L : Alphabet (words S Q)} {u : Net L J A B} {h : J → Bool}
    {x : Wire A (words S Q)} {M : Pull Q (grid A S) (grid B S)}
    (hu : u.unroll.AtInput h ((collect A S Q).symm x) M) :
    u.AtInput h x (gather M) := by
  refine ⟨unroll_full _ _ hu.mem, ?_, ?_⟩
  · rw [gather_one]
    exact hu.norm
  cases u with
  | thenDo u v =>
    obtain ⟨X, hx, hm⟩ := hu.cut
    exact ⟨gather X, unroll_full _ _ hx, gather_cut (cut_mono (unroll_full _ _)
      (unroll_full _ _) hm)⟩
  | _ => exact True.intro

theorem index_point (u : Net G J A B) (i : J → O) (a : O → Bool) (b : J → Bool)
    (he : ∀ j ∈ u.events, a (i j) = b j) {x : Wire A Q} {M : Pull Q A B}
    (hu : (u.index i).AtInput a x M) : u.AtInput b x M := by
  refine ⟨by rw [← full_index u i a b he]; exact hu.mem, hu.norm, ?_⟩
  cases u with
  | thenDo u v =>
    obtain ⟨X, hx, hm⟩ := hu.cut
    have hu' := full_index u i a b fun j hj => he j (by simp [events, hj])
    have hv' := full_index v i a b fun j hj => he j (by simp [events, hj])
    refine ⟨X, hu' ▸ hx, ?_⟩
    rw [← hu', ← hv']
    exact hm
  | _ => exact True.intro

end Net

section

open SupportedChannel

/-!
## The measured diagonal functional on a basis input

The classical probability is one diagonal entry of a pullback.
This description commutes with both grouping the register and
recovering a leaked symbol.
-/

namespace Point

variable [DecidableEq O]

def outcome (x : Wire A Q) (f : Wire B Q → O) (L : Pull Q A B) (z : O) :=
  (L (Matrix.fiberProj f z) x x).re

theorem prepared (x : Wire A Q) (M : Act Q A A) (i j : Wire start Q) :
    (Entrance.prepare x).adjoint.map M i j = M x x := by
  change (KrausFamily.single (loadWord x)ᴴ).map M i j = _
  rw [KrausFamily.map_single, Matrix.conjTranspose_conjTranspose]
  simp [Matrix.mul_apply, loadWord]

theorem observed (x : Wire A Q) (f : Wire B Q → O) (K : Device Q A B) :
    born f (K.map (Entrance.density x)) = outcome x f K.adjoint.map := by
  funext z
  rw [born, Terminal.Records.mass_at, Entrance.density,
    (Entrance.prepare x).trace_map_mul, Matrix.one_mul, Matrix.trace, Fintype.sum_unique]
  exact congrArg Complex.re (prepared x _ _ _)

theorem grouped (x : Wire A (words S Q)) (f : Wire B (words S Q) → O)
    (M : Pull Q (grid A S) (grid B S)) :
    outcome ((collect A S Q).symm x) (f ∘ collect B S Q) M = outcome x f (gather M) := by
  have he (z) : Matrix.fiberProj (f ∘ collect B S Q) z =
      (Matrix.fiberProj f z).submatrix (collect B S Q) (collect B S Q) := by
    ext i j
    simp [Matrix.fiberProj, Matrix.diagonal_apply]
  funext z
  rw [outcome, he, outcome, gather_apply]
  rfl

end Point

namespace Adapter

variable (a : Adapter Q T) [DecidableEq O]

theorem unpack_test (f : Wire B Q → O) (z : O) :
    (a.unpack B).adjoint.map (Matrix.fiberProj f z) = Matrix.fiberProj (f ∘ a.output) z := by
  ext x y
  rw [a.unpack_pull]
  by_cases he : x = y
  · subst y
    simp [Matrix.fiberProj]
  rw [Matrix.fiberProj, Matrix.fiberProj, Matrix.diagonal_apply_ne _ he]
  split
  · rename_i ht
    have hn : a.output x ≠ a.output y :=
      fun ho => he (funext fun i => a.unique (congrFun ht i) (congrFun ho i))
    exact Matrix.diagonal_apply_ne _ hn
  rfl

theorem lower_point (x : Wire A Q) (f : Wire B Q → O) (L : Pull T A B) :
    Point.outcome x f (a.lowerPull L) = Point.outcome (a.input x) (f ∘ a.output) L := by
  funext z
  rw [Point.outcome, a.lowerPull_apply, a.pack_pull, a.unpack_test]
  rfl

end Adapter

/-!
## Reading a pointwise response through a physical terminal circuit

The prefix may have only pointwise normalization. The terminal
channel still pulls identity back to identity at the temporal cut.
-/

theorem Terminal.point_before [Finite O] [DecidableEq O]
    {v : Terminal G J B} {u w : Net G J A B} {x : Wire A Q}
    {f g : Wire B Q → O} {h : J → Bool}
    (hv : v.Records u h f g) (hu : w.path h ≤ serial (u.path h) ⊤)
    {M : Pull Q A B} (hm : (v.finish w).AtInput h x M) :
    ∃ K ∈ w.full (G.intact _) h, K 1 x x = 1 ∧
      Point.outcome x g M = Point.outcome x f K := by
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    refine ⟨M, hm.mem, hm.norm, ?_⟩
    funext b
    have he := hv.complete_before
      (cross_pull D fun _ => Submodule.subset_span (Set.mem_singleton _))
      (pull_one _ (Coding.identity_tp _ _)) hu (w.full_le _ hm.mem) b
    have hd (Y) : D.adjoint.map Y = Y := by
      change (KrausFamily.single (1 : Act Q B B)ᴴ).map Y = _
      simp [KrausFamily.map_single]
    rw [hd] at he
    rw [Point.outcome, Point.outcome, he]
  obtain ⟨K, hk, hc⟩ := hm.cut
  refine ⟨K, hk, ?_, ?_⟩
  · rw [← cut_one hc]
    exact hm.norm
  funext b
  rw [Point.outcome, Point.outcome, cut_value hc fun _ hl _ hr h₁ =>
    hv.complete_before (t.full_le _ hr) h₁ hu (w.full_le _ hl) b]

end

end

end FTQCLean.AharonovBenOr.Network
