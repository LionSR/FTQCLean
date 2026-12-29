/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Rail

/-!
# Fault propagation outside the dual-rail subspace

An error can take a pair to weight zero or two. An arbitrarily large
rotation on that pair is then a genuine physical operation. Push
errors through the remaining controls on the **full** Hilbert space,
and restrict to fresh partners only after the errors have moved.
This avoids a leakage-free hypothesis and a norm cost for the large
rotations. The same partner can be reused within a whole closed stage.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat AmplitudeMasks
open PermutationCat.Quantum (MassBound evolve evolve_succ)
open PersistentEnv (Joint envBlock envBlock_mul envBlock_kronecker Couplings)
open scoped Kronecker MatrixOrder

namespace AtomArray.Transport.Rail

noncomputable section

open Cat.Contacts (Closed Interleaved)
open Cat.Timeline (select tailBlock)

variable {A B E I : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- Conjugation by a control preserves a specified local algebra. -/
def Keeps (S : Finset A) (G : Quantum.Op A) : Prop :=
  ∀ ⦃H : Quantum.Op A⦄, H.IsSupportedOn S →
    ∃ K : Quantum.Op A, K.IsSupportedOn S ∧ G * H = K * G

namespace Keeps

variable {S : Finset A} {G H : Quantum.Op A}

theorem one (S : Finset A) : Keeps S 1 :=
  fun _ h => ⟨_, h, by simp⟩

theorem mul (hg : Keeps S G) (hh : Keeps S H) : Keeps S (G * H) := by
  intro L hl
  obtain ⟨M,hm,h⟩ := hh hl
  obtain ⟨N,hn,g⟩ := hg hm
  exact ⟨N,hn,by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, g, Matrix.mul_assoc]⟩

theorem all {L : Fin n → Quantum.Op A} (h : ∀ i, Keeps S (L i)) :
    Keeps S (evolve L) := by
  induction n with
  | zero => exact one _
  | succ n ih =>
    rw [evolve_succ]
    exact (ih fun t => h t.succ).mul (h 0)

theorem gates {m : FlatCircuit A} (hc : Closed S m) : Keeps S (zeroOp m) := by
  cases m with
  | nil => exact one _
  | cons i m =>
    obtain ⟨g,rfl,_⟩ := hc i List.mem_cons_self
    intro N hn
    rw [zeroOp_gate, Matrix.mul_assoc]
    have hm : Closed S m := fun j hj => hc j (List.mem_cons_of_mem _ hj)
    exact (Interleaved.gate (g := g) hn hm.ideal).collect hc

theorem rotation (S : Finset A) (θ : A → ℝ) : Keeps S (Echo.rotation θ) := by
  intro N hn
  have h : (Echo.rotation θ * N * (Echo.rotation θ)ᴴ).IsSupportedOn S := by
    have he (i : A) : (Echo.turn (-θ i))ᴴ * Echo.turn (-θ i) = 1 := by
      rw [Echo.turn_star, ← Echo.turn_add, neg_add_cancel, Echo.turn_zero]
    have g := hn.piKron_mul_mul_piKron he
    rw [Echo.rotation_star]
    simp only [Echo.turn_star, neg_neg] at g
    exact g
  exact ⟨_, h, by rw [Matrix.mul_assoc, Echo.rotation_unitary, Matrix.mul_one]⟩

end Keeps

/-- Chronological controls. A motion interval can be split into
arbitrarily many shorter intervals. -/
def total (L : List (Quantum.Op A)) : Quantum.Op A := L.reverse.prod

theorem total_get (L : List (Quantum.Op A)) : total L = evolve L.get := by
  simp [total, evolve]

theorem total_append (L M : List (Quantum.Op A)) : total (L ++ M) = total M * total L := by
  simp [total]

def Clean (L : List (Quantum.Op A)) : Prop := ∀ G ∈ L, Gᴴ * G = 1

def Preserves (S : Finset A) (L : List (Quantum.Op A)) : Prop := ∀ G ∈ L, Keeps S G

theorem Clean.append {L M : List (Quantum.Op A)} (h : Clean L) (g : Clean M) :
    Clean (L ++ M) := fun G hG => (List.mem_append.mp hG).elim (h G) (g G)

theorem Preserves.append {S : Finset A} {L M : List (Quantum.Op A)}
    (h : Preserves S L) (g : Preserves S M) : Preserves S (L ++ M) :=
  fun G hG => (List.mem_append.mp hG).elim (h G) (g G)

theorem Clean.gram {L : List (Quantum.Op A)} (h : Clean L) : (total L)ᴴ * total L = 1 := by
  induction L with
  | nil => simp [total]
  | cons G L ih =>
    rw [show total (G :: L) = total L * G by simp [total]]
    exact Cat.Bath.gram_mul (ih fun H hh => h _ (List.mem_cons_of_mem _ hh))
      (h _ List.mem_cons_self)

variable [Fintype E] [DecidableEq E]

/-- With a common bath, a single bath block is a *coherent sum* of
paths. The final perturbation is still supported on the original set. -/
theorem push (G : Fin n → Quantum.Op A) (P : Fin n → Joint A E) {S : Finset A}
    (hg : ∀ t, Keeps S (G t))
    (hp : ∀ t i j, (envBlock (P t) i j).IsSupportedOn S) (i j : E) :
    ∃ H : Quantum.Op A, H.IsSupportedOn S ∧
      envBlock (evolve fun t => P t * (G t ⊗ₖ 1)) i j = H * evolve G := by
  induction n generalizing j with
  | zero =>
    simp only [evolve, List.ofFn_zero, List.reverse_nil, List.prod_nil]
    rw [← one_kronecker_one, envBlock_kronecker]
    exact ⟨_, (Matrix.isSupportedOn_one _).smul _, (Matrix.mul_one _).symm⟩
  | succ n ih =>
    let R := fun t : Fin n => G t.succ
    have hR := Keeps.all (L := R) fun t => hg t.succ
    choose H hH he using fun k => ih R (fun t => P t.succ) (fun t => hg t.succ)
      (fun t => hp t.succ) k
    choose M hM hmove using fun k => hR (hp 0 k j)
    refine ⟨∑ k, H k * M k, ?_, ?_⟩
    · change _ ∈ supportedOperators (fun _ : A => F2) S
      exact sum_mem fun k _ => (hH k).mul (hM k)
    · rw [evolve_succ, evolve_succ G, envBlock_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [he, Cat.Bath.envBlock_right, Matrix.mul_assoc, ← Matrix.mul_assoc (evolve R),
        hmove, Matrix.mul_assoc, Matrix.mul_assoc]

section Driven

variable {L : List (Quantum.Op A)}

def FollowedBy (S : Finset A) (L : List (Quantum.Op A)) (F : Joint A E) : Prop :=
  ∀ i j, ∃ H : Quantum.Op A, H.IsSupportedOn S ∧ envBlock F i j = H * total L

/-- A list of physical controls with a common environment. Its
allowed classical choices may vary independently from slot to slot. -/
structure Drive (L : List (Quantum.Op A)) (E : Type) [Fintype E] [DecidableEq E] where
  op : Fin L.length → Joint A E
  unitary : ∀ t, (op t)ᴴ * op t = 1
  alphabet : Fin L.length → Set (Quantum.Op A)
  blocks : ∀ t i j, envBlock (op t) i j ∈ Submodule.span ℂ (alphabet t)

namespace Drive

variable (D : Drive L E)

def Writes (G : List (Quantum.Op A)) : Prop :=
  ∃ f : Fin L.length → Quantum.Op A, (∀ t, f t ∈ D.alphabet t) ∧ G = List.ofFn f

def realizes (S : Finset A) : Set (Joint A E) :=
  {F | ∃ G, D.Writes G ∧ (Preserves S G → FollowedBy S G F)}

def fixed (E : Type) [Fintype E] [DecidableEq E] (h : Clean L) : Drive L E where
  op i := L.get i ⊗ₖ 1
  unitary t := Cat.Bath.lift_gram (h _ (List.get_mem _ t))
  alphabet i := {L.get i}
  blocks t i j := by
    rw [envBlock_kronecker]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem writes_fixed {h : Clean L} {G : List (Quantum.Op A)}
    (hg : (fixed E h).Writes G) : G = L := by
  obtain ⟨f, hf, rfl⟩ := hg
  rw [show f = L.get from funext fun i => hf i, List.ofFn_get]

omit [Fintype A] [DecidableEq A] in
private theorem expand (R : Joint A E) :
    R = ∑ i, ∑ j, envBlock R i j ⊗ₖ Matrix.single i j (1 : ℂ) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [Matrix.sum_apply]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp [Matrix.single_apply, envBlock, mul_ite]
  · intro i _ hi
    simp [hi]

omit [DecidableEq E] in
private theorem absorb (P : Joint A E) (B : Matrix E E ℂ) {S : Finset A}
    (hp : ∀ i j, (envBlock P i j).IsSupportedOn S) (i j : E) :
    (envBlock (P * (1 ⊗ₖ B)) i j).IsSupportedOn S := by
  rw [envBlock_mul]
  change _ ∈ supportedOperators (fun _ : A => F2) S
  refine sum_mem fun k _ => ?_
  rw [envBlock_kronecker]
  exact (hp _ _).mul ((Matrix.isSupportedOn_one S).smul _)

def factors (t : Fin L.length) (S : Finset A) : Set (Joint A E) :=
  {F | ∃ G ∈ D.alphabet t, ∃ P : Joint A E,
    (∀ i j, (envBlock P i j).IsSupportedOn S) ∧ F = P * (G ⊗ₖ 1)}

theorem at_slot (t : Fin L.length) (P : Joint A E) {S : Finset A}
    (hp : ∀ i j, (envBlock P i j).IsSupportedOn S) :
    P * D.op t ∈ Submodule.span ℂ (D.factors t S) := by
  rw [expand (D.op t), Matrix.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Matrix.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h := D.blocks t i j
  generalize envBlock (D.op t) i j = X at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    refine Submodule.subset_span ⟨x, hx, _, absorb P (Matrix.single i j 1) hp, ?_⟩
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_kronecker, Matrix.mul_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_kronecker, Matrix.mul_smul]
    exact Submodule.smul_mem _ _ hx

end Drive

end Driven

variable (L : List (Quantum.Op A)) (cell : I → Finset A)
  (E : Type) [Fintype E] [DecidableEq E]

/-- One ordered sequence of residual interactions per time slice.
The same environment participates throughout. -/
structure Noise where
  w : Fin L.length → I → ℝ
  act : ∀ t, Couplings cell E (w t)

namespace Noise

variable {L cell E} (P : Noise L cell E)

def applyTo (op : Fin L.length → Joint A E) (a : Fin L.length × I → Mode) : Joint A E :=
  evolve fun t => (P.act t).eval (fun i => a (t, i)) * op t

theorem applyTo_varies (op : Fin L.length → Joint A E) :
    Grouped.Varying (P.applyTo op) (Function.uncurry P.w) := by
  rintro ⟨t,i⟩ a ha
  refine Cat.Timeline.evolve_one (fun m v => (P.act v).eval (fun j => a m (v, j)) *
    op v) t ?_ ?_
  · refine ((P.act t).varies i (fun m j => a m (t, j)) ?_).right _
    exact ⟨ha.here, fun j hj => ha.away _ (by simpa using hj)⟩
  · intro v hv m
    have h : (fun j => a m (v, j)) = fun j => a .actual (v, j) :=
      funext fun j => ha.away _ (by simp [hv]) _
    rw [h]

theorem applyTo_gram (op : Fin L.length → Joint A E) (hg : ∀ t, (op t)ᴴ * op t = 1)
    (a : Fin L.length × I → Mode) :
    (P.applyTo op a)ᴴ * P.applyTo op a ≤ 1 ∧
    (a = (fun _ => .actual) → (P.applyTo op a)ᴴ * P.applyTo op a = 1) := by
  refine Cat.Timeline.evolve_gram _ ?_
  intro t
  refine ⟨gram_mul_le ((P.act t).gram _) (hg t).le, ?_⟩
  rintro rfl
  exact Cat.Bath.gram_mul (P.act t).full (hg t)

theorem applyTo_span (D : Drive L E) {S : Finset A} {a : Fin L.length × I → Mode}
    (h : ∀ t i, a (t, i) ≠ .ideal → cell i ⊆ S) :
    P.applyTo D.op a ∈ Submodule.span ℂ (D.realizes S) := by
  refine Cat.Spectators.evolve_span _ (fun t => D.factors t S)
    (fun t => D.at_slot _ _ ((P.act t).block_support (h t))) ?_
  intro M hM
  choose G hG R hR he using hM
  refine Submodule.subset_span ⟨List.ofFn G, ⟨G, hG, rfl⟩, ?_⟩
  intro hk i j
  rw [funext he]
  exact push G R (fun t => hk _ (List.mem_ofFn.mpr ⟨t, rfl⟩)) hR i j

def run := P.applyTo (fun t => L.get t ⊗ₖ 1)

theorem varying : Grouped.Varying P.run (Function.uncurry P.w) :=
  P.applyTo_varies _

theorem gram (h : Clean L) (a : Fin L.length × I → Mode) :
    (P.run a)ᴴ * P.run a ≤ 1 ∧ (a = (fun _ => .actual) → (P.run a)ᴴ * P.run a = 1) :=
  P.applyTo_gram _ (fun t => Cat.Bath.lift_gram (h _ (List.get_mem L t))) a

theorem support {S : Finset A} (hc : Preserves S L) {a : Fin L.length × I → Mode}
    (h : ∀ t i, a (t, i) ≠ .ideal → cell i ⊆ S) (i j : E) :
    ∃ H : Quantum.Op A, H.IsSupportedOn S ∧ envBlock (P.run a) i j = H * total L := by
  rw [total_get]
  exact push L.get (fun t => (P.act t).eval (fun i => a (t, i)))
    (fun t => hc _ (List.get_mem L t)) (fun t => (P.act t).block_support (h t)) i j

end Noise

section Projection

variable {E} [Fintype B] [DecidableEq B]

/-- An ideal implementation must restore the secondary word. Only
the input, not the output, has to be fresh in a noisy run. -/
def Carries (G : Quantum.Op A) (L : List (Quantum.Op (A ⊕ B))) (w : B → F2 := 1) : Prop :=
  total L * (select A w)ᴴ = (select A w)ᴴ * G

theorem Carries.append {G H : Quantum.Op A} {L M : List (Quantum.Op (A ⊕ B))}
    {w : B → F2} (h : Carries G L w) (g : Carries H M w) : Carries (H * G) (L ++ M) w := by
  rw [Carries, total_append, Matrix.mul_assoc, h, ← Matrix.mul_assoc, g, Matrix.mul_assoc]

variable {L : List (Quantum.Op (A ⊕ B))} {cell : I → Finset (A ⊕ B)}
  (P : Noise L cell E)

/-- Trace out the partners at the end of the stage. No selection for
successful return to the initial subspace is made. -/
def discard (a : Fin L.length × I → Mode) (z : B → F2) : Joint A E :=
  tailBlock (P.run a) 1 z

theorem discard_bound {p : Prop} (hc : Clean L) (a : Fin L.length × I → Mode)
    (he : p → a = fun _ => .actual) (v : (A → F2) × E → ℂ) :
    MassBound p (mass fun z => discard P a z *ᵥ v) (star v ⬝ᵥ v) :=
  Cat.Timeline.tail_bound (P.gram hc a).1 ((P.gram hc a).2 ∘ he) _ _

theorem discard_block {G : Quantum.Op A} {S : Finset A} {T : Finset B}
    (hc : Preserves (S.disjSum T) L) (hg : Carries G L) {a : Fin L.length × I → Mode}
    (h : ∀ t i, a (t, i) ≠ .ideal → cell i ⊆ S.disjSum T) (z : B → F2) (i j : E) :
    ∃ H : Quantum.Op A, H.IsSupportedOn S ∧ envBlock (discard P a z) i j = H * G := by
  obtain ⟨N,hn,he⟩ := P.support hc h i j
  have hs : N.IsSupportedOn (S.disjSum univ) :=
    hn.mono (disjSum_mono (Subset.refl _) (subset_univ _))
  refine ⟨_, Cat.Timeline.select_support hs z 1, ?_⟩
  rw [discard, Cat.Timeline.tailBlock_entry, he, Matrix.mul_assoc, Matrix.mul_assoc, hg]
  simp only [Matrix.mul_assoc]

theorem discard_varies (z : B → F2) :
    Grouped.Varying (fun a => discard P a z) (Function.uncurry P.w) := by
  intro l a ha
  exact (P.varying l a ha).map
    (PersistentEnv.sandwich (select A z ⊗ₖ 1) ((select A (1 : B → F2))ᴴ ⊗ₖ 1))

end Projection

end

end AtomArray.Transport.Rail
