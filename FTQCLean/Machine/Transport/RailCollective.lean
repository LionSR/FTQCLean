/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import FTQCLean.Machine.Transport.RailGates

/-!
# Coherent collective dephasing on the full moving register

The bath can respond jointly to all excitation counts, including
those of leaked pairs. Its response can be a different unitary on
the same bath for every count vector. There is no commutation
condition. At any slot the resulting matrix is in the linear span
of products of classical phase rotations and arbitrary bath maps.
This is an exact finite interpolation, with no bound on the
coefficients required for the support argument.
-/

open Finset Matrix ConstantOverheadCSS PermutationCat
open PersistentEnv (Joint envBlock)
open scoped Kronecker

namespace AtomArray.Transport.Rail

noncomputable section

namespace Collective

variable {X A B E : Type}

section Characters

variable [Fintype B]

def wave (t w : B → ℝ) : ℂ :=
  Complex.exp (((∑ b, t b * w b : ℝ) : ℂ) * Complex.I)

theorem wave_add (t v w : B → ℝ) : wave (t + v) w = wave t w * wave v w := by
  simp only [wave, Pi.add_apply, add_mul, sum_add_distrib, Complex.ofReal_add, Complex.exp_add]

theorem separate {w v : B → ℝ} (h : w ≠ v) : ∃ t, wave t w ≠ wave t v := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.mp h
  let c := Real.pi / (w b - v b)
  refine ⟨fun i => if i = b then c else 0, ?_⟩
  simp only [wave, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  intro he
  have hp : c * w b - c * v b = Real.pi := by
    rw [← mul_sub]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hb)
  have hz : (-1 : ℂ) = 1 := by
    rw [← Complex.exp_pi_mul_I, ← hp, Complex.ofReal_sub, sub_mul, Complex.exp_sub, he,
      div_self (Complex.exp_ne_zero _)]
  norm_num at hz

variable (q : X → B → ℝ)

def waves := Set.range fun t x => wave t (q x)

theorem shift (t : B → ℝ) {f : X → ℂ} (hf : f ∈ Submodule.span ℂ (waves q)) :
    (fun x => wave t (q x)) * f ∈ Submodule.span ℂ (waves q) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    exact Submodule.subset_span ⟨t + u, funext fun x => wave_add _ _ _⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

private theorem isolate (w : B → ℝ) (s : Finset (B → ℝ)) :
    ∃ f ∈ Submodule.span ℂ (waves q), (∀ x, q x = w → f x = 1) ∧
      ∀ x, q x ∈ s → q x ≠ w → f x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_, Submodule.subset_span ⟨0, rfl⟩, fun x _ => ?_, by simp⟩
    simp [wave]
  | @insert y s _ ih =>
    obtain ⟨f, hf, hx, hz⟩ := ih
    by_cases h : w = y
    · subst y
      exact ⟨f, hf, hx, fun x hy h => hz x ((mem_insert.mp hy).resolve_left h) h⟩
    obtain ⟨t, ht⟩ := separate h
    let K := Submodule.span ℂ (waves q)
    refine ⟨_, K.smul_mem (wave t w - wave t y)⁻¹
      (K.sub_mem (shift q t hf) (K.smul_mem (wave t y) hf)), ?_, ?_⟩
    · intro x h
      simp [h, hx x h, inv_mul_cancel₀ (sub_ne_zero.mpr ht)]
    · intro x hy h
      rcases mem_insert.mp hy with he | he
      · simp [he]
      · simp [hz _ he h]

theorem interpolate [Finite X] (f : (B → ℝ) → ℂ) :
    (fun x => f (q x)) ∈ Submodule.span ℂ (waves q) := by
  classical
  let := Fintype.ofFinite X
  let s := univ.image q
  choose p hp hone hzero using fun w => isolate q w s
  have he : (fun x => f (q x)) = ∑ w ∈ s, f w • p w := by
    funext x
    have h : q x ∈ s := mem_image_of_mem _ (mem_univ x)
    rw [Finset.sum_apply, sum_eq_single_of_mem (q x) h]
    · simp [hone _ _ rfl]
    · intro w _ hw
      simp [hzero _ _ h (Ne.symm hw)]
  rw [he]
  exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (hp w)

end Characters


section Environment

variable [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  (q : X → B → ℝ) (V : (B → ℝ) → Matrix E E ℂ)

/-- A unitary acting on the bath conditioned on the entire vector
of commuting observables. No measurement of that vector is made. -/
def coupling : Matrix (X × E) (X × E) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then V (q x.1) x.2 y.2 else 0

theorem gram (h : ∀ x, (V (q x))ᴴ * V (q x) = 1) :
    (coupling q V)ᴴ * coupling q V = 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases he : x = y
  · subst y
    rw [sum_eq_single_of_mem x (mem_univ x)]
    · simpa [coupling, Matrix.one_apply, Matrix.mul_apply] using congrFun (congrFun (h x) i) j
    · intro z _ hz
      simp [coupling, hz]
  · rw [Matrix.one_apply, ite_eq_right (by simp [he])]
    refine sum_eq_zero fun z _ => ?_
    by_cases h : z = x
    · subst z
      simp [coupling, he]
    · simp [coupling, h]

omit [Fintype X] [Fintype E] [DecidableEq E] in
theorem block (i j : E) :
    envBlock (coupling q V) i j = diagonal fun x => V (q x) i j := by
  ext x y
  simp [envBlock, coupling, diagonal_apply]

omit [Fintype X] [Fintype E] [DecidableEq E] in
theorem block_span [Finite X] [Fintype B] (i j : E) :
    envBlock (coupling q V) i j ∈
      Submodule.span ℂ (Set.range fun t => diagonal fun x => wave t (q x)) := by
  rw [block]
  let F := diagonalLinearMap X ℂ ℂ
  let S := Submodule.span ℂ (Set.range fun t => diagonal fun x => wave t (q x))
  change (fun x => V (q x) i j) ∈ S.comap F
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (waves q) ≤ S.comap F)
    (interpolate q fun u => V u i j)
  rintro _ ⟨t, rfl⟩
  exact Submodule.subset_span ⟨t, rfl⟩

end Environment


section Pairs

variable (e : A ↪ B)

def spin (x : F2) : ℝ := if x = 0 then 1 else -1

/-- Plus or minus one on a parked atom. On an active pair this is
twice the difference of one and the excitation count, giving zero for both codewords. -/
def count (x : A ⊕ B → F2) (b : B) : ℝ :=
  spin (x (.inr b)) + Function.extend e (fun a => spin (x (.inl a))) 0 b

theorem active (x : A ⊕ B → F2) (a : A) :
    count e x (e a) = spin (x (.inr (e a))) + spin (x (.inl a)) := by
  simp [count, e.injective.extend_apply]

theorem parked (x : A ⊕ B → F2) {b : B} (hb : ¬∃ a, e a = b) :
    count e x b = spin (x (.inr b)) := by simp [count, Function.extend_apply' _ _ _ hb]

def probe (t : B → ℝ) : Field A B := ⟨t ∘ e, t⟩

variable [Fintype A] [Fintype B]

theorem sum_count (x : A ⊕ B → F2) (t : B → ℝ) :
    ∑ b, t b * count e x b =
      ∑ i, (probe e t).profile e i * spin (x i) := by
  classical
  have hp (b) : (probe e t).profile e (.inr b) = t b := by
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h
      exact ((probe e t).common e a).2
    exact (probe e t).spectator e h
  have he : (∑ b, t b * Function.extend e (fun a => spin (x (.inl a))) 0 b) =
      ∑ a, (probe e t).profile e (.inl a) * spin (x (.inl a)) := by
    rw [← sum_subset (subset_univ (univ.map e)) ?_, Finset.sum_map]
    · exact sum_congr rfl fun a _ => by
        rw [e.injective.extend_apply, ((probe e t).common e a).1]
        rfl
    · intro b _ hb
      have h : ¬∃ a, e a = b := by simpa using hb
      simp [Function.extend_apply' _ _ _ h]
  simp only [count, mul_add, sum_add_distrib, he, Fintype.sum_sum_type, hp]
  exact add_comm _ _

theorem sample (t : B → ℝ) :
    diagonal (fun x => wave t (count e x)) = (probe e t).scalar e • (probe e t).apply e := by
  rw [Field.apply, smul_smul, mul_comm, Field.unimodular, one_smul, Echo.rotation_diagonal]
  refine congrArg diagonal (funext fun x => ?_)
  rw [wave, sum_count, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : x i = 0 <;> simp [Echo.turn, spin, h]

theorem allowed (V : (B → ℝ) → Matrix E E ℂ) (i j : E) :
    envBlock (coupling (count e) V) i j ∈
      Submodule.span ℂ (Set.range fun f : Field A B => f.apply e) := by
  classical
  refine (Submodule.span_le.mpr ?_) (block_span (count e) V i j)
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [sample e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Pairs

/-- A unitary that can occur for free on synchronized flights.
Only a span certificate is needed. In particular its bath blocks
may come from an arbitrary function of the full charge vector. -/
structure Response {Φ : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Shield A B Φ) (E : Type) [Fintype E] [DecidableEq E] where
  U : Joint (A ⊕ B) E
  unitary : Uᴴ * U = 1
  blocks : ∀ i j, envBlock U i j ∈ Submodule.span ℂ (Set.range G.phase)

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype E] [DecidableEq E] {Φ : Type} {G : Shield A B Φ}

/-- The bath may undergo a different unitary for every joint
vector of pair charges and parked spins at every time. -/
def pairs (e : A ↪ B) (V : (B → ℝ) → Matrix E E ℂ)
    (h : ∀ x, (V (count e x))ᴴ * V (count e x) = 1) : Response (Field.shield e) E :=
  ⟨coupling (count e) V, gram _ _ h, allowed _ _⟩

namespace Response

variable (C : Response G E)

/-- An ideal control at a slot, before charged residual noise. -/
def op : Cycle A B → Joint (A ⊕ B) E
  | .flight => C.U
  | .wait => 1 ⊗ₖ 1
  | .pulse m => zeroOp m ⊗ₖ 1

theorem clean {L : Code A B} (h : L.Valid) (x : Cycle A B) (hx : x ∈ L) :
    (C.op x)ᴴ * C.op x = 1 := by
  cases x with
  | wait => simp [op]
  | flight => exact C.unitary
  | pulse m => exact Cat.Bath.lift_gram (Cat.Amplitude.gram_zeroOp _ (h m hx))

theorem span (f : Φ) (x : Cycle A B) (i j : E) :
    envBlock (C.op x) i j ∈ Submodule.span ℂ (Set.range fun f => x.op G f) := by
  cases x with
  | flight => exact C.blocks i j
  | wait | pulse =>
    rw [op, PersistentEnv.envBlock_kronecker]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)

end Response

variable (G : Shield A B Φ) (f : ℕ → Φ) (L : Code A B)
  (h : L.Valid) (C : ℕ → Response G E)

def slot (i : Fin (Code.run G f L).length) : Cycle A B :=
  L.get (Fin.cast (Code.run_length G f L) i)

def drive (h : L.Valid) (C : ℕ → Response G E) : Drive (Code.run G f L) E where
  op i := (C i).op (slot G f L i)
  unitary i := (C i).clean h _ (List.get_mem _ _)
  alphabet i := Set.range fun g => (slot G f L i).op G g
  blocks i := (C i).span (f i) _

theorem written {H : List (Quantum.Op (A ⊕ B))} (hG : (drive G f L h C).Writes H) :
    ∃ g, Code.run G g L = H := by
  obtain ⟨U, hU, rfl⟩ := hG
  change ∀ i, ∃ v, (slot G f L i).op G v = U i at hU
  choose v hv using hU
  let g := fun i => if h : i < (Code.run G f L).length then v ⟨i, h⟩ else f i
  refine ⟨g, List.ext_getElem ?_ ?_⟩
  · rw [List.length_ofFn, Code.run_length, Code.run_length]
  · intro i hi hj
    have hs : i < (Code.run G f L).length := by simpa only [List.length_ofFn] using hj
    rw [List.getElem_ofFn]
    refine (List.getElem_mapIdx (l := L) (f := fun i a => a.op G (g i))
      (i := i) (h := hi)).trans ?_
    simp only [g, dite_eq_left hs]
    exact hv ⟨i, hs⟩

end Collective

end

end AtomArray.Transport.Rail
