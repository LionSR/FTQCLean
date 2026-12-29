/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.RailDetector

/-!
# One initial supply of partners for an entire round

Each stage selects available partners. The supply is prepared
once. There is no reset operation or intermediate measurement. In a
coherent sum over paths of the partner register, every nonzero path
reaches each stage with its unpaid subset fresh. This is true even
if all previous partners are now entangled with a persistent bath.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat
open PermutationCat.Quantum (evolve evolve_succ)
open PersistentEnv (Joint envBlock)
open scoped Kronecker

namespace AtomArray.Transport.Rail

noncomputable section

open Cat.Timeline

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] {n : ℕ}

/-- The allocation only reuses a partner for compatible charges,
including charges incurred while that partner is dormant. -/
def Compatible (e : Fin n → A ↪ B) (S : Fin n → Finset A) : Prop :=
  ∀ t u i j, e t i = e u j → i ∈ S t → j ∈ S u

def reserve (e : Fin n → A ↪ B) (S : Fin n → Finset A) : Finset B :=
  univ.biUnion fun t => (S t).map (e t)

omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem Compatible.matching {e : Fin n → A ↪ B} {S : Fin n → Finset A}
    (h : Compatible e S) (t : Fin n) (i : A) : e t i ∈ reserve e S ↔ i ∈ S t := by
  constructor
  · intro hi
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hi
    obtain ⟨j,hj,he⟩ := mem_map.mp hu
    exact h u t j i he hj
  · intro hi
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_map_of_mem (e t) hi⟩

/-- Only partners outside the charged reserve require freshness. -/
def Available (T : Finset B) (x fresh : B → F2) : Prop := ∀ j, j ∉ T → x j = fresh j

variable {fresh : B → F2}

private theorem fix_word (S : Finset A) {T : Finset B} {x : B → F2} (h : Available T x fresh) :
    ∃ H : Quantum.Op (A ⊕ B), H.IsSupportedOn (S.disjSum T) ∧
      (select A x)ᴴ = H * (select A fresh)ᴴ := by
  let v : A ⊕ B → F2 := Sum.elim 0 (x + fresh)
  let P : Pauli (A ⊕ B) := Pauli.ofX v
  refine ⟨(Pauli.toMatrix P)ᴴ, ?_, ?_⟩
  · refine ((Pauli.isSupportedOn_toMatrix P).mono ?_).conjTranspose
    rintro (i | j) hp
    · simp [P, GenPauli.mem_support, v] at hp
    · apply inr_mem_disjSum.mpr
      by_contra hj
      simp [P, GenPauli.mem_support, v, h j hj, F2.add_self] at hp
  · rw [← Matrix.conjTranspose_mul]
    congr 1
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun f => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec]
    funext d
    have he : Sum.elim d fresh + v = Sum.elim d x := by
      funext i
      rcases i with a | b
      · exact add_zero _
      change fresh b + (x b + fresh b) = x b
      rw [add_left_comm, F2.add_self, add_zero]
    rw [select_mulVec, select_mulVec, Pauli.toMatrix_ofX_mulVec_apply, he]

/-- A single stage has the right support on the full physical array. -/
abbrev ConfinedTo (T : Finset B) (S : Finset A) (L : List (Quantum.Op (A ⊕ B)))
    (F : Joint (A ⊕ B) E) : Prop :=
  FollowedBy (S.disjSum T) L F

section One

variable {T : Finset B} {S : Finset A} {L : List (Quantum.Op (A ⊕ B))}
  {F : Joint (A ⊕ B) E} {x : B → F2} {G : Quantum.Op A}

theorem ConfinedTo.block (h : ConfinedTo T S L F) (hg : Carries G L fresh)
    (hk : Preserves (S.disjSum T) L) (hx : Available T x fresh)
    (z : B → F2) (i j : E) :
    ∃ H : Quantum.Op (A ⊕ B), H.IsSupportedOn (S.disjSum T) ∧
        envBlock (tailBlock F x z) i j = select A z * H * (select A fresh)ᴴ * G := by
  obtain ⟨X,hX,hx'⟩ := fix_word S hx
  obtain ⟨H,hh,he⟩ := h i j
  have hl : Keeps (S.disjSum T) (total L) := by
    rw [total_get]
    exact Keeps.all fun t => hk _ (List.get_mem L t)
  obtain ⟨Y,hY,hmove⟩ := hl hX
  refine ⟨_,hh.mul hY,?_⟩
  rw [tailBlock_entry, he, hx', Matrix.mul_assoc, Matrix.mul_assoc H,
    ← Matrix.mul_assoc (total L), hmove, Matrix.mul_assoc Y, hg]
  simp only [Matrix.mul_assoc]

theorem ConfinedTo.project (h : ConfinedTo T S L F) (hg : Carries G L fresh)
    (hk : Preserves (S.disjSum T) L) (hx : Available T x fresh)
    (z : B → F2) (i j : E) :
    ∃ H : Quantum.Op A, H.IsSupportedOn S ∧ envBlock (tailBlock F x z) i j = H * G := by
  obtain ⟨H,hh,he⟩ := h.block hg hk hx z i j
  exact ⟨_, select_support (hh.mono (disjSum_mono (Subset.refl _) (subset_univ _))) z fresh, he⟩

/-- Any path spoiling an unpaid future partner has zero amplitude. -/
theorem ConfinedTo.untouched (h : ConfinedTo T S L F) (hg : Carries G L fresh)
    (hk : Preserves (S.disjSum T) L) (hx : Available T x fresh)
    {z : B → F2} (hz : ¬ Available T z fresh) : tailBlock F x z = 0 := by
  unfold Available at hz
  push Not at hz
  obtain ⟨b,hs,hb⟩ := hz
  ext ⟨d,i⟩ ⟨a,j⟩
  obtain ⟨H,hh,he⟩ := h.block hg hk hx z i j
  have hz' : select A z * H * (select A fresh)ᴴ = 0 := by
    ext u v
    rw [select_entry]
    exact hh.apply_eq_zero (v := .inr b) (fun h => hs (inr_mem_disjSum.mp h)) hb
  change envBlock (tailBlock F x z) i j d a = _
  rw [he, hz', Matrix.zero_mul]
  rfl

end One

theorem tailBlock_one (x z : B → F2) :
    tailBlock (1 : Joint (A ⊕ B) E) x z = if z = x then 1 else 0 := by
  rw [tailBlock, Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul]
  by_cases h : z = x
  · subst z
    simp [select_iso]
  · have he : select A z * (select A x)ᴴ = 0 := by
      ext u v
      have hne : Sum.elim u z ≠ Sum.elim v x :=
        fun e => h (funext fun i => congrFun e (.inr i))
      simpa [hne, Matrix.one_apply] using select_entry 1 z x u v
    simp [he,h]

/-- Transfer an arbitrary linear condition from logical stage
operators to the actual, single-supply, physical evolution. -/
theorem trajectories (T : Finset B) (S : Fin n → Finset A)
    (L : Fin n → List (Quantum.Op (A ⊕ B))) (G : Fin n → Quantum.Op A)
    (F : Fin n → Joint (A ⊕ B) E)
    (hk : ∀ t, Preserves ((S t).disjSum T) (L t))
    (hg : ∀ t, Carries (G t) (L t) fresh)
    (hf : ∀ t, ConfinedTo T (S t) (L t) (F t))
    (K : Submodule ℂ (Joint A E))
    (h : ∀ H : Fin n → Joint A E,
      (∀ t i j, ∃ N : Quantum.Op A, N.IsSupportedOn (S t) ∧ envBlock (H t) i j = N * G t) →
      evolve H ∈ K)
    {x : B → F2} (hx : Available T x fresh) (z : B → F2) :
    tailBlock (evolve F) x z ∈ K := by
  induction n generalizing x K with
  | zero =>
    have he := h (fun _ => 1) fun t => Fin.elim0 t
    change (1 : Joint A E) ∈ K at he
    change tailBlock (1 : Joint (A ⊕ B) E) x z ∈ K
    rw [tailBlock_one]
    split
    · exact he
    · exact K.zero_mem
  | succ n ih =>
    rw [evolve_succ, tailBlock_mul]
    refine K.sum_mem fun w _ => ?_
    by_cases hw : Available T w fresh
    · let B₀ := tailBlock (F 0) x w
      let K' := K.comap (PersistentEnv.sandwich 1 B₀)
      have ht := ih (fun t => S t.succ) (fun t => L t.succ)
        (fun t => G t.succ) (fun t => F t.succ)
        (fun t => hk t.succ)
        (fun t => hg t.succ) (fun t => hf t.succ) K' (fun M hM => ?_) hw
      · change (1 : Joint A E) * _ * B₀ ∈ K at ht
        rw [Matrix.one_mul] at ht
        exact ht
      · have hM' := h (Fin.cons B₀ M) (fun t => ?_)
        · rw [evolve_succ] at hM'
          change (1 : Joint A E) * evolve M * B₀ ∈ K
          simpa only [Matrix.one_mul, Fin.cons_zero, Fin.cons_succ] using hM'
        · cases t using Fin.cases with
          | zero => exact (hf 0).project (hg 0) (hk 0) hx w
          | succ t => exact hM t
    · rw [(hf 0).untouched (hg 0) (hk 0) hx hw, Matrix.mul_zero]
      exact K.zero_mem

end

end AtomArray.Transport.Rail
