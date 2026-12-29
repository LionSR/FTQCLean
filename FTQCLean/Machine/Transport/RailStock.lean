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

def Fresh (e : A ↪ B) (x : B → F2) : Prop := ∀ i, x (e i) = 1

def Restores (e : A ↪ B) (G : Quantum.Op A) (L : List (Quantum.Op (A ⊕ B))) : Prop :=
  ∀ x, Fresh e x → total L * (select A x)ᴴ = (select A x)ᴴ * G

theorem Restores.carries {e : A ↪ B} {G : Quantum.Op A} {L : List (Quantum.Op (A ⊕ B))}
    (h : Restores e G L) : Carries G L := h 1 fun _ => rfl

theorem Restores.append {e : A ↪ B} {G H : Quantum.Op A}
    {L M : List (Quantum.Op (A ⊕ B))} (h : Restores e G L) (g : Restores e H M) :
    Restores e (H * G) (L ++ M) := by
  intro x hx
  rw [total_append, Matrix.mul_assoc, h x hx, ← Matrix.mul_assoc, g x hx, Matrix.mul_assoc]

theorem ready_select {e : A ↪ B} {x : B → F2} (h : Fresh e x) :
    ready e * (select A x)ᴴ = (select A x)ᴴ := by
  ext w d
  rw [ready, diagonal_mul]
  by_cases hw : Sum.elim d x = w
  · subst w
    unfold Fresh at h
    simp [h]
  · simp [select, hw]

theorem Restores.of_ready {e : A ↪ B} {G : Quantum.Op A}
    {L : List (Quantum.Op (A ⊕ B))} (h : total L * ready e = lift B G * ready e) :
    Restores e G L := by
  intro x hx
  rw [← select_lift, ← ready_select hx, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- If a partner is reused, an earlier charge on it must also pay
for the subsequent use. Thus a qubit can keep its original partner
even through a long sequence of distinct matchings. -/
def Compatible (e : Fin n → A ↪ B) (S : Fin n → Finset A) : Prop :=
  ∀ t u, t < u → ∀ i j, e t i = e u j → i ∈ S t → j ∈ S u

/-- Only unpaid wires require fresh partners. -/
def Available (e : A ↪ B) (S : Finset A) (x : B → F2) : Prop :=
  ∀ i, i ∉ S → x (e i) = 1

private theorem fix_word {e : A ↪ B} {S : Finset A} {x : B → F2} (h : Available e S x) :
    ∃ y : B → F2, Fresh e y ∧ (∀ j, j ∉ S.map e → y j = x j) ∧
      ∃ H : Quantum.Op (A ⊕ B), H.IsSupportedOn (includePartners e S) ∧
        (select A x)ᴴ = H * (select A y)ᴴ := by
  let y : B → F2 := fun j => if j ∈ S.map e then 1 else x j
  have hy (j : B) (hj : j ∉ S.map e) : y j = x j := ite_eq_right hj
  let v : A ⊕ B → F2 := Sum.elim 0 (x + y)
  let P : Pauli (A ⊕ B) := Pauli.ofX v
  refine ⟨y, ?_, hy, (Pauli.toMatrix P)ᴴ, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · exact ite_eq_left (mem_map_of_mem e hi)
    · simpa [y,hi] using h i hi
  · refine ((Pauli.isSupportedOn_toMatrix P).mono ?_).conjTranspose
    rintro (i | j) hp
    · simp [P, GenPauli.mem_support, v] at hp
    · apply inr_mem_disjSum.mpr
      by_contra hj
      simp [P, GenPauli.mem_support, v, hy j hj, F2.add_self] at hp
  · rw [← Matrix.conjTranspose_mul]
    congr 1
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun f => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec]
    funext d
    have he : Sum.elim d y + v = Sum.elim d x := by
      funext i
      cases i <;> simp [v, add_left_comm, F2.add_self]
    rw [select_mulVec, select_mulVec, Pauli.toMatrix_ofX_mulVec_apply, he]

/-- A single stage has the right support on the full physical array. -/
def ConfinedTo (e : A ↪ B) (S : Finset A) (L : List (Quantum.Op (A ⊕ B)))
    (F : Joint (A ⊕ B) E) : Prop :=
  ∀ i j, ∃ H : Quantum.Op (A ⊕ B), H.IsSupportedOn (includePartners e S) ∧
    envBlock F i j = H * total L

section One

variable {e e' : A ↪ B} {S : Finset A} {L : List (Quantum.Op (A ⊕ B))}
  {F : Joint (A ⊕ B) E} {x : B → F2} {G : Quantum.Op A}

theorem ConfinedTo.block (h : ConfinedTo e S L F) (hg : Restores e G L)
    (hk : Preserves (includePartners e S) L) (hx : Available e S x)
    (z : B → F2) (i j : E) :
    ∃ y : B → F2, (∀ j, j ∉ S.map e → y j = x j) ∧
      ∃ H : Quantum.Op (A ⊕ B), H.IsSupportedOn (includePartners e S) ∧
        envBlock (tailBlock F x z) i j = select A z * H * (select A y)ᴴ * G := by
  obtain ⟨y,hy,hey,X,hX,hx'⟩ := fix_word hx
  obtain ⟨H,hh,he⟩ := h i j
  have hl : Keeps (includePartners e S) (total L) := by
    rw [total_get]
    exact Keeps.all fun t => hk _ (List.get_mem L t)
  obtain ⟨Y,hY,hmove⟩ := hl hX
  refine ⟨y,hey,_,hh.mul hY,?_⟩
  rw [tailBlock_entry, he, hx', Matrix.mul_assoc, Matrix.mul_assoc H,
    ← Matrix.mul_assoc (total L), hmove, Matrix.mul_assoc Y, hg y hy]
  simp only [Matrix.mul_assoc]

theorem ConfinedTo.project (h : ConfinedTo e S L F) (hg : Restores e G L)
    (hk : Preserves (includePartners e S) L) (hx : Available e S x)
    (z : B → F2) (i j : E) :
    ∃ H : Quantum.Op A, H.IsSupportedOn S ∧ envBlock (tailBlock F x z) i j = H * G := by
  obtain ⟨y,_,H,hh,he⟩ := h.block hg hk hx z i j
  exact ⟨_, select_support (hh.mono (disjSum_mono (Subset.refl _) (subset_univ _))) z y, he⟩

/-- Any path spoiling an unpaid future partner has zero amplitude. -/
theorem ConfinedTo.untouched {S' : Finset A} (h : ConfinedTo e S L F) (hg : Restores e G L)
    (hk : Preserves (includePartners e S) L)
    (hd : ∀ i j, e i = e' j → i ∈ S → j ∈ S') (hx : Available e S x)
    (hx' : Available e' S' x) {z : B → F2} (hz : ¬ Available e' S' z) :
    tailBlock F x z = 0 := by
  unfold Available at hz
  push Not at hz
  obtain ⟨b,hs,hb⟩ := hz
  have he' : e' b ∉ S.map e := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_map.mp h
    exact hs (hd i b he hi)
  ext ⟨d,i⟩ ⟨a,j⟩
  obtain ⟨y,hy,H,hh,he⟩ := h.block hg hk hx z i j
  have hz' : select A z * H * (select A y)ᴴ = 0 := by
    ext u v
    rw [select_entry]
    refine hh.apply_eq_zero (v := .inr (e' b)) (fun h => he' (inr_mem_disjSum.mp h)) ?_
    change z (e' b) ≠ y (e' b)
    rwa [hy _ he', hx' b hs]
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
theorem trajectories (e : Fin n → A ↪ B) (S : Fin n → Finset A)
    (L : Fin n → List (Quantum.Op (A ⊕ B))) (G : Fin n → Quantum.Op A)
    (F : Fin n → Joint (A ⊕ B) E) (hd : Compatible e S)
    (hk : ∀ t, Preserves (includePartners (e t) (S t)) (L t))
    (hg : ∀ t, Restores (e t) (G t) (L t))
    (hf : ∀ t, ConfinedTo (e t) (S t) (L t) (F t))
    (K : Submodule ℂ (Joint A E))
    (h : ∀ H : Fin n → Joint A E,
      (∀ t i j, ∃ N : Quantum.Op A, N.IsSupportedOn (S t) ∧ envBlock (H t) i j = N * G t) →
      evolve H ∈ K)
    {x : B → F2} (hx : ∀ t, Available (e t) (S t) x) (z : B → F2) :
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
    by_cases hw : ∀ t : Fin n, Available (e t.succ) (S t.succ) w
    · let B₀ := tailBlock (F 0) x w
      let K' := K.comap (PersistentEnv.sandwich 1 B₀)
      have ht := ih (fun t => e t.succ) (fun t => S t.succ) (fun t => L t.succ)
        (fun t => G t.succ) (fun t => F t.succ)
        (fun u v h => hd u.succ v.succ (by simpa using h)) (fun t => hk t.succ)
        (fun t => hg t.succ) (fun t => hf t.succ) K' (fun M hM => ?_) hw
      · change (1 : Joint A E) * _ * B₀ ∈ K at ht
        rw [Matrix.one_mul] at ht
        exact ht
      · have hM' := h (Fin.cons B₀ M) (fun t => ?_)
        · rw [evolve_succ] at hM'
          change (1 : Joint A E) * evolve M * B₀ ∈ K
          simpa only [Matrix.one_mul, Fin.cons_zero, Fin.cons_succ] using hM'
        · cases t using Fin.cases with
          | zero => exact (hf 0).project (hg 0) (hk 0) (hx 0) w
          | succ t => exact hM t
    · obtain ⟨t, ht⟩ := not_forall.mp hw
      rw [(hf 0).untouched (hg 0) (hk 0) (hd 0 _ (Fin.succ_pos _)) (hx 0)
        (hx t.succ) ht, Matrix.mul_zero]
      exact K.zero_mem

end

end AtomArray.Transport.Rail
