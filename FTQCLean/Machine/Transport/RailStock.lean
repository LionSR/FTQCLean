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
coherent sum over paths of the partner register, the residue from a
previously damaged partner can be carried back as a phase to a
paid location. This needs the explicit `Reuse` conditions. A fixed
set of paid positions gives the simpler fresh-word corollary.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat
open PermutationCat.Quantum (evolve evolve_succ)
open PersistentEnv (Joint envBlock envBlock_kronecker_one_mul)
open scoped Kronecker

namespace AtomArray.Transport.Rail

noncomputable section

open Cat.Timeline
open Echo (rotation rotation_add rotation_zero)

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

def OnSites (S : Finset A) (θ : A → ℝ) := ∀ i, i ∉ S → θ i = 0

namespace OnSites

variable {S T : Finset A} {θ φ : A → ℝ}

omit [Fintype A] [DecidableEq A] in
theorem zero (S : Finset A) : OnSites S 0 := fun _ _ => rfl

omit [Fintype A] [DecidableEq A] in
theorem empty (h : OnSites ∅ θ) : θ = 0 := funext fun i => h i (notMem_empty _)

omit [Fintype A] [DecidableEq A] in
theorem add (h : OnSites S θ) (h' : OnSites S φ) : OnSites S (θ + φ) :=
  fun i hi => by simp [h i hi, h' i hi]

omit [Fintype A] [DecidableEq A] in
theorem mono (h : OnSites S θ) (hs : S ⊆ T) : OnSites T θ :=
  fun i hi => h i (notMem_mono hs hi)

omit [Fintype A] in
theorem split (h : OnSites S θ) (T : Finset A) :
    ∃ α β, OnSites T α ∧ OnSites (S \ T) β ∧ θ = α + β := by
  refine ⟨fun i => if i ∈ T then θ i else 0, fun i => if i ∈ T then 0 else θ i,
    fun i hi => ite_eq_right hi, ?_, ?_⟩
  · intro i hi
    by_cases ht : i ∈ T
    · exact ite_eq_left ht
    · exact (ite_eq_right ht).trans (h i fun he => hi (mem_sdiff.mpr ⟨he,ht⟩))
  · funext i
    by_cases ht : i ∈ T <;> simp [ht]

omit [DecidableEq A] in
theorem supported (h : OnSites S θ) : (rotation θ).IsSupportedOn S := by
  classical
  convert Matrix.isSupportedOn_piKron_ite S (fun i => Echo.turn (θ i)) using 1
  unfold rotation
  refine congrArg piKron (funext fun i => ?_)
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, h i hi, Echo.turn_zero]

end OnSites

/-- `X` and `Y` are the possibly spoiled partner positions on entry
and exit. `V` and `W` are the primary wires along which a phase may
still travel backward at these two cuts. -/
structure Reuse (S : Finset A) (T X Y : Finset B) (V W : Finset A)
    (L : List (Quantum.Op (A ⊕ B))) (G : Quantum.Op A) (fresh : B → F2) : Prop where
  available : X ∪ T ⊆ Y
  backward : W \ S ⊆ V
  commutes : ∀ θ, OnSites (W \ S) θ → rotation θ * G = G * rotation θ
  carries : ∀ x, Available (X \ T) x fresh →
    ∃ (c : ℂ) (θ : A → ℝ), OnSites V θ ∧ Carries (c • (G * rotation θ)) L x

namespace Reuse

variable {S V W : Finset A} {T X Y : Finset B} {x fresh : B → F2}
  {L : List (Quantum.Op (A ⊕ B))} {G : Quantum.Op A} {F : Joint (A ⊕ B) E}
  (R : Reuse S T X Y V W L G fresh)

omit [Fintype B] in
private theorem restrict (hx : Available X x fresh) (T : Finset B) :
    ∃ u, Available T x u ∧ Available (X \ T) u fresh := by
  refine ⟨fun b => if b ∈ T then fresh b else x b, fun b hb => (ite_eq_right hb).symm, ?_⟩
  intro b hb
  by_cases ht : b ∈ T
  · exact ite_eq_left ht
  · exact (ite_eq_right ht).trans (hx b fun he => hb (mem_sdiff.mpr ⟨he,ht⟩))

include R in
theorem motion (hk : Preserves (S.disjSum T) L) (hf : ConfinedTo T S L F)
    (hx : Available X x fresh) (z : B → F2) :
    (¬ Available Y z fresh → tailBlock F x z = 0) ∧
    ∃ θ, OnSites V θ ∧ ∀ i j, ∃ H : Quantum.Op A, H.IsSupportedOn S ∧
      envBlock (tailBlock F x z) i j = H * G * rotation θ := by
  obtain ⟨u,hu,hx'⟩ := restrict hx T
  obtain ⟨c,θ,hθ,hc⟩ := R.carries u hx'
  constructor
  · intro hz
    refine hf.untouched hc hk hu fun he => hz ?_
    intro b hb
    have hn : b ∉ X ∪ T := notMem_mono R.available hb
    exact (he b (fun h => hn (mem_union_right _ h))).trans
      (hx' b fun h => hn (mem_union_left _ (mem_sdiff.mp h).1))
  · refine ⟨θ,hθ,fun i j => ?_⟩
    obtain ⟨H,hH,he⟩ := hf.project hc hk hu z i j
    exact ⟨c • H,hH.smul c, by rw [he, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc]⟩

include R in
/-- Pull an outgoing phase past a layer. Part of it is absorbed in
the current error, and the rest joins the phase due to stale bits. -/
theorem peel (hk : Preserves (S.disjSum T) L) (hf : ConfinedTo T S L F)
    (hx : Available X x fresh) (z : B → F2) {q : A → ℝ} (hq : OnSites W q) :
    ∃ (r : A → ℝ) (D : Joint A E), OnSites V r ∧
      (∀ i j, ∃ H : Quantum.Op A, H.IsSupportedOn S ∧ envBlock D i j = H * G) ∧
      (rotation q ⊗ₖ 1) * tailBlock F x z = D * (rotation r ⊗ₖ 1) := by
  obtain ⟨θ,hθ,hf'⟩ := (R.motion hk hf hx z).2
  obtain ⟨α,β,hα,hβ,rfl⟩ := hq.split S
  let r := β + θ
  let D := (rotation (α + β) ⊗ₖ 1) * tailBlock F x z
  refine ⟨r,D * (rotation (-r) ⊗ₖ 1),(hβ.mono R.backward).add hθ,?_,?_⟩
  · intro i j
    obtain ⟨H,hH,he⟩ := hf' i j
    refine ⟨rotation α * H,hα.supported.mul hH,?_⟩
    have hc := hβ.supported.commute_of_disjoint hH sdiff_disjoint
    have hg : envBlock D i j = rotation α * H * G * rotation r := by
      rw [show D = (rotation (α + β) ⊗ₖ 1) * tailBlock F x z from rfl,
        envBlock_kronecker_one_mul, he, rotation_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ _ H, hc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ G,
        R.commutes β hβ, ← Matrix.mul_assoc, Matrix.mul_assoc, ← rotation_add]
    rw [Cat.Bath.envBlock_right, hg, Matrix.mul_assoc _ (rotation r), ← rotation_add,
      add_neg_cancel, rotation_zero, Matrix.mul_one]
  · rw [Matrix.mul_assoc, ← mul_kronecker_mul, ← rotation_add, neg_add_cancel, rotation_zero,
      Matrix.one_mul, one_kronecker_one, Matrix.mul_one]


/-- A backward induction over phases, combined with a forward
induction over the words still possible on the partner register.
The proof keeps the whole common-bath operator together. -/
theorem transfer (T : Fin n → Finset B) (S : Fin n → Finset A)
    (X : Fin (n + 1) → Finset B) (V : Fin (n + 1) → Finset A)
    (L : Fin n → List (Quantum.Op (A ⊕ B))) (G : Fin n → Quantum.Op A)
    (F : Fin n → Joint (A ⊕ B) E)
    (hk : ∀ t, Preserves ((S t).disjSum (T t)) (L t))
    (hr : ∀ t, Reuse (S t) (T t) (X t.castSucc) (X t.succ)
      (V t.castSucc) (V t.succ) (L t) (G t) fresh)
    (hf : ∀ t, ConfinedTo (T t) (S t) (L t) (F t))
    (K : Submodule ℂ (Joint A E))
    (h : ∀ q, OnSites (V 0) q → ∀ H : Fin n → Joint A E,
      (∀ t i j, ∃ N : Quantum.Op A, N.IsSupportedOn (S t) ∧ envBlock (H t) i j = N * G t) →
      evolve H * (rotation q ⊗ₖ 1) ∈ K)
    {x : B → F2} (hx : Available (X 0) x fresh) (z : B → F2) {p : A → ℝ}
    (hp : OnSites (V (Fin.last n)) p) :
    (rotation p ⊗ₖ 1) * tailBlock (evolve F) x z ∈ K := by
  induction n generalizing x K with
  | zero =>
    have he := h p hp (fun _ => 1) fun t => Fin.elim0 t
    change (1 : Joint A E) * (rotation p ⊗ₖ 1) ∈ K at he
    change (rotation p ⊗ₖ 1) * tailBlock (1 : Joint (A ⊕ B) E) x z ∈ K
    rw [tailBlock_one]
    split
    · simpa only [Matrix.mul_one, Matrix.one_mul] using he
    · simp
  | succ n ih =>
    rw [evolve_succ, tailBlock_mul, Matrix.mul_sum]
    refine K.sum_mem fun w _ => ?_
    by_cases hw : Available (X (Fin.succ 0)) w fresh
    · let B₀ := tailBlock (F 0) x w
      let K' := K.comap (PersistentEnv.sandwich 1 B₀)
      have ht := ih (fun t => T t.succ) (fun t => S t.succ)
        (fun t => X t.succ) (fun t => V t.succ) (fun t => L t.succ) (fun t => G t.succ)
        (fun t => F t.succ) (fun t => hk t.succ) (fun t => hr t.succ) (fun t => hf t.succ)
        K' (fun q hq M hM => ?_) hw hp
      · change (1 : Joint A E) * _ * B₀ ∈ K at ht
        rw [Matrix.one_mul, Matrix.mul_assoc] at ht
        exact ht
      · obtain ⟨r,D,hr',hD,hE⟩ := (hr 0).peel (hk 0) (hf 0) hx w hq
        have ht' := h r hr' (Fin.cons D M) (fun t => ?_)
        · change (1 : Joint A E) * (evolve M * (rotation q ⊗ₖ 1)) * B₀ ∈ K
          rw [Matrix.one_mul, Matrix.mul_assoc, show B₀ = tailBlock (F 0) x w from rfl, hE]
          rw [evolve_succ] at ht'
          simpa only [Fin.cons_zero, Fin.cons_succ, Matrix.mul_assoc] using ht'
        · cases t using Fin.cases with
          | zero => exact hD
          | succ t => exact hM t
    · rw [((hr 0).motion (hk 0) (hf 0) hx w).1 hw, Matrix.mul_zero, Matrix.mul_zero]
      exact K.zero_mem

/-- With a fixed set of paid atoms there is no delayed phase. -/
theorem fixed (hg : Carries G L fresh) (S : Finset A) (T : Finset B) :
    Reuse S T T T ∅ ∅ L G fresh where
  available := by simp
  backward := by simp
  commutes θ h := by
    have he : θ = 0 := funext fun i => h i (by simp)
    simp [he, rotation_zero]
  carries x hx := by
    obtain rfl : x = fresh := funext fun b => hx b (by simp)
    refine ⟨1,0,OnSites.zero _,?_⟩
    simpa only [rotation_zero, Matrix.mul_one, one_smul] using hg

end Reuse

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
  have he := Reuse.transfer (fun _ => T) S (fun _ => T) (fun _ => ∅) L G F hk
    (fun t => Reuse.fixed (hg t) _ _) hf K (fun q hq H hH => by
      simpa only [hq.empty, rotation_zero, one_kronecker_one, Matrix.mul_one] using h H hH)
      hx z (OnSites.zero _)
  simpa only [rotation_zero, one_kronecker_one, Matrix.one_mul] using he

end

end AtomArray.Transport.Rail
