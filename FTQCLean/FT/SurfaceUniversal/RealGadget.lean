/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.WordThreshold

/-!
# Gadgets: complete noisy instruments realizing one instruction

A `Gadget enc K p β` is what a noisy physical operation must provide in order to stand for one
instruction with Kraus family `K` in a `Realization`: fault slots, records with a recorded bit,
one operator for every set of faulty slots and every record, such that

* for every fault set the operators form a complete Kraus family on the whole physical space;
* outside a failure event, witnessed by fault sets of weight at most `β`, the operator acts on
  encoded states as a multiple of the encoded Kraus operator of the recorded bit.

Nothing is asked about the multiple. `Gadget.sum_normSq_scalar_le` derives the unbiasedness
that a `Realization` needs from completeness alone: every Kraus operator of an instruction is
zero or attains norm one (`LInstr.kraus_eq_zero_or_unit`), so the squared multiples of the good
records with a given bit sum to at most one. This is why the scalar hidden in `Step.law` is
never needed.

`Gadget.seq` composes a gadget with one that realizes `skip`, as the noisy memory of the patches
that wait while the first acts; `Witnessed.or_of_disjoint` and `Witnessed.comap_exists` are the
rules for the weights of failure events read off a larger set of locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 and Theorem 10.4 (the gadgets are those of Sections 17.3.2 to 17.3.4).
-/

open Finset Matrix

namespace SurfaceComputation

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Squared norms of vectors are nonnegative. -/
theorem vecNormSq_nonneg {V : Type*} [Fintype V] (ψ : V → ℂ) : 0 ≤ vecNormSq ψ :=
  Finset.sum_nonneg fun v _ => Complex.normSq_nonneg (ψ v)

/-- A basis vector has squared norm one. -/
theorem vecNormSq_single {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    vecNormSq (Pi.single u (1 : ℂ)) = 1 := by
  rw [vecNormSq, Finset.sum_eq_single u (fun v _ hv => by simp [Pi.single_eq_of_ne hv])
    (by simp)]
  simp

/-- An idempotent operator is zero or fixes a unit vector, hence attains norm one. -/
theorem eq_zero_or_unit_of_idem {V : Type*} [Fintype V] (P : Matrix V V ℂ)
    (hP : ∀ ψ, P *ᵥ (P *ᵥ ψ) = P *ᵥ ψ) :
    P = 0 ∨ ∃ φ : V → ℂ, vecNormSq φ = 1 ∧ vecNormSq (P *ᵥ φ) = 1 := by
  classical
  by_cases h : ∃ ψ, P *ᵥ ψ ≠ 0
  · obtain ⟨ψ, hψ⟩ := h
    have hn : 0 < vecNormSq (P *ᵥ ψ) := by
      refine lt_of_le_of_ne (vecNormSq_nonneg _) fun h0 => hψ ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
        Complex.normSq_nonneg ((P *ᵥ ψ) v)).mp h0.symm
      exact funext fun v => Complex.normSq_eq_zero.mp (this v (Finset.mem_univ v))
    set n := vecNormSq (P *ᵥ ψ)
    have hφ : vecNormSq (((Real.sqrt n)⁻¹ : ℝ) • (P *ᵥ ψ) : V → ℂ) = 1 := by
      rw [show (((Real.sqrt n)⁻¹ : ℝ) • (P *ᵥ ψ) : V → ℂ) =
          (((Real.sqrt n)⁻¹ : ℝ) : ℂ) • (P *ᵥ ψ) from rfl, vecNormSq_smul,
        Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hn.le, inv_mul_cancel₀ hn.ne']
    refine Or.inr ⟨_, hφ, ?_⟩
    rw [show (((Real.sqrt n)⁻¹ : ℝ) • (P *ᵥ ψ) : V → ℂ) =
        (((Real.sqrt n)⁻¹ : ℝ) : ℂ) • (P *ᵥ ψ) from rfl, Matrix.mulVec_smul, hP]
    exact hφ
  · push Not at h
    refine Or.inl (Matrix.ext fun i j => ?_)
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this

/-- The outcome projectors of a `Z` measurement are idempotent. -/
theorem zProj_mulVec_mulVec (v : κ → F2) (b : F2) (ψ : (κ → F2) → ℂ) :
    zProj v b *ᵥ (zProj v b *ᵥ ψ) = zProj v b *ᵥ ψ := by
  funext u
  rw [zProj_mulVec, zProj_mulVec]
  split_ifs <;> simp

/-- The outcome projectors of an `X` measurement are idempotent. -/
theorem xProj_mulVec_mulVec (w : κ → F2) (b : F2) (ψ : (κ → F2) → ℂ) :
    xProj w b *ᵥ (xProj w b *ᵥ ψ) = xProj w b *ᵥ ψ := by
  funext u
  have hs : ((-1 : ℂ) ^ b.val) * (-1 : ℂ) ^ b.val = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [xProj_mulVec, add_assoc, F2.vec_add_self, add_zero]
  linear_combination (2⁻¹ * 2⁻¹ * ψ u) * hs

/-- The reset to a unit vector with outcome `b` maps the basis state `Pi.single i b` to a unit
vector. -/
theorem vecNormSq_resetOp_single (i : κ) {φ : F2 → ℂ} (hφ : vecNormSq φ = 1) (b : F2) :
    vecNormSq (resetOp i φ b *ᵥ Pi.single (Pi.single i b) 1) = 1 := by
  have h := sum_vecNormSq_resetOp i hφ (Pi.single (Pi.single i b) 1)
  rw [vecNormSq_single, Finset.sum_eq_single b (fun b' _ hb' => ?_) (by simp)] at h
  · exact h
  · have h0 : resetOp i φ b' *ᵥ Pi.single (Pi.single i b) (1 : ℂ) = 0 := by
      funext u
      rw [resetOp_mulVec, Pi.single_eq_of_ne, mul_zero, Pi.zero_apply]
      intro he
      exact hb' (by simpa using congrFun he i)
    rw [h0, vecNormSq_zero]

/-- An instruction without outcome has a norm-preserving Kraus operator for the bit `0`. -/
theorem LInstr.vecNormSq_kraus_zero (I : LInstr κ) (h1 : I.kraus 1 = 0) (ψ : (κ → F2) → ℂ) :
    vecNormSq (I.kraus 0 *ᵥ ψ) = vecNormSq ψ := by
  simpa [F2.sum_eq, h1] using I.sum_vecNormSq_kraus ψ

/-- **Every Kraus operator of an instruction is zero or attains norm one**: either it vanishes
or it maps some unit vector to a unit vector. -/
theorem LInstr.kraus_eq_zero_or_unit (I : LInstr κ) (b : F2) :
    I.kraus b = 0 ∨
      ∃ φ : (κ → F2) → ℂ, vecNormSq φ = 1 ∧ vecNormSq (I.kraus b *ᵥ φ) = 1 := by
  have hu : ∀ J : LInstr κ, J.kraus 1 = 0 → (∀ c : F2, c ≠ 0 → J.kraus c = 0) →
      J.kraus b = 0 ∨
        ∃ φ : (κ → F2) → ℂ, vecNormSq φ = 1 ∧ vecNormSq (J.kraus b *ᵥ φ) = 1 := by
    intro J h1 hc
    by_cases hb : b = 0
    · subst hb
      exact Or.inr ⟨Pi.single 0 1, vecNormSq_single _, by
        rw [J.vecNormSq_kraus_zero h1, vecNormSq_single]⟩
    · exact Or.inl (hc b hb)
  cases I with
  | skip => exact hu _ (by simp [LInstr.kraus]) fun c hc => by simp [LInstr.kraus, hc]
  | had i => exact hu _ (by simp [LInstr.kraus]) fun c hc => by simp [LInstr.kraus, hc]
  | mzz i j => exact eq_zero_or_unit_of_idem _ (zProj_mulVec_mulVec _ b)
  | mxx i j => exact eq_zero_or_unit_of_idem _ (xProj_mulVec_mulVec _ b)
  | mz i => exact eq_zero_or_unit_of_idem _ (zProj_mulVec_mulVec _ b)
  | mx i => exact eq_zero_or_unit_of_idem _ (xProj_mulVec_mulVec _ b)
  | prep i s =>
    exact Or.inr ⟨Pi.single (Pi.single i b) 1, vecNormSq_single _,
      vecNormSq_resetOp_single i s.vecNormSq_vec b⟩

section Witness

/-- **Pulling a witnessed event back along an embedding of slots.** If an event of the fault
sets of `S` and of the records `Q` is witnessed with weight `b` under the uniform rate `p`, the
same event for some record, read off a run through an embedding `e` of `S` into the locations, is
witnessed with weight `b` in every region containing the image of `e`. -/
theorem Witnessed.comap_exists {S Q Loc Ω : Type*} [Fintype S] [DecidableEq Loc] {p b : ℝ}
    {E : Finset S × Q → Prop}
    (h : Witnessed (fun θ : Finset S × Q => θ.1) (fun _ => p) univ E b) (e : S ↪ Loc)
    (path : Ω → Finset Loc) {R : Finset Loc} (hR : ∀ s, e s ∈ R) :
    Witnessed path (fun _ => p) R
      (fun ω => ∃ q, E (univ.filter fun s => e s ∈ path ω, q)) b := by
  obtain ⟨Fam, -, hw, he⟩ := h
  refine ⟨Fam.map (Finset.mapEmbedding e).toEmbedding, fun f hf => ?_, fun ω hω => ?_, ?_⟩
  · obtain ⟨f, -, rfl⟩ := Finset.mem_map.mp hf
    intro l hl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hl
    exact hR s
  · obtain ⟨q, hq⟩ := hω
    obtain ⟨f, hf, hfs⟩ := hw _ hq
    refine ⟨f.map e, Finset.mem_map_of_mem _ hf, fun l hl => ?_⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hl
    exact (Finset.mem_filter.mp (hfs hs)).2
  · simpa [BadFamily.enumerator, Finset.sum_map] using he

/-- Pulling a witnessed event back along an embedding of slots, the record read off the run. -/
theorem Witnessed.comap {S Q Loc Ω : Type*} [Fintype S] [DecidableEq Loc] {p b : ℝ}
    {E : Finset S × Q → Prop}
    (h : Witnessed (fun θ : Finset S × Q => θ.1) (fun _ => p) univ E b) (e : S ↪ Loc)
    (path : Ω → Finset Loc) (g : Ω → Q) {R : Finset Loc} (hR : ∀ s, e s ∈ R) :
    Witnessed path (fun _ => p) R (fun ω => E (univ.filter fun s => e s ∈ path ω, g ω)) b :=
  (h.comap_exists e path hR).mono subset_rfl (fun ω hω => ⟨g ω, hω⟩) le_rfl

variable {Loc Ω : Type*} {path : Ω → Finset Loc} {ρ : Loc → ℝ}

/-- **Union rule for disjoint regions.** The weights of events witnessed in disjoint regions add,
whatever the signs of the rates: the two bad families share at most the empty set. -/
theorem Witnessed.or_of_disjoint [DecidableEq Loc] {R₁ R₂ : Finset Loc} (hd : Disjoint R₁ R₂)
    {E₁ E₂ : Ω → Prop} {b₁ b₂ : ℝ} (h₁ : Witnessed path ρ R₁ E₁ b₁)
    (h₂ : Witnessed path ρ R₂ E₂ b₂) :
    Witnessed path ρ (R₁ ∪ R₂) (fun ω => E₁ ω ∨ E₂ ω) (b₁ + b₂) := by
  obtain ⟨F₁, hF₁, hw₁, he₁⟩ := h₁
  obtain ⟨F₂, hF₂, hw₂, he₂⟩ := h₂
  refine ⟨F₁ ∪ F₂, fun f hf => ?_, fun ω hω => ?_, ?_⟩
  · rcases mem_union.mp hf with hf | hf
    · exact (hF₁ f hf).trans subset_union_left
    · exact (hF₂ f hf).trans subset_union_right
  · rcases hω with hω | hω
    · obtain ⟨f, hf, hfp⟩ := hw₁ ω hω
      exact ⟨f, mem_union_left _ hf, hfp⟩
    · obtain ⟨f, hf, hfp⟩ := hw₂ ω hω
      exact ⟨f, mem_union_right _ hf, hfp⟩
  · have h := sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := fun f => ∏ l ∈ f, ρ l)
    have hi : 0 ≤ ∑ f ∈ F₁ ∩ F₂, ∏ l ∈ f, ρ l := by
      refine sum_nonneg fun f hf => ?_
      obtain ⟨hf₁, hf₂⟩ := mem_inter.mp hf
      have h0 : f = ∅ := subset_empty.mp <| by
        rw [← disjoint_iff_inter_eq_empty.mp hd]
        exact subset_inter (hF₁ f hf₁) (hF₂ f hf₂)
      rw [h0, prod_empty]
      exact zero_le_one
    change ∑ f ∈ F₁ ∪ F₂, ∏ l ∈ f, ρ l ≤ b₁ + b₂
    have e₁ : ∑ f ∈ F₁, ∏ l ∈ f, ρ l ≤ b₁ := he₁
    have e₂ : ∑ f ∈ F₂, ∏ l ∈ f, ρ l ≤ b₂ := he₂
    linarith

/-- **Finite union rule for pairwise disjoint regions**, whatever the signs of the rates. -/
theorem Witnessed.biUnion_of_disjoint [DecidableEq Loc] {ι : Type*} (s : Finset ι)
    {R : ι → Finset Loc} {E : ι → Ω → Prop} {b : ι → ℝ}
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (R i) (R j))
    (h : ∀ i ∈ s, Witnessed path ρ (R i) (E i) (b i)) :
    Witnessed path ρ (s.biUnion R) (fun ω => ∃ i ∈ s, E i ω) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Witnessed.bot ∅).mono (by simp) (by simp) (by simp)
  | insert a s ha ih =>
    have hs := ih (fun i hi j hj => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      fun i hi => h i (mem_insert_of_mem hi)
    have hdis : Disjoint (R a) (s.biUnion R) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact hd a (mem_insert_self a s) j (mem_insert_of_mem hj) fun e => ha (e ▸ hj)
    refine ((h a (mem_insert_self a s)).or_of_disjoint hdis hs).mono
      (by rw [biUnion_insert]) ?_ (by rw [sum_insert ha])
    rintro ω ⟨i, hi, hE⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact Or.inl hE
    · exact Or.inr ⟨i, hi, hE⟩

end Witness

/-- **A gadget for the Kraus family `K`** through the encoding `enc`, under faults of strength
`p`, with failure weight `β`. For every set `F` of faulty slots the operators `op F r` over the
records `r` are a complete Kraus family; unless the gadget fails, `op F r` acts on encoded
states as a multiple of the encoded `K (bit r)`; the failure event is witnessed by sets of
faulty slots with weight enumerator at most `β`. -/
structure Gadget {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    (enc : (W → ℂ) →ₗ[ℂ] (V → ℂ)) (K : F2 → Matrix W W ℂ) (p β : ℝ) where
  /-- The fault slots of the gadget. -/
  Slot : Type
  /-- The records of the gadget. -/
  Rec : Type
  /-- The slots are finitely many. -/
  [fintypeSlot : Fintype Slot]
  /-- Equality of slots is decidable. -/
  [decEqSlot : DecidableEq Slot]
  /-- The records are finitely many. -/
  [fintypeRec : Fintype Rec]
  /-- Equality of records is decidable. -/
  [decEqRec : DecidableEq Rec]
  /-- The recorded bit. -/
  bit : Rec → F2
  /-- The operator applied when the slots of `F` are faulty and the record is `r`. -/
  op : Finset Slot → Rec → Matrix V V ℂ
  /-- For every fault set the operators are a complete Kraus family. -/
  complete : ∀ (F : Finset Slot) (ψ : V → ℂ), ∑ r, vecNormSq (op F r *ᵥ ψ) = vecNormSq ψ
  /-- The failure event. -/
  fails : Finset Slot × Rec → Prop
  /-- The failure event is witnessed by sets of faulty slots of weight at most `β`. -/
  witnessed : Witnessed (fun θ : Finset Slot × Rec => θ.1) (fun _ => p) Finset.univ fails β
  /-- The law: unless the gadget fails, it acts on encoded states as a multiple of the encoded
  Kraus operator of the recorded bit. -/
  law : ∀ F r, ¬ fails (F, r) →
    ∃ c : ℂ, ∀ φ : W → ℂ, op F r *ᵥ enc φ = c • enc (K (bit r) *ᵥ φ)

attribute [instance] Gadget.fintypeSlot Gadget.decEqSlot Gadget.fintypeRec Gadget.decEqRec

namespace Gadget

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
  {enc : (W → ℂ) →ₗ[ℂ] (V → ℂ)} {K : F2 → Matrix W W ℂ} {p β : ℝ}

open Classical in
/-- **The scalar of a gadget** on the fault set `F` and the record `r`: a multiple as in the
law when the gadget does not fail and the Kraus operator of the recorded bit is not zero, and
zero otherwise. -/
noncomputable def scalar (g : Gadget enc K p β) (F : Finset g.Slot) (r : g.Rec) : ℂ :=
  if h : ¬ g.fails (F, r) ∧ K (g.bit r) ≠ 0 then Classical.choose (g.law F r h.1) else 0

/-- The scalar satisfies the law of the gadget. -/
theorem scalar_spec (g : Gadget enc K p β) (F : Finset g.Slot) (r : g.Rec)
    (h : ¬ g.fails (F, r)) (φ : W → ℂ) :
    g.op F r *ᵥ enc φ = g.scalar F r • enc (K (g.bit r) *ᵥ φ) := by
  by_cases hK : K (g.bit r) = 0
  · obtain ⟨c, hc⟩ := g.law F r h
    rw [hc, hK, Matrix.zero_mulVec, map_zero, smul_zero, smul_zero]
  · rw [scalar, dite_eq_left ⟨h, hK⟩]
    exact Classical.choose_spec (g.law F r h) φ

open Classical in
/-- **Unbiasedness from completeness.** If the encoding preserves the norm and every `K b` is
zero or attains norm one, then for every fault set and every bit the squared scalars of the
records with that bit on which the gadget does not fail sum to at most one. -/
theorem sum_normSq_scalar_le (g : Gadget enc K p β)
    (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ)
    (hK : ∀ b, K b = 0 ∨ ∃ φ : W → ℂ, vecNormSq φ = 1 ∧ vecNormSq (K b *ᵥ φ) = 1)
    (F : Finset g.Slot) (l : F2) :
    ∑ r with g.bit r = l ∧ ¬ g.fails (F, r), Complex.normSq (g.scalar F r) ≤ 1 := by
  rcases hK l with hl | ⟨φ₀, hφ₀, hKφ₀⟩
  · rw [Finset.sum_eq_zero fun r hr => ?_]
    · exact zero_le_one
    · have hb := (Finset.mem_filter.mp hr).2.1
      rw [scalar, dite_eq_right fun h' => h'.2 (hb ▸ hl), map_zero]
  calc ∑ r with g.bit r = l ∧ ¬ g.fails (F, r), Complex.normSq (g.scalar F r)
      = ∑ r with g.bit r = l ∧ ¬ g.fails (F, r), vecNormSq (g.op F r *ᵥ enc φ₀) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        obtain ⟨-, hb, hf⟩ := Finset.mem_filter.mp hr
        rw [g.scalar_spec F r hf, vecNormSq_smul, henc, hb, hKφ₀, mul_one]
    _ ≤ ∑ r, vecNormSq (g.op F r *ᵥ enc φ₀) :=
        Finset.sum_le_univ_sum_of_nonneg fun r => vecNormSq_nonneg _
    _ = 1 := by rw [g.complete, henc, hφ₀]

/-- The event that never happens is witnessed with any nonnegative weight. -/
theorem witnessed_false {Ω Loc : Type} (path : Ω → Finset Loc) (ρ : Loc → ℝ)
    (R : Finset Loc) {b : ℝ} (hb : 0 ≤ b) : Witnessed path ρ R (fun _ => False) b :=
  (Witnessed.bot R).mono subset_rfl (fun _ h => h) hb

/-- **The gadget that does nothing**, for a Kraus family whose operator of the bit `0` is the
identity: no slot, one record, the identity operator. It realizes `skip` and the measurements
`Z_i Z_i`, `X_i X_i` of the identity. -/
def trivial [DecidableEq W] (hK : K 0 = 1) (hβ : 0 ≤ β) : Gadget enc K p β where
  Slot := Empty
  Rec := Unit
  bit _ := 0
  op _ _ := 1
  complete F ψ := by simp
  fails _ := False
  witnessed := witnessed_false _ _ _ hβ
  law F r _ := ⟨1, fun φ => by rw [hK, Matrix.one_mulVec, Matrix.one_mulVec, one_smul]⟩

/-- A gadget with a larger failure weight. -/
def weaken {β' : ℝ} (g : Gadget enc K p β) (h : β ≤ β') : Gadget enc K p β' where
  Slot := g.Slot
  Rec := g.Rec
  bit := g.bit
  op := g.op
  complete := g.complete
  fails := g.fails
  witnessed := g.witnessed.mono subset_rfl (fun _ hω => hω) h
  law := g.law

section Seq

variable {enc : ((κ → F2) → ℂ) →ₗ[ℂ] (V → ℂ)} {K : F2 → Matrix (κ → F2) (κ → F2) ℂ} {γ : ℝ}

/-- **A gadget followed by a gadget that does nothing** on the encoded states: its slots are those
of both, it records the bit of the first, and its weight is the sum of the two weights. -/
def seq (g : Gadget enc K p β) (w : Gadget enc (LInstr.skip : LInstr κ).kraus p γ) :
    Gadget enc K p (β + γ) where
  Slot := g.Slot ⊕ w.Slot
  Rec := g.Rec × w.Rec
  bit r := g.bit r.1
  op F r := w.op (univ.filter fun s => .inr s ∈ F) r.2 *
    g.op (univ.filter fun s => .inl s ∈ F) r.1
  complete F ψ := by
    simp only [Fintype.sum_prod_type, ← Matrix.mulVec_mulVec, w.complete, g.complete]
  fails θ := g.fails (univ.filter fun s => .inl s ∈ θ.1, θ.2.1) ∨
    w.fails (univ.filter fun s => .inr s ∈ θ.1, θ.2.2)
  witnessed := by
    have h₁ := g.witnessed.comap Function.Embedding.inl
      (fun θ : Finset (g.Slot ⊕ w.Slot) × (g.Rec × w.Rec) => θ.1) (fun θ => θ.2.1)
      (R := univ.map .inl) fun s => mem_map_of_mem _ (mem_univ s)
    have h₂ := w.witnessed.comap Function.Embedding.inr
      (fun θ : Finset (g.Slot ⊕ w.Slot) × (g.Rec × w.Rec) => θ.1) (fun θ => θ.2.2)
      (R := univ.map .inr) fun s => mem_map_of_mem _ (mem_univ s)
    exact (h₁.or_of_disjoint (Finset.disjoint_map_inl_map_inr _ _) h₂).mono (subset_univ _)
      (fun _ h => h) le_rfl
  law F r h := by
    obtain ⟨h₁, h₂⟩ := not_or.mp h
    obtain ⟨a, ha⟩ := g.law _ _ h₁
    obtain ⟨b, hb⟩ := w.law _ _ h₂
    by_cases hw : w.bit r.2 = 0
    · refine ⟨a * b, fun φ => ?_⟩
      rw [← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul, hb, hw, smul_smul]
      simp [LInstr.kraus]
    · refine ⟨0, fun φ => ?_⟩
      rw [← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul, hb]
      simp [LInstr.kraus, hw]

end Seq

end Gadget

/-- The measurement of `Z_x Z_x` is that of the identity: its operator of the bit `0` is the
identity. -/
theorem LInstr.kraus_mzz_self {x y : κ} (h : x = y) : (LInstr.mzz x y).kraus 0 = 1 := by
  subst h
  rw [LInstr.kraus, F2.vec_add_self, zProj]
  simp

/-- The measurement of `X_x X_x` is that of the identity: its operator of the bit `0` is the
identity. -/
theorem LInstr.kraus_mxx_self {x y : κ} (h : x = y) : (LInstr.mxx x y).kraus 0 = 1 := by
  subst h
  have hf : flipOp (0 : κ → F2) = 1 := by
    ext u v
    simp [flipOp, Matrix.one_apply]
  rw [LInstr.kraus, F2.vec_add_self, xProj, hf]
  ext u v
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  norm_num
  ring

end SurfaceComputation
