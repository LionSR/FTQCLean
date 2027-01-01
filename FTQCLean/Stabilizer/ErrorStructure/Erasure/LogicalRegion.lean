/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Capacity
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCounting

/-!
# Cutting a code with one logical qubit

Remove a correctable set `W` of qubits from a stabilizer code and join two of the remaining
qubits when they lie in a common generator. The qubits off `W` fall into connected pieces. For a
code with *one* logical qubit, all logical operators live in one of the pieces: there is a piece
`C` whose complement is correctable (`StabCode.exists_logicalRegion`).

The reason is short. Every logical operator can be cleaned off `W`, and no generator touches two
pieces outside `W`, so the restriction of a cleaned logical operator to a piece still commutes with
the stabilizer. Operators on different pieces commute. The logical Pauli group of one qubit is not
a product of two commuting nontrivial parts, so one piece carries all of it. With two logical
qubits the statement is false: two separate blocks, each with one logical qubit, have a piece each.

The cleaning step is Lemma 2 of S. Bravyi and B. Terhal, *A no-go theorem for a two-dimensional
self-correcting quantum memory based on stabilizer codes*, arXiv:0810.1983. The union of a
correctable set with separated correctable sets is standard there and in S. Bravyi, D. Poulin and
B. Terhal, *Tradeoffs for reliable quantum information storage in 2D systems*, arXiv:0909.5200,
Lemma 2. The statement here chooses one piece from the qubit count alone, with no assumption on
the size of the pieces.

## Main statements

* `StabCode.mem_hat_of_form_eq_zero`: with one logical qubit, a dual vector orthogonal to an
  anticommuting pair of dual vectors is a stabilizer.
* `StabCode.exists_logicalRegion`: the piece that carries the logical qubit.
-/

open Module

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- With one logical qubit, a logical operator that commutes with an anticommuting pair of logical
operators is a stabilizer. -/
theorem mem_hat_of_form_eq_zero {S : StabCode ι} (hk : S.numLogical = 1) {a b v : Symp ι F2}
    (ha : a ∈ Symp.dual S.hat) (hb : b ∈ Symp.dual S.hat) (hab : Symp.form a b = 1)
    (hv : v ∈ Symp.dual S.hat) (hva : Symp.form v a = 0) (hvb : Symp.form v b = 0) :
    v ∈ S.hat := by
  classical
  let f : Symp.dual S.hat →ₗ[F2] F2 × F2 :=
    ((Symp.form.flip a).prod (Symp.form.flip b)).comp (Symp.dual S.hat).subtype
  have hf : ∀ w : Symp.dual S.hat,
      f w = (Symp.form (w : Symp ι F2) a, Symp.form (w : Symp ι F2) b) := fun _ => rfl
  have hba : Symp.form b a = 1 := by rw [Symp.form_comm]; exact hab
  have hsurj : Function.Surjective f := by
    rintro ⟨c, d⟩
    refine ⟨d • ⟨a, ha⟩ + c • ⟨b, hb⟩, ?_⟩
    rw [map_add, map_smul, map_smul, hf, hf]
    simp [hab, hba]
  let H : Submodule F2 (Symp.dual S.hat) := S.hat.comap (Symp.dual S.hat).subtype
  have hH : H ≤ LinearMap.ker f := by
    intro w hw
    rw [LinearMap.mem_ker, hf]
    exact Prod.ext (Symp.mem_dual.1 ha _ hw) (Symp.mem_dual.1 hb _ hw)
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_self] at h1
  have h2 : finrank F2 H = finrank F2 S.hat :=
    (Submodule.comapSubtypeEquivOfLe S.hat_le_dual).finrank_eq
  have h3 := Symp.finrank_add_finrank_dual S.hat
  have h4 := S.rank_add_numLogical
  rw [rank] at h4
  have h5 : H = LinearMap.ker f := Submodule.eq_of_le_of_finrank_eq hH (by omega)
  have h6 : (⟨v, hv⟩ : Symp.dual S.hat) ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, hf]
    exact Prod.ext hva hvb
  rw [← h5] at h6
  exact h6

/-- With at least one logical qubit there is an anticommuting pair of logical operators. -/
theorem exists_form_eq_one {S : StabCode ι} (hk : S.numLogical = 1) :
    ∃ a ∈ Symp.dual S.hat, ∃ b ∈ Symp.dual S.hat, Symp.form a b = 1 := by
  by_contra h
  push Not at h
  have h0 : ∀ a ∈ Symp.dual S.hat, ∀ b ∈ Symp.dual S.hat, Symp.form a b = 0 := fun a ha b hb =>
    (F2.eq_zero_or_eq_one _).resolve_right (h a ha b hb)
  have hle : Symp.dual S.hat ≤ S.hat := fun b hb => by
    rw [← Symp.dual_dual S.hat]
    exact Symp.mem_dual.2 fun a ha => h0 a ha b hb
  have h1 := Submodule.finrank_mono hle
  have h2 := Symp.finrank_add_finrank_dual S.hat
  have h3 := S.rank_add_numLogical
  rw [rank] at h3
  omega

variable [DecidableEq ι]

/-- **One piece carries the logical qubit.** Let a stabilizer code with one logical qubit be
spanned by `gens`, let the relation `G` join any two qubits of a common generator, and let `W` be a
correctable set. Then there is a set `C` of qubits off `W` such that `Cᶜ` is correctable and every
labelling of the qubits that agrees across the edges of `G` off `W` is constant on `C`. -/
theorem exists_logicalRegion {S : StabCode ι} (hk : S.numLogical = 1) {gens : Set (Symp ι F2)}
    (hgens : S.hat = Submodule.span F2 gens) {G : ι → ι → Prop}
    (hG : ∀ g ∈ gens, ∀ u ∈ Symp.support g, ∀ v ∈ Symp.support g, u ≠ v → G u v)
    {W : Finset ι} (hW : S.CorrectsErasure W) :
    ∃ C : Finset ι, Disjoint C W ∧ S.CorrectsErasure Cᶜ ∧
      ∀ x : ι → F2, (∀ u v, u ∉ W → v ∉ W → G u v → x u = x v) →
        ∃ β, ∀ q ∈ C, x q = β := by
  classical
  -- an anticommuting pair off `W`
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := exists_form_eq_one hk
  obtain ⟨s, hs, has⟩ := S.exists_clean_of_correctsErasure hW ha₀
  obtain ⟨t, ht, hbt⟩ := S.exists_clean_of_correctsErasure hW hb₀
  have ha : a₀ + s ∈ Symp.dual S.hat := add_mem ha₀ (S.hat_le_dual hs)
  have hb : b₀ + t ∈ Symp.dual S.hat := add_mem hb₀ (S.hat_le_dual ht)
  have hab : Symp.form (a₀ + s) (b₀ + t) = 1 := by
    have h1 : Symp.form s (b₀ + t) = 0 := Symp.mem_dual.1 hb s hs
    have h2 : Symp.form a₀ t = 0 := Symp.mem_dual'.1 ha₀ t ht
    rw [(map_add Symp.form a₀ s : _), LinearMap.add_apply, h1, add_zero, map_add, h2, add_zero,
      hab₀]
  generalize a₀ + s = a at ha has hab
  generalize b₀ + t = b at hb hbt hab
  -- the pieces
  let r : ι → ι → Prop := fun u v => u ∉ W ∧ v ∉ W ∧ G u v
  let π : ι → Quot r := Quot.mk r
  let _ : Fintype (Quot r) := Fintype.ofFinite _
  let P : Quot r → Set ι := fun κ => {i | i ∉ W ∧ π i = κ}
  -- restrictions to a piece still commute with the stabilizer
  have hres : ∀ c ∈ Symp.dual S.hat, c ∈ Symp.supported ((Wᶜ : Finset ι) : Set ι) →
      ∀ κ, Symp.restrict (P κ) c ∈ Symp.dual S.hat := by
    intro c hc hcW κ
    rw [hgens, Symp.mem_dual']
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      have hcg : Symp.form c g = 0 :=
        Symp.mem_dual'.1 hc g (hgens ▸ Submodule.subset_span hg)
      have hc0 : ∀ i ∈ W, c (Sum.inl i) = 0 ∧ c (Sum.inr i) = 0 := fun i hi =>
        hcW i (by simpa using hi)
      have hg0 : ∀ i ∉ Symp.support g, g (Sum.inl i) = 0 ∧ g (Sum.inr i) = 0 := fun i hi =>
        Symp.notMem_support.1 hi
      by_cases h : ∃ i ∈ Symp.support g, i ∈ P κ
      · obtain ⟨i, hig, hiW, hiκ⟩ := h
        rw [← hcg, Symp.form_apply, Symp.form_apply]
        have hin : ∀ j ∈ Symp.support g, j ∉ W → j ∈ P κ := fun j hj hjW => by
          refine ⟨hjW, ?_⟩
          by_cases hij : i = j
          · rw [← hij, hiκ]
          · rw [← hiκ]
            exact (Quot.sound ⟨hiW, hjW, hG g hg i hig j hj hij⟩).symm
        have h1 : ∀ j, Symp.z (Symp.restrict (P κ) c) j * Symp.x g j =
            Symp.z c j * Symp.x g j := fun j => by
          change (if j ∈ P κ then c (Sum.inr j) else 0) * g (Sum.inl j) =
            c (Sum.inr j) * g (Sum.inl j)
          by_cases hj : j ∈ Symp.support g
          · by_cases hjW : j ∈ W
            · simp [(hc0 j hjW).2]
            · rw [ite_eq_left (hin j hj hjW)]
          · simp [(hg0 j hj).1]
        have h2 : ∀ j, Symp.x (Symp.restrict (P κ) c) j * Symp.z g j =
            Symp.x c j * Symp.z g j := fun j => by
          change (if j ∈ P κ then c (Sum.inl j) else 0) * g (Sum.inr j) =
            c (Sum.inl j) * g (Sum.inr j)
          by_cases hj : j ∈ Symp.support g
          · by_cases hjW : j ∈ W
            · simp [(hc0 j hjW).1]
            · rw [ite_eq_left (hin j hj hjW)]
          · simp [(hg0 j hj).2]
        simp only [dotProduct, h1, h2]
      · push Not at h
        refine Symp.form_eq_zero_of_disjoint (s := P κ) (t := (Symp.support g : Set ι)) ?_
          (Symp.restrict_mem_supported _ _) (Symp.mem_supported_iff.2 subset_rfl)
        exact Set.disjoint_left.2 fun i hi hig => h i hig hi
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul k y _ hy => rw [map_smul, hy, smul_zero]
  -- some piece carries an anticommuting pair
  have hsum : a = ∑ κ, Symp.restrict (P κ) a := by
    have ha0 : ∀ i ∈ W, a (Sum.inl i) = 0 ∧ a (Sum.inr i) = 0 := fun i hi =>
      has i (by simpa using hi)
    funext j
    rw [Finset.sum_apply]
    rcases j with i | i
    · by_cases hi : i ∈ W
      · simp [P, hi, (ha0 i hi).1]
      · simp [P, hi]
    · by_cases hi : i ∈ W
      · simp [P, hi, (ha0 i hi).2]
      · simp [P, hi]
  have hidem : ∀ κ, Symp.restrict (P κ) (Symp.restrict (P κ) a) = Symp.restrict (P κ) a :=
    fun κ => Symp.restrict_eq_self_iff.2 (Symp.restrict_mem_supported _ _)
  obtain ⟨κ, hκ⟩ : ∃ κ, Symp.form (Symp.restrict (P κ) a) (Symp.restrict (P κ) b) = 1 := by
    by_contra h
    push Not at h
    have h0 : ∀ κ, Symp.form (Symp.restrict (P κ) a) b = 0 := fun κ => by
      rw [← hidem, Symp.form_restrict_left]
      exact (F2.eq_zero_or_eq_one _).resolve_right (h κ)
    rw [hsum, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero fun κ _ => h0 κ] at hab
    exact zero_ne_one hab
  refine ⟨Finset.univ.filter (· ∈ P κ), ?_, ?_, fun x hx => ?_⟩
  · exact Finset.disjoint_left.2 fun i hi => (Finset.mem_filter.1 hi).2.1
  · rw [correctsErasure_iff_symp]
    rintro v ⟨hvD, hvS⟩
    have hdis : Disjoint (((Finset.univ.filter (· ∈ P κ))ᶜ : Finset ι) : Set ι) (P κ) :=
      Set.disjoint_left.2 fun i hi hi' => by simp [hi'] at hi
    exact mem_hat_of_form_eq_zero hk (hres a ha has κ) (hres b hb hbt κ) hκ hvD
      (Symp.form_eq_zero_of_disjoint hdis hvS (Symp.restrict_mem_supported _ _))
      (Symp.form_eq_zero_of_disjoint hdis hvS (Symp.restrict_mem_supported _ _))
  · let y : Quot r → F2 := Quot.lift x fun u v h => hx u v h.1 h.2.1 h.2.2
    exact ⟨y κ, fun q hq => by rw [← (Finset.mem_filter.1 hq).2.2]⟩

end StabCode
