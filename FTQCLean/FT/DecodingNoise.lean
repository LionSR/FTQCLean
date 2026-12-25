/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadTeleportNoise

/-!
# The noise of qubits decoded level by level from a concatenated code

A state can be prepared by a fault-tolerant circuit on a concatenated code and then be decoded
level by level. The step that decodes the level `j + 1` runs on qubits which are still protected by
`j` levels, so its locations fail with probability of order `(A p) ^ (2 ^ j)`. The last steps have
little or no protection, and the decoded qubits have errors of rate `C p`, with a constant `C` that
does not depend on the number of levels (Gottesman `1310.2984v3`, Section 5, after
Knill and Laflamme).

This file has the probabilistic part, for any code and any circuits:

* `mass`: the sum over a family of sets of locations of the products of their rates.
* `graft`, `mass_graft_le`: families of witnesses are composed over one level of simulation.
* `IsLocalStochastic.sum_exists_le`: the union bound for the faults that contain a set of a family.
* `pull`, `exists_pull`: the physical witnesses of the bad locations of the level `j` of a tower;
  `mass_pull_le`: their mass is at most `(A p) ^ (2 ^ j) / A`.
* `isLocalStochastic_of_region`: outputs whose errors have witnesses in disjoint regions have
  local stochastic errors.
* `isNearLS_of_region`: the same up to `δ`, if the witnesses exist except on an event of probability
  at most `δ`.
* `isLocalStochastic_decoded`: **the decoded qubits have local stochastic errors of rate
  `2 m p`**, if every output depends on at most `m` locations of each level.

No independence is used: the noise of the physical locations is local stochastic, and the witnesses
of different outputs are in disjoint sets of locations. That a concrete decoding circuit has this
form is a hypothesis here.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 5 (the preparation of ancillas with concatenated codes); the reduction
of one level is Theorem 14.6 of D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(2026 draft).
-/

open Finset ConstantOverheadTeleport

namespace DecodingNoise

section Mass

variable {L L₀ : Type*} [DecidableEq L] [DecidableEq L₀]

/-- The sum over the sets of a family of the products of the rates of their locations. -/
def mass (p : L → ℝ) (F : Finset (Finset L)) : ℝ := ∑ M ∈ F, ∏ l ∈ M, p l

omit [DecidableEq L] in
theorem mass_nonneg {p : L → ℝ} (hp : ∀ l, 0 ≤ p l) (F : Finset (Finset L)) : 0 ≤ mass p F :=
  sum_nonneg fun _ _ => prod_nonneg fun l _ => hp l

theorem mass_biUnion_le {κ : Type*} {p : L → ℝ} (hp : ∀ l, 0 ≤ p l) (s : Finset κ)
    (F : κ → Finset (Finset L)) : mass p (s.biUnion F) ≤ ∑ x ∈ s, mass p (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have h := sum_union_inter (s₁ := F a) (s₂ := s.biUnion F) (f := fun M => ∏ l ∈ M, p l)
    have h' := mass_nonneg hp (F a ∩ s.biUnion F)
    unfold mass at h' ⊢
    linarith

/-- The unions of pairwise disjoint sets, one from the family `m l` for every `l ∈ N`. -/
def graft (m : L₀ → Finset (Finset L)) (N : Finset L₀) : Finset (Finset L) :=
  ((N.pi m).filter fun f => ∀ l (hl : l ∈ N) l' (hl' : l' ∈ N), l ≠ l' →
    Disjoint (f l hl) (f l' hl')).image fun f => N.attach.biUnion fun l => f l.val l.property

theorem mem_graft {m : L₀ → Finset (Finset L)} {N : Finset L₀} {g : L₀ → Finset L}
    (hg : ∀ l ∈ N, g l ∈ m l) (hd : ∀ l ∈ N, ∀ l' ∈ N, l ≠ l' → Disjoint (g l) (g l')) :
    N.biUnion g ∈ graft m N := by
  refine mem_image.2 ⟨fun l _ => g l, mem_filter.2 ⟨mem_pi.2 hg, hd⟩, ?_⟩
  ext x
  simp

/-- **Composition of witnesses**: the mass of the composed family is at most the product of the
masses. -/
theorem mass_graft_le {p : L → ℝ} (hp : ∀ l, 0 ≤ p l) (m : L₀ → Finset (Finset L))
    (N : Finset L₀) : mass p (graft m N) ≤ ∏ l ∈ N, mass p (m l) := by
  unfold mass
  rw [prod_sum]
  refine (sum_image_le_of_nonneg fun f _ => prod_nonneg fun l _ => hp l).trans ?_
  refine (sum_le_sum fun f hf => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun f _ _ => prod_nonneg fun l _ => prod_nonneg fun x _ => hp x)
  rw [prod_biUnion fun l _ l' _ hne => (mem_filter.1 hf).2 l.val l.property l'.val l'.property
    fun h => hne (Subtype.ext h)]

/-- The elements of a set of the composed family come from the sets of the families. -/
theorem exists_of_mem_graft {m : L₀ → Finset (Finset L)} {N : Finset L₀} {M : Finset L}
    (hM : M ∈ graft m N) {x : L} (hx : x ∈ M) : ∃ l ∈ N, ∃ M' ∈ m l, x ∈ M' := by
  simp only [graft, mem_image, mem_filter, mem_pi] at hM
  obtain ⟨f, ⟨hf, -⟩, rfl⟩ := hM
  obtain ⟨l, -, hx⟩ := mem_biUnion.1 hx
  exact ⟨l.val, l.property, _, hf l.val l.property, hx⟩

/-- The mass of a union is at most the sum of the masses. -/
theorem mass_union_le {p : ℝ} (hp : 0 ≤ p) (A B : Finset (Finset L)) :
    mass (fun _ => p) (A ∪ B) ≤ mass (fun _ => p) A + mass (fun _ => p) B := by
  have h := sum_union_inter (s₁ := A) (s₂ := B) (f := fun M => ∏ _l ∈ M, p)
  have h' := mass_nonneg (fun _ => hp) (A ∩ B)
  unfold mass at h' ⊢
  linarith

/-- The mass of a composed family, if every family has mass at most `y`. -/
theorem mass_graft_const {p y : ℝ} (hp : 0 ≤ p) {m : L₀ → Finset (Finset L)}
    (hm : ∀ l, mass (fun _ => p) (m l) ≤ y)
    (W : Finset (Finset L₀)) :
    mass (fun _ => p) (W.biUnion (graft m)) ≤ mass (fun _ => y) W :=
  (mass_biUnion_le (fun _ => hp) _ _).trans <| sum_le_sum fun M _ =>
    (mass_graft_le (fun _ => hp) m M).trans <|
      prod_le_prod₀ (fun _ _ => mass_nonneg (fun _ => hp) _) fun l _ => hm l

omit [DecidableEq L] in
/-- The mass of a family moved by an injective map. -/
theorem mass_image_comp {L' : Type*} [DecidableEq L'] {f : L → L'}
    (hf : Function.Injective f) (p : L' → ℝ) (W : Finset (Finset L)) :
    mass p (W.image fun M => M.image f) = mass (p ∘ f) W := by
  unfold mass
  rw [sum_image fun M _ N _ h => image_injective hf h]
  exact sum_congr rfl fun M _ => prod_image fun a _ b _ h => hf h

omit [DecidableEq L] in
/-- The mass of a family does not change under a relabelling of the locations. -/
theorem mass_image {L' : Type*} [DecidableEq L'] {f : L → L'} (hf : Function.Injective f)
    (p : ℝ) (W : Finset (Finset L)) :
    mass (fun _ => p) (W.image fun M => M.image f) = mass (fun _ => p) W :=
  mass_image_comp hf _ W

end Mass

section Tower

/-! ## A tower of simulations

`Loc 0` has the physical locations. The locations `Loc (j + 1)` are simulated by those of level
`j`: `bad j Φ` are the locations of the level `j + 1` whose rectangle is bad when the locations `Φ`
of level `j` are faulty, and `mal j l` is a family of sets that witness that `l` is bad. This is the
part of `LevelReduction` that concerns the fault paths. -/

variable {Loc : ℕ → Type*} [∀ j, DecidableEq (Loc j)]

/-- The faulty locations of the level `j`, for the physical faults `Φ`. -/
def badAt (bad : ∀ j, Finset (Loc j) → Finset (Loc (j + 1))) (Φ : Finset (Loc 0)) :
    ∀ j, Finset (Loc j)
  | 0 => Φ
  | j + 1 => bad j (badAt bad Φ j)

/-- The physical witnesses of a fault at a location of the level `j`. -/
def pull (mal : ∀ j, Loc (j + 1) → Finset (Finset (Loc j))) :
    ∀ j, Loc j → Finset (Finset (Loc 0))
  | 0, l => {{l}}
  | j + 1, l => (mal j l).biUnion (graft (pull mal j))

/-- The bad locations of a level have pairwise disjoint physical witnesses. -/
theorem exists_pull {bad : ∀ j, Finset (Loc j) → Finset (Loc (j + 1))}
    {mal : ∀ j, Loc (j + 1) → Finset (Finset (Loc j))}
    (hw : ∀ j Φ, ∃ g : Loc (j + 1) → Finset (Loc j),
      (∀ l ∈ bad j Φ, g l ∈ mal j l ∧ g l ⊆ Φ) ∧
        ∀ l ∈ bad j Φ, ∀ l' ∈ bad j Φ, l ≠ l' → Disjoint (g l) (g l'))
    (Φ : Finset (Loc 0)) (j : ℕ) : ∃ g : Loc j → Finset (Loc 0),
      (∀ l ∈ badAt bad Φ j, g l ∈ pull mal j l ∧ g l ⊆ Φ) ∧
        ∀ l ∈ badAt bad Φ j, ∀ l' ∈ badAt bad Φ j, l ≠ l' → Disjoint (g l) (g l') := by
  induction j with
  | zero =>
    exact ⟨fun l => {l}, fun l hl => ⟨mem_singleton_self _, singleton_subset_iff.2 hl⟩,
      fun l _ l' _ hne => disjoint_singleton.2 hne⟩
  | succ j ih =>
    obtain ⟨g, hg, hgd⟩ := ih
    obtain ⟨h, hh, hhd⟩ := hw j (badAt bad Φ j)
    refine ⟨fun l => (h l).biUnion g, fun l hl => ⟨mem_biUnion.2 ⟨h l, (hh l hl).1,
      mem_graft (fun x hx => (hg x ((hh l hl).2 hx)).1) fun x hx y hy =>
        hgd x ((hh l hl).2 hx) y ((hh l hl).2 hy)⟩,
      biUnion_subset.2 fun x hx => (hg x ((hh l hl).2 hx)).2⟩, fun l hl l' hl' hne => ?_⟩
    refine (disjoint_biUnion_left _ _ _).2 fun x hx => (disjoint_biUnion_right _ _ _).2
      fun y hy => hgd x ((hh l hl).2 hx) y ((hh l' hl').2 hy) fun hxy => ?_
    exact disjoint_left.1 (hhd l hl l' hl' hne) hx (hxy ▸ hy)

/-- **The mass of the physical witnesses of the level `j`**, if every location has at most `A`
malignant sets, all of at least two elements. -/
theorem mass_pull_le {mal : ∀ j, Loc (j + 1) → Finset (Finset (Loc j))} {A : ℕ}
    (hA0 : 0 < A) (hA : ∀ j l, #(mal j l) ≤ A) (h2 : ∀ j l, ∀ M ∈ mal j l, 2 ≤ #M)
    {r : Loc 0 → ℝ} {p : ℝ} (hr0 : ∀ l, 0 ≤ r l) (hr : ∀ l, r l ≤ p) (hp0 : 0 ≤ p)
    (hp : A * p ≤ 1) (j : ℕ) (l : Loc j) :
    mass r (pull mal j l) ≤ (A * p) ^ (2 ^ j) / A := by
  have hA1 : (0 : ℝ) < A := Nat.cast_pos.2 hA0
  have hx0 : 0 ≤ A * p := by positivity
  induction j with
  | zero => simpa [pull, mass, mul_div_cancel_left₀ _ hA1.ne'] using hr l
  | succ j ih =>
    set y := (A * p) ^ (2 ^ j) / A with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := (div_le_one hA1).2 ((pow_le_one₀ hx0 hp).trans (Nat.one_le_cast.2 hA0))
    calc mass r (pull mal (j + 1) l) ≤ ∑ M ∈ mal j l, mass r (graft (pull mal j) M) :=
          mass_biUnion_le hr0 _ _
      _ ≤ ∑ M ∈ mal j l, y ^ 2 := sum_le_sum fun M hM =>
          (mass_graft_le hr0 _ M).trans <|
            (prod_le_prod₀ (fun x _ => mass_nonneg hr0 _) fun x _ => ih x).trans <| by
              rw [prod_const]
              exact pow_le_pow_of_le_one hy0 hy1 (h2 j l M hM)
      _ ≤ A * y ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hA j l)) (sq_nonneg _)
      _ = (A * p) ^ (2 ^ (j + 1)) / A := by
          rw [hy, pow_succ 2 j, pow_mul]
          field_simp

end Tower

open Classical in
/-- **The union bound for local stochastic noise**: the weight of the faults that contain a set of
a family is at most the mass of the family. -/
theorem _root_.IsLocalStochastic.sum_exists_le {L : Type*} [Fintype L] [DecidableEq L]
    {w : Finset L → ℝ} {r : L → ℝ} (hw : IsLocalStochastic w r) (V : Finset (Finset L)) :
    ∑ Φ with ∃ M ∈ V, M ⊆ Φ, w Φ ≤ mass r V := by
  calc ∑ Φ with ∃ M ∈ V, M ⊆ Φ, w Φ ≤ ∑ Φ, ∑ M ∈ V, if M ⊆ Φ then w Φ else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun Φ _ => ?_
        have h0 : ∀ M ∈ V, 0 ≤ if M ⊆ Φ then w Φ else 0 := fun M _ => by
          split_ifs
          · exact hw.nonneg Φ
          · exact le_rfl
        split_ifs with h
        · obtain ⟨M, hM, hs⟩ := h
          exact (ite_eq_left hs).symm.le.trans (single_le_sum h0 hM)
        · exact sum_nonneg h0
    _ = ∑ M ∈ V, ∑ Φ with M ⊆ Φ, w Φ := by
        rw [sum_comm]
        simp only [sum_filter]
    _ ≤ mass r V := sum_le_sum fun M _ => hw.sum_superset_le M

section Output

variable {L I : Type*} [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]

/-- **Outputs with witnesses in disjoint regions have local stochastic errors.** If an error of the
output `i` needs a set of the family `W i` to be faulty, and the sets of `W i` are in the region
`R i`, then the rate of the output `i` is the mass of `W i`. -/
theorem isLocalStochastic_of_region {w : Finset L → ℝ} {r : L → ℝ} (hw : IsLocalStochastic w r)
    (out : Finset L → Finset I) (W : I → Finset (Finset L)) (R : I → Finset L)
    (hR : ∀ i i', i ≠ i' → Disjoint (R i) (R i')) (hWR : ∀ i, ∀ M ∈ W i, M ⊆ R i)
    (hout : ∀ Φ, ∀ i ∈ out Φ, ∃ M ∈ W i, M ⊆ Φ) :
    IsLocalStochastic (mapLaw out w) fun i => mass r (W i) where
  nonneg := mapLaw_nonneg hw.nonneg
  sum_eq_one := by rw [sum_mapLaw, hw.sum_eq_one]
  sum_superset_le T := by
    rw [sum_mapLaw_filter]
    refine hw.sum_le_prod_of_disjoint_witness T W (fun Φ => T ⊆ out Φ) fun Φ hΦ => ?_
    choose! g hg hgΦ using hout Φ
    exact ⟨g, fun i hi => ⟨hg i (hΦ hi), hgΦ i (hΦ hi)⟩, fun i hi i' hi' hne =>
      (hR i i' hne).mono (hWR i _ (hg i (hΦ hi))) (hWR i' _ (hg i' (hΦ hi')))⟩

/-- **Outputs with a common failure.** As `isLocalStochastic_of_region`, but the errors of the
outputs need their witnesses only if the event `E` does not occur. If `E` has probability at most
`δ`, the errors of the outputs are local stochastic up to `δ`. The event and the errors come from
the same noise `w`; nothing is assumed about the law of `w` given `E`. -/
theorem isNearLS_of_region {w : Finset L → ℝ} {r : L → ℝ} (hw : IsLocalStochastic w r)
    (out : Finset L → Finset I) (W : I → Finset (Finset L)) (R : I → Finset L)
    (hR : ∀ i i', i ≠ i' → Disjoint (R i) (R i')) (hWR : ∀ i, ∀ M ∈ W i, M ⊆ R i)
    (E : Finset L → Prop) [DecidablePred E] {δ : ℝ} (hE : ∑ Φ with E Φ, w Φ ≤ δ)
    (hout : ∀ Φ, ¬ E Φ → ∀ i ∈ out Φ, ∃ M ∈ W i, M ⊆ Φ) :
    IsNearLS (mapLaw out w) (fun i => mass r (W i)) δ where
  nonneg := mapLaw_nonneg hw.nonneg
  sum_eq_one := by rw [sum_mapLaw, hw.sum_eq_one]
  dom := by
    refine ⟨mapLaw (fun Φ => if E Φ then ∅ else out Φ) w,
      mapLaw out fun Φ => if E Φ then w Φ else 0,
      isLocalStochastic_of_region hw _ W R hR hWR fun Φ i hi => ?_, mapLaw_nonneg fun Φ => ?_, ?_,
      fun Ψ => ?_⟩
    · split_ifs at hi with h
      · exact absurd hi (notMem_empty i)
      · exact hout Φ h i hi
    · split_ifs
      · exact hw.nonneg Φ
      · exact le_rfl
    · rwa [sum_mapLaw, ← sum_filter]
    · unfold mapLaw
      rw [← sum_add_distrib]
      refine sum_le_sum fun Φ _ => ?_
      have := hw.nonneg Φ
      by_cases h : E Φ
      · simp only [h, ite_true]
        split_ifs <;> linarith
      · simp only [h, ite_false]
        split_ifs <;> linarith

end Output

section Decoded

/-- The masses of all levels have a sum of order `p`. -/
theorem sum_pow_two_pow_le {A p : ℝ} (hA : 0 < A) (hp0 : 0 ≤ p) (hp : 2 * (A * p) ≤ 1) (K : ℕ) :
    ∑ j ∈ range K, (A * p) ^ (2 ^ j) / A ≤ 2 * p := by
  have hx0 : 0 ≤ A * p := by positivity
  have hx : A * p ≤ 1 / 2 := by linarith
  have h1 : ∀ j, (A * p) ^ (2 ^ j) / A ≤ p * (1 / 2) ^ j := fun j => by
    have h2 : 2 ^ j = (2 ^ j - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
    have h3 : j ≤ 2 ^ j - 1 := Nat.le_sub_one_of_lt Nat.lt_two_pow_self
    have h4 : (A * p) ^ (2 ^ j - 1) ≤ (1 / 2) ^ j :=
      (pow_le_pow_left₀ hx0 hx _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h3)
    calc (A * p) ^ (2 ^ j) / A = p * (A * p) ^ (2 ^ j - 1) := by
          rw [h2, pow_succ, Nat.add_sub_cancel]
          field_simp
      _ ≤ p * (1 / 2) ^ j := mul_le_mul_of_nonneg_left h4 hp0
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [← mul_sum, mul_comm 2 p]
  refine mul_le_mul_of_nonneg_left ?_ hp0
  rw [geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

variable {Loc : ℕ → Type*} [∀ j, DecidableEq (Loc j)] [Fintype (Loc 0)]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- **The qubits decoded level by level have local stochastic errors of rate `2 m p`**
(Gottesman `1310.2984v3`, Section 5). The physical noise is local stochastic of rate `p`, and
`2 A p ≤ 1`. An output `i` has an error only if one of the locations `D i j` of a level `j < K` is
faulty, at most `m` of each level. The physical witnesses of the outputs are in disjoint regions
`R i`. The rate does not depend on the number `K` of levels. -/
theorem isLocalStochastic_decoded {bad : ∀ j, Finset (Loc j) → Finset (Loc (j + 1))}
    {mal : ∀ j, Loc (j + 1) → Finset (Finset (Loc j))}
    (hw : ∀ j Φ, ∃ g : Loc (j + 1) → Finset (Loc j),
      (∀ l ∈ bad j Φ, g l ∈ mal j l ∧ g l ⊆ Φ) ∧
        ∀ l ∈ bad j Φ, ∀ l' ∈ bad j Φ, l ≠ l' → Disjoint (g l) (g l'))
    {A : ℕ} (hA0 : 0 < A) (hA : ∀ j l, #(mal j l) ≤ A) (h2 : ∀ j l, ∀ M ∈ mal j l, 2 ≤ #M)
    {w : Finset (Loc 0) → ℝ} {p : ℝ} (hν : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p)
    (hp : 2 * (A * p) ≤ 1) (K m : ℕ) (D : I → ∀ j, Finset (Loc j)) (hD : ∀ i j, #(D i j) ≤ m)
    (R : I → Finset (Loc 0)) (hR : ∀ i i', i ≠ i' → Disjoint (R i) (R i'))
    (hDR : ∀ i, ∀ j < K, ∀ l ∈ D i j, ∀ M ∈ pull mal j l, M ⊆ R i)
    (out : Finset (Loc 0) → Finset I)
    (hout : ∀ Φ, ∀ i ∈ out Φ, ∃ j < K, ∃ l ∈ D i j, l ∈ badAt bad Φ j) :
    IsLocalStochastic (mapLaw out w) fun _ => 2 * m * p := by
  have hx0 : 0 ≤ A * p := by positivity
  set W : I → Finset (Finset (Loc 0)) := fun i =>
    (range K).biUnion fun j => (D i j).biUnion (pull mal j)
  have h := isLocalStochastic_of_region hν out W R hR
    (fun i M hM => by
      obtain ⟨j, hj, hM⟩ := mem_biUnion.1 hM
      obtain ⟨l, hl, hM⟩ := mem_biUnion.1 hM
      exact hDR i j (mem_range.1 hj) l hl M hM)
    (fun Φ i hi => by
      obtain ⟨j, hj, l, hl, hb⟩ := hout Φ i hi
      obtain ⟨g, hg, -⟩ := exists_pull hw Φ j
      exact ⟨g l, mem_biUnion.2 ⟨j, mem_range.2 hj, mem_biUnion.2 ⟨l, hl, (hg l hb).1⟩⟩,
        (hg l hb).2⟩)
  refine ⟨h.nonneg, h.sum_eq_one, fun T => (h.sum_superset_le T).trans
    (prod_le_prod₀ (fun i _ => mass_nonneg (fun _ => hp0) _) fun i _ => ?_)⟩
  calc mass (fun _ => p) (W i) ≤ ∑ j ∈ range K, ∑ l ∈ D i j, mass (fun _ => p) (pull mal j l) :=
        (mass_biUnion_le (fun _ => hp0) _ _).trans
          (sum_le_sum fun j _ => mass_biUnion_le (fun _ => hp0) _ _)
    _ ≤ ∑ j ∈ range K, m * ((A * p) ^ (2 ^ j) / A) := sum_le_sum fun j _ => by
        refine (sum_le_card_nsmul _ _ _ fun l _ => mass_pull_le hA0 hA h2 (fun _ => hp0)
          (fun _ => le_rfl) hp0 (by linarith) j l).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hD i j)) (by positivity)
    _ ≤ 2 * m * p := by
        rw [← mul_sum]
        have := mul_le_mul_of_nonneg_left (sum_pow_two_pow_le (Nat.cast_pos.2 hA0) hp0 hp K)
          (Nat.cast_nonneg (α := ℝ) m)
        linarith

end Decoded

end DecodingNoise
