/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PermutationChannel

/-!
# A virtual coset measurement separates the two CSS decoders

Keep the part of a branch that stays in its initial X-stabilizer coset.
This pinching is a proof operation. The physical circuit does not read a
logical observable. A path without an X discrepancy is unchanged. A path
without a Z discrepancy becomes scalar on the code. The mixed instruments
remain contractions because the input and output tests are orthogonal.
This permits a separate paired cluster estimate for each detector graph.
-/

open Finset Matrix AmplitudeMasks PermutationCat.Syndrome
open ClusterChannels (act act_apply)
open scoped ComplexOrder

namespace PermutationCat.Quantum

noncomputable section

variable {J K Q V A R L : Type} {r T : ℕ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  [Fintype A] [DecidableEq A] [Fintype R] [Fintype L] [DecidableEq L]
  {C : CSSCode Q} {D : Design C J K V r}

section Cosets

/-- Label of a computational basis state in the quotient by X stabilizers. -/
abbrev Label (C : CSSCode Q) := Fin (Module.finrank F2 C.C_X.dual) → F2

def label (C : CSSCode Q) (x : Q → F2) : Label C := C.xLogicalMatrix *ᵥ x

/-- Keep only the matrix blocks that preserve this label. -/
def pinch (C : CSSCode Q) : Op Q →ₗ[ℂ] Op Q where
  toFun U := Matrix.of (fun x y => if label C x = label C y then U x y else 0)
  map_add' M N := by
    ext x y
    by_cases h : label C x = label C y <;> simp [h]
  map_smul' a M := by
    ext x y
    by_cases h : label C x = label C y <;> simp [h]

omit [DecidableEq Q] in
theorem pinch_apply (U : Op Q) (x y : Q → F2) :
    pinch C U x y = if label C x = label C y then U x y else 0 := rfl

theorem label_projector {x y : Q → F2} (h : C.toStabCode.projector x y ≠ 0) :
    label C x = label C y := by
  classical
  rw [StabCode.projector, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h
  obtain ⟨P, hP, hn⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp h).2
  have he : x = y + P.x := by
    by_contra hh
    exact hn (by simp [Pauli.toMatrix_apply, hh])
  subst x
  rw [label, label, mulVec_add,
    (C.xLogicalMatrix_mulVec_eq_zero_iff _).mpr
      (CSSCode.mem_toStabCode.mp (mem_filter.mp hP).2).1, add_zero]

theorem pinch_projector (U : Op Q) :
    pinch C (U * C.toStabCode.projector) = pinch C U * C.toStabCode.projector := by
  ext x y
  rw [pinch_apply, Matrix.mul_apply, Matrix.mul_apply]
  split
  · next he =>
      refine sum_congr rfl fun i _ => ?_
      by_cases h : C.toStabCode.projector i y = 0
      · simp [h]
      · rw [pinch_apply, label_projector h, ite_eq_left he]
  · next he =>
      symm
      refine sum_eq_zero fun i _ => ?_
      by_cases h : C.toStabCode.projector i y = 0
      · simp [h]
      · rw [pinch_apply, label_projector h, ite_eq_right he, zero_mul]

theorem label_image {E : Pauli Q} {x y : Q → F2} (h : image C E x y ≠ 0) :
    label C x = label C y + label C E.x := by
  rw [image, Matrix.mul_apply] at h
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨he, hp⟩ := mul_ne_zero_iff.mp hi
  have hx : x = i + E.x := by
    by_contra hn
    exact he (by simp [Pauli.toMatrix_apply, hn])
  rw [hx, label, mulVec_add, ← label_projector hp]
  rfl

theorem pinch_image (C : CSSCode Q) (E : Pauli Q) :
    pinch C (image C E) = if label C E.x = 0 then image C E else 0 := by
  split
  · next h =>
      ext x y
      rw [pinch_apply]
      by_cases hz : image C E x y = 0
      · simp [hz]
      · rw [label_image hz, h, add_zero, ite_eq_left rfl]
  · next h =>
      ext x y
      rw [pinch_apply, Matrix.zero_apply]
      by_cases hz : image C E x y = 0
      · simp [hz]
      · simp only [label_image hz, add_eq_left, h, ite_false]

/-- Components of the input state in distinct cosets. -/
def slice (i : Label C) (ψ : (Q → F2) × A → ℂ) (x : (Q → F2) × A) : ℂ :=
  if label C x.1 = i then ψ x else 0

theorem act_pinch (U : Op Q) (ψ : (Q → F2) × A → ℂ) (x : (Q → F2) × A) :
    act (pinch C U) ψ x = act U (slice (label C x.1) ψ) x := by
  rcases x with ⟨x, a⟩
  rw [act_apply, act_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine sum_congr rfl fun y _ => ?_
  simp [slice, pinch_apply, ite_mul, mul_ite, eq_comm]

omit [DecidableEq A] in
theorem mass_slice (ψ : (Q → F2) × A → ℂ) :
    ∑ i : Label C, star (slice i ψ) ⬝ᵥ slice i ψ = star ψ ⬝ᵥ ψ := by
  simp only [dotProduct, Pi.star_apply, slice]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (label C x.1) (mem_univ _) (fun i _ hi => ?_)]
  · simp
  · simp [Ne.symm hi]

private theorem diagonal_mass {I B : Type} [Fintype I] [Fintype B] (f : B → I)
    (X : I → R → B → ℂ) : mass (fun y x => X (f x) y x) ≤ ∑ i, mass (X i) := by
  simp only [mass, dotProduct, Pi.star_apply]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm (s := (univ : Finset I))]
  exact sum_le_sum fun x _ => single_le_sum
    (f := fun i => star (X i y x) * X i y x) (fun _ _ => star_mul_self_nonneg _) (mem_univ (f x))

/-- A family contractive on every input remains contractive after
pinching every operator, also in the presence of a reference. -/
theorem mass_pinch (U : R → Op Q)
    (h : ∀ ψ : (Q → F2) × A → ℂ, mass (fun y => act (U y) ψ) ≤ star ψ ⬝ᵥ ψ)
    (ψ : (Q → F2) × A → ℂ) :
    mass (fun y => act (pinch C (U y)) ψ) ≤ star ψ ⬝ᵥ ψ := by
  let X : Label C → R → (Q → F2) × A → ℂ := fun i y => act (U y) (slice i ψ)
  have h1 := diagonal_mass (fun x : (Q → F2) × A => label C x.1) X
  have h2 : (fun y => act (pinch C (U y)) ψ) = fun y x => X (label C x.1) y x :=
    funext fun _ => funext fun _ => act_pinch _ _ _
  rw [h2]
  refine h1.trans ?_
  exact (sum_le_sum fun i _ => h (slice i ψ)).trans_eq (mass_slice ψ)

end Cosets

namespace Design

variable (D : Design C J K V r) {o : Record J K V r T} {s : J ⊕ K → F2}
  {F : Finset (Site J K Q V r T)} {U : Op Q}

def xMismatch (o : Record J K V r T) (s : J ⊕ K → F2) (F : Finset (Site J K Q V r T)) :=
  (model D.hp D.x_safe D.a false o.x).Mismatch F (differences o.mz (s ∘ Sum.inr))

def zMismatch (o : Record J K V r T) (s : J ⊕ K → F2) (F : Finset (Site J K Q V r T)) :=
  (model D.hp D.z_safe D.b true o.z).Mismatch (opposite F) (differences o.mx (s ∘ Sum.inl))

theorem shifted_image (o : Record J K V r T) (P : Pauli Q)
    (hs : s = Sum.elim (D.A *ᵥ P.z) (D.B *ᵥ P.x)) :
    D.recovery o s * image C P = image C ((GenPauli.ofSymp (D.frame o s) : Pauli Q) * P) := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ => ?_
  have hm := image_mem D.hA D.hB P ψ
  rw [← hs] at hm
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, recovery, ClusterChannels.correct,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Submodule.projMatrix_mulVec_of_mem _ hm, ClusterChannels.mat, image, image,
    Matrix.mulVec_mulVec, map_mul, Matrix.mul_assoc]

/-- No X disagreement implies that pinching leaves the response unchanged.
Z errors can still be present. -/
theorem pinch_fixed (hu : U ∈ D.responses o s F) (hg : ¬ D.xMismatch o s F) :
    pinch C U = U := by
  let L := LinearMap.ker (pinch C - LinearMap.id)
  suffices h : U ∈ L by
    simpa [L, LinearMap.mem_ker, sub_eq_zero] using h
  by_contra hn
  obtain ⟨E, h0, hE, hs, hbad⟩ := D.response_witness hu hn
  have hx := (D.runs h0 hE).1
  subst s
  have hcx := hx.recover_record D.hp D.x_safe hg
  simp only [h0, GenPauli.one_x, add_zero] at hcx
  let P := E (Fin.last T)
  let word := Sum.elim (D.A *ᵥ P.z) (D.B *ᵥ P.x)
  have hk : label C (((GenPauli.ofSymp (D.frame o word) : Pauli Q) * P).x) = 0 := by
    change label C ((D.frame o word).x + P.x) = 0
    rw [add_comm]
    exact hcx
  apply hbad
  rw [D.shifted_image _ _ rfl]
  apply LinearMap.mem_ker.mpr
  rw [LinearMap.sub_apply, LinearMap.id_apply, pinch_image, ite_eq_left hk, sub_self]

/-- No Z disagreement implies that the pinched response is scalar,
including on paths with an X discrepancy. -/
theorem pinch_scalar (hu : U ∈ D.responses o s F) (hg : ¬ D.zMismatch o s F) :
    ∃ c : ℂ, pinch C U = c • C.toStabCode.projector := by
  let L := Submodule.comap (pinch C) (ℂ ∙ C.toStabCode.projector)
  suffices h : U ∈ L by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_comap.mp h)
    exact ⟨c, hc.symm⟩
  by_contra hn
  obtain ⟨E, h0, hE, hs, hbad⟩ := D.response_witness hu hn
  have hz := (D.runs h0 hE).2
  subst s
  have hcz := hz.recover_record D.hp D.z_safe hg
  simp only [h0, GenPauli.one_z, add_zero] at hcz
  let P := E (Fin.last T)
  let word := Sum.elim (D.A *ᵥ P.z) (D.B *ᵥ P.x)
  let R := (GenPauli.ofSymp (D.frame o word) : Pauli Q) * P
  apply hbad
  apply Submodule.mem_comap.mpr
  have he : D.recovery o word * image C P = image C R := D.shifted_image _ _ rfl
  change pinch C (D.recovery o word * image C P) ∈ ℂ ∙ C.toStabCode.projector
  rw [he, pinch_image]
  split
  · next h =>
      rw [← he]
      apply D.recover_image
      refine CSSCode.mem_hat_toStabCode.mpr ⟨(C.xLogicalMatrix_mulVec_eq_zero_iff _).mp h, ?_⟩
      rw [add_comm]
      exact (C.zDistProblem_L_mulVec_eq_zero_iff D.A _).mp hcz
  · exact Submodule.zero_mem _

end Design

section Transfer

/-- Subtract two tests, allowing the worst-case cost of the difference. -/
theorem half_difference {I B Ω : Type} [Fintype Ω] [DecidableEq B] [DecidableEq I]
    {P : SyndromeTransfer.Paths Ω B I} {η : ℝ} {f g : Ω → ℂ}
    (hf : P.CylinderBound f η) (hg : P.CylinderBound g η) :
    P.CylinderBound (fun ω => (f ω - g ω) / 2) η := by
  intro U T ht S
  rw [← Finset.sum_div, Finset.sum_sub_distrib, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (norm_sub_le _ _).trans ((add_le_add (hf U T ht S) (hg U T ht S)).trans_eq
    (mul_two _).symm)

omit [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [Fintype L]
  [DecidableEq L] in
theorem image_swap (mark : L → Site J K Q V r T) (F : Finset L) :
    F.image (swapSites ∘ mark) = opposite (F.image mark) := by
  rw [opposite, map_eq_image, image_image]
  rfl

omit [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [DecidableEq V] [DecidableEq L] in
theorem near_swap (mark : L → Site J K Q V r T) (i : Node K J Q T) :
    near (swapSites ∘ mark) i = near mark (mirror.symm i) := by
  ext l
  rw [mem_near, mem_near]
  change mirror (mark l).1 = i ↔ _
  exact mirror.eq_symm_apply.symm

namespace Execution

variable (P : Execution D T L R) (ψ : (Q → F2) × A → ℂ)

/-- Only the branches returning to the initial coset. This is a proof
device, with no additional measurement in the architecture. -/
def diagonal (F : Finset L) (y : R) := act (pinch C (P.op F y)) ψ

variable {ψ} {H : Matrix ((Q → F2) × A) ((Q → F2) × A) ℂ}

omit [Fintype L] [DecidableEq L] [Fintype R] in
private theorem live (ω : Paths L R)
    (h : weight (P.amplitudes ψ) H ω ≠ 0 ∨ weight (P.diagonal ψ) H ω ≠ 0) :
    D.Possible (P.read ω.2.2) (P.last ω.2.2) (ω.1.image P.mark) ∧
      D.Possible (P.read ω.2.2) (P.last ω.2.2) (ω.2.1.image P.mark) := by
  constructor
  · apply D.possible (P.valid _ _)
    intro he
    simp [weight, amplitudes, diagonal, he, act] at h
  · apply D.possible (P.valid _ _)
    intro he
    simp [weight, amplitudes, diagonal, he, act] at h

omit [Fintype L] [DecidableEq L] [Fintype R] in
private theorem different (ω : Paths L R)
    (h : (weight (P.amplitudes ψ) H ω - weight (P.diagonal ψ) H ω) / 2 ≠ 0) :
    D.xMismatch (P.read ω.2.2) (P.last ω.2.2) (ω.1.image P.mark) ∨
      D.xMismatch (P.read ω.2.2) (P.last ω.2.2) (ω.2.1.image P.mark) := by
  by_contra! hn
  have h₁ := D.pinch_fixed (P.valid _ _) hn.1
  have h₂ := D.pinch_fixed (P.valid _ _) hn.2
  exact h (by rw [weight, weight]; simp only [diagonal, amplitudes, h₁, h₂, sub_self, zero_div])

omit [Fintype L] [DecidableEq L] [Fintype R] in
private theorem phase (hc : act C.toStabCode.projector ψ = ψ)
    (h0 : star ψ ⬝ᵥ H *ᵥ ψ = 0) (ω : Paths L R) (h : weight (P.diagonal ψ) H ω ≠ 0) :
    D.zMismatch (P.read ω.2.2) (P.last ω.2.2) (ω.1.image P.mark) ∨
      D.zMismatch (P.read ω.2.2) (P.last ω.2.2) (ω.2.1.image P.mark) := by
  have scalar (F : Finset L) (hg : ¬ D.zMismatch (P.read ω.2.2) (P.last ω.2.2) (F.image P.mark)) :
      ∃ c : ℂ, P.diagonal ψ F ω.2.2 = c • ψ := by
    obtain ⟨c, he⟩ := D.pinch_scalar (P.valid _ _) hg
    refine ⟨c, ?_⟩
    rw [diagonal, he]
    conv => rhs; rw [← hc]
    funext ⟨q, a⟩
    rw [act_apply, Pi.smul_apply, act_apply, smul_mulVec, Pi.smul_apply]
  by_contra! hn
  obtain ⟨c, h₁⟩ := scalar _ hn.1
  obtain ⟨d, h₂⟩ := scalar _ hn.2
  apply h
  rw [weight, h₁, h₂, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, h0,
    smul_zero, smul_zero]

private theorem combine {Ω : Type} [Fintype Ω] {f g : Ω → ℂ} {R : ℝ}
    (hx : ‖∑ ω, (f ω - g ω) / 2‖ ≤ R) (hz : ‖∑ ω, g ω‖ ≤ R) :
    ‖∑ ω, f ω‖ ≤ 3 * R := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib, norm_div, Complex.norm_ofNat] at hx
  have h := norm_add_le ((∑ ω, f ω) - ∑ ω, g ω) (∑ ω, g ω)
  rw [sub_add_cancel] at h
  linarith


/-- **Sectorwise coherent memory.** Each sector uses its own graph of
degree at most `degree w w c c`. This improves the inverse-degree exponent
from two to three halves. The extra mask hypothesis follows for a
`Process` from contractivity of the mixed instruments. -/
theorem traceDistance_le_sectors {w c k d : ℕ} {η u z b : ℝ} (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hk : ∀ i, #(near P.mark i) ≤ k)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hc : act C.toStabCode.projector ψ = ψ)
    (hn : mass (∑ F, P.amplitudes ψ F) = 1)
    (hv : Bounded (P.amplitudes ψ) η) (hv' : Bounded (P.diagonal ψ) η)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ SyndromeTransfer.budget (degree w w c c) k 1 u b * z) :
    traceDistance (vecMulVec ψ (star ψ)) (P.output ψ) ≤
      3 * (Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1) := by
  apply LocationChannels.traceDistance_le_of_centered_test hψ (hermitian _)
    ((trace_state _).trans hn)
  intro H hH h0
  rw [← sum_weight]
  obtain ⟨hx,hz₀⟩ := CSSCode.distGE_toStabCode_iff.mp hd
  apply combine (g := weight (P.diagonal ψ) H)
  · let dec := fun y => sectorReport D.hp D.x_safe D.a false (P.read y).x
      (differences (P.read y).mz (P.last y ∘ Sum.inr))
    refine sector_bound P.mark (fun ω : Paths L R => ω.1) (fun ω => ω.2.1)
      D.hp D.x_safe D.a false (fun ω => (P.read ω.2.2).x)
      (fun ω => differences (P.read ω.2.2).mz (P.last ω.2.2 ∘ Sum.inr))
      ((C.distGE_xDistProblem_iff D.hB d).mpr hx) hwA hwB hcA hcB hk
      (half_difference (hv.cylinder hη hH (near P.mark) dec)
        (hv'.cylinder hη hH (near P.mark) dec)) ?_ (P.different (ψ := ψ) (H := H))
      hu hu' hb hz hz' hη ha
    intro ω h
    have hl : weight (P.amplitudes ψ) H ω ≠ 0 ∨ weight (P.diagonal ψ) H ω ≠ 0 := by
      by_contra! h'
      exact h (by simp [h'.1, h'.2])
    obtain ⟨h₁,h₂⟩ := P.live ω hl
    exact ⟨h₁.1,h₂.1⟩
  · let dec := fun y => sectorReport D.hp D.z_safe D.b true (P.read y).z
      (differences (P.read y).mx (P.last y ∘ Sum.inl))
    have he : Fintype.card (Node J K Q T) = Fintype.card (Node K J Q T) :=
      Fintype.card_congr mirror
    rw [he]
    refine sector_bound (swapSites ∘ P.mark) (fun ω : Paths L R => ω.1) (fun ω => ω.2.1)
      D.hp D.z_safe D.b true (fun ω => (P.read ω.2.2).z)
      (fun ω => differences (P.read ω.2.2).mx (P.last ω.2.2 ∘ Sum.inl))
      ((C.distGE_zDistProblem_iff D.hA d).mpr hz₀) hwB hwA hcB hcA
      (fun i => by rw [near_swap]; exact hk _)
      (hv'.cylinder hη hH (near (swapSites ∘ P.mark)) dec)
      ?_ ?_ hu hu' hb hz hz' hη ha
    · intro ω h
      rw [image_swap, image_swap]
      obtain ⟨h₁,h₂⟩ := P.live (ψ := ψ) (H := H) ω (.inr h)
      exact ⟨h₁.2,h₂.2⟩
    · intro ω h
      rw [image_swap, image_swap]
      exact P.phase hc h0 ω h

end Execution

namespace Process

variable {η : ℝ} (P : Process D T L R η) {ψ : (Q → F2) × A → ℂ}

/-- The pinched expansion obeys the same exact mask estimate as the
original expansion, with no dependence on the number of cosets. -/
theorem diagonal_bounded (hψ : star ψ ⬝ᵥ ψ = 1) (hc : act C.toStabCode.projector ψ = ψ) :
    Bounded (P.execution.diagonal ψ) η := by
  let X := fun a y => act (pinch C (P.corrected a y)) ψ
  have hx : Expands X η := by
    intro l a ha
    apply split_pi
    intro y
    have h := (evolve_split (fun t m => P.row t m (y.1 t)) (fun t => P.split t _)
      l a ha).left (D.recovery (P.read y.1) y.2)
    have h' := h.map (pinch C)
    rw [Split] at h' ⊢
    funext ⟨q, b⟩
    simp only [X, corrected, act_apply, Pi.add_apply, Pi.smul_apply, h', add_mulVec, smul_mulVec]
  have he : P.execution.diagonal ψ = term X η := by
    have hw (b : A) : C.toStabCode.projector *ᵥ (fun q => ψ (q, b)) = fun q => ψ (q, b) := by
      funext q
      exact (act_apply _ _ q b).symm.trans (congrFun hc _)
    funext F y ⟨q, b⟩
    simp only [Execution.diagonal, execution, term, X, act_apply, map_smul, pinch_projector,
      smul_mulVec, ← mulVec_mulVec, hw, Pi.smul_apply]
  rw [he]
  refine hx.bounded fun a => ?_
  have h := mass_pinch (C := C) (P.corrected a) (fun v => (P.mass_vectors v a).le) ψ
  exact (Complex.le_def.mp (h.trans_eq hψ)).1

/-- The pinched mask bound is automatic for repeated substitutable
instruments. No change is made to either physical decoder. -/
theorem traceDistance_le_sectors {w c k d : ℕ} {u z b : ℝ} (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hk : ∀ i, #(near P.mark i) ≤ k)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hc : act C.toStabCode.projector ψ = ψ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ SyndromeTransfer.budget (degree w w c c) k 1 u b * z) :
    traceDistance (vecMulVec ψ (star ψ)) (P.output ψ) ≤
      3 * (Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1) := by
  obtain ⟨he, hn, hv⟩ := P.specification hψ hc
  rw [← he]
  exact P.execution.traceDistance_le_sectors hd hwA hwB hcA hcB hk hψ hc hn hv
    (P.diagonal_bounded hψ hc) hu hu' hb hz hz' hη ha

end Process

end Transfer

end

end PermutationCat.Quantum
