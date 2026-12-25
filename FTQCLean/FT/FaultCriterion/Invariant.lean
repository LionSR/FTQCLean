/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Quotient
import FTQCLean.Pauli.Matrix.Qubit

/-!
# Pauli faults in postselected Clifford circuits

A postselected Clifford circuit with inputs is a linear map `M` from the inputs to the register. A
pair of Pauli operators acts on such maps, one operator after the map and one before it. This file
follows the map through Clifford gates, faults and projections, for all fault configurations at
once.

The invariant `FaultCriterion.Tracks` says that the pairs which fix the map up to a scalar contain a
Lagrangian subspace, that the configurations which are not rejected with certainty form a subspace,
and that each of them changes the map by a pair of Pauli operators that is linear in the
configuration. This is the step *Signs* of the proof of Theorem 1 of arXiv:2611.24852, with maps in
place of Choi vectors, and it replaces the normal form of bipartite stabilizer states used there.

## Main statements

* `FaultCriterion.IsLagrangian.measure`: the subspace after a measurement.
* `FaultCriterion.Tracks.fault`, `FaultCriterion.Tracks.clifford`,
  `FaultCriterion.Tracks.project`: the invariant is kept.
-/

open Matrix Pauli

namespace FaultCriterion

variable {β κ : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]

/-- The Hermitian Pauli matrix above a binary symplectic vector. -/
noncomputable abbrev W (v : Symp β F2) : Matrix (β → F2) (β → F2) ℂ := toMatrix (herm v)

theorem W_mul_self (v : Symp β F2) : W v * W v = 1 :=
  toMatrix_mul_self_of_isHermitian (isHermitian_herm v)

/-- Two Pauli operators over the same vector have proportional matrices. -/
theorem exists_smul_W (P : Pauli β) : ∃ c : ℂ, c ≠ 0 ∧ toMatrix P = c • W P.toSymp := by
  obtain ⟨k, hk⟩ := GenPauli.toSymp_eq_iff.1 (toSymp_herm P.toSymp)
  refine ⟨Complex.I ^ k.val, pow_ne_zero _ Complex.I_ne_zero, ?_⟩
  conv_lhs => rw [hk]
  rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

theorem W_mul (v w : Symp β F2) : ∃ c : ℂ, c ≠ 0 ∧ W v * W w = c • W (v + w) := by
  obtain ⟨c, hc, h⟩ := exists_smul_W (herm v * herm w)
  rw [map_mul, GenPauli.toSymp_mul, toSymp_herm, toSymp_herm] at h
  exact ⟨c, hc, h⟩

theorem W_zero : W (0 : Symp β F2) = 1 := by rw [W, herm_zero, map_one]

/-- The sign of a bit. -/
def sgn (b : F2) : ℂ := (-1) ^ b.val

@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

@[simp] theorem sgn_one : sgn 1 = -1 := by simp [sgn, show (1 : F2).val = 1 from rfl]

theorem sgn_add (a b : F2) : sgn (a + b) = sgn a * sgn b := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl]

theorem sgn_mul_self (a : F2) : sgn a * sgn a = 1 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

theorem sgn_ne_zero (a : F2) : sgn a ≠ 0 := left_ne_zero_of_mul_eq_one (sgn_mul_self a)

theorem W_comm (v w : Symp β F2) : W v * W w = sgn (Symp.form v w) • (W w * W v) := by
  rcases F2.eq_zero_or_eq_one (Symp.form v w) with h | h
  · rw [h, sgn_zero, one_smul]
    exact toMatrix_mul_eq_iff.2 (by simpa using h)
  · rw [h, sgn_one, neg_one_smul]
    exact toMatrix_mul_eq_neg_iff.2 (by simpa using h)

/-! ### Pairs of Pauli operators -/

/-- A pair of Pauli operators, on the register and on the inputs, up to phases. -/
abbrev PairSymp (β κ : Type*) := Symp β F2 × Symp κ F2

/-- The symplectic form of pairs. -/
def pairForm (g h : PairSymp β κ) : F2 := Symp.form g.1 h.1 + Symp.form g.2 h.2

omit [DecidableEq β] [DecidableEq κ] in
theorem pairForm_add_right (g h k : PairSymp β κ) :
    pairForm g (h + k) = pairForm g h + pairForm g k := by
  simp only [pairForm, Prod.fst_add, Prod.snd_add, map_add]
  abel

omit [DecidableEq β] [DecidableEq κ] in
theorem pairForm_comm (g h : PairSymp β κ) : pairForm g h = pairForm h g := by
  rw [pairForm, pairForm, Symp.form_comm g.1, Symp.form_comm g.2]

omit [DecidableEq β] [DecidableEq κ] in
theorem pairForm_self (g : PairSymp β κ) : pairForm g g = 0 := by simp [pairForm]

omit [DecidableEq β] [DecidableEq κ] in
theorem pairForm_smul_right (g h : PairSymp β κ) (c : F2) :
    pairForm g (c • h) = c * pairForm g h := by
  simp [pairForm, mul_add]

/-- The pairing with a fixed pair as a linear functional. -/
def pairLin (g : PairSymp β κ) : PairSymp β κ →ₗ[F2] F2 where
  toFun := pairForm g
  map_add' := pairForm_add_right g
  map_smul' c h := pairForm_smul_right g h c

omit [DecidableEq β] [DecidableEq κ] in
@[simp] theorem pairLin_apply (g h : PairSymp β κ) : pairLin g h = pairForm g h := rfl

/-- The action of a pair on a map from the inputs to the register: one operator after the map and
one before it. -/
noncomputable def act (g : PairSymp β κ) (M : Matrix (β → F2) (κ → F2) ℂ) :
    Matrix (β → F2) (κ → F2) ℂ := W g.1 * M * W g.2

theorem act_smul (g : PairSymp β κ) (c : ℂ) (M : Matrix (β → F2) (κ → F2) ℂ) :
    act g (c • M) = c • act g M := by simp [act]

theorem act_add (g : PairSymp β κ) (M N : Matrix (β → F2) (κ → F2) ℂ) :
    act g (M + N) = act g M + act g N := by simp [act, Matrix.mul_add, Matrix.add_mul]

theorem act_zero (M : Matrix (β → F2) (κ → F2) ℂ) : act 0 M = M := by simp [act, W_zero]

theorem act_act_self (g : PairSymp β κ) (M : Matrix (β → F2) (κ → F2) ℂ) :
    act g (act g M) = M := by
  rw [act, act, Matrix.mul_assoc, Matrix.mul_assoc, W_mul_self, Matrix.mul_one,
    ← Matrix.mul_assoc, W_mul_self, Matrix.one_mul]

theorem act_comm (g h : PairSymp β κ) (M : Matrix (β → F2) (κ → F2) ℂ) :
    act g (act h M) = sgn (pairForm g h) • act h (act g M) := by
  have e1 : act g (act h M) = (W g.1 * W h.1) * M * (W h.2 * W g.2) := by
    simp only [act, Matrix.mul_assoc]
  have e2 : act h (act g M) = (W h.1 * W g.1) * M * (W g.2 * W h.2) := by
    simp only [act, Matrix.mul_assoc]
  rw [e1, e2, W_comm g.1, W_comm h.2, Symp.form_comm h.2, pairForm, sgn_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (sgn (Symp.form g.2 h.2))]

theorem act_mul (g h : PairSymp β κ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ M : Matrix (β → F2) (κ → F2) ℂ, act g (act h M) = c • act (g + h) M := by
  obtain ⟨c, hc, h1⟩ := W_mul g.1 h.1
  obtain ⟨d, hd, h2⟩ := W_mul h.2 g.2
  refine ⟨c * d, mul_ne_zero hc hd, fun M => ?_⟩
  have e1 : act g (act h M) = (W g.1 * W h.1) * M * (W h.2 * W g.2) := by
    simp only [act, Matrix.mul_assoc]
  rw [e1, h1, h2, act, Prod.fst_add, Prod.snd_add, add_comm h.2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-! ### Lagrangian subspaces -/

/-- A subspace of pairs that is its own orthogonal complement. -/
structure IsLagrangian (L : Submodule F2 (PairSymp β κ)) : Prop where
  isotropic : ∀ g ∈ L, ∀ h ∈ L, pairForm g h = 0
  maximal : ∀ x, (∀ g ∈ L, pairForm g x = 0) → x ∈ L

omit [DecidableEq β] [DecidableEq κ] in
/-- Measuring the pair `g`: the elements orthogonal to `g`, and `g` itself. -/
theorem IsLagrangian.measure {L : Submodule F2 (PairSymp β κ)} (hL : IsLagrangian L)
    (g : PairSymp β κ) :
    IsLagrangian ((L ⊓ LinearMap.ker (pairLin g)) ⊔ Submodule.span F2 {g}) := by
  have hmem : ∀ x, x ∈ (L ⊓ LinearMap.ker (pairLin g)) ⊔ Submodule.span F2 {g} ↔
      ∃ l ∈ L, pairForm g l = 0 ∧ ∃ c : F2, l + c • g = x := by
    intro x
    simp only [Submodule.mem_sup, Submodule.mem_inf, LinearMap.mem_ker, pairLin_apply,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨l, ⟨h1, h2⟩, _, ⟨c, rfl⟩, rfl⟩
      exact ⟨l, h1, h2, c, rfl⟩
    · rintro ⟨l, h1, h2, c, rfl⟩
      exact ⟨l, ⟨h1, h2⟩, _, ⟨c, rfl⟩, rfl⟩
  refine ⟨fun a ha b hb => ?_, fun x hx => ?_⟩
  · obtain ⟨l, h1, h2, c, rfl⟩ := (hmem a).1 ha
    obtain ⟨m, h3, h4, d, rfl⟩ := (hmem b).1 hb
    rw [pairForm_add_right, pairForm_comm _ m, pairForm_add_right, pairForm_smul_right,
      pairForm_smul_right, pairForm_comm m g, h4, pairForm_comm _ g, pairForm_add_right, h2,
      pairForm_smul_right, pairForm_self, hL.isotropic m h3 l h1]
    simp
  · have hgx : pairForm g x = 0 :=
      hx g ((hmem g).2 ⟨0, L.zero_mem, by simpa using (pairLin g).map_zero, 1, by simp⟩)
    have hlx : ∀ l ∈ L, pairForm g l = 0 → pairForm l x = 0 := fun l h1 h2 =>
      hx l ((hmem l).2 ⟨l, h1, h2, 0, by simp⟩)
    by_cases h : ∃ l ∈ L, pairForm g l = 1
    · obtain ⟨m, hm, hgm⟩ := h
      refine (hmem x).2 ⟨x + pairForm m x • g, hL.maximal _ fun l hl => ?_, ?_, pairForm m x, ?_⟩
      · rw [pairForm_add_right, pairForm_smul_right, pairForm_comm l g]
        rcases F2.eq_zero_or_eq_one (pairForm g l) with h0 | h1
        · rw [h0, hlx l hl h0]; simp
        · have := hlx (l + m) (L.add_mem hl hm) (by rw [pairForm_add_right, h1, hgm]; rfl)
          rw [pairForm_comm, pairForm_add_right, pairForm_comm x l, pairForm_comm x m] at this
          rw [h1, mul_one, this]
      · rw [pairForm_add_right, pairForm_smul_right, pairForm_self, hgx]; simp
      · rw [add_assoc, ← add_smul, F2.add_self, zero_smul, add_zero]
    · have h0 : ∀ l ∈ L, pairForm g l = 0 := fun l hl =>
        (F2.eq_zero_or_eq_one _).resolve_right fun h1 => h ⟨l, hl, h1⟩
      exact (hmem x).2 ⟨x, hL.maximal x fun l hl => hlx l hl (h0 l hl), hgx, 0, by simp⟩

/-! ### The invariant -/

variable {V : Type*} [AddCommGroup V] [Module F2 V]

/-- The runs of a postselected Clifford circuit, for the fault configurations in `V`, as maps from
the inputs to the register. The run without faults is `v 0`, and `L` contains its Pauli symmetries.
Configurations outside `K` are detected. The others act as a pair of Pauli operators, linear in the
configuration. -/
structure Tracks (v : V → Matrix (β → F2) (κ → F2) ℂ) (L : Submodule F2 (PairSymp β κ))
    (K : Submodule F2 V) (A : V →ₗ[F2] PairSymp β κ) : Prop where
  lagrangian : IsLagrangian L
  symm : ∀ g ∈ L, ∃ c : ℂ, act g (v 0) = c • v 0
  accepted : ∀ F ∈ K, ∃ c : ℂ, c ≠ 0 ∧ v F = c • act (A F) (v 0)
  detected : ∀ F, F ∉ K → v F = 0

/-- The symmetries act by signs. -/
theorem eq_or_eq_neg_of_act {g : PairSymp β κ} {M : Matrix (β → F2) (κ → F2) ℂ} (hM : M ≠ 0)
    {c : ℂ} (h : act g M = c • M) : c = 1 ∨ c = -1 := by
  have h2 := act_act_self g M
  rw [h, act_smul, h, smul_smul] at h2
  have : (c * c - 1) • M = 0 := by rw [sub_smul, h2, one_smul, sub_self]
  rcases smul_eq_zero.1 this with h3 | h3
  · exact mul_self_eq_one_iff.1 (sub_eq_zero.1 h3)
  · exact absurd h3 hM

/-- The projection onto the eigenvalue `s` of a pair. -/
noncomputable def proj (s : ℂ) (g : PairSymp β κ) (M : Matrix (β → F2) (κ → F2) ℂ) :
    Matrix (β → F2) (κ → F2) ℂ := (2⁻¹ : ℂ) • (M + s • act g M)

theorem proj_smul (s c : ℂ) (g : PairSymp β κ) (M : Matrix (β → F2) (κ → F2) ℂ) :
    proj s g (c • M) = c • proj s g M := by
  simp only [proj, act_smul, smul_add, smul_smul, mul_comm c, mul_assoc]

theorem proj_act (s : ℂ) (g h : PairSymp β κ) (M : Matrix (β → F2) (κ → F2) ℂ) :
    proj s g (act h M) = act h (proj (s * sgn (pairForm g h)) g M) := by
  simp only [proj, act_smul, act_add, act_comm g h, smul_smul]

namespace Tracks

variable {v : V → Matrix (β → F2) (κ → F2) ℂ} {L : Submodule F2 (PairSymp β κ)}
  {K : Submodule F2 V} {A : V →ₗ[F2] PairSymp β κ}

/-- A Pauli fault after a step. -/
theorem fault (h : Tracks v L K A) (p : V →ₗ[F2] PairSymp β κ) :
    Tracks (fun F => act (p F) (v F)) L K (p + A) := by
  have h0 : act (p 0) (v 0) = v 0 := by rw [map_zero, act_zero]
  refine ⟨h.lagrangian, by simpa only [h0] using h.symm, fun F hF => ?_, fun F hF => ?_⟩
  · obtain ⟨c, hc, e⟩ := h.accepted F hF
    obtain ⟨d, hd, e'⟩ := act_mul (p F) (A F)
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    simp only [h0]
    rw [e, act_smul, e', smul_smul, LinearMap.add_apply]
  · simp only [h.detected F hF, act, Matrix.mul_zero, Matrix.zero_mul]

/-- A Clifford gate. -/
theorem clifford (h : Tracks v L K A) (U : Clifford β) : ∃ L' A',
    Tracks (fun F => ((U : Matrix.unitaryGroup (β → F2) ℂ) : Matrix (β → F2) (β → F2) ℂ) * v F)
      L' K A' := by
  set M : Matrix (β → F2) (β → F2) ℂ :=
    ((U : Matrix.unitaryGroup (β → F2) ℂ) : Matrix (β → F2) (β → F2) ℂ) with hM
  let φ : Symp β F2 →ₗ[F2] Symp β F2 := Matrix.mulVecLin (Clifford.conjAut U).symplecticMatrix
  have hφ : ∀ P : Pauli β, φ P.toSymp = (Clifford.conjAut U P).toSymp := fun P => by
    rw [PauliAut.toSymp_apply]; rfl
  have hform : ∀ a b, Symp.form (φ a) (φ b) = Symp.form a b := fun a b => by
    have := PauliAut.form_toSymp_apply (Clifford.conjAut U) (herm a) (herm b)
    rwa [← hφ, ← hφ, toSymp_herm, toSymp_herm] at this
  have hsurj : ∀ a, ∃ b, φ b = a := fun a => by
    obtain ⟨P, hP⟩ := (Clifford.conjAut U).surjective (herm a)
    exact ⟨P.toSymp, by rw [hφ, hP, toSymp_herm]⟩
  have hU : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ M * W a = c • (W (φ a) * M) := fun a => by
    obtain ⟨c, hc, e⟩ := exists_smul_W (Clifford.conjAut U (herm a))
    refine ⟨c, hc, ?_⟩
    rw [Clifford.toMatrix_conjAut, ← hφ, toSymp_herm] at e
    rw [← Matrix.smul_mul, ← e, Matrix.mul_assoc _ _ M, Clifford.conjTranspose_mul_self,
      Matrix.mul_one]
  let Φ : PairSymp β κ →ₗ[F2] PairSymp β κ := φ.prodMap LinearMap.id
  have hact : ∀ g, ∃ c : ℂ, c ≠ 0 ∧ ∀ N, M * act g N = c • act (Φ g) (M * N) := fun g => by
    obtain ⟨c, hc, e⟩ := hU g.1
    refine ⟨c, hc, fun N => ?_⟩
    change M * (W g.1 * N * W g.2) = c • (W (φ g.1) * (M * N) * W g.2)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc _ M N]
  have hΦ : ∀ g h, pairForm (Φ g) (Φ h) = pairForm g h := fun g h => by
    change Symp.form (φ g.1) (φ h.1) + Symp.form g.2 h.2 = _
    rw [hform]; rfl
  refine ⟨L.map Φ, Φ ∘ₗ A, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
    rw [hΦ]
    exact h.lagrangian.isotropic g hg g' hg'
  · intro x hx
    obtain ⟨b, hb⟩ := hsurj x.1
    have e : Φ (b, x.2) = x := Prod.ext hb rfl
    refine ⟨(b, x.2), h.lagrangian.maximal _ fun g hg => ?_, e⟩
    rw [← hΦ, e]
    exact hx _ ⟨g, hg, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨c, hc, e⟩ := hact g
    obtain ⟨d, hd⟩ := h.symm g hg
    refine ⟨c⁻¹ * d, ?_⟩
    rw [mul_smul, ← Matrix.mul_smul, ← hd, e, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro F hF
    obtain ⟨c, hc, e⟩ := h.accepted F hF
    obtain ⟨d, hd, e'⟩ := hact (A F)
    exact ⟨c * d, mul_ne_zero hc hd, by rw [e, Matrix.mul_smul, e', smul_smul]; rfl⟩
  · intro F hF
    simp only [h.detected F hF, Matrix.mul_zero]

/-- A projection onto an eigenspace of a pair of Pauli operators, with a sign that may be flipped by
the fault. -/
theorem project (h : Tracks v L K A) (g : PairSymp β κ) (s : F2) (t : V →ₗ[F2] F2)
    (h0 : proj (sgn s) g (v 0) ≠ 0) : ∃ L' K' A',
    Tracks (fun F => proj (sgn (s + t F)) g (v F)) L' K' A' := by
  have hv0 : v 0 ≠ 0 := by
    intro h1; apply h0; simp [proj, act, h1]
  -- the sign seen by the fault-free run
  have key : ∀ (F : V) (c : ℂ), v F = c • act (A F) (v 0) → proj (sgn (s + t F)) g (v F) =
      c • act (A F) (proj (sgn (s + (t F + pairForm g (A F)))) g (v 0)) := by
    intro F c e
    rw [e, proj_smul, proj_act, ← sgn_add, add_assoc]
  have ht0 : sgn (s + t 0) = sgn s := by simp
  by_cases hg : ∃ l ∈ L, pairForm g l = 1
  · obtain ⟨l, hl, hgl⟩ := hg
    obtain ⟨d, hd⟩ := h.symm l hl
    have hd0 : d ≠ 0 := by
      rcases eq_or_eq_neg_of_act hv0 hd with rfl | rfl <;> norm_num
    let r : V →ₗ[F2] F2 := t + pairLin g ∘ₗ A
    have hr : ∀ F, r F = t F + pairForm g (A F) := fun F => rfl
    have flip : ∀ b : F2, ∃ c : ℂ, c ≠ 0 ∧
        proj (sgn (s + b)) g (v 0) = c • act (b • l) (proj (sgn s) g (v 0)) := by
      intro b
      rcases F2.eq_zero_or_eq_one b with rfl | rfl
      · exact ⟨1, one_ne_zero, by rw [add_zero, zero_smul, act_zero, one_smul]⟩
      · refine ⟨d⁻¹, inv_ne_zero hd0, ?_⟩
        have e : v 0 = d⁻¹ • act l (v 0) := by rw [hd, smul_smul, inv_mul_cancel₀ hd0, one_smul]
        conv_lhs => rw [e, proj_smul, proj_act, hgl, ← sgn_add, add_assoc,
          show (1 : F2) + 1 = 0 from rfl, add_zero]
        rw [one_smul]
    refine ⟨_, K, A + r.smulRight l, h.lagrangian.measure g, ?_, fun F hF => ?_, fun F hF => ?_⟩
    · intro x hx
      simp only [ht0]
      obtain ⟨m, ⟨hm, hgm⟩, _, hc, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
      have hgm : pairForm g m = 0 := hgm
      obtain ⟨e, he⟩ := h.symm m hm
      have e1 : act m (proj (sgn s) g (v 0)) = e • proj (sgn s) g (v 0) := by
        rw [← proj_smul, ← he, proj_act, hgm, sgn_zero, mul_one]
      have e2 : ∃ f : ℂ, act (c • g) (proj (sgn s) g (v 0)) = f • proj (sgn s) g (v 0) := by
        rcases F2.eq_zero_or_eq_one c with rfl | rfl
        · exact ⟨1, by rw [zero_smul, act_zero, one_smul]⟩
        · refine ⟨sgn s, ?_⟩
          rw [one_smul]
          simp only [proj, act_smul, act_add, act_act_self, smul_add, smul_smul]
          rw [mul_left_comm, sgn_mul_self, mul_one, add_comm, mul_comm (sgn s)]
      obtain ⟨f, hf⟩ := e2
      obtain ⟨a, ha, e3⟩ := act_mul m (c • g)
      refine ⟨a⁻¹ * (f * e), ?_⟩
      rw [mul_smul, mul_smul, ← e1, ← act_smul, ← hf, e3, smul_smul, inv_mul_cancel₀ ha, one_smul]
    · obtain ⟨c, hc, e⟩ := h.accepted F hF
      obtain ⟨d', hd', e'⟩ := flip (r F)
      obtain ⟨a, ha, e3⟩ := act_mul (A F) (r F • l)
      refine ⟨c * (d' * a), mul_ne_zero hc (mul_ne_zero hd' ha), ?_⟩
      simp only [ht0]
      rw [key F c e, ← hr, e', act_smul, e3, smul_smul, smul_smul, mul_assoc]
      rfl
    · simp only [h.detected F hF, proj, act, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
  · have hg0 : ∀ l ∈ L, pairForm l g = 0 := fun l hl => by
      rw [pairForm_comm]
      exact (F2.eq_zero_or_eq_one _).resolve_right fun h1 => hg ⟨l, hl, h1⟩
    obtain ⟨c, hc⟩ := h.symm g (h.lagrangian.maximal g hg0)
    have hcs : c = sgn s := by
      have h1 : proj (sgn s) g (v 0) = (2⁻¹ * (1 + sgn s * c)) • v 0 := by
        rw [proj, hc, smul_smul, ← one_smul ℂ (v 0), smul_smul, ← add_smul, smul_smul]
        simp
      rw [h1] at h0
      rcases eq_or_eq_neg_of_act hv0 hc with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> simp at h0 ⊢
    have hp : ∀ b, proj (sgn (s + b)) g (v 0) = if b = 0 then v 0 else 0 := by
      intro b
      have h1 : proj (sgn (s + b)) g (v 0) = (2⁻¹ * (1 + sgn b)) • v 0 := by
        rw [proj, hc, hcs, smul_smul, sgn_add, mul_right_comm, sgn_mul_self, one_mul]
        rw [mul_smul, add_smul, one_smul]
      rw [h1]
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> norm_num
    have hv : proj (sgn (s + t 0)) g (v 0) = v 0 := by rw [map_zero, hp, ite_eq_left rfl]
    let r : V →ₗ[F2] F2 := t + pairLin g ∘ₗ A
    refine ⟨L, K ⊓ LinearMap.ker r, A, h.lagrangian, ?_, fun F hF => ?_, fun F hF => ?_⟩
    · simpa only [hv] using h.symm
    · obtain ⟨c, hc, e⟩ := h.accepted F hF.1
      refine ⟨c, hc, ?_⟩
      simp only [hv]
      rw [key F c e, hp, ite_eq_left (show t F + pairForm g (A F) = 0 from hF.2)]
    · by_cases hK : F ∈ K
      · obtain ⟨c, hc, e⟩ := h.accepted F hK
        have : ¬ t F + pairForm g (A F) = 0 := fun h1 => hF ⟨hK, h1⟩
        rw [key F c e, hp, ite_eq_right this, act, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
      · simp only [h.detected F hK, proj, act, Matrix.mul_zero, Matrix.zero_mul, smul_zero,
          add_zero]

end Tracks

end FaultCriterion
