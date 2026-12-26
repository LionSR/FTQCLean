/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157Records

/-!
# Unitary circuits with a terminal measurement, for a noise that does not depend on the input

Gottesman, Section 15.8.3, proves the threshold theorem for non-Markovian noise for a unitary
computation followed by a measurement of all qubits, eqs. (15.97)-(15.104). In a simulation by the
gadgets of a general code this measurement is itself a sequence of gadgets, whose outcomes are
kept in the classical memory. Then a circuit has many noiseless records, and the vectors of the
noiseless runs with the records `o` are `∑ o, |o⟩ ⊗ K_o ψ ⊗ y_o`, `K_o` the operator of the record
and `ψ` the input state. Nothing in a single family of fault-path operators fixes the relative
norms of the vectors `y_o` of the bath.

They are fixed because the noise does not depend on the input. The vector of the noiseless runs is
linear in `ψ`, so `y_o` is the same for all inputs (`Kit.exists_smul_of_linear`). For a terminal
measurement, `K_oᴴ K_o` is a projection (`Kit.ACircuit.IsTerminal.mul_self_recOp`), so some input
gives the outcome `o` with certainty, and `y_o` has a norm close to `1`.

## Main definitions

* `Kit.ACircuit.IsTerminal`: every location is a unitary gate, or a measurement after which its
  blocks are not used again.

## Main statements

* `Kit.exists_smul_of_linear`: a linear family of product vectors has one factor `y_o`.
* `Kit.ACircuit.IsTerminal.statDist_le_of_linear`: **if the good part of a final state is linear in
  the input and the bad part has norm at most `e` for all inputs, then the outcome distribution is
  within statistical distance `e (2 + 3 e)` of the ideal one.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312), Theorem 15.5, eqs. (15.97)-(15.104).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip QHam QCoh CoherentTower

open scoped ComplexOrder

namespace Kit

/-! ### Linear families of product vectors -/

/-- **A linear map whose values are product vectors `K ψ ⊗ y` with a linear map `K` has one
factor `y`** for all `ψ`. -/
theorem exists_smul_of_linear {E Y H : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup H]
    [Module ℂ H] (K : E →ₗ[ℂ] Y → ℂ) (T : E →ₗ[ℂ] Y → H)
    (h : ∀ ψ, ∃ y : H, ∀ σ, T ψ σ = K ψ σ • y) : ∃ y : H, ∀ ψ σ, T ψ σ = K ψ σ • y := by
  by_cases hK : ∀ ψ, K ψ = 0
  · refine ⟨0, fun ψ σ => ?_⟩
    obtain ⟨y, hy⟩ := h ψ
    rw [hy, hK, Pi.zero_apply, zero_smul, zero_smul]
  · push Not at hK
    obtain ⟨ψ₁, h₁⟩ := hK
    obtain ⟨σ₁, hσ₁⟩ := Function.ne_iff.1 h₁
    obtain ⟨y, hy⟩ := h ψ₁
    refine ⟨y, fun ψ σ => ?_⟩
    obtain ⟨z, hz⟩ := h ψ
    obtain ⟨w, hw⟩ := h (ψ + ψ₁)
    have hs : ∀ τ, K ψ τ • (z - w) + K ψ₁ τ • (y - w) = 0 := fun τ => by
      have h2 := hw τ
      rw [map_add, map_add, Pi.add_apply, Pi.add_apply, hz, hy, add_smul] at h2
      rw [smul_sub, smul_sub, sub_add_sub_comm, h2, sub_self]
    by_cases hzw : z - w = 0
    · have h2 := hs σ₁
      rw [hzw, smul_zero, zero_add] at h2
      have h3 := (smul_eq_zero.1 h2).resolve_left hσ₁
      rw [hz, sub_eq_zero.1 hzw, sub_eq_zero.1 h3]
    · set c := K ψ σ₁ / K ψ₁ σ₁ with hc
      have hyw : y - w = -(c • (z - w)) := by
        have h2 := hs σ₁
        have h3 : K ψ₁ σ₁ • (y - w) = -(K ψ σ₁ • (z - w)) := (neg_eq_of_add_eq_zero_right h2).symm
        rw [← inv_smul_smul₀ hσ₁ (y - w), h3, smul_neg, smul_smul, hc, div_eq_inv_mul]
      have hp : K ψ = c • K ψ₁ := by
        funext τ
        have h2 := hs τ
        rw [hyw, smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul] at h2
        have h3 := sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hzw)
        rw [h3, Pi.smul_apply, smul_eq_mul, mul_comm]
      obtain ⟨v, hv⟩ := h (ψ - c • ψ₁)
      have h2 := hv σ
      rw [map_sub, map_sub, map_smul, map_smul, hp, sub_self, Pi.zero_apply, zero_smul,
        Pi.sub_apply, sub_eq_zero] at h2
      rw [h2, hp, Pi.smul_apply, hy, Pi.smul_apply, smul_assoc]

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-! ### Vectors of norm one -/

section Norm

variable {X : Type} [Fintype X]

/-- The inner product of a vector with itself is the sum of the squared moduli of its entries. -/
theorem star_dotProduct_self (ψ : X → ℂ) : star ψ ⬝ᵥ ψ = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- A vector is normalized if the squared moduli of its entries sum to one. -/
theorem star_dotProduct_self_eq_one_iff {ψ : X → ℂ} :
    star ψ ⬝ᵥ ψ = 1 ↔ ∑ x, ‖ψ x‖ ^ 2 = 1 := by
  rw [star_dotProduct_self]
  exact_mod_cast Iff.rfl

/-- A nonzero vector is a multiple of a vector of norm one. -/
theorem exists_smul_eq_of_ne_zero {ψ : X → ℂ} (h : ψ ≠ 0) :
    ∃ (c : ℂ) (φ : X → ℂ), star φ ⬝ᵥ φ = 1 ∧ ψ = c • φ ∧ c ≠ 0 := by
  have hr : 0 < ∑ x, ‖ψ x‖ ^ 2 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    exact sum_pos' (fun _ _ => by positivity) ⟨x, mem_univ x, by
      have := norm_pos_iff.2 hx
      positivity⟩
  set r := √(∑ x, ‖ψ x‖ ^ 2) with hrd
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0
  refine ⟨r, (r : ℂ)⁻¹ • ψ, star_dotProduct_self_eq_one_iff.2 ?_, ?_, hc⟩
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum]
    rw [← Real.sq_sqrt hr.le, ← hrd, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow,
      sq_abs, inv_mul_cancel₀ (pow_ne_zero 2 hr0)]
  · rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- An operator `K ≠ 0` for which `Kᴴ K` is a projection preserves the norm of some unit
vector. -/
theorem exists_unit_of_mul_self {K : Matrix X X ℂ}
    (hK : Kᴴ * K * (Kᴴ * K) = Kᴴ * K) (h0 : K ≠ 0) :
    ∃ φ : X → ℂ, star φ ⬝ᵥ φ = 1 ∧ star (K *ᵥ φ) ⬝ᵥ (K *ᵥ φ) = 1 := by
  classical
  have h1 : Kᴴ * K ≠ 0 := fun h => h0 (conjTranspose_mul_self_eq_zero.1 h)
  obtain ⟨x, hx⟩ : ∃ x, (Kᴴ * K) *ᵥ Pi.single x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact h1 (Matrix.ext_of_mulVec_single fun x => (h x).trans (zero_mulVec _).symm)
  obtain ⟨c, φ, hφ, he, hc⟩ := exists_smul_eq_of_ne_zero hx
  have h2 : (Kᴴ * K) *ᵥ φ = φ := by
    refine smul_right_injective _ hc ?_
    change c • _ = c • _
    rw [← mulVec_smul, ← he, mulVec_mulVec, hK]
  refine ⟨φ, hφ, ?_⟩
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h2, hφ]

end Norm

/-! ### Circuits with a terminal measurement -/

/-- Every Kraus operator `G` of a projective instrument is a partial isometry. -/
theorem mul_conjTranspose_mul_of_isProj {X : Type} [Fintype X] [DecidableEq X] {F : KFam X}
    (hF : F.IsProj) (a : F.idx) : (F.op a)ᴴ * F.op a * (F.op a)ᴴ = (F.op a)ᴴ := by
  set G := F.op a with hG
  have h1 : Gᴴ * G * (Gᴴ * G) = Gᴴ * G := by
    have h2 := congrArg (Gᴴ * G * ·) hF.tp
    simp only [Matrix.mul_sum, Matrix.mul_one] at h2
    rwa [sum_eq_single a (fun b _ hb => hF.orth a b (Ne.symm hb)) fun h => absurd (mem_univ _) h]
      at h2
  have h3 : (G - G * (Gᴴ * G))ᴴ * (G - G * (Gᴴ * G)) = 0 := by
    have e : (Gᴴ * G)ᴴ = Gᴴ * G := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [conjTranspose_sub, conjTranspose_mul G, e, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc Gᴴ G (Gᴴ * G), h1, Matrix.mul_assoc (Gᴴ * G) Gᴴ G, h1,
      Matrix.mul_assoc (Gᴴ * G) Gᴴ (G * (Gᴴ * G)), ← Matrix.mul_assoc Gᴴ G (Gᴴ * G), h1, h1]
    simp
  have h4 := conjTranspose_mul_self_eq_zero.1 h3
  have h5 := congrArg conjTranspose (sub_eq_zero.1 h4)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h5
  exact h5.symm

/-- An operator on systems on which no location of a list acts commutes with the run through it. -/
theorem Prog.commute_pathOp {V Mm : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (P : Prog A V Mm n) (F : Finset (Fin (n + 2)))
    (U : ∀ i, Matrix (Fin (A.ar (P.sh i)) → Lb) (Fin (A.ar (P.sh i)) → Lb) ℂ)
    (o : ∀ i, A.O (P.sh i)) {S : Finset V} {N : Matrix (V → Lb) (V → Lb) ℂ}
    (hN : N.IsSupportedOn (X := fun _ : V => Lb) S) : ∀ (l : List (Fin (n + 2))),
      (∀ i ∈ l, Disjoint S (P.blk i)) → ∀ m, N * P.pathOp F U o l m = P.pathOp F U o l m * N
  | [], _, _ => (Matrix.mul_one N).trans (Matrix.one_mul N).symm
  | i :: l, h, m => by
    rw [Prog.pathOp, ← Matrix.mul_assoc,
      Prog.commute_pathOp P F U o hN l fun j hj => h j (List.mem_cons_of_mem _ hj),
      Matrix.mul_assoc, Matrix.mul_assoc]
    exact congrArg _ (hN.commute_of_disjoint (isSupportedOn_lift (P.pos i) _)
      (h i List.mem_cons_self))

namespace ACircuit

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

/-- **A circuit of unitary gates with a terminal measurement** (Gottesman, the computations of
Theorem 15.5): the outcomes of every location are recorded in the classical memory, and a location
is a unitary gate, with one outcome, or a measurement after which no location acts on its blocks.
The gates and the later measurements may be controlled by the outcomes. Preparations, whose
outcomes are not recorded, belong to the input state. -/
def IsTerminal : Prop :=
  ∀ i, Function.Injective (A.vis (C.prog.sh i)) ∧
    (Subsingleton (A.O (C.prog.sh i)) ∨ ∀ j, i < j → Disjoint (C.blk i) (C.blk j))

/-- A circuit of unitary gates is a circuit with a terminal measurement, of no block. -/
theorem isTerminal_of_subsingleton (h : ∀ j, Subsingleton (A.O (C.prog.sh j))) :
    C.IsTerminal := fun i => ⟨fun _ _ _ => (h i).elim _ _, Or.inl (h i)⟩

variable {C}

/-- A terminal measurement is a property of the program, not of the input. -/
theorem IsTerminal.withInput (hC : C.IsTerminal) (ψ : (B → Lb) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (C.withInput ψ hψ).IsTerminal := hC

/-- **The operator of a record is a partial isometry**: `K_oᴴ K_o` is a projection. -/
theorem IsTerminal.mul_self_pathOp (hC : C.IsTerminal) (o : C.Rec) :
    ∀ (l : List (Fin (n + 2))), l.Pairwise (· < ·) → ∀ m,
      (C.prog.pathOp ∅ (fun _ => 1) o l m)ᴴ * C.prog.pathOp ∅ (fun _ => 1) o l m *
        ((C.prog.pathOp ∅ (fun _ => 1) o l m)ᴴ * C.prog.pathOp ∅ (fun _ => 1) o l m) =
      (C.prog.pathOp ∅ (fun _ => 1) o l m)ᴴ * C.prog.pathOp ∅ (fun _ => 1) o l m
  | [], _, m => by simp [Prog.pathOp]
  | i :: l, hl, m => by
    obtain ⟨hi, hl⟩ := List.pairwise_cons.1 hl
    rw [Prog.pathOp, ite_eq_right (notMem_empty i)]
    have hR := IsTerminal.mul_self_pathOp hC o l hl (C.prog.upd i m (A.vis _ (o i)))
    set R := C.prog.pathOp ∅ (fun _ => 1) o l (C.prog.upd i m (A.vis _ (o i)))
    set g := A.gate (C.prog.sh i) (C.prog.sel i m) (o i) with hg
    have hproj := A.gate_proj (C.prog.sh i) (C.prog.sel i m)
    have hp : gᴴ * g * gᴴ = gᴴ := mul_conjTranspose_mul_of_isProj hproj (o i)
    have hG : (lift (C.prog.pos i) g)ᴴ * lift (C.prog.pos i) g * (lift (C.prog.pos i) g)ᴴ =
        (lift (C.prog.pos i) g)ᴴ := by
      rw [lift_conjTranspose, ← lift_mul, ← lift_mul, hp]
    have hcomm : lift (C.prog.pos i) (g * gᴴ) * R = R * lift (C.prog.pos i) (g * gᴴ) := by
      rcases (hC i).2 with hs | hd
      · have h1 : gᴴ * g = 1 := by
          have h2 : ∑ a : A.O (C.prog.sh i), (A.gate _ (C.prog.sel i m) a)ᴴ *
            A.gate _ (C.prog.sel i m) a = 1 := hproj.tp
          rwa [sum_eq_single (o i) (fun a _ ha => absurd (hs.elim _ _) ha)
            fun h => absurd (mem_univ _) h] at h2
        rw [mul_eq_one_comm.1 h1, lift_one, Matrix.one_mul, Matrix.mul_one]
      · exact C.prog.commute_pathOp _ _ _ (isSupportedOn_lift _ _) l (fun j hj => hd j (hi j hj)) _
    set G := lift (C.prog.pos i) g with hGd
    have hGG : lift (C.prog.pos i) (g * gᴴ) = G * Gᴴ := by
      rw [lift_mul, hGd, lift_conjTranspose]
    rw [hGG] at hcomm
    have hQ : G * Gᴴ * (Rᴴ * R) = Rᴴ * R * (G * Gᴴ) := by
      have h := congrArg conjTranspose hcomm
      simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h
      rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
    calc (R * G)ᴴ * (R * G) * ((R * G)ᴴ * (R * G))
        = Gᴴ * (Rᴴ * R * (G * Gᴴ)) * (Rᴴ * R) * G := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = Gᴴ * G * Gᴴ * (Rᴴ * R * (Rᴴ * R)) * G := by
          rw [← hQ]
          simp only [Matrix.mul_assoc]
      _ = (R * G)ᴴ * (R * G) := by
          rw [hG, hR, conjTranspose_mul]
          simp only [Matrix.mul_assoc]

/-- **The operator `K_o` of a record is a partial isometry**: `K_oᴴ K_o` is a projection. -/
theorem IsTerminal.mul_self_recOp (hC : C.IsTerminal) (o : C.Rec) :
    (C.recOp o)ᴴ * C.recOp o * ((C.recOp o)ᴴ * C.recOp o) = (C.recOp o)ᴴ * C.recOp o :=
  hC.mul_self_pathOp o _ (List.pairwise_lt_finRange _) _

/-- **The vectors of the noiseless runs with a bath**: if the outcomes of all locations are
recorded, their component at the record `o` is `K_o ψ ⊗ y`. -/
theorem exists_smul_of_mem_tensSp (hv : ∀ i, Function.Injective (A.vis (C.prog.sh i)))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ψ : StateSp (C.Rec × (B → Lb)) H} (hΨ : Ψ ∈ tensSp H (C.runSpan ∅)) (o : C.Rec) :
    ∃ y : H, ∀ σ, Ψ (o, σ) = (C.recOp o *ᵥ C.input) σ • y := by
  refine Submodule.span_induction (p := fun Ψ _ => ∃ y : H, ∀ σ, Ψ (o, σ) =
    (C.recOp o *ᵥ C.input) σ • y) ?_ ⟨0, fun σ => (smul_zero _).symm⟩ ?_ ?_ hΨ
  · rintro _ ⟨ξ, hξ, h, rfl⟩
    have h1 : (fun σ => ξ (o, σ)) ∈ Submodule.span ℂ {C.idealVec o} := by
      refine (C.runV_empty_le _).trans (Submodule.span_mono ?_) (hξ o)
      rintro _ ⟨o', ho', rfl⟩
      exact congrArg C.idealVec (funext fun i => hv i (congrFun ho' i))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    refine ⟨c • h, fun σ => ?_⟩
    rw [tensV_apply, ← C.idealVec_eq, smul_smul, mul_comm]
    exact congrArg (· • h) (congrFun hc σ).symm
  · rintro Ψ Ψ' - - ⟨y, hy⟩ ⟨y', hy'⟩
    exact ⟨y + y', fun σ => by rw [PiLp.add_apply, hy, hy', smul_add]⟩
  · rintro c Ψ - ⟨y, hy⟩
    exact ⟨c • y, fun σ => by rw [PiLp.smul_apply, hy, smul_comm]⟩

variable [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]

/-- **The outcome distribution of a unitary circuit with a terminal measurement under a noise that
does not depend on the input** (Gottesman, eqs. (15.97)-(15.104)). For every input state `ψ` let
`Ψ ψ` be a normalized final state of computer and bath, and `T ψ` its good part, a combination of
noiseless runs from `ψ` tensored with vectors of the bath. If `T` is linear in `ψ` and the bad part
`Ψ ψ - T ψ` has norm at most `e` for all `ψ`, then the outcome distribution from the input of the
circuit is within statistical distance `e (2 + 3 e)` of the ideal one. -/
theorem IsTerminal.statDist_le_of_linear (hC : C.IsTerminal) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : ((B → Lb) → ℂ) →ₗ[ℂ] StateSp (C.Rec × (B → Lb)) H)
    (Ψ : ((B → Lb) → ℂ) → StateSp (C.Rec × (B → Lb)) H) {e : ℝ}
    (hT : ∀ ψ hψ, T ψ ∈ tensSp H ((C.withInput ψ hψ).runSpan ∅))
    (hΨ : ∀ ψ, star ψ ⬝ᵥ ψ = 1 → ‖Ψ ψ‖ = 1) (he : ∀ ψ, star ψ ⬝ᵥ ψ = 1 → ‖Ψ ψ - T ψ‖ ≤ e) :
    statDist (outDistQ C.readR (Ψ C.input)) C.cm.ideal ≤ e * (2 + 3 * e) := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he _ C.input_norm)
  -- the good part is `∑ o, |o⟩ ⊗ K_o ψ ⊗ y o`
  have h1 : ∀ o : C.Rec, ∃ y : H, ∀ (ψ : (B → Lb) → ℂ) (σ : B → Lb),
      T ψ (o, σ) = (C.recOp o *ᵥ ψ) σ • y := by
    intro o
    refine exists_smul_of_linear (Matrix.mulVecLin (C.recOp o))
      { toFun := fun ψ σ => T ψ (o, σ)
        map_add' := fun ψ ψ' => by rw [map_add]; rfl
        map_smul' := fun c ψ => by rw [map_smul]; rfl } fun ψ => ?_
    by_cases h0 : ψ = 0
    · exact ⟨0, fun σ => by subst h0; simp⟩
    · obtain ⟨c, φ, hφ, rfl, -⟩ := exists_smul_eq_of_ne_zero h0
      obtain ⟨y, hy⟩ := exists_smul_of_mem_tensSp (C := C.withInput φ hφ) (fun i => (hC i).1)
        (hT φ hφ) o
      refine ⟨y, fun σ => ?_⟩
      change T (c • φ) (o, σ) = (C.recOp o *ᵥ (c • φ)) σ • y
      rw [map_smul, PiLp.smul_apply, hy, mulVec_smul, Pi.smul_apply, smul_assoc]
      rfl
  choose y hy using h1
  have hsum : ∀ ψ, star ψ ⬝ᵥ ψ = 1 → ∑ o, ∑ σ, ‖(C.recOp o *ᵥ ψ) σ‖ ^ 2 = 1 := fun ψ hψ =>
    (C.withInput ψ hψ).sum_norm_recOp_mulVec_sq
  have hsq : ∀ ψ p, ‖T ψ p‖ ^ 2 = ‖(C.recOp p.1 *ᵥ ψ) p.2‖ ^ 2 * ‖y p.1‖ ^ 2 := fun ψ p => by
    rw [← mul_pow, ← norm_smul, ← hy]
  have hTn : ∀ ψ, star ψ ⬝ᵥ ψ = 1 → |‖T ψ‖ - 1| ≤ e := fun ψ hψ => by
    have h := abs_norm_sub_norm_le (Ψ ψ) (T ψ)
    rw [hΨ ψ hψ, abs_sub_comm] at h
    exact h.trans (he ψ hψ)
  -- every possible record has a vector `y o` of norm close to one
  have hyo : ∀ o, C.recOp o ≠ 0 → |‖y o‖ ^ 2 - 1| ≤ e * (2 + e) := by
    intro o ho
    obtain ⟨φ, hφ, hKφ⟩ := exists_unit_of_mul_self (hC.mul_self_recOp o) ho
    have h2 := star_dotProduct_self_eq_one_iff.1 hKφ
    have h3 : ‖T φ‖ ^ 2 = ‖y o‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      simp only [hsq, ← sum_mul]
      have h4 := hsum φ hφ
      rw [← add_sum_erase _ _ (mem_univ o), h2, add_eq_left] at h4
      have h5 := (sum_eq_zero_iff_of_nonneg fun o' _ => sum_nonneg fun σ _ => by positivity).1 h4
      rw [← add_sum_erase _ _ (mem_univ o), h2, one_mul, add_eq_left]
      exact sum_eq_zero fun o' ho' => by rw [h5 o' ho', zero_mul]
    have h6 := abs_le.1 (hTn φ hφ)
    have h7 : 0 ≤ ‖T φ‖ := norm_nonneg _
    rw [← h3, abs_le]
    constructor <;> nlinarith
  -- the good part has nearly the ideal distribution
  have hG : ∑ out, |outDistQ C.readR (T C.input) out - C.cm.ideal out| ≤ e * (2 + e) := by
    calc ∑ out, |outDistQ C.readR (T C.input) out - C.cm.ideal out|
        ≤ ∑ out, ∑ p with C.readR p = out, ‖(C.recOp p.1 *ᵥ C.input) p.2‖ ^ 2 * (e * (2 + e)) := by
          refine sum_le_sum fun out _ => ?_
          rw [C.ideal_eq_sum, outDistQ, ← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
          rw [hsq, ← mul_sub_one, abs_mul, abs_of_nonneg (by positivity)]
          by_cases h0 : C.recOp p.1 = 0
          · rw [h0, zero_mulVec, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hyo p.1 h0) (by positivity)
      _ = e * (2 + e) := by
          rw [sum_fiberwise univ C.readR fun p =>
            ‖(C.recOp p.1 *ᵥ C.input) p.2‖ ^ 2 * (e * (2 + e)), ← sum_mul, Fintype.sum_prod_type,
            hsum _ C.input_norm, one_mul]
  -- the bad part changes the distribution little
  have hB := sum_abs_outDistQ_add_sub_le C.readR (T C.input) (Ψ C.input - T C.input)
  rw [add_sub_cancel] at hB
  have hB1 := he _ C.input_norm
  have hT1 := (abs_le.1 (hTn _ C.input_norm)).2
  have hB2 : ‖Ψ C.input - T C.input‖ * (2 * ‖T C.input‖ + ‖Ψ C.input - T C.input‖) ≤
      e * (2 * (1 + e) + e) := by
    gcongr
    linarith
  unfold statDist
  calc 1 / 2 * ∑ out, |outDistQ C.readR (Ψ C.input) out - C.cm.ideal out|
      ≤ 1 / 2 * ∑ out, (|outDistQ C.readR (Ψ C.input) out - outDistQ C.readR (T C.input) out| +
          |outDistQ C.readR (T C.input) out - C.cm.ideal out|) := by
        gcongr with out
        exact abs_sub_le _ _ _
    _ ≤ 1 / 2 * (e * (2 * (1 + e) + e) + e * (2 + e)) := by
        rw [sum_add_distrib]
        gcongr
        exact hB.trans hB2
    _ ≤ e * (2 + 3 * e) := by nlinarith

end ACircuit

end Kit

end HilbertMB
