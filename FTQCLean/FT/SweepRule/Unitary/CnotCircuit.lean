/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SweepRule.Unitary.CnotFrame

/-!
# Logical CNOT gates between two measurement-free memories: state vectors

The two blocks and the schedule of transversal CNOT gates are those of `CnotFrame.lean`. Here the
gates act on the state vector of the data of both blocks (`cnotVec`), and each block runs the half
rounds of `Circuit.lean`.

* `isCode2_cnotVec`: the transversal CNOT gate preserves the code space of the two blocks.
* `circ2_eq`: the state of the circuit is given by the Pauli frames `st2`. So the rule for the
  frames in `CnotFrame.lean` is that of the gates.
* `cnot_circuit_threshold`: **below the threshold of one memory, the circuit maps every encoded
  state `ψ` to `± V ψ`**, where `V` is the ideal circuit of the logical CNOT gates.

## What is new

J. Ponarovsky, arXiv:2610.38847, claims more for stochastic Pauli noise and *measured* syndromes
with classical logic: fault-tolerant computation with the 4D toric code and a sweep rule. New here
are the circuit without measurement and the formal proof.
-/

open Finset Matrix
open LinearCode ( )

namespace SweepRule.Unitary

variable {L : ℕ}

theorem IsSign.ne_zero {s : ℂ} (h : IsSign s) : s ≠ 0 := by
  rcases h with rfl | rfl <;> norm_num

/-! ### Operators on one of two blocks -/

/-- State vectors of the data of two blocks. -/
abbrev Vec2 (L : ℕ) := (Dat L → F2) → (Dat L → F2) → ℂ

/-- An operator on the first block, `false`. -/
def on0 (F : Vec (Dat L) →ₗ[ℂ] Vec (Dat L)) (ψ : Vec2 L) : Vec2 L :=
  fun ya yb => F (fun y => ψ y yb) ya

/-- An operator on the second block, `true`. -/
def on1 (F : Vec (Dat L) →ₗ[ℂ] Vec (Dat L)) (ψ : Vec2 L) : Vec2 L := fun ya => F (ψ ya)

theorem on0_smul (F : Vec (Dat L) →ₗ[ℂ] Vec (Dat L)) (s : ℂ) (ψ : Vec2 L) :
    on0 F (s • ψ) = s • on0 F ψ :=
  funext fun ya => funext fun yb => congrFun (F.map_smul s fun y => ψ y yb) ya

theorem on1_smul (F : Vec (Dat L) →ₗ[ℂ] Vec (Dat L)) (s : ℂ) (ψ : Vec2 L) :
    on1 F (s • ψ) = s • on1 F ψ := funext fun ya => F.map_smul s (ψ ya)

variable [NeZero L]

theorem lin_apply (F : Vec (Dat L) →ₗ[ℂ] Vec (Dat L)) (φ : Vec (Dat L)) (a : Dat L → F2) :
    F φ a = ∑ y, F (Pi.single y 1) a * φ y := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ F φ, Finset.sum_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, show (fun j => if y = j then (1 : ℂ) else 0) =
    Pi.single y 1 from funext fun z => by simp [Pi.single_apply, eq_comm]]

/-- The slices in the other block are linear combinations of the slices before. -/
theorem on1_slice (F : Vec (Dat L) →ₗ[ℂ] Vec (Dat L)) (ψ : Vec2 L) (yb : Dat L → F2) :
    (fun ya => on1 F ψ ya yb) = ∑ y, F (Pi.single y 1) yb • fun ya => ψ ya y :=
  funext fun ya => (lin_apply F _ _).trans (by simp only [Finset.sum_apply]; rfl)

theorem on0_slice (F : Vec (Dat L) →ₗ[ℂ] Vec (Dat L)) (ψ : Vec2 L) (ya : Dat L → F2) :
    on0 F ψ ya = ∑ y, F (Pi.single y 1) ya • ψ y :=
  funext fun yb => (lin_apply F _ _).trans (by simp only [Finset.sum_apply]; rfl)

/-- Operators on different blocks commute. -/
theorem on0_on1 (F G : Vec (Dat L) →ₗ[ℂ] Vec (Dat L)) (ψ : Vec2 L) :
    on0 F (on1 G ψ) = on1 G (on0 F ψ) := by
  funext ya yb
  have h := congrFun (on1_slice G (on0 F ψ) yb) ya
  refine Eq.trans ?_ h.symm
  change F (fun ya => on1 G ψ ya yb) ya = _
  rw [on1_slice, map_sum, Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun y _ => by rw [map_smul]; rfl

/-! ### One half round, with one sign for all states -/

/-- A Pauli operator on the data. -/
def pauliLin (z x : Dat L → F2) : Vec (Dat L) →ₗ[ℂ] Vec (Dat L) where
  toFun := pauli1 z x
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The change of the coordinates to the dual lattice, with Hadamard gates. -/
noncomputable def dualLin : Vec (Dat L) →ₗ[ℂ] Vec (Dat L) where
  toFun := dualize dualDat
  map_add' φ χ := funext fun y => by
    simp only [dualize, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c φ := funext fun y => by
    simp only [dualize, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun _ _ => by ring

/-- A half round of one block, with the Pauli errors `P`, if the ancillas are discarded in the state
`k`. -/
noncomputable def halfLin (P : ℕ → Frame L) (k : Anc L → F2) : Vec (Dat L) →ₗ[ℂ] Vec (Dat L) where
  toFun φ := dualize dualDat (hout P k φ)
  map_add' := circ_step_add P k
  map_smul' := circ_step_smul P k

/-- The states that a half round reads without a syndrome. -/
def invSp (L : ℕ) [NeZero L] : Submodule ℂ (Vec (Dat L)) where
  carrier := {φ | InvX φ}
  add_mem' hφ hχ C hC y := congrArg₂ (· + ·) (hφ C hC y) (hχ C hC y)
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hφ C hC y := congrArg (c * ·) (hφ C hC y)

theorem pauliLin_pauliLin (z x : Dat L → F2) (φ : Vec (Dat L)) :
    pauliLin z x (pauliLin z x φ) = F2.sign ℂ (z ⬝ᵥ x) • φ := by
  funext y
  change F2.sign ℂ _ * (F2.sign ℂ _ * φ (y + x + x)) = F2.sign ℂ _ * φ y
  rw [F2.vec_add_add_cancel, dotProduct_add, F2.sign_add]
  rcases isSign_sgn (z ⬝ᵥ y) with h | h <;> rw [h] <;> ring

/-- The Pauli operator of a frame on the data. -/
def frLin (S : Frame L) : Vec (Dat L) →ₗ[ℂ] Vec (Dat L) := pauliLin (fr S).z (fr S).x

omit [NeZero L] in
/-- If a linear map is a multiple of an invertible one on every vector of a subspace, with signs as
factors, there is one sign for all vectors. -/
theorem exists_one_sign {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Submodule ℂ V}
    {F G G' : V →ₗ[ℂ] V} {σ : ℂ} (hσ : σ ≠ 0) (hG : ∀ φ, G' (G φ) = σ • φ)
    (h : ∀ φ ∈ W, ∃ s, IsSign s ∧ F φ = s • G φ) : ∃ s, IsSign s ∧ ∀ φ ∈ W, F φ = s • G φ := by
  have h2 : ∀ φ s, F φ = s • G φ → G' (F φ) = (s * σ) • φ := fun φ s h => by
    rw [h, map_smul, hG, smul_smul]
  obtain ⟨c, hc⟩ := exists_scalar (W := W) (f := G' ∘ₗ F) fun φ hφ => by
    obtain ⟨s, -, h⟩ := h φ hφ
    exact ⟨_, h2 φ s h⟩
  have h3 : ∀ φ ∈ W, ∀ s, F φ = s • G φ → φ ≠ 0 → s * σ = c := fun φ hφ s h h0 =>
    smul_left_injective ℂ h0 ((h2 φ s h).symm.trans (hc φ hφ))
  by_cases hW : ∃ φ ∈ W, φ ≠ 0
  · obtain ⟨φ₀, hφ₀, h0⟩ := hW
    obtain ⟨s, hs, h4⟩ := h φ₀ hφ₀
    refine ⟨s, hs, fun φ hφ => ?_⟩
    by_cases h1 : φ = 0
    · rw [h1, map_zero, map_zero, smul_zero]
    obtain ⟨s', -, h'⟩ := h φ hφ
    rw [h', mul_right_cancel₀ hσ ((h3 φ hφ s' h' h1).trans (h3 φ₀ hφ₀ s h4 h0).symm)]
  · push Not at hW
    exact ⟨1, .inl rfl, fun φ hφ => by rw [hW φ hφ, map_zero, map_zero, smul_zero]⟩

theorem dual_dual (φ : Vec (Dat L)) : dualLin (dualLin φ) = φ :=
  dualize_dualize dualDat_involutive φ

theorem dual_fr_fr (S : Frame L) (φ : Vec (Dat L)) :
    dualLin (frLin S (frLin S (dualLin φ))) = F2.sign ℂ ((fr S).z ⬝ᵥ (fr S).x) • φ := by
  rw [frLin, pauliLin_pauliLin, map_smul, dual_dual]

theorem exists_sign_of {P : ℕ → Frame L} {S S' : Frame L} {k : Anc L → F2}
    (hh : ∀ φ, InvX φ → ∃ s, IsSign s ∧ hout P k (pauli1 (fr S).z (fr S).x φ) =
      if k = (fr S').xa then s • pauli1 (fr S').z (fr S').x φ else 0) :
    ∃ s, IsSign s ∧ ∀ φ, InvX φ → halfLin P k (frLin S φ) =
      if k = (fr S').xa then s • frLin (conj S') (dualLin φ) else 0 := by
  have h0 : ∀ φ, InvX φ → ∃ s, IsSign s ∧ halfLin P k (frLin S φ) =
      if k = (fr S').xa then s • frLin (conj S') (dualLin φ) else 0 := by
    intro φ hφ
    obtain ⟨s, hs, h⟩ := hh φ hφ
    obtain ⟨s', hs', h'⟩ := dualize_pauli1 dualDat_involutive (fr S').z (fr S').x φ
    refine ⟨s * s', hs.mul hs', ?_⟩
    change dualLin (hout P k (pauli1 (fr S).z (fr S).x φ)) = _
    rw [h]
    split_ifs
    · rw [map_smul, mul_smul]
      exact congrArg (s • ·) h'
    · exact map_zero _
  generalize (fr S').xa = κ at h0 ⊢
  by_cases hk : k = κ
  swap
  · refine ⟨1, .inl rfl, fun φ hφ => ?_⟩
    obtain ⟨s, -, h⟩ := h0 φ hφ
    rw [ite_eq_right hk] at h ⊢
    exact h
  simp only [ite_eq_left hk] at h0 ⊢
  refine exists_one_sign (W := invSp L) (F := halfLin P k ∘ₗ frLin S)
    (G := frLin (conj S') ∘ₗ dualLin) (G' := dualLin ∘ₗ frLin (conj S'))
    (σ := F2.sign ℂ ((fr (conj S')).z ⬝ᵥ (fr (conj S')).x)) (isSign_sgn _).ne_zero
    (dual_fr_fr (conj S')) h0

/-- **A half round follows the frames, with one sign for all states.** -/
theorem exists_sign_half (P : ℕ → Frame L) (S : Frame L) (k : Anc L → F2) :
    ∃ s, IsSign s ∧ ∀ φ, InvX φ → halfLin P k (frLin S φ) =
      if k = (fr (half P S)).xa then s • frLin (conj (half P S)) (dualLin φ) else 0 :=
  exists_sign_of fun _ hφ => hout_eq P S hφ k

/-! ### The circuit of two blocks -/

/-- The transversal CNOT gate on the data, `|a, b⟩ ↦ |a, b + a⟩` for the control `false`. -/
def cnotVec : Option Bool → Vec2 L → Vec2 L
  | none, ψ => ψ
  | some false, ψ => fun ya yb => ψ ya (yb + ya)
  | some true, ψ => fun ya yb => ψ (ya + yb) yb

/-- The gate before the half round `h`: there is one at the beginning of every round. -/
def gate2 (g : ℕ → Option Bool) (h : ℕ) (ψ : Vec2 L) : Vec2 L :=
  if h % 2 = 0 then cnotVec (g (h / 2)) ψ else ψ

/-- **The state of the data of both blocks after `h` half rounds**, with the Pauli errors `P` and
the gates `g`, if the ancillas are discarded in the states `ks`. -/
noncomputable def circ2 (P : Bool → ℕ → ℕ → Frame L) (g : ℕ → Option Bool)
    (ks : ℕ → Bool → Anc L → F2) (ψ : Vec2 L) : ℕ → Vec2 L
  | 0 => ψ
  | h + 1 => on0 (halfLin (P false h) (ks h false)) (on1 (halfLin (P true h) (ks h true))
      (gate2 g h (circ2 P g ks ψ h)))

/-- **The ideal logical circuit**: the CNOT gates of `n` rounds. -/
def idealCnot (g : ℕ → Option Bool) (ψ : Vec2 L) : ℕ → Vec2 L
  | 0 => ψ
  | n + 1 => cnotVec (g n) (idealCnot g ψ n)

/-- The states of two encoded blocks: every slice is in the code space of its block. This is exactly
the tensor product `C ⊗ C` of the two code spaces, since the projections on the two conditions
commute and their product is `Π ⊗ Π`. (This remark is not proved here.) -/
def IsCode2 (ψ : Vec2 L) : Prop := (∀ yb, IsCode fun ya => ψ ya yb) ∧ ∀ ya, IsCode (ψ ya)

/-- **Transversal CNOT gates preserve the code space.** -/
theorem isCode2_cnotVec (g : Option Bool) {ψ : Vec2 L} (hψ : IsCode2 ψ) :
    IsCode2 (cnotVec g ψ) := by
  obtain ⟨h0, h1⟩ := hψ
  have h2 : ∀ {C}, IsChain 1 C → ∀ y yb, ψ (y + res (Dim.coboundary C)) yb = ψ y yb :=
    fun hC y yb => (h0 yb).1 _ hC y
  rcases g with _ | _ | _
  · exact ⟨h0, h1⟩
  · refine ⟨fun yb => ⟨fun C hC y => ?_, fun C hC y hy => (h0 _).2 C hC y hy⟩, fun ya =>
      ⟨fun C hC y => ?_, fun C hC y hy => ?_⟩⟩
    · change ψ (y + _) (yb + (y + _)) = ψ y (yb + y)
      rw [← add_assoc, (h1 _).1 C hC, h2 hC]
    · change ψ ya (y + _ + ya) = ψ ya (y + ya)
      rw [add_right_comm, (h1 _).1 C hC]
    · have h2 := (h1 ya).2 C hC _ hy
      rwa [dotProduct_add, (h0 _).2 C hC ya hy, add_zero] at h2
  · refine ⟨fun yb => ⟨fun C hC y => ?_, fun C hC y hy => ?_⟩, fun ya =>
      ⟨fun C hC y => ?_, fun C hC y hy => (h1 _).2 C hC y hy⟩⟩
    · change ψ (y + _ + yb) yb = ψ (y + yb) yb
      rw [add_right_comm, h2 hC]
    · have h2 := (h0 yb).2 C hC _ hy
      rwa [dotProduct_add, (h1 _).2 C hC yb hy, add_zero] at h2
    · change ψ (ya + (y + _)) (y + _) = ψ (ya + y) y
      rw [← add_assoc, (h1 _).1 C hC, h2 hC]

theorem isCode2_idealCnot (g : ℕ → Option Bool) {ψ : Vec2 L} (hψ : IsCode2 ψ) :
    ∀ n, IsCode2 (idealCnot g ψ n)
  | 0 => hψ
  | n + 1 => isCode2_cnotVec _ (isCode2_idealCnot g hψ n)

/-- The Pauli operators of two frames. -/
def pauliV (S : Bool → Frame L) (ψ : Vec2 L) : Vec2 L :=
  on0 (frLin (S false)) (on1 (frLin (S true)) ψ)

/-- **The rule for the frames is the rule of the gate.** -/
theorem cnotVec_pauliV (g : Option Bool) (S : Bool → Frame L) (ψ : Vec2 L) :
    cnotVec g (pauliV S ψ) = pauliV (cnotFrame g S) (cnotVec g ψ) := by
  have hz : ∀ j, (fr (cnotFrame g S j)).z = ∑ k, cnotMat g false j k • (fr (S k)).z := fun j => by
    funext f
    rw [Finset.sum_apply]
    exact ite_eq_left f.property
  have hx : ∀ j, (fr (cnotFrame g S j)).x = ∑ k, cnotMat g true j k • (fr (S k)).x := fun j => by
    funext f
    rw [Finset.sum_apply]
    exact ite_eq_left f.property
  have key : ∀ (S : Bool → Frame L) ψ ya yb, pauliV S ψ ya yb = F2.sign ℂ ((fr (S false)).z ⬝ᵥ ya) *
      (F2.sign ℂ ((fr (S true)).z ⬝ᵥ yb) * ψ (ya + (fr (S false)).x) (yb + (fr (S true)).x)) :=
    fun _ _ _ _ => rfl
  funext ya yb
  rw [key, hz, hz, hx, hx]
  rcases g with _ | _ | _ <;> simp only [cnotVec, key, Fintype.sum_bool, cnotMat, dotProduct_add,
    Bool.false_eq_true, bne_self_eq_false, or_true, ite_true, ite_false, one_smul,
    add_dotProduct, Bool.bne_false, Option.some.injEq, or_false, Bool.true_eq_false, zero_smul,
    add_zero, Bool.bne_true, Bool.not_false, zero_add, F2.sign_add, reduceCtorEq]
  · rw [show yb + ((fr (S true)).x + (fr (S false)).x) + (ya + (fr (S false)).x) =
      yb + ya + (fr (S true)).x + (fr (S false)).x + (fr (S false)).x by abel,
        F2.vec_add_add_cancel]
    ring
  · rw [show ya + ((fr (S true)).x + (fr (S false)).x) + (yb + (fr (S true)).x) =
      ya + yb + (fr (S false)).x + (fr (S true)).x + (fr (S true)).x by abel, F2.vec_add_add_cancel]
    ring

/-- One half round of both blocks. -/
theorem half2_eq (P : Bool → ℕ → Frame L) (S : Bool → Frame L) (k : Bool → Anc L → F2) :
    ∃ s, IsSign s ∧ ∀ χ : Vec2 L, (∀ yb, InvX fun ya => χ ya yb) → (∀ ya, InvX (χ ya)) →
      on0 (halfLin (P false) (k false)) (on1 (halfLin (P true) (k true)) (pauliV S χ)) =
        if k = fun j => (fr (half (P j) (S j))).xa then
          s • pauliV (fun j => conj (half (P j) (S j))) (on0 dualLin (on1 dualLin χ)) else 0 := by
  obtain ⟨s0, hs0, h0⟩ := exists_sign_half (P false) (S false) (k false)
  obtain ⟨s1, hs1, h1⟩ := exists_sign_half (P true) (S true) (k true)
  refine ⟨s0 * s1, hs0.mul hs1, fun χ hχ0 hχ1 => ?_⟩
  have hk : (k = fun j => (fr (half (P j) (S j))).xa) ↔
      k false = (fr (half (P false) (S false))).xa ∧
        k true = (fr (half (P true) (S true))).xa := by
    rw [funext_iff, Bool.forall_bool]
  have e1 : on1 (halfLin (P true) (k true)) (on1 (frLin (S true)) χ) =
      if k true = (fr (half (P true) (S true))).xa then
        s1 • on1 (frLin (conj (half (P true) (S true)))) (on1 dualLin χ) else 0 := by
    funext ya
    refine (h1 _ (hχ1 ya)).trans ?_
    split_ifs <;> rfl
  have e0 : on0 (halfLin (P false) (k false)) (on0 (frLin (S false)) χ) =
      if k false = (fr (half (P false) (S false))).xa then
        s0 • on0 (frLin (conj (half (P false) (S false)))) (on0 dualLin χ) else 0 := by
    funext ya yb
    refine (congrFun (h0 _ (hχ0 yb)) ya).trans ?_
    split_ifs <;> rfl
  rw [pauliV, ← on0_on1, e1]
  by_cases h3 : k true = (fr (half (P true) (S true))).xa
  swap
  · rw [ite_eq_right h3, ite_eq_right fun h => h3 (hk.1 h).2]
    have h4 : ∀ F : Vec (Dat L) →ₗ[ℂ] Vec (Dat L), on0 F 0 = 0 := fun F =>
      funext fun ya => funext fun _ => congrFun (map_zero F) ya
    rw [h4, h4]
  rw [ite_eq_left h3, on0_smul, on0_smul, on0_on1, on0_on1, on0_on1, on0_on1, e0]
  by_cases h2 : k false = (fr (half (P false) (S false))).xa
  · rw [ite_eq_left h2, ite_eq_left (hk.2 ⟨h2, h3⟩), pauliV, on1_smul, on1_smul, smul_smul,
      mul_comm s1, on0_on1, on0_on1, on0_on1]
  · rw [ite_eq_right h2, ite_eq_right fun h => h2 (hk.1 h).1]
    have h4 : ∀ F : Vec (Dat L) →ₗ[ℂ] Vec (Dat L), on1 F 0 = 0 := fun F =>
      funext fun _ => map_zero F
    rw [h4, h4, smul_zero]

/-! ### All half rounds -/

theorem dual_dual2 (ψ : Vec2 L) : on0 dualLin (on1 dualLin (on0 dualLin (on1 dualLin ψ))) = ψ := by
  rw [on0_on1, on0_on1]
  have h0 : ∀ χ : Vec2 L, on0 dualLin (on0 dualLin χ) = χ := fun χ =>
    funext fun ya => funext fun yb => congrFun (dual_dual fun y => χ y yb) ya
  have h1 : ∀ χ : Vec2 L, on1 dualLin (on1 dualLin χ) = χ := fun χ =>
    funext fun ya => dual_dual (χ ya)
  rw [on0_on1, h0, h1]

/-- The slices of an encoded state, on the primal and on the dual lattice, have no syndrome. -/
theorem invX_slices {ψ : Vec2 L} (hψ : IsCode2 ψ) :
    ((∀ yb, InvX fun ya => ψ ya yb) ∧ ∀ ya, InvX (ψ ya)) ∧
      (∀ yb, InvX fun ya => on0 dualLin (on1 dualLin ψ) ya yb) ∧
        ∀ ya, InvX (on0 dualLin (on1 dualLin ψ) ya) := by
  have hd : ∀ {φ : Vec (Dat L)}, IsCode φ → InvX (dualLin φ) := fun h => invX_ref h 1
  refine ⟨⟨fun yb => (hψ.1 yb).1, fun ya => (hψ.2 ya).1⟩, fun yb => ?_, fun ya => ?_⟩
  · refine hd (φ := fun ya => on1 dualLin ψ ya yb) ?_
    rw [on1_slice]
    exact (codeSp L).sum_mem fun y _ => (codeSp L).smul_mem _ (hψ.1 y)
  · have h1 : on0 dualLin (on1 dualLin ψ) ya = dualLin fun yb => on0 dualLin ψ ya yb := by
      rw [on0_on1]; rfl
    rw [h1]
    refine hd (φ := on0 dualLin ψ ya) ?_
    rw [on0_slice]
    exact (codeSp L).sum_mem fun y _ => (codeSp L).smul_mem _ (hψ.2 y)

variable {P : Bool → ℕ → ℕ → Frame L} {g : ℕ → Option Bool}

omit [NeZero L] in
theorem gate2_smul (h : ℕ) (s : ℂ) (ψ : Vec2 L) : gate2 g h (s • ψ) = s • gate2 g h ψ := by
  unfold gate2
  split_ifs
  · rcases g (h / 2) with _ | _ | _ <;> rfl
  · rfl

theorem gate2_pauliV (h : ℕ) (S : Bool → Frame L) (ψ : Vec2 L) :
    gate2 g h (pauliV S ψ) = pauliV (pre g h S) (gate2 g h ψ) := by
  unfold gate2 pre
  split_ifs
  exacts [cnotVec_pauliV _ _ _, rfl]

/-- The ideal state before the half round `h`, in the coordinates of this half round. -/
noncomputable def ideal2 (g : ℕ → Option Bool) (ψ : Vec2 L) : ℕ → Vec2 L
  | 0 => ψ
  | h + 1 => on0 dualLin (on1 dualLin (gate2 g h (ideal2 g ψ h)))

theorem ideal2_even (ψ : Vec2 L) (n : ℕ) : ideal2 g ψ (2 * n) = idealCnot g ψ n ∧
    gate2 g (2 * n) (ideal2 g ψ (2 * n)) = idealCnot g ψ (n + 1) := by
  have h1 : ∀ n, ideal2 g ψ (2 * n) = idealCnot g ψ n →
      gate2 g (2 * n) (ideal2 g ψ (2 * n)) = idealCnot g ψ (n + 1) := fun n h => by
    rw [h, gate2, ite_eq_left (by omega), Nat.mul_div_cancel_left n two_pos, idealCnot]
  induction n with
  | zero => exact ⟨rfl, h1 0 rfl⟩
  | succ n ih =>
    have h2 : ideal2 g ψ (2 * (n + 1)) = idealCnot g ψ (n + 1) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, ideal2, ideal2, ih.2, gate2,
        ite_eq_right (by omega), dual_dual2]
    exact ⟨h2, h1 _ h2⟩

theorem invX_ideal2 {ψ : Vec2 L} (hψ : IsCode2 ψ) (h : ℕ) :
    (∀ yb, InvX fun ya => gate2 g h (ideal2 g ψ h) ya yb) ∧
      ∀ ya, InvX (gate2 g h (ideal2 g ψ h) ya) := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' h
  · rw [(ideal2_even ψ n).2]
    exact (invX_slices (isCode2_idealCnot g hψ _)).1
  · rw [gate2, ite_eq_right (by omega), ideal2, (ideal2_even ψ n).2]
    exact (invX_slices (isCode2_idealCnot g hψ _)).2

/-- **The circuit of two blocks is given by the frames**: the discarded ancillas are in one sequence
`κ` of basis states, and then the state is that of the ideal circuit with the Pauli errors `st2`.
The sign does not depend on the encoded state. -/
theorem circ2_eq (P : Bool → ℕ → ℕ → Frame L) (g : ℕ → Option Bool) :
    ∃ κ : ℕ → Bool → Anc L → F2, ∀ ks h, ∃ s, IsSign s ∧ ∀ ψ : Vec2 L, IsCode2 ψ →
      circ2 P g ks ψ h =
        if ∀ i < h, ks i = κ i then s • pauliV (st2 P g h) (ideal2 g ψ h) else 0 := by
  refine ⟨fun h j => (fr (half (P j h) (pre g h (st2 P g h) j))).xa, fun ks h => ?_⟩
  induction h with
  | zero =>
    refine ⟨1, .inl rfl, fun ψ _ => ?_⟩
    rw [ite_eq_left (by simp), one_smul]
    funext ya yb
    change ψ ya yb = F2.sign ℂ ((0 : Dat L → F2) ⬝ᵥ ya) * (F2.sign ℂ ((0 : Dat L → F2) ⬝ᵥ yb) *
      ψ (ya + 0) (yb + 0))
    rw [zero_dotProduct, zero_dotProduct, F2.sign_zero, one_mul, one_mul, add_zero, add_zero]
  | succ h ih =>
    obtain ⟨s, hs, ih⟩ := ih
    obtain ⟨s', hs', h1⟩ := half2_eq (fun j => P j h) (pre g h (st2 P g h)) (ks h)
    refine ⟨s * s', hs.mul hs', fun ψ hψ => ?_⟩
    obtain ⟨h2, h3⟩ := invX_ideal2 (g := g) hψ h
    have h4 := h1 _ h2 h3
    rw [circ2, ih ψ hψ]
    by_cases hA : ∀ i < h, ks i = fun j => (fr (half (P j i) (pre g i (st2 P g i) j))).xa
    · rw [ite_eq_left hA, gate2_smul, on1_smul, on0_smul, gate2_pauliV, h4]
      by_cases hB : ks h = fun j => (fr (half (P j h) (pre g h (st2 P g h) j))).xa
      · rw [ite_eq_left hB, ite_eq_left fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (hA i)
          fun h => h ▸ hB, smul_smul]
        rfl
      · rw [ite_eq_right hB, ite_eq_right fun h' => hB (h' h h.lt_succ_self), smul_zero]
    · have h5 : gate2 g h (0 : Vec2 L) = 0 := by simpa using gate2_smul (g := g) h 0 (0 : Vec2 L)
      have h6 := on1_smul (halfLin (P true h) (ks h true)) 0 (0 : Vec2 L)
      have h7 := on0_smul (halfLin (P false h) (ks h false)) 0 (0 : Vec2 L)
      rw [zero_smul, zero_smul] at h6 h7
      rw [ite_eq_right hA, h5, h6, h7, ite_eq_right fun h' => hA fun i hi => h' i (by omega)]

/-! ### The theorem -/

/-- **The fault set `Φ` is harmless for the logical circuit `g`**: for all Pauli errors on its
locations, joint for both blocks, the discarded ancillas are in one sequence `κ` of basis states,
and then every encoded state `ψ` of the two blocks is mapped to `± V ψ`, where `V` is the ideal
circuit of the CNOT gates of all rounds. The sequence and the sign do not depend on `ψ`. -/
def Harmless2 {T : ℕ} (g : ℕ → Option Bool) (Φ : Finset (CLoc T L)) : Prop :=
  ∀ P : Bool → ℕ → ℕ → Frame L, (∀ j, Compat (P j) Φ) →
    ∃ κ : ℕ → Bool → Anc L → F2, ∀ ks, ∃ s, IsSign s ∧ ∀ ψ : Vec2 L, IsCode2 ψ →
      circ2 P g ks ψ (2 * (T + 1 + L)) = if ∀ i < 2 * (T + 1 + L), ks i = κ i then
        s • idealCnot g ψ (T + 1 + L) else 0

/-- Stabilizers do not change encoded states. -/
theorem frLin_of_restored {n : ℕ} {j : Bool} (h : Restored2 P g n j) {φ : Vec (Dat L)}
    (hφ : IsCode φ) : frLin (st2 P g (2 * n) j) φ = φ := by
  obtain ⟨⟨C, hC, hz⟩, C', hC', hx⟩ := h
  have hz' : (fr (st2 P g (2 * n) j)).z = res (boundary C) := funext fun f => by
    rw [res, hz]
    exact (ite_eq_left f.property).symm
  have hx' : (fr (st2 P g (2 * n) j)).x = res (Dim.coboundary C') := funext fun f => by
    rw [res, hx]
    exact (ite_eq_left f.property).symm
  funext y
  change F2.sign ℂ (_ ⬝ᵥ y) * φ (y + _) = φ y
  rw [hz', hx', hφ.1 C' hC' y]
  by_cases hy : φ y = 0
  · rw [hy, mul_zero]
  · rw [hφ.2 C hC y hy, F2.sign_zero, one_mul]

theorem harmless2_of_not_linked {T : ℕ} (hL : 8 ≤ L) {Φ : Finset (CLoc T L)}
    (hΦ : ¬ LinkedFaults Φ) (g : ℕ → Option Bool) : Harmless2 g Φ := by
  intro P hP
  have hr := restored2_of_not_linked hL hΦ hP g
  obtain ⟨κ, hκ⟩ := circ2_eq P g
  refine ⟨κ, fun ks => ?_⟩
  obtain ⟨s, hs, h⟩ := hκ ks (2 * (T + 1 + L))
  refine ⟨s, hs, fun ψ hψ => ?_⟩
  have h1 := isCode2_idealCnot g hψ (T + 1 + L)
  have h2 : pauliV (st2 P g (2 * (T + 1 + L))) (idealCnot g ψ (T + 1 + L)) =
      idealCnot g ψ (T + 1 + L) := by
    have h3 : on1 (frLin (st2 P g (2 * (T + 1 + L)) true)) (idealCnot g ψ (T + 1 + L)) =
        idealCnot g ψ (T + 1 + L) := funext fun ya => frLin_of_restored (hr true) (h1.2 ya)
    rw [pauliV, h3]
    exact funext fun ya => funext fun yb => congrFun (frLin_of_restored (hr false) (h1.1 yb)) ya
  rw [h ψ hψ, (ideal2_even ψ _).1, h2]

open Classical in
/-- **A logical circuit of CNOT gates between two measurement-free memories has the threshold of one
memory.**

The circuit runs Toom's rule in both blocks, with fresh ancillas, CNOT, Hadamard and `CCZ` gates,
and without measurement. The schedule `g` gives for every round at most one transversal CNOT gate,
in either direction. The random set `Φ` of faulty locations in `T` rounds is local stochastic with
the rate `p ≤ linkedRate`, about `10 ^ (-212)`; a location stands for this location in both blocks.
`L + 1` rounds without faults follow, which may have gates. Except with probability at most
`linkedBound T L p`, the fault set satisfies `Harmless2`: for **all** Pauli errors on the faulty
locations and **all** encoded states `ψ` of the two blocks, also entangled ones, the result is `± V
ψ`, with the ideal logical circuit `V = idealCnot g · (T + 1 + L)` and one sign for all `ψ`.

*Limits.* Pauli errors only: arbitrary operators and Hamiltonian noise are not treated here. The
encoded state is perfect at the start. A reference system that is entangled with the data is not
written out; the statement for it follows by linearity, since `κ` and the sign do not depend on `ψ`.
Two blocks. CNOT gates only, so the logical circuit is classical in the standard basis. For the
comparison with J. Ponarovsky, arXiv:2610.38847, see the introduction of this file. -/
theorem cnot_circuit_threshold (hL : 8 ≤ L) {T : ℕ} (g : ℕ → Option Bool) {p : ℝ} (hp : 0 ≤ p)
    (hpp : p ≤ linkedRate) {w : Finset (CLoc T L) → ℝ} (hw : IsLocalStochastic w fun _ => p) :
    ∑ Φ with ¬ Harmless2 g Φ, w Φ ≤ linkedBound T L p := by
  refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _, ?_⟩)
    fun Φ _ _ => hw.nonneg Φ).trans (sum_linkedFaults_le hp hpp hw)
  exact by_contra fun h => (mem_filter.1 hΦ).2 (harmless2_of_not_linked hL h g)

end SweepRule.Unitary
