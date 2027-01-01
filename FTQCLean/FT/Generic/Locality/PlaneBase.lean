/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.DistSpec
import FTQCLean.FT.Generic.Locality.PlaneTable
import FTQCLean.FT.Generic.Scheduling.RegisterSharing

/-!
# Circuits with gates between neighbours only (Proposition 15.3)

Every circuit over the qubit alphabet is converted to a circuit with gates between neighbours on the
square grid. The systems of the circuit are put on a row. A location on two systems of the row is
replaced by a `CNOT` along the row, and all other systems of the row wait. In terms of kits the
location is a location on the whole row, and the conversion is the compilation with the gadget table
of the code of one bare qubit, routed on the square grid, which tolerates no fault. The locations of
the first time step, which prepare the systems, are kept on their systems.

The circuit on the row is the given circuit. An ideal location of the row may change the
environments of all systems of the row, so the circuit on the row tolerates faults under block-local
noise if the given circuit tolerates them with one environment shared by all locations.

## Main definitions

* `Kit.Alphabet.row`: the locations on a row of systems.
* `Kit.KSpec.row`: the circuit whose locations after the first `k` act on the whole row.
* `Kit.rowKit`: the gadget table of a bare qubit, for locations on a row.

## Main statements

* `Kit.KSpec.SharedTol.row`, `Kit.KSpec.inTimeSteps_row`, `Kit.KSpec.placed_row`: the properties of
  the circuit on the row.
* `Kit.KSpec.FragTol.ftSpec_zero`: compilation with a table that tolerates no fault keeps the
  tolerance of fragile faults.
* `Kit.rowKit_isFTF`, `Kit.rowKit_fragLocal`, `Kit.rowKit_inTimeSteps`, `Kit.rowKit_placed`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.1, Proposition 15.3; Section 15.2.2; Definitions 10.1, 14.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip CMCircuit

/-! ### Locations on a row -/

namespace Kit

section Row

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] [Nonempty Lb]

/-- **The locations on rows of at most `N` systems**: a location of `A` on some systems of the row,
which the shape chooses. -/
@[reducible] noncomputable def Alphabet.row (A : Alphabet Lb) (N : ℕ) : Alphabet Lb where
  Sh := (σ : A.Sh) × (a : Fin N) × (Fin (A.ar σ) ↪ Fin (a.val + 1))
  ar σ := σ.2.1.val + 1
  O σ := A.O σ.1
  P σ := A.P σ.1
  gate σ p o := lift σ.2.2 (A.gate σ.1 p o)
  gate_proj σ p := isProj_lift σ.2.2 (A.gate_proj σ.1 p)
  gate_inj σ _ _ h := A.gate_inj σ.1 (funext fun o => lift_injective σ.2.2 (congrFun h o))
  Ov σ := A.Ov σ.1
  vis σ := A.vis σ.1
  rep σ := A.rep σ.1
  vis_rep σ := A.vis_rep σ.1
  Rd := A.Rd
  rdL := A.rdL

variable {A : Alphabet Lb} {Out : Type} (s : KSpec A Out) (k : ℕ)

/-- **The row of a location**: the first `k` locations, if they act on one system, stay on their
system, and every other location acts on the row of all systems. The data are the length of the row,
the places of the systems of the location, and the systems of the row. -/
noncomputable def KSpec.rowAt (i : Fin (s.n + 2)) : (a : Fin (Fintype.card s.B)) ×
    (Fin (A.ar (s.circ.prog.sh i)) ↪ Fin (a.val + 1)) × (Fin (a.val + 1) ↪ s.B) :=
  if h : i.val < k ∧ A.ar (s.circ.prog.sh i) = 1 then
    ⟨⟨0, Fintype.card_pos⟩, (finCongr h.2).toEmbedding,
      (finCongr h.2.symm).toEmbedding.trans (s.circ.prog.pos i)⟩
  else
    ⟨⟨Fintype.card s.B - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩,
      (s.circ.prog.pos i).trans ((Fintype.equivFin s.B).trans
        (finCongr (Nat.sub_add_cancel Fintype.card_pos).symm)).toEmbedding,
      ((Fintype.equivFin s.B).trans
        (finCongr (Nat.sub_add_cancel Fintype.card_pos).symm)).symm.toEmbedding⟩

omit [Nonempty Lb] in
/-- The systems of a location are at their places in the row. -/
theorem KSpec.rowAt_trans (i : Fin (s.n + 2)) :
    (s.rowAt k i).2.1.trans (s.rowAt k i).2.2 = s.circ.prog.pos i := by
  by_cases h : i.val < k ∧ A.ar (s.circ.prog.sh i) = 1
  · rw [rowAt, dite_eq_left h]
    rfl
  · rw [rowAt, dite_eq_right h]
    exact Function.Embedding.ext fun c => Equiv.symm_apply_apply _ _

omit [Nonempty Lb] in
/-- The row of a location that stays on its system. -/
theorem KSpec.map_rowAt_of_lt {i : Fin (s.n + 2)}
    (h : i.val < k ∧ A.ar (s.circ.prog.sh i) = 1) :
    univ.map (s.rowAt k i).2.2 = s.circ.prog.blk i := by
  rw [rowAt, dite_eq_left h]
  exact (Finset.map_map _ _ _).symm.trans (congrArg _ (map_univ_equiv _))

omit [Nonempty Lb] in
/-- The row of all other locations. -/
theorem KSpec.map_rowAt_of_not {i : Fin (s.n + 2)}
    (h : ¬(i.val < k ∧ A.ar (s.circ.prog.sh i) = 1)) : univ.map (s.rowAt k i).2.2 = univ := by
  rw [rowAt, dite_eq_right h]
  exact map_univ_equiv _

omit [Nonempty Lb] in
/-- **The systems of a location are at consecutive places of the row.** -/
theorem KSpec.exists_rowAt (i : Fin (s.n + 2)) :
    ∃ o : ℕ, ∀ c, (Fintype.equivFin s.B ((s.rowAt k i).2.2 c)).val = o + c.val := by
  by_cases h : i.val < k ∧ A.ar (s.circ.prog.sh i) = 1
  · rw [rowAt, dite_eq_left h]
    refine ⟨(Fintype.equivFin s.B (s.circ.prog.pos i ⟨0, h.2.symm ▸ Nat.one_pos⟩)).val,
      fun c => ?_⟩
    have hc : c = 0 := Subsingleton.elim (α := Fin 1) c 0
    subst hc
    rfl
  · rw [rowAt, dite_eq_right h]
    refine ⟨0, fun c => (congrArg Fin.val (Equiv.apply_symm_apply _ _)).trans ?_⟩
    exact (Nat.zero_add _).symm

/-- **The circuit on a row** (Gottesman, Proposition 15.3): the first `k` locations stay on their
systems, and every other location is a location on the row of all systems. -/
noncomputable def KSpec.row : KSpec (A.row (Fintype.card s.B)) Out where
  n := s.n
  B := s.B
  M := s.M
  circ :=
    { prog :=
        { sh := fun i => ⟨s.circ.prog.sh i, (s.rowAt k i).1, (s.rowAt k i).2.1⟩
          pos := fun i => (s.rowAt k i).2.2
          sel := s.circ.prog.sel
          upd := s.circ.prog.upd }
      input := s.circ.input
      input_norm := s.circ.input_norm
      m0 := s.circ.m0
      read := s.circ.read }

/-- **The circuit on the row is the given circuit.** -/
theorem KSpec.cm_row : (s.row k).circ.cm = s.circ.cm :=
  CMCircuit.eq_of_cast (fun _ => rfl)
    (fun i m o => (congrArg (fun p => lift p (A.gate (s.circ.prog.sh i) (s.circ.prog.sel i m) o))
      (s.rowAt_trans k i).symm).trans (lift_trans _ _ _)) (fun _ _ _ => rfl) rfl rfl rfl

variable {s k}

/-- **The circuit on the row is placed on the first line of the grid.** -/
theorem KSpec.placed_row : (s.row k).Placed (fun _ c => (c.val, 0))
    fun b => ((Fintype.equivFin s.B b).val, 0) := by
  refine ⟨fun b b' h => (Fintype.equivFin s.B).injective (Fin.ext (congrArg Prod.fst h)),
    fun i => ?_⟩
  obtain ⟨o, ho⟩ := s.exists_rowAt k i
  exact ⟨(o, 0), fun c => Prod.ext (ho c) rfl⟩

/-- **The circuit on the row runs in time steps with every system in a location** (Gottesman,
Definition 10.1), if the first `k` locations act on different systems, which cover all systems, and
do not depend on each other: they form the first step, and every other location is a step. -/
theorem KSpec.inTimeSteps_row (h1 : ∀ i, i.val < k → A.ar (s.circ.prog.sh i) = 1)
    (hc : ∀ i j, i < j → j.val < k → Disjoint (s.circ.prog.blk i) (s.circ.prog.blk j) ∧
      (∀ m v, s.circ.prog.sel j (s.circ.prog.upd i m v) = s.circ.prog.sel j m) ∧
        (∀ m w, s.circ.prog.sel i (s.circ.prog.upd j m w) = s.circ.prog.sel i m) ∧
          ∀ m v w, s.circ.prog.upd j (s.circ.prog.upd i m v) w =
            s.circ.prog.upd i (s.circ.prog.upd j m w) v) : (s.row k).InTimeSteps := by
  have hb : ∀ i, i.val < k → (s.row k).circ.prog.blk i = s.circ.prog.blk i := fun i hi =>
    s.map_rowAt_of_lt k ⟨hi, h1 i hi⟩
  have hb' : ∀ i, ¬i.val < k → (s.row k).circ.prog.blk i = univ := fun i hi =>
    s.map_rowAt_of_not k fun h => hi h.1
  refine ⟨fun i => if i.val < k then 0 else i.val - k + 1, fun i j hij hji => ?_,
    fun i j x hi _ hlt => ?_⟩
  · have hij' : i.val < j.val := hij
    beta_reduce at hji
    have hj : j.val < k := by
      by_contra hj
      rw [ite_eq_right hj] at hji
      split_ifs at hji <;> omega
    obtain ⟨hd, h2⟩ := hc i j hij hj
    refine ⟨?_, h2⟩
    rw [image_id, image_id, hb i (hij'.trans hj), hb j hj]
    exact hd
  · beta_reduce at hlt ⊢
    have hj : ¬j.val < k := fun hj => by
      rw [ite_eq_left hj] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
    rw [ite_eq_right hj] at hlt ⊢
    by_cases hjk : j.val = k
    · refine ⟨i, hi, ?_⟩
      split_ifs at hlt ⊢ <;> omega
    · have h3 : ¬j.val - 1 < k := by omega
      refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_⟩
      · rw [hb' _ h3]
        exact mem_univ x
      · rw [ite_eq_right h3]
        change j.val - 1 - k + 1 + 1 = _
        omega

end Row

/-! ### The noise on the row -/

section Noise

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Noise with a shared environment and ideal locations on more systems**: an ideal location acts
on its systems whatever it does to the environment. -/
theorem exists_real_blk {n : ℕ} {B M : Type} [Fintype B] [DecidableEq B] [Fintype M]
    [DecidableEq M] {C : CMCircuit n (B → Lb) M Out} {blk blk' : Fin (n + 2) → Finset B}
    (hg : C.GateLocal blk) {F : Finset (Fin (n + 2))} (h : ∀ i ∈ F, blk' i = blk i)
    (r : (C.noisySharedAny blk').Real F) :
    ∃ r' : (C.noisySharedAny blk).Real F,
      (C.noisySharedAny blk).out r' = (C.noisySharedAny blk').out r := by
  obtain ⟨E, r, hr⟩ := r
  refine ⟨⟨E, r, hr.1, fun j m k u u' => ?_⟩, rfl⟩
  by_cases hj : j ∈ F
  · exact h j hj ▸ hr.2 j m k u u'
  · obtain ⟨X, hX, -⟩ := hr.1 j hj m
    have h1 : (fun σ τ => r.op j (C.gate j m) k (σ, u) (τ, u')) =
        X k u u' • C.gate j m (r.outc j (C.gate j m) k) := by
      ext σ τ
      exact (congrFun (congrFun (hX k) (σ, u)) (τ, u')).trans (mul_comm _ _)
    exact (congrArg (fun N => Matrix.IsSupportedOn (X := fun _ : B => Lb) N (blk j)) h1).mpr
      ((hg j m _).smul _)

variable [Inhabited Lb] {A : Alphabet Lb} {s : KSpec A Out} {k : ℕ} {fr : A.Sh → Bool}
  {τ : Out → ℝ} {x η : ℝ}

/-- **The circuit on the row tolerates the fragile faults that the given circuit tolerates with one
environment shared by all locations** (Gottesman, Section 13.5 and Definition 14.1), if the fragile
locations are among those that stay on their systems. -/
theorem KSpec.SharedTol.row (h : s.SharedTol fr x η τ)
    (hk : ∀ i, fr (s.circ.prog.sh i) = true → i.val < k ∧ A.ar (s.circ.prog.sh i) = 1) :
    (s.row k).FragTol (fun σ => fr σ.1) x η τ := by
  have key : ∀ C : CMCircuit s.n (s.B → Lb) s.M Out, C = s.circ.cm →
      ∀ F : Finset (Fin (s.n + 2)), (∀ L ∈ F, fr (s.circ.prog.sh L) = true) →
        ∀ r : (C.noisySharedAny (s.row k).circ.layout.blk).Real F,
          ∃ r' : s.noisyShared.Real F, s.noisyShared.out r' =
            (C.noisySharedAny (s.row k).circ.layout.blk).out r := by
    rintro _ rfl F hF r
    exact exists_real_blk (gateLocal s.circ) (fun i hi => s.map_rowAt_of_lt k (hk i (hF i hi))) r
  let r₁ : (s.row k).noisy.Real ∅ := ⟨Unit,
    CMCircuit.trivialViewLocalRealization (gateLocal (s.row k).circ) Unit fun _ => ()⟩
  obtain ⟨r₀, -⟩ := (s.row k).noisy_realizedIn_noisyShared r₁
  exact KSpec.SharedTol.fragTol (NoisyCircuit.KindTol.of_confined h r₀ (key _ (s.cm_row k)))

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Nonempty W] [Fintype Rb] [DecidableEq Rb] [Fintype Sc]
  [DecidableEq Sc] {K : Kit A' A W Sc Rb} {fr' : A'.Sh → Bool}

/-- **A kit that tolerates no fault keeps the tolerance of fragile faults** (Gottesman,
Section 13.5 and Proposition 15.3): the only fragile location of the gadget of a fragile location is
faulty with the same probability, and the faults of the other locations are bounded by their
number. -/
theorem KSpec.FragTol.ftSpec_zero (hK : K.IsFTF 0 fr') (hF : K.FragLocal fr' fr)
    {s : KSpec A' Out} (h : s.FragTol fr' x η τ) (hx : 0 ≤ x) :
    (K.ftSpec s).FragTol fr x η τ := by
  refine NoisyCircuit.KindTol.of_forall_confined (n := (K.ftSpec s).n + 2) ⟨Unit,
    CMCircuit.trivialViewLocalRealization (gateLocal (K.ftSpec s).circ) Unit fun _ => ()⟩
      fun I _ ν hp hν => ?_
  let ν₁ : AdvNoise (K.ftSpec s).noisy I :=
    { w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := ν.real
      rate := fun L => if fr ((K.ftSpec s).circ.prog.sh L) = true then ν.rate L else 0
      sum_superset_le := fun T => by
        by_cases hT : ∀ L ∈ T, fr ((K.ftSpec s).circ.prog.sh L) = true
        · rw [prod_congr rfl fun L hL => ite_eq_left (hT L hL)]
          exact ν.sum_superset_le T
        · push Not at hT
          obtain ⟨L, hL, hk⟩ := hT
          rw [filter_false_of_mem fun i _ hi => hk (hp i L (hi hL)), sum_empty]
          exact (prod_eq_zero hL (ite_eq_right hk)).ge }
  let r : Bool → ℝ := fun b => if b = true then x else 0
  obtain ⟨ν', ho, hr⟩ := K.profileReducesF s.circ hK hF.ec hF.gad hF.one I (r := r)
    (fun b => by cases b <;> simp [r, hx]) ν₁ fun L => by
      change (if _ then ν.rate L else 0) ≤ if _ then x else 0
      by_cases hL : fr ((K.ftSpec s).circ.prog.sh L) = true
      · rw [ite_eq_left hL]
        exact (hν L hL).trans_eq (ite_eq_left hL).symm
      · rw [ite_eq_right hL]
        exact (ite_eq_right hL).ge
  have h2 := h I 0 le_rfl ν' fun j => (hr j).trans (by
    beta_reduce
    by_cases hj : fr' (s.circ.prog.sh j) = true
    · rw [ite_eq_left hj, hj]
      simp [fragStep, r]
    · rw [ite_eq_right hj, Bool.eq_false_iff.2 hj]
      simp [fragStep, r])
  calc statDist ν.out τ = statDist ν'.out τ := congrArg (statDist · τ) ho.symm
    _ ≤ _ := h2
    _ = η := by rw [mul_zero, zero_add]

end Noise

/-! ### The code of a bare qubit -/

section One

open MemEC KitCode KitMeas KitRoute KitPlane SteaneKit SteaneCh Wire StabKit Geometry

/-- The basis states of the qubit of a block. -/
def oneEquiv : F2 × Unit ≃ (Unit → F2) := (Equiv.prodPUnit F2).trans (Equiv.funUnique Unit F2).symm

/-- **The code of a bare qubit**, without a syndrome. -/
noncomputable def oneCode : BlockCode (Unit → F2) F2 Unit where
  D := (1 : Matrix (Unit → F2) (Unit → F2) ℂ).submatrix oneEquiv id
  D_isometry := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul,
      submatrix_id_id]
  D_unitary := by
    rw [conjTranspose_submatrix, conjTranspose_one,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, submatrix_one_equiv]
  filt _ := 1
  filt_isHermitian _ := isHermitian_one
  filt_mono _ _ _ := Matrix.one_mul _
  zero := ()
  filt_zero _ := one_mulVec _

/-- The qubits of the blocks. -/
def oneEmb (B : Type) : B ↪ B × Unit := (Equiv.prodPUnit B).symm.toEmbedding

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The basis states of the qubits of the blocks. -/
def oneCfg (B : Type) : (B × Unit → F2) ≃ (B → F2) := (Equiv.prodPUnit B).arrowCongr (Equiv.refl F2)

omit [DecidableEq B] in
/-- The encoded states of bare qubits are the states. -/
theorem encCol_oneCode (ρ : B → Unit) :
    encCol oneCode ρ = (1 : Matrix (B → F2) (B → F2) ℂ).submatrix (oneCfg B) id := by
  ext q l
  change star (∏ b, (1 : Matrix (Unit → F2) (Unit → F2) ℂ) (oneEquiv (l b, ρ b))
    fun a => q (b, a)) = (1 : Matrix (B → F2) (B → F2) ℂ) (oneCfg B q) l
  have h : (∀ b ∈ univ, oneEquiv (l b, ρ b) = fun a => q (b, a)) ↔ oneCfg B q = l :=
    ⟨fun h => funext fun b => (congrFun (h b (mem_univ b)) ()).symm,
      fun h b _ => funext fun _ => (congrFun h b).symm⟩
  simp only [Matrix.one_apply]
  rw [prod_ite_zero, prod_const_one]
  by_cases h1 : oneCfg B q = l
  · rw [ite_eq_left (h.2 h1), ite_eq_left h1, star_one]
  · rw [ite_eq_right fun h2 => h1 (h.1 h2), ite_eq_right h1, star_zero]

/-- An operator on bare qubits, on the encoded states. -/
theorem lift_mul_encCol_oneCode (N : Matrix (B → F2) (B → F2) ℂ) (ρ : B → Unit) :
    lift (oneEmb B) N * encCol oneCode ρ = encCol oneCode ρ * N := by
  have h : lift (oneEmb B) N = N.submatrix (oneCfg B) (oneCfg B) := by
    ext σ τ
    exact ite_eq_left fun b hb => absurd rfl (hb b.1)
  have h2 : (1 : Matrix (B → F2) (B → F2) ℂ).submatrix (oneCfg B) id * N =
      N.submatrix (oneCfg B) id := by
    ext σ τ
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [encCol_oneCode, h, submatrix_mul_equiv, Matrix.mul_one, h2]

/-- **An ideal run of one location.** -/
theorem ideal_of_run {V Bc : Type} [Fintype V] [DecidableEq V] {θ : Bc → F2} {k : MLoc V Bc}
    {r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun id θ 0 [k] 0 0 r' M) :
    k.Ideal θ 0 0 r' M := by
  generalize hs : 0 = s at h
  generalize hr : (0 : ℕ → F2) = r at h
  generalize hP : [k] = P at h
  cases h with
  | nil => exact nomatch hP
  | cons h1 h2 =>
    cases hP
    cases h2
    cases h1 with
    | ok h => rwa [Matrix.one_mul]
    | fault _ _ => omega

variable {u : Prop}

/-- **An ideal run of the locations of a shape on bare qubits** applies the Kraus operator of its
outcome. -/
theorem run_shQ_single {V : Type} [Fintype V] [DecidableEq V] (σ : SSh u) (e : Fin σ.ar ↪ V)
    (p : σ.P) {r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun id (par σ p) 0 (shQ (fun k => [k]) σ e) 0 0 r' M) :
    ∃ a : ℂ, M = a • lift e (SSh.gate σ p (labQ (fun k => [k]) (fun _ r => r 0) σ e r')) := by
  have hseq : ∀ {k₁ k₂ : MLoc V (Fin 2)}, MRun id (par σ p) 0 (MLoc.seq [k₁] [k₂]) 0 0 r' M →
      ∃ M₁ M₂, k₁.Ideal (par σ p) 0 0 (MLoc.cut 1 r') M₁ ∧
        k₂.Ideal (par σ p) 0 0 (fun i => r' (1 + i)) M₂ ∧ M = M₂ * M₁ := fun h => by
    obtain ⟨s₁, s₂, M₁, M₂, H1, H2, hs, hM⟩ := h.seq_inv
    obtain rfl : s₁ = 0 := by omega
    obtain rfl : s₂ = 0 := by omega
    exact ⟨M₁, M₂, ideal_of_run H1, ideal_of_run H2, hM⟩
  have hb : ∀ {b : F2} {r₁ : ℕ → F2}, r₁ = Function.update (0 : ℕ → F2) 0 b →
      r₁ 0 = b := fun h => by
    rw [h, Function.update_self]
  cases σ with
  | prep =>
    obtain ⟨_, _, ⟨b, h1, rfl⟩, ⟨-, x, rfl⟩, rfl⟩ := hseq h
    refine ⟨if x = b then 1 else 0, ?_⟩
    rw [WRun.on1_mul, ketbra_mul_single, ← StabKit.smul_on1, ← ket0bra_eq, ← hb h1]
    exact congrArg _ (lift_place1_zero e _).symm
  | had =>
    obtain ⟨-, rfl⟩ := ideal_of_run h
    exact ⟨1, ((one_smul ℂ _).trans (lift_place1_zero e _)).symm⟩
  | cx =>
    obtain ⟨-, rfl⟩ := ideal_of_run h
    exact ⟨1, ((one_smul ℂ _).trans
      (liftI_cxQ (ι := (e : Fin 2 → V)) e.injective (0 : Fin 2) (1 : Fin 2))).symm⟩
  | measZ =>
    obtain ⟨b, h1, rfl⟩ := ideal_of_run h
    refine ⟨1, ?_⟩
    rw [one_smul, ← MemTower.hZ_eq_single, ← hb h1]
    exact (lift_place1_zero e _).symm
  | measX =>
    obtain ⟨_, _, ⟨-, rfl⟩, ⟨b, h1, rfl⟩, rfl⟩ := hseq h
    refine ⟨1, ?_⟩
    rw [one_smul, WRun.on1_mul, single_mul_hadM, ← hb h1]
    exact (lift_place1_zero e _).symm
  | pauli =>
    obtain ⟨-, rfl⟩ := ideal_of_run h
    refine ⟨1, ?_⟩
    rw [one_smul, ← pauliM_eq]
    exact (lift_place1_zero e _).symm
  | phase =>
    obtain ⟨_, _, ⟨-, rfl⟩, ⟨-, rfl⟩, rfl⟩ := hseq h
    refine ⟨1, ?_⟩
    rw [one_smul, WRun.on1_mul]
    exact (congrArg (on1 (e (0 : Fin 1))) (phaseM_digits p)).trans (lift_place1_zero e _).symm
  | inj _ =>
    obtain ⟨_, _, ⟨b, h1, rfl⟩, ⟨-, x, rfl⟩, rfl⟩ := hseq h
    refine ⟨if x = b then 1 else 0, ?_⟩
    rw [WRun.on1_mul, ketbra_mul_single, ← StabKit.smul_on1, ← ketAbra_eq, ← hb h1]
    exact congrArg _ (lift_place1_zero e _).symm

/-! ### The table for locations on a row -/

/-- The blocks of a row are connected. -/
theorem conn_row {a : ℕ} (c c' : Fin (a + 1)) : Relation.ReflTransGen
    (fun c c' : Fin (a + 1) => GridAdj (c.val, 0) (c'.val, 0)) c c' := by
  have h1 : ∀ n (hn : n < a + 1), Relation.ReflTransGen
      (fun c c' : Fin (a + 1) => GridAdj (c.val, 0) (c'.val, 0)) 0 ⟨n, hn⟩ ∧ Relation.ReflTransGen
        (fun c c' : Fin (a + 1) => GridAdj (c.val, 0) (c'.val, 0)) ⟨n, hn⟩ 0 := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨.refl, .refl⟩
    | succ n ih =>
      intro hn
      obtain ⟨h2, h3⟩ := ih (Nat.lt_of_succ_lt hn)
      exact ⟨h2.tail (.inr ⟨rfl, .inl rfl⟩), .head (b := ⟨n, Nat.lt_of_succ_lt hn⟩)
        (.inr ⟨rfl, .inr rfl⟩) h3⟩
  exact (h1 c.val c.isLt).2.trans (h1 c'.val c'.isLt).1

variable (u) {Rd : Type} (rdL : F2 → Rd) (N : ℕ)

/-- **The locations of a shape on a row of bare qubits.** -/
def rowSh (σ : ((alph u rdL).row N).Sh) :
    List (MLoc (Fin (((alph u rdL).row N).ar σ) × Unit) (Fin 2)) :=
  shQ (fun k => [k]) σ.1 (σ.2.2.trans (oneEmb _))

/-- The locations are programs over the alphabet. -/
theorem fits_rowSh (σ : ((alph u rdL).row N).Sh) : Fits u (rowSh u rdL N σ) :=
  shQ_fits (fun _ hk _ hm => List.mem_singleton.1 hm ▸ hk)
    (fun _ h a ha => h a (List.mem_singleton.1 ha).symm) σ.1 (σ.2.2.trans (oneEmb _))

/-- There are at most two locations. -/
theorem length_rowSh (σ : ((alph u rdL).row N).Sh) : (rowSh u rdL N σ).length ≤ 2 :=
  length_shQ_le (prog := fun k => [k]) (L := 1) (fun _ => le_rfl) σ.1 _

/-- **An ideal run of the locations of a shape on a row** applies the Kraus operator of its
outcome. -/
theorem run_rowSh (σ : ((alph u rdL).row N).Sh) (p : ((alph u rdL).row N).P σ) {r' : ℕ → F2}
    {M : Matrix (Fin (((alph u rdL).row N).ar σ) × Unit → F2)
      (Fin (((alph u rdL).row N).ar σ) × Unit → F2) ℂ}
    (h : MRun id (par σ.1 p) 0 (rowSh u rdL N σ) 0 0 r' M) :
    ∃ a : ℂ, M = a • lift (oneEmb _) (((alph u rdL).row N).gate σ p
      (labQ (fun k => [k]) (fun _ r => r 0) σ.1 (σ.2.2.trans (oneEmb _)) r')) := by
  obtain ⟨a, hM⟩ := run_shQ_single σ.1 (σ.2.2.trans (oneEmb _)) p h
  exact ⟨a, hM.trans (congrArg (a • ·) (lift_trans _ _ _))⟩

/-- The gadget table of a bare qubit, routed on the square grid, for gadgets on a row of blocks. -/
noncomputable def rowTable : Kit ((alph u rdL).row N) (alph u rdL) (Unit ⊕ Unit × Fin 3)
    (Fin (N * waitLen (planeD Unit N * 2) (Fintype.card (Unit ⊕ Unit × Fin 3))) → F2)
      (Unit × (Unit × Fin 3 → F2)) :=
  planeTable (A' := (alph u rdL).row N) rdL oneCode (fun f => f ())
    (fun _ _ _ h => congrArg rdL (congrFun
      (not_imp_comm.1 (Matrix.one_apply_ne (α := ℂ)) h) ()).symm)
    one_le_two (ecP := []) (fun _ h => nomatch h) (fits_rowSh u rdL N) (fun σ => par σ.1)
    (fun σ => labQ (fun k => [k]) (fun _ r => r 0) σ.1 (σ.2.2.trans (oneEmb _)))
    (fun _ => Nat.succ_pos _) N (fun σ => σ.2.1.isLt) (Fintype.equivFin Unit)
    (bs := fun _ c => (c.val, 0)) fun _ => conn_row

/-- **The gadget table that runs a location of a row of bare qubits between neighbours** (Gottesman,
Proposition 15.3), with the directions as labels. -/
noncomputable def rowKit : Kit ((alph u rdL).row N) ((alph u rdL).tag (Fin 4))
    (Unit ⊕ Unit × Fin 3)
    (Fin (N * waitLen (planeD Unit N * 2) (Fintype.card (Unit ⊕ Unit × Fin 3))) → F2)
      (Unit × (Unit × Fin 3 → F2)) :=
  (rowTable u rdL N).tag (exists_tag_placed_planeTable _ _ _ _ _ _ _ _ _ _ _ _ _ _).choose
    (exists_tag_placed_planeTable _ _ _ _ _ _ _ _ _ _ _ _ _ _).choose_spec.choose

/-- **The gadgets act on neighbours.** -/
theorem rowKit_placed : (rowKit u rdL N).Placed (fun _ c => (c.val, 0)) (dirBs (alph u rdL))
    (2 * Fintype.card Unit) 2 (cellSite (Fintype.equivFin Unit)) :=
  (exists_tag_placed_planeTable _ _ _ _ _ _ _ _ _ _ _ _ _ _).choose_spec.choose_spec

variable {N}

/-- **The gadgets are correct without faults.** -/
theorem rowKit_isFTF (hN : 1 ≤ N) (fr : ((alph u rdL).row N).Sh → Bool) :
    (rowKit u rdL N).IsFTF 0 fr := by
  refine IsFTF.tag (planeTable_isFTF (pass := fun _ _ => True) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN
    (fun r => ?_) (fun _ _ _ _ h => h) (fun {B} _ _ r F hF ρ _ M hM => ?_)
    (length_rowSh u rdL N) (fun σ q r s _ hs ρ _ r' M h => ?_)
    (Nat.zero_le _) fun s _ r' M h ρ => ?_)
  · change (1 : Matrix Unit Unit ℂ) = _
    rw [← diagonal_one]
    exact congrArg diagonal (funext fun _ => (ite_eq_left trivial).symm)
  · have h0 : (univ : Finset B) ×ˢ F = ∅ := by
      rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
      · rw [univ_eq_empty, empty_product]
      · have h1 := hF b
        rw [card_eq_zero.1 (show #F = 0 by omega), product_empty]
    rw [h0] at hM
    obtain ⟨c, rfl⟩ := hM.exists_eq_smul_one_of_empty
    rw [Matrix.smul_mul, Matrix.one_mul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨ρ, fun _ => trivial, 1,
      Set.mem_singleton _, (Matrix.mul_one _).symm⟩)
  · obtain rfl : s = 0 := by omega
    obtain ⟨a, rfl⟩ := run_rowSh u rdL N σ q h
    rw [Matrix.smul_mul, lift_mul_encCol_oneCode]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨ρ, fun _ => trivial, _,
      Set.mem_singleton _, rfl⟩)
  · cases h
    rw [Matrix.one_mul]
    have h1 : ∀ 𝓛 : Set (Matrix F2 F2 ℂ), 1 ∈ 𝓛 →
        enc1 oneCode ρ ∈ outs1 oneCode (fun _ _ => True) 0 𝓛 := fun 𝓛 h𝓛 =>
      Submodule.subset_span ⟨ρ, trivial, 1, h𝓛, (Matrix.mul_one _).symm⟩
    exact ⟨h1 _ (Set.mem_univ _), fun _ _ _ => h1 _ (Set.mem_singleton _)⟩

/-- **The magic state is prepared at most once in a gadget**, and only in its own gadget. -/
theorem rowKit_fragLocal :
    (rowKit u rdL N).FragLocal (fun σ => isInj σ.1) fun σ => isInj σ.1 := by
  have h1 : ∀ {V : Type} (k : MLoc V (Fin 2)), (∀ b, k ≠ .prepT b) → ∀ a, .prepT a ∉ [k] :=
    fun _ h a ha => h a (List.mem_singleton.1 ha).symm
  refine FragLocal.tag (planeTable_fragLocal _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ h => nomatch h)
    (fun σ hσ => prepT_notMem_shQ h1 σ.1 hσ _) fun σ => shQ_unique h1 (fun b i j a a' hi hj => ?_)
      σ.1 _)
  have h2 : ∀ {i : ℕ} {a}, ([MLoc.prepT b] : List (MLoc _ (Fin 2)))[i]? = some (.prepT a) →
      i = 0 := fun {i a} h => by
    by_contra h0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact nomatch h
  rw [h2 hi, h2 hj]

/-- **The gadgets run in time steps with every qubit in a location** (Gottesman,
Definition 10.1). -/
theorem rowKit_inTimeSteps (hN : 1 ≤ N) : (rowKit u rdL N).InTimeSteps id :=
  InTimeSteps.tag (planeTable_inTimeSteps _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN
    (length_rowSh u rdL N))

end One

end Kit

end HilbertMB
