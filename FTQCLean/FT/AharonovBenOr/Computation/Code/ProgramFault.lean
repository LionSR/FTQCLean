/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.SingleFault

/-!
# Register programs with one faulty gate

The pullback of observables through a register program and through its runs with exactly one faulty
gate, for programs in sequence, side by side, after a relabelling of the registers, and for
batches of programs, one for each row. In a batch the faulty gate belongs to one row.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B : Ports} {G : Alphabet Q} {T W X Y Z I J : Type}

namespace Program

variable {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z} {U : Layout Q T} {V : Layout Q W}

/-- A map of observables in the bases of two register layouts. -/
def see (L : Layout Q X) (M : Layout Q Y) (K : Pull Q L.ports M.ports) :
    Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun R := (K (R.submatrix M.unpack M.unpack)).submatrix L.unpack.symm L.unpack.symm
  map_add' _ _ := congrArg (fun R => R.submatrix L.unpack.symm L.unpack.symm) (K.map_add _ _)
  map_smul' _ _ := congrArg (fun R => R.submatrix L.unpack.symm L.unpack.symm) (K.map_smul _ _)

theorem see_apply (K : Pull Q L.ports M.ports) (R : Matrix Y Y ℂ) :
    see L M K R = (K (R.submatrix M.unpack M.unpack)).submatrix L.unpack.symm L.unpack.symm := rfl

/-- The pullback of observables through a program without faults. -/
def pull (P : Program G L M) : Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ := see L M P.net.ideal.adjoint.map

/-- The pullbacks of observables through the runs of a program with one faulty gate. -/
def Hit (P : Program G L M) (K : Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ) : Prop :=
  ∃ K', Net.Hit P.net K' ∧ K = see L M K'

/-- The operators of a program with an arbitrary operator at one fixed gate. -/
def Spot (P : Program G L M) (S : Set (Matrix Y X ℂ)) : Prop :=
  ∃ S', Net.Spot P.net S' ∧ S = {F | ∃ t ∈ S', F = t.submatrix M.unpack.symm L.unpack.symm}

theorem see_device [Fintype Y] (K : Device Q L.ports M.ports) (R : Matrix Y Y ℂ) :
    see L M K.adjoint.map R = ∑ i, ((K.op i).submatrix M.unpack.symm L.unpack.symm)ᴴ * R *
      (K.op i).submatrix M.unpack.symm L.unpack.symm := by
  rw [see_apply, pull_sum]
  ext x y
  simp only [Matrix.submatrix_apply, LinearMap.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [sandwich_apply]
  have h : (((K.op i)ᴴ * R.submatrix M.unpack M.unpack * K.op i).submatrix L.unpack.symm
      L.unpack.symm) = ((K.op i).submatrix M.unpack.symm L.unpack.symm)ᴴ * R *
        (K.op i).submatrix M.unpack.symm L.unpack.symm := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ M.unpack.symm, ← Matrix.submatrix_mul_equiv _ _ _
      M.unpack.symm, Matrix.submatrix_submatrix, Matrix.conjTranspose_submatrix]
    simp
  exact congrFun (congrFun h x) y

/-- The faultless pullback in terms of the faultless operators. -/
theorem pull_ops [Fintype Y] [DecidableEq X] (P : Program G L M) :
    ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix Y X ℂ), (∀ i, P.act 0 (K i)) ∧
      (∀ R, P.pull R = ∑ i, (K i)ᴴ * R * K i) ∧ ∑ i, (K i)ᴴ * K i = 1 := by
  classical
  refine ⟨P.net.ideal.Index, inferInstance,
    fun i => (P.net.ideal.op i).submatrix M.unpack.symm L.unpack.symm,
    fun i => ⟨_, ComputationCode.ideal_branch P.net i, rfl⟩, see_device _, ?_⟩
  have h := see_device (L := L) (M := M) P.net.ideal 1
  simp only [Matrix.mul_one] at h
  rw [← h, see_apply, Matrix.submatrix_one_equiv, pull_one _ P.net.ideal_tp,
    Matrix.submatrix_one_equiv]

/-- A pullback with one fault in terms of operators with a fault at one fixed gate. -/
theorem Hit.ops [Fintype Y] [DecidableEq X] {P : Program G L M}
    {K : Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ} (h : P.Hit K) :
    ∃ S, P.Spot S ∧ ∃ (ι : Type) (_ : Fintype ι) (F : ι → Matrix Y X ℂ), (∀ i, F i ∈ S) ∧
      (∀ R, K R = ∑ i, (F i)ᴴ * R * F i) ∧ ∑ i, (F i)ᴴ * F i = 1 := by
  classical
  obtain ⟨K', hk, rfl⟩ := h
  obtain ⟨S, D, hs, hd, rfl, hi⟩ := hk.spot
  refine ⟨_, ⟨S, hs, rfl⟩, D.Index, inferInstance,
    fun i => (D.op i).submatrix M.unpack.symm L.unpack.symm, fun i => ⟨_, hi i, rfl⟩,
    see_device _, ?_⟩
  have h := see_device (L := L) (M := M) D 1
  simp only [Matrix.mul_one] at h
  rw [← h, see_apply, Matrix.submatrix_one_equiv, pull_one _ hd, Matrix.submatrix_one_equiv]

theorem pull_one [DecidableEq Y] [DecidableEq X] (P : Program G L M) : P.pull 1 = 1 := by
  rw [pull, see_apply, Matrix.submatrix_one_equiv, Network.pull_one _ P.net.ideal_tp,
    Matrix.submatrix_one_equiv]

theorem Hit.one [DecidableEq Y] [DecidableEq X] {P : Program G L M}
    {K : Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ} (h : P.Hit K) : K 1 = 1 := by
  obtain ⟨K', hk, rfl⟩ := h
  rw [see_apply, Matrix.submatrix_one_equiv, hk.one, Matrix.submatrix_one_equiv]

/-- A program with one operator up to a factor, an isometry, pulls back by conjugation. -/
theorem Line.pull [Fintype Y] [DecidableEq X] {P : Program G L M}
    {F : Matrix Y X ℂ} (h : P.Line F) (hf : Fᴴ * F = 1) (R : Matrix Y Y ℂ) :
    P.pull R = Fᴴ * R * F := by
  classical
  obtain ⟨ι, _, K, hk, hr, h1⟩ := P.pull_ops
  choose z hz using fun i => h _ (hk i)
  rw [hr]
  have hs : ∀ S : Matrix Y Y ℂ, ∑ i, (K i)ᴴ * S * K i =
      (∑ i, star (z i) * z i) • (Fᴴ * S * F) := by
    intro S
    rw [Finset.sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [hz i, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
  rw [hs]
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
  · ext i
    exact isEmptyElim i
  have h2 := hs 1
  simp only [Matrix.mul_one] at h2
  rw [h1, hf] at h2
  have h3 := congrFun (congrFun h2 x) x
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
  rw [← h3, one_smul]

/-! ### Programs in sequence, side by side and with relabelled registers -/

theorem see_comp (K : Pull Q L.ports M.ports) (K' : Pull Q M.ports N.ports) (R : Matrix Z Z ℂ) :
    see L N (K.comp K') R = see L M K (see M N K' R) := by
  rw [see_apply, see_apply, see_apply, Matrix.submatrix_submatrix]
  have h : (M.unpack.symm ∘ M.unpack : Wire M.ports Q → _) = id :=
    funext M.unpack.symm_apply_apply
  rw [h, Matrix.submatrix_id_id]
  rfl

theorem pull_seq (P : Program G L M) (P' : Program G M N) (R : Matrix Z Z ℂ) :
    (P.seq P').pull R = P.pull (P'.pull R) := by
  rw [pull, pull, pull, ← see_comp]
  exact congrArg (fun K => see L N K R) (Net.ideal_seq _ _)

theorem Hit.seq {P : Program G L M} {P' : Program G M N}
    {K : Matrix Z Z ℂ →ₗ[ℂ] Matrix X X ℂ} (h : (P.seq P').Hit K) :
    (∃ F, P.Hit F ∧ ∀ R, K R = F (P'.pull R)) ∨ ∃ F, P'.Hit F ∧ ∀ R, K R = P.pull (F R) := by
  obtain ⟨_, ⟨F, hf, rfl⟩ | ⟨F, hf, rfl⟩, rfl⟩ := h
  · exact .inl ⟨_, ⟨F, hf, rfl⟩, see_comp _ _⟩
  exact .inr ⟨_, ⟨F, hf, rfl⟩, see_comp _ _⟩

theorem see_pair (K : Pull Q L.ports M.ports) (K' : Pull Q U.ports V.ports)
    (R : Matrix Y Y ℂ) (R' : Matrix W W ℂ) :
    see (L.pair U) (M.pair V) (pullPair K K') (R ⊗ₖ R') = see L M K R ⊗ₖ see U V K' R' := by
  have h := pullPair_apply K K' (R.submatrix M.unpack M.unpack) (R'.submatrix V.unpack V.unpack)
  exact congrArg (fun S : Act Q (L.pair U).ports (L.pair U).ports =>
    S.submatrix (L.pair U).unpack.symm (L.pair U).unpack.symm) h

theorem pull_par (P : Program G L M) (P' : Program G U V) (h : P.time = P'.time)
    (R : Matrix Y Y ℂ) (R' : Matrix W W ℂ) :
    (P.par P' h).pull (R ⊗ₖ R') = P.pull R ⊗ₖ P'.pull R' :=
  (congrArg (fun K => see (L.pair U) (M.pair V) K (R ⊗ₖ R')) (Net.ideal_par _ _)).trans
    (see_pair _ _ _ _)

theorem Hit.par {P : Program G L M} {P' : Program G U V} {h : P.time = P'.time}
    {K : Matrix (Y × W) (Y × W) ℂ →ₗ[ℂ] Matrix (X × T) (X × T) ℂ} (hk : (P.par P' h).Hit K) :
    (∃ F, P.Hit F ∧ ∀ R R', K (R ⊗ₖ R') = F R ⊗ₖ P'.pull R') ∨
      ∃ F, P'.Hit F ∧ ∀ R R', K (R ⊗ₖ R') = P.pull R ⊗ₖ F R' := by
  obtain ⟨_, ⟨F, hf, rfl⟩ | ⟨F, hf, rfl⟩, rfl⟩ := hk
  · exact .inl ⟨_, ⟨F, hf, rfl⟩, see_pair _ _⟩
  exact .inr ⟨_, ⟨F, hf, rfl⟩, see_pair _ _⟩

theorem see_route (i : Wiring U L) (o : Wiring V M) (K : Pull Q L.ports M.ports)
    (R : Matrix W W ℂ) :
    see U V (realign i.ports.symm o.ports.symm K) R =
      (see L M K (R.submatrix o.basis.symm o.basis.symm)).submatrix i.basis i.basis := by
  have ho : R.submatrix V.unpack V.unpack = rename o.ports.symm o.ports.symm
      ((R.submatrix o.basis.symm o.basis.symm).submatrix M.unpack M.unpack) := by
    ext x y
    have hz (z : Wire V.ports Q) :
        o.basis.symm (M.unpack (move Q o.ports.symm z)) = V.unpack z := by
      have := o.move_eq (V.unpack z)
      rw [Equiv.symm_apply_apply] at this
      rw [this, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    change R _ _ = R (o.basis.symm (M.unpack (move Q o.ports.symm x)))
      (o.basis.symm (M.unpack (move Q o.ports.symm y)))
    rw [hz, hz]
  rw [see_apply, ho, realign_eq]
  ext x y
  change K _ (move Q i.ports.symm (U.unpack.symm x)) (move Q i.ports.symm (U.unpack.symm y)) = _
  rw [i.move_eq, i.move_eq]
  rfl

theorem pull_route (P : Program G L M) (i : Wiring U L) (o : Wiring V M) (R : Matrix W W ℂ) :
    (P.route i o).pull R =
      (P.pull (R.submatrix o.basis.symm o.basis.symm)).submatrix i.basis i.basis :=
  (congrArg (fun K => see U V K R) (Net.ideal_ports _ _ _)).trans (see_route i o _ R)

theorem Hit.route {P : Program G L M} {i : Wiring U L} {o : Wiring V M}
    {K : Matrix W W ℂ →ₗ[ℂ] Matrix T T ℂ} (h : (P.route i o).Hit K) :
    ∃ F, P.Hit F ∧ ∀ R,
      K R = (F (R.submatrix o.basis.symm o.basis.symm)).submatrix i.basis i.basis := by
  obtain ⟨_, ⟨F, hf, rfl⟩, rfl⟩ := h
  exact ⟨_, ⟨F, hf, rfl⟩, see_route i o _⟩

/-! ### The same rules for the operators -/

theorem Spot.seq [Fintype Y] {P : Program G L M} {P' : Program G M N} {S : Set (Matrix Z X ℂ)}
    (h : (P.seq P').Spot S) :
    (∃ S', P.Spot S' ∧ ∀ F ∈ S, ∃ a ∈ S', ∃ b, P'.act 0 b ∧ F = b * a) ∨
      ∃ S', P'.Spot S' ∧ ∀ F ∈ S, ∃ b ∈ S', ∃ a, P.act 0 a ∧ F = b * a := by
  obtain ⟨_, ⟨S', hs, rfl⟩ | ⟨S', hs, rfl⟩, rfl⟩ := h
  · refine .inl ⟨_, ⟨S', hs, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by rw [Matrix.submatrix_mul_equiv]⟩
  refine .inr ⟨_, ⟨S', hs, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by rw [Matrix.submatrix_mul_equiv]⟩

theorem Spot.par {P : Program G L M} {P' : Program G U V} {h : P.time = P'.time}
    {S : Set (Matrix (Y × W) (X × T) ℂ)} (hs : (P.par P' h).Spot S) :
    (∃ S', P.Spot S' ∧ ∀ F ∈ S, ∃ a ∈ S', ∃ b, P'.act 0 b ∧ F = a ⊗ₖ b) ∨
      ∃ S', P'.Spot S' ∧ ∀ F ∈ S, ∃ b ∈ S', ∃ a, P.act 0 a ∧ F = a ⊗ₖ b := by
  obtain ⟨_, ⟨S', hs, rfl⟩ | ⟨S', hs, rfl⟩, rfl⟩ := hs
  · refine .inl ⟨_, ⟨S', hs, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  refine .inr ⟨_, ⟨S', hs, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩

theorem Spot.route {P : Program G L M} {i : Wiring U L} {o : Wiring V M}
    {S : Set (Matrix W T ℂ)} (h : (P.route i o).Spot S) :
    ∃ S', P.Spot S' ∧ ∀ F ∈ S, ∃ a ∈ S', F = a.submatrix o.basis i.basis := by
  obtain ⟨_, ⟨S', hs, rfl⟩, rfl⟩ := h
  refine ⟨_, ⟨S', hs, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
  ext x y
  simp only [rename, Matrix.submatrix_apply, Wiring.move_eq]

/-! ### Batches -/

section Batch

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {t : ℕ}

namespace Batch

/-- Observables on the rows pull back row by row, and a fault affects one row. -/
structure Local {P : I → Program G L M} (b : Batch P t) : Prop where
  pull : ∀ x : I → Matrix Y Y ℂ,
    b.program.pull (Matrix.piKronecker x) = Matrix.piKronecker fun i => (P i).pull (x i)
  hit : ∀ K, b.program.Hit K → ∃ j F, (P j).Hit F ∧ ∀ x : I → Matrix Y Y ℂ,
    K (Matrix.piKronecker x) = Matrix.piKronecker fun i => if i = j then F (x i) else (P i).pull (x
        i)
  spot : ∀ S, b.program.Spot S → ∃ j S', (P j).Spot S' ∧ ∀ F ∈ S, ∃ a : I → Matrix Y X ℂ,
    (∀ i, i ≠ j → (P i).act 0 (a i)) ∧ a j ∈ S' ∧ F = Matrix.piKronecker a

theorem single_local (P : Unit → Program G L M) (ht : ∀ i, (P i).time = t) :
    (single P ht).Local where
  pull x := by
    refine (pull_route _ _ _ _).trans ?_
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.piKronecker_apply, Fintype.prod_unique]
    refine congrArg (fun R => (P ()).pull R (a ()) (b ())) ?_
    ext c d
    simp only [Matrix.submatrix_apply, Matrix.piKronecker_apply, Fintype.prod_unique]
    rfl
  hit K hk := by
    obtain ⟨F, hf, hr⟩ := hk.route
    refine ⟨(), F, hf, fun x => ?_⟩
    rw [hr]
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.piKronecker_apply, Fintype.prod_unique, ite_true]
    refine congrArg (fun R => F R (a ()) (b ())) ?_
    ext c d
    simp only [Matrix.submatrix_apply, Matrix.piKronecker_apply, Fintype.prod_unique]
    rfl
  spot S hs := by
    obtain ⟨S', hs', h⟩ := hs.route
    refine ⟨(), S', hs', fun F hF => ?_⟩
    obtain ⟨a, ha, rfl⟩ := h F hF
    refine ⟨fun _ => a, fun i hi => (hi rfl).elim, ha, ?_⟩
    ext x y
    rw [Matrix.piKronecker_apply, Fintype.prod_unique]
    rfl

theorem append_tensor (x : I ⊕ J → Matrix Y X ℂ) :
    (Matrix.piKronecker x).submatrix (Wiring.append I J M).basis.symm (Wiring.append I J
        L).basis.symm =
      Matrix.piKronecker (fun i => x (.inl i)) ⊗ₖ Matrix.piKronecker fun j => x (.inr j) := by
  ext a b
  rw [Matrix.submatrix_apply, Matrix.piKronecker_apply, Fintype.prod_sum_type]
  rfl

theorem append_join (x : I ⊕ J → Matrix Y X ℂ) :
    (Matrix.piKronecker (fun i => x (.inl i)) ⊗ₖ Matrix.piKronecker fun j => x (.inr j)).submatrix
      (Wiring.append I J M).basis (Wiring.append I J L).basis = Matrix.piKronecker x := by
  ext a b
  rw [Matrix.piKronecker_apply, Fintype.prod_sum_type]
  rfl

theorem Local.pair {P : I ⊕ J → Program G L M} {u : Batch (fun i => P (.inl i)) t}
    {v : Batch (fun j => P (.inr j)) t} (hu : u.Local) (hv : v.Local) : (pair P u v).Local where
  pull x := by
    refine (pull_route _ _ _ _).trans ?_
    rw [append_tensor, pull_par, hu.pull, hv.pull]
    exact append_join fun i => (P i).pull (x i)
  hit K hk := by
    obtain ⟨F, hf, hr⟩ := hk.route
    rcases hf.par with ⟨F', hf', h⟩ | ⟨F', hf', h⟩
    · obtain ⟨j, E, he, hj⟩ := hu.hit _ hf'
      refine ⟨.inl j, E, he, fun x => ?_⟩
      rw [hr, append_tensor, h, hj, hv.pull]
      refine Eq.trans ?_ (append_join (L := L) (M := L) fun k =>
        if k = .inl j then E (x k) else (P k).pull (x k))
      simp
    obtain ⟨j, E, he, hj⟩ := hv.hit _ hf'
    refine ⟨.inr j, E, he, fun x => ?_⟩
    rw [hr, append_tensor, h, hj, hu.pull]
    refine Eq.trans ?_ (append_join (L := L) (M := L) fun k =>
      if k = .inr j then E (x k) else (P k).pull (x k))
    simp
  spot S hs := by
    obtain ⟨S₁, hs₁, h₁⟩ := hs.route
    rcases hs₁.par with ⟨S₂, hs₂, h₂⟩ | ⟨S₂, hs₂, h₂⟩
    · obtain ⟨j, S₃, hs₃, h₃⟩ := hu.spot _ hs₂
      refine ⟨.inl j, S₃, hs₃, fun F hF => ?_⟩
      obtain ⟨_, ha, rfl⟩ := h₁ F hF
      obtain ⟨_, hb, _, hc, rfl⟩ := h₂ _ ha
      obtain ⟨a, ha', haj, rfl⟩ := h₃ _ hb
      obtain ⟨c, hc', rfl⟩ := v.quiet hc
      refine ⟨Sum.elim a c, ?_, haj, append_join (L := L) (M := M) (Sum.elim a c)⟩
      rintro (i | i) hi
      · exact ha' i fun h => hi (congrArg _ h)
      exact hc' i
    obtain ⟨j, S₃, hs₃, h₃⟩ := hv.spot _ hs₂
    refine ⟨.inr j, S₃, hs₃, fun F hF => ?_⟩
    obtain ⟨_, ha, rfl⟩ := h₁ F hF
    obtain ⟨_, hb, _, hc, rfl⟩ := h₂ _ ha
    obtain ⟨a, ha', haj, rfl⟩ := h₃ _ hb
    obtain ⟨c, hc', rfl⟩ := u.quiet hc
    refine ⟨Sum.elim c a, ?_, haj, append_join (L := L) (M := M) (Sum.elim c a)⟩
    rintro (i | i) hi
    · exact hc' i
    exact ha' i fun h => hi (congrArg _ h)

theorem reindex_tensor (e : I ≃ J) (x : I → Matrix Y X ℂ) :
    (Matrix.piKronecker x).submatrix (Wiring.reindex e M).basis.symm (Wiring.reindex e L).basis.symm
        =
      Matrix.piKronecker fun j => x (e.symm j) := by
  ext a b
  rw [Matrix.submatrix_apply, Matrix.piKronecker_apply, Matrix.piKronecker_apply, ← Equiv.prod_comp
      e]
  refine prod_congr rfl fun i _ => ?_
  rw [Equiv.symm_apply_apply]
  rfl

theorem reindex_join (e : I ≃ J) (x : I → Matrix Y X ℂ) :
    (Matrix.piKronecker fun j => x (e.symm j)).submatrix (Wiring.reindex e M).basis
      (Wiring.reindex e L).basis = Matrix.piKronecker x := by
  rw [← reindex_tensor (L := L) (M := M), Matrix.submatrix_submatrix]
  ext a b
  simp only [Matrix.submatrix_apply, Function.comp, Equiv.symm_apply_apply]

theorem Local.changeOrder {P : I → Program G L M} (e : I ≃ J)
    {u : Batch (fun j => P (e.symm j)) t} (hu : u.Local) : (changeOrder P e u).Local where
  pull x := by
    refine (pull_route _ _ _ _).trans ?_
    rw [reindex_tensor, hu.pull]
    exact reindex_join e fun i => (P i).pull (x i)
  hit K hk := by
    obtain ⟨F, hf, hr⟩ := hk.route
    obtain ⟨j, E, he, hj⟩ := hu.hit _ hf
    refine ⟨e.symm j, E, he, fun x => ?_⟩
    rw [hr, reindex_tensor, hj]
    refine Eq.trans ?_ (reindex_join (L := L) (M := L) e fun i =>
      if i = e.symm j then E (x i) else (P i).pull (x i))
    simp only [EmbeddingLike.apply_eq_iff_eq]
  spot S hs := by
    obtain ⟨S₁, hs₁, h₁⟩ := hs.route
    obtain ⟨j, S₂, hs₂, h₂⟩ := hu.spot _ hs₁
    refine ⟨e.symm j, S₂, hs₂, fun F hF => ?_⟩
    obtain ⟨_, ha', rfl⟩ := h₁ F hF
    obtain ⟨a, ha, haj, rfl⟩ := h₂ _ ha'
    refine ⟨fun i => a (e i), fun i hi => ?_, ?_, ?_⟩
    · have := ha (e i) fun h => hi (by rw [← h, Equiv.symm_apply_apply])
      rwa [Equiv.symm_apply_apply] at this
    · change a (e (e.symm j)) ∈ S₂
      rwa [Equiv.apply_symm_apply]
    rw [← reindex_join (L := L) (M := M) e]
    simp only [Equiv.apply_symm_apply]

theorem stripes_local : ∀ (n : ℕ) (P : stripe n → Program G L M) (h : ∀ i, (P i).time = t),
    (stripes n P h).Local
  | 0, P, h => single_local P h
  | n + 1, P, h => Local.pair (I := stripe n) (J := Unit)
      (stripes_local n (fun i => P (.inl i)) fun i => h (.inl i)) (single_local _ _)

theorem assemble_local [Nonempty I] (P : I → Program G L M) (ht : ∀ i, (P i).time = t) :
    (assemble P ht).Local := by
  let : Nonempty (Ports.of I).Carrier := inferInstanceAs (Nonempty I)
  exact Local.changeOrder (stripeOrder (Ports.of I)) (stripes_local _ _ _)

end Batch

end Batch

end Program

end

end FTQCLean.AharonovBenOr.Network
