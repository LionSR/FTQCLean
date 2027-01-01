/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.IndependentOps

/-!
# Independent noise on a circuit over any alphabet: the outcome distribution

Gottesman, Section 15.8.2: in the independent error model every location performs a quantum
operation of its own, and the outcomes of the measurements steer the later locations. This file
defines the outcome distribution of such a noisy circuit, as a realization of the circuit with a
classical memory (`HilbertExRec.CMCircuit.Realization`) in which every location is faulty, and
proves that the purified noisy circuit of `KitIndependentOps` has this outcome distribution.

## Main definitions

* `Kit.ACircuit.noisy`: **the noisy circuit**, a location after the other with its channel.

## Main statements

* `Kit.ACircuit.outDistQ_chanV`: **the purification has the outcome distribution of the noisy
  circuit** (Gottesman, eqs. (15.33), (15.34)); it may purify another Kraus representation of the
  channels.
* `Kit.ACircuit.norm_cutT_noisyOp`: the purified noisy circuit preserves the norm of the states with
  blank cells, also with a unitary operator between two locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, eqs. (15.31)-(15.34).
-/

open Finset Matrix
open scoped InnerProductSpace ComplexOrder Kronecker

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianModel DiamondKraus HilbertExRec

namespace Kit

/-! ### Operators on some of the systems -/

section Lift

variable {Lb α β : Type} [Fintype Lb] [DecidableEq Lb] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

/-- Placement along an embedding is the operator of the cell of its systems. -/
theorem lift_eq_op (ι : α ↪ β) (N : Matrix (α → Lb) (α → Lb) ℂ) :
    lift ι N = (placeCell ι).op fun _ => N :=
  Matrix.ext_of_mulVec_single fun q => funext fun σ => by
    rw [lift_mulVec, Cell.op_mulVec]
    rfl

/-- The entries of the conjugation by a placed operator. -/
theorem lift_conj_apply (ι : α ↪ β) (N : Matrix (α → Lb) (α → Lb) ℂ)
    (ρ : Matrix (β → Lb) (β → Lb) ℂ) (σ τ : β → Lb) : (lift ι N * ρ * (lift ι N)ᴴ) σ τ =
      (N * (Matrix.of fun y y' => ρ (Function.extend ι y σ) (Function.extend ι y' τ)) * Nᴴ)
        (σ ∘ ι) (τ ∘ ι) := by
  have h1 : ∀ (R : Matrix (β → Lb) (β → Lb) ℂ) s q, (lift ι N * R) s q =
      ∑ y, N (s ∘ ι) y * R (Function.extend ι y s) q := fun R s q =>
    lift_mulVec ι N (fun r => R r q) s
  have h2 : (lift ι N * ρ * (lift ι N)ᴴ) σ τ = star ((lift ι N * (lift ι N * ρ)ᴴ) τ σ) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h2, h1, star_sum, Matrix.mul_apply]
  refine sum_congr rfl fun y' _ => ?_
  rw [star_mul', conjTranspose_apply, star_star, h1, conjTranspose_apply, mul_comm]
  rfl

/-- Two families of operators with the same conjugation action have the same conjugation action when
they are placed on some of the systems. -/
theorem sum_lift_conj {J J' : Type} [Fintype J] [Fintype J'] (ι : α ↪ β)
    {E : J → Matrix (α → Lb) (α → Lb) ℂ} {E' : J' → Matrix (α → Lb) (α → Lb) ℂ}
    (h : ∀ X, ∑ a, E a * X * (E a)ᴴ = ∑ a, E' a * X * (E' a)ᴴ) (ρ : Matrix (β → Lb) (β → Lb) ℂ) :
    ∑ a, lift ι (E a) * ρ * (lift ι (E a))ᴴ = ∑ a, lift ι (E' a) * ρ * (lift ι (E' a))ᴴ := by
  ext σ τ
  simp only [Matrix.sum_apply, lift_conj_apply]
  have h1 := congrFun (congrFun (h (Matrix.of fun y y' =>
    ρ (Function.extend ι y σ) (Function.extend ι y' τ))) (σ ∘ ι)) (τ ∘ ι)
  rwa [Matrix.sum_apply, Matrix.sum_apply] at h1

end Lift

/-! ### Sums over records -/

section Records

/-- A sum over the records of a function of the cell `i` and the record with this cell blank. -/
theorem sum_update_blank {ι : Type} [Fintype ι] [DecidableEq ι] {O : ι → Type}
    [∀ i, Fintype (O i)] [∀ i, DecidableEq (O i)] {E : Type*} [AddCommMonoid E] (i : ι) (b : O i)
    (F : O i → (∀ i, O i) → E) : ∑ o : ∀ i, O i, F (o i) (Function.update o i b) =
      ∑ v, ∑ o with o i = b, F v o := by
  rw [← sum_product']
  refine sum_nbij' (fun o => (o i, Function.update o i b)) (fun p => Function.update p.2 i p.1)
    (fun o _ => ?_) (fun _ _ => mem_univ _) (fun o _ => ?_) (fun p hp => ?_) fun _ _ => rfl
  · exact mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, Function.update_self _ _ _⟩⟩
  · rw [Function.update_idem, Function.update_eq_self]
  · have h := (mem_filter.1 (mem_product.1 hp).2).2
    refine Prod.ext (Function.update_self _ _ _) ?_
    change Function.update (Function.update p.2 i p.1) i b = p.2
    rw [Function.update_idem, ← h, Function.update_eq_self]

/-- One step of the states of the memory `m`, each a sum over the records that lead to `m`. -/
theorem sum_branch {X M V R : Type} [Fintype X] [Fintype M] [DecidableEq M] [Fintype V] [Fintype R]
    (J : M → Type) [∀ m, Fintype (J m)] (E : ∀ m, J m → V → Matrix X X ℂ) (r : R → M)
    (u : M → V → M) (g : R → Matrix X X ℂ) (m' : M) :
    ∑ m, ∑ k : J m × V, (if u m k.2 = m' then
      E m k.1 k.2 * (∑ o with r o = m, g o) * (E m k.1 k.2)ᴴ else 0) =
      ∑ v, ∑ o, if u (r o) v = m' then ∑ a, E (r o) a v * g o * (E (r o) a v)ᴴ else 0 := by
  have h1 : ∀ v, (∑ o, if u (r o) v = m' then ∑ a, E (r o) a v * g o * (E (r o) a v)ᴴ else 0) =
      ∑ m, ∑ o with r o = m, if u m v = m' then ∑ a, E m a v * g o * (E m a v)ᴴ else 0 := by
    intro v
    rw [← sum_fiberwise univ r]
    refine sum_congr rfl fun m _ => sum_congr rfl fun o ho => ?_
    obtain rfl := (mem_filter.1 ho).2
    rfl
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun v _ => ?_
  split_ifs
  · simp only [Matrix.mul_sum, Matrix.sum_mul]
    exact sum_comm
  · simp

end Records

namespace ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M] {C : ACircuit A n B M Out}

/-! ### The noisy circuit -/

omit [Fintype M] [DecidableEq M] in
/-- The instrument of a noisy location on the systems of the circuit, for the memory `m`. -/
noncomputable def chanK (T : C.Chans) (i : Fin (n + 2)) (m : M) : KFam (B → Lb) :=
  ⟨(T i m).Index × A.O (C.prog.sh i),
    fun k => lift (C.prog.pos i) (outcomeOp (T i m) k.1 k.2)⟩

omit [Fintype M] [DecidableEq M] in
theorem isTP_chanK {T : C.Chans} {i : Fin (n + 2)} {m : M} (hT : (T i m).IsTP) :
    (chanK T i m).IsTP := by
  change ∑ k : (T i m).Index × A.O (C.prog.sh i),
    (lift (C.prog.pos i) (outcomeOp (T i m) k.1 k.2))ᴴ *
      lift (C.prog.pos i) (outcomeOp (T i m) k.1 k.2) = 1
  simp only [lift_conjTranspose, ← lift_mul, ← lift_sum]
  rw [Fintype.sum_prod_type, sum_outcomeOp_conj hT, lift_one]

/-- **The noisy circuit with independent noise** (Gottesman, Section 15.8.2, eq. (15.31)): every
location performs its channel, chosen by the classical memory, on its systems, and the classical
computer updates the memory from the recorded outcome without error. -/
noncomputable def noisy (T : C.Chans) (hT : ∀ i m, (T i m).IsTP) :
    C.cm.Realization Unit univ where
  Mr := M
  proj := id
  mr0 := C.m0
  proj_mr0 := rfl
  env := 1
  env_psd := PosSemidef.one
  env_trace := by simp
  loc i := ⟨fun m => (chanK T i m).extOne, fun m k => C.prog.upd i m (A.vis _ k.2)⟩
  loc_tp i m := (KFam.idealOn_extOne _).isTP (isTP_chanK (hT i m))
  outc _ _ k := k.2
  proj_nxt _ _ _ := rfl
  loc_ideal j hj := absurd (mem_univ j) hj

/-! ### The reduced states of the purification -/

section Gram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [Fintype M] [DecidableEq M] in
/-- The unnormalized state of the systems for the record `o` in the cells, with the environment
discarded. -/
noncomputable def gram (Ψ : StateSp (C.Rec × (B → Lb)) H) (o : C.Rec) :
    Matrix (B → Lb) (B → Lb) ℂ :=
  Matrix.of fun q q' => ⟪Ψ (o, q'), Ψ (o, q)⟫_ℂ

omit [Fintype M] [DecidableEq M] in
theorem gram_diag (Ψ : StateSp (C.Rec × (B → Lb)) H) (o : C.Rec) (q : B → Lb) :
    (gram Ψ o q q).re = ‖Ψ (o, q)‖ ^ 2 := by
  rw [gram, of_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

end Gram

variable (T : C.Chans) (b : C.Rec)

/-- **The reduced state after a purified location**: the operators of the label `a` and the outcome
in the cell act on the state with the cell blank, and the label is discarded. -/
theorem gram_purOp (i : Fin (n + 2))
    (X : ∀ m, (T i m).Index → A.O (C.prog.sh i) → Matrix (C.LocY i) (C.LocY i) ℂ)
    (Ψ : StateSp (C.Rec × (B → Lb)) (Bath T.Lab)) (o : C.Rec) :
    gram (purOp T b i X Ψ) o = ∑ a, lift (C.prog.pos i) (X (C.runMem o i) a (o i)) *
      gram Ψ (Function.update o i (b i)) *
        (lift (C.prog.pos i) (X (C.runMem o i) a (o i)))ᴴ := by
  classical
  have hv : ∀ q, purOp T b i X Ψ (o, q) = ∑ e : Σ m, (T i m).Index, bathS (⟨i, e⟩ : T.Lab)
      (if C.runMem o i = e.1 then ∑ q', lift (C.prog.pos i) (X e.1 e.2 (o i)) q q' •
        Ψ (Function.update o i (b i), q') else 0) := by
    intro q
    rw [purOp, sum_matB_apply (S := fun e : Σ m, (T i m).Index => bathS (⟨i, e⟩ : T.Lab))]
    refine sum_congr rfl fun e _ => congrArg _ ?_
    rw [Cell.sum_op_smul]
    change ∑ y : C.LocSp i, (if C.runMem (C.earlier Fin.val b i o) i = e.1 then
      writeOp (b i) (X e.1 e.2) else 0) (o i, q ∘ C.prog.pos i) y •
        Ψ (Function.update o i y.1, Function.extend (C.prog.pos i) y.2 q) = _
    rw [runMem_earlier]
    split_ifs with hm
    · rw [Fintype.sum_prod_type, sum_eq_single (b i) (fun v _ hv => sum_eq_zero fun y _ => ?_)
        (by simp), lift_eq_op, Cell.sum_op_smul]
      · exact sum_congr rfl fun y _ => congrArg (· • _) (ite_eq_left rfl)
      · exact (congrArg (· • _) (ite_eq_right hv)).trans (zero_smul _ _)
    · exact sum_eq_zero fun y _ => zero_smul _ _
  ext q q'
  rw [gram, of_apply, hv, hv, inner_sum_isometry (bathS_lab_orth T i), Fintype.sum_sigma,
    sum_eq_single (C.runMem o i) (fun m _ hm => sum_eq_zero fun a _ => ?_) (by simp),
    Matrix.sum_apply]
  · refine sum_congr rfl fun a _ => ?_
    rw [ite_eq_left rfl, ite_eq_left rfl, inner_sum_smul_sum_smul]
    simp only [Matrix.mul_apply, sum_mul, conjTranspose_apply, gram, of_apply]
    exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by ring
  · rw [ite_eq_right (Ne.symm hm), inner_zero_left]

omit [Fintype M] [DecidableEq M] in
/-- The map of a noisy location on the systems of the circuit, for the memory `m` and the outcome
`v`. -/
noncomputable def locMap (i : Fin (n + 2)) (m : M) (v : A.O (C.prog.sh i))
    (R : Matrix (B → Lb) (B → Lb) ℂ) : Matrix (B → Lb) (B → Lb) ℂ :=
  ∑ a, lift (C.prog.pos i) (outcomeOp (T i m) a v) * R *
    (lift (C.prog.pos i) (outcomeOp (T i m) a v))ᴴ

omit [Fintype M] [DecidableEq M] in
theorem locMap_zero (i : Fin (n + 2)) (m : M) (v : A.O (C.prog.sh i)) :
    locMap T i m v 0 = 0 :=
  sum_eq_zero fun _ _ => by rw [Matrix.mul_zero, Matrix.zero_mul]

omit [Fintype M] [DecidableEq M] in
/-- A noisy location preserves the trace. -/
theorem sum_trace_locMap {i : Fin (n + 2)} {m : M} (hT : (T i m).IsTP)
    (R : Matrix (B → Lb) (B → Lb) ℂ) : ∑ v, (locMap T i m v R).trace = R.trace := by
  have h2 : ∑ k : (T i m).Index × A.O (C.prog.sh i),
      (lift (C.prog.pos i) (outcomeOp (T i m) k.1 k.2))ᴴ *
        lift (C.prog.pos i) (outcomeOp (T i m) k.1 k.2) = 1 := isTP_chanK hT
  calc ∑ v, (locMap T i m v R).trace
      = ∑ k : (T i m).Index × A.O (C.prog.sh i),
          ((lift (C.prog.pos i) (outcomeOp (T i m) k.1 k.2))ᴴ *
            lift (C.prog.pos i) (outcomeOp (T i m) k.1 k.2) * R).trace := by
        refine Eq.trans (sum_congr rfl fun v _ => ?_) (Fintype.sum_prod_type_right _).symm
        rw [locMap, trace_sum]
        exact sum_congr rfl fun a _ => trace_mul_cycle _ _ _
    _ = R.trace := by rw [← trace_sum, ← Matrix.sum_mul, h2, Matrix.one_mul]

/-- The reduced state after a noisy location, as a function of its outcome and of the record with
its cell blank. -/
theorem gram_noisyOp (i : Fin (n + 2)) (Ψ : StateSp (C.Rec × (B → Lb)) (Bath T.Lab)) (o : C.Rec) :
    gram (noisyOp T b i Ψ) o = locMap T i (C.runMem (Function.update o i (b i)) i) (o i)
      (gram Ψ (Function.update o i (b i))) := by
  have h : C.runMem (Function.update o i (b i)) i = C.runMem o i :=
    C.runMem_congr fun j hj => Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hj)) _ _
  rw [h, noisyOp, gram_purOp]
  rfl

omit [Fintype M] [DecidableEq M] in
/-- The norm of a state is the total trace of its reduced states. -/
theorem norm_sq_eq_sum_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ψ : StateSp (C.Rec × (B → Lb)) H) : ‖Ψ‖ ^ 2 = ∑ o, (gram Ψ o).trace.re := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  rw [Matrix.trace, Complex.re_sum]
  exact sum_congr rfl fun q _ => (gram_diag Ψ o q).symm

/-- **A purified location preserves the norm** of the states with its cell blank. -/
theorem norm_noisyOp {i : Fin (n + 2)} (hT : ∀ m, (T i m).IsTP)
    {Ψ : StateSp (C.Rec × (B → Lb)) (Bath T.Lab)} (h : ∀ o, o i ≠ b i → ∀ q, Ψ (o, q) = 0) :
    ‖noisyOp T b i Ψ‖ = ‖Ψ‖ := by
  have h0 : ∀ o, o i ≠ b i → gram Ψ o = 0 := fun o ho => by
    ext q q'
    rw [gram, of_apply, h o ho, h o ho, inner_zero_left]
    rfl
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq_sum_gram, norm_sq_eq_sum_gram]
  have h1 : ∑ o : C.Rec with o i = b i, (gram Ψ o).trace.re = ∑ o : C.Rec, (gram Ψ o).trace.re :=
    sum_filter_of_ne fun o _ ho => by
      by_contra ho'
      exact ho (by rw [h0 o ho', trace_zero, Complex.zero_re])
  have h2 := sum_update_blank i (b i) fun v (o : C.Rec) =>
    (locMap T i (C.runMem o i) v (gram Ψ o)).trace.re
  have h3 : ∑ o, (gram (noisyOp T b i Ψ) o).trace.re = ∑ o : C.Rec,
      (locMap T i (C.runMem (Function.update o i (b i)) i) (o i)
        (gram Ψ (Function.update o i (b i)))).trace.re :=
    sum_congr rfl fun o _ => by rw [gram_noisyOp]
  have h4 : ∀ o : C.Rec, ∑ v, (locMap T i (C.runMem o i) v (gram Ψ o)).trace.re =
      (gram Ψ o).trace.re := fun o => by
    rw [← Complex.re_sum, sum_trace_locMap T (hT _)]
  rw [← h1, h3, h2, sum_comm]
  exact sum_congr rfl fun o _ => h4 o

/-- The purified locations of a list preserve the norm of the states with blank cells. -/
theorem norm_prod_noisyOp (hT : ∀ i m, (T i m).IsTP) (post : List (Fin (n + 2))) :
    ∀ l pre : List (Fin (n + 2)), pre ++ (l ++ post) = List.finRange (n + 2) →
      ∀ Ψ ∈ tensSp (Bath T.Lab) (C.ampR b (fun _ _ => ⊤) (l ++ post)),
        ((l.map (noisyOp T b)).reverse.prod) Ψ ∈
            tensSp (Bath T.Lab) (C.ampR b (fun _ _ => ⊤) post) ∧
          ‖((l.map (noisyOp T b)).reverse.prod) Ψ‖ = ‖Ψ‖
  | [], _, _, _, hΨ => ⟨hΨ, rfl⟩
  | i :: l, pre, hl, Ψ, hΨ => by
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    have h1 : noisyOp T b i Ψ ∈ tensSp (Bath T.Lab) (C.ampR b (fun _ _ => ⊤) (l ++ post)) :=
      purOp_mem_tensSp (F := True) hl (fun _ _ _ => rfl) (fun _ _ _ _ _ => Submodule.mem_top)
        (fun m a o => by rw [locSp_of_fault trivial]; exact Submodule.mem_top) hΨ
    have h2 := norm_prod_noisyOp hT post l (pre ++ [i])
      (by rw [List.append_assoc]; exact hl) _ h1
    exact ⟨h2.1, h2.2.trans (norm_noisyOp T b (hT i) fun o ho q =>
      eq_zero_of_mem_ampR hΨ List.mem_cons_self ho q)⟩

/-- **The purified noisy circuit preserves the norm** of the states with blank cells, also with a
unitary operator `U` inserted before the location `k`. -/
theorem norm_cutT_noisyOp (hT : ∀ i m, (T i m).IsTP) (k : ℕ) {U : Matrix (B → Lb) (B → Lb) ℂ}
    (hU : Uᴴ * U = 1) (Ψ : StateSp (B → Lb) (Bath T.Lab)) :
    ‖cutT k (noisyOp T b) (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1)
      (HamNoise.blankI b _ Ψ)‖ = ‖Ψ‖ := by
  have hl := List.take_append_drop k (List.finRange (n + 2))
  have h0 : HamNoise.blankI b _ Ψ ∈ tensSp (Bath T.Lab) (C.ampR b (fun _ _ => ⊤)
      ((List.finRange (n + 2)).take k ++ (List.finRange (n + 2)).drop k)) := by
    rw [hl]
    exact tensSp_mono (fun ξ hξ o => ⟨(hξ o).1, fun _ _ => Submodule.mem_top⟩)
      (HamNoise.blankI_mem_tensSp b Ψ ∅)
  obtain ⟨h1, h2⟩ := norm_prod_noisyOp T b hT _ _ [] hl _ h0
  have h3 := matB_one_kronecker_mem_tensSp (R' := fun _ _ => ⊤) (U := U)
    (fun _ _ _ _ _ => Submodule.mem_top) h1
  obtain ⟨-, h4⟩ := norm_prod_noisyOp T b hT [] ((List.finRange (n + 2)).drop k)
    ((List.finRange (n + 2)).take k) (by rw [List.append_nil]; exact hl) _
    (by rw [List.append_nil]; exact h3)
  have h5 : (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) (1 : Bath T.Lab →L[ℂ] Bath T.Lab)) ∈
      unitary (CoherentTower.Op _ (Bath T.Lab)) := matB_one_mem_unitary (by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, hU,
      one_kronecker_one])
  rw [cutT_apply]
  exact h4.trans ((ContinuousLinearMap.norm_map_of_mem_unitary h5 _).trans
    (h2.trans ((HamNoise.blankI b _).norm_map Ψ)))

/-- The purified noisy circuit gives normalized states. -/
theorem norm_chanV_inputI (hT : ∀ i m, (T i m).IsTP) (h : Bath T.Lab) :
    ‖chanV T b (C.inputI _ b h)‖ = ‖h‖ := by
  have h1 := norm_cutT_noisyOp T b hT 0 (U := 1) (by rw [conjTranspose_one, one_mul])
    (tensI _ C.input_norm h)
  rw [one_kronecker_one, matB_one, cutT_one] at h1
  exact h1.trans ((tensI _ C.input_norm).norm_map h)

/-- The state of the purified noisy circuit after the first `k` locations. -/
noncomputable def chanSt (Ψ : StateSp (C.Rec × (B → Lb)) (Bath T.Lab)) (k : ℕ) :
    StateSp (C.Rec × (B → Lb)) (Bath T.Lab) :=
  ((((List.finRange (n + 2)).take k).map (noisyOp T b)).reverse.prod) Ψ

theorem chanSt_succ (Ψ : StateSp (C.Rec × (B → Lb)) (Bath T.Lab)) {k : ℕ} (hk : k < n + 2) :
    chanSt T b Ψ (k + 1) = noisyOp T b ⟨k, hk⟩ (chanSt T b Ψ k) := by
  rw [chanSt, take_succ_finRange hk, List.map_append, List.reverse_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_singleton]
  rfl

theorem chanV_eq_chanSt (Ψ : StateSp (C.Rec × (B → Lb)) (Bath T.Lab)) :
    chanV T b Ψ = chanSt T b Ψ (n + 2) := by
  rw [chanV, chanSt, List.take_of_length_le (List.length_finRange).le]

omit [Fintype M] [DecidableEq M] in
/-- The initial reduced states. -/
theorem gram_inputI {h₀ : Bath T.Lab} (h1 : ‖h₀‖ = 1) (o : C.Rec) :
    gram (C.inputI _ b h₀) o = if o = b then C.cm.inState else 0 := by
  ext q q'
  have e : ∀ q, C.inputI (Bath T.Lab) b h₀ (o, q) = if o = b then C.input q • h₀ else 0 :=
    fun _ => rfl
  rw [gram, of_apply, e, e]
  split_ifs with ho
  · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
    change starRingEnd ℂ (C.input q') * (C.input q * _) = C.input q * star (C.input q')
    simp [mul_comm]
  · exact inner_zero_left _

/-- The cells of the later locations are blank. -/
theorem gram_chanSt_eq_zero {h₀ : Bath T.Lab} (h1 : ‖h₀‖ = 1) : ∀ (k : ℕ) (o : C.Rec),
    k ≤ n + 2 → (∃ j : Fin (n + 2), k ≤ j.val ∧ o j ≠ b j) →
      gram (chanSt T b (C.inputI _ b h₀) k) o = 0
  | 0, o, _, ⟨j, _, hj⟩ => (gram_inputI T b h1 o).trans (ite_eq_right fun h => hj (congrFun h j))
  | k + 1, o, hk, ⟨j, hkj, hj⟩ => by
    rw [chanSt_succ T b _ hk, gram_noisyOp]
    have h2 := gram_chanSt_eq_zero h1 k (Function.update o ⟨k, hk⟩ (b ⟨k, hk⟩))
      (Nat.le_of_succ_le hk) ⟨j, Nat.le_of_succ_le hkj, by
        rwa [Function.update_of_ne (show j ≠ ⟨k, hk⟩ from
          Fin.ne_of_val_ne (Nat.ne_of_gt hkj))]⟩
    rw [h2, locMap_zero]

variable {T' : C.Chans}

/-- **The state of the noisy circuit after `k` locations** is the reduced state of the purification,
summed over the records that lead to the same memory. The purification may be that of another Kraus
representation `T` of the channels `T'` of the locations. -/
theorem state_noisy (hT' : ∀ i m, (T' i m).IsTP)
    (hTT : ∀ i m o X, ∑ a, outcomeOp (T' i m) a o * X * (outcomeOp (T' i m) a o)ᴴ =
      ∑ a, outcomeOp (T i m) a o * X * (outcomeOp (T i m) a o)ᴴ)
    {h₀ : Bath T.Lab} (h1 : ‖h₀‖ = 1) : ∀ k ≤ n + 2, ∀ m : M, (noisy T' hT').state k m =
      (∑ o with C.runMem o k = m, gram (chanSt T b (C.inputI _ b h₀) k) o) ⊗ₖ
        (1 : Matrix Unit Unit ℂ)
  | 0, _, m => by
    have h3 : (noisy T' hT').state 0 = (Pi.single C.m0 (C.cm.inState ⊗ₖ (1 : Matrix Unit Unit ℂ)) :
        M → Matrix ((B → Lb) × Unit) ((B → Lb) × Unit) ℂ) := CKFam.step_one _
    have h2 : ∑ o with C.runMem o 0 = m, gram (chanSt T b (C.inputI _ b h₀) 0) o =
        if C.m0 = m then C.cm.inState else 0 := by
      change ∑ o with C.m0 = m, gram (C.inputI _ b h₀) o = _
      rw [sum_congr rfl fun o _ => gram_inputI T b h1 o, sum_filter]
      split_ifs
      · rw [sum_ite_eq' univ b, ite_eq_left (mem_univ _)]
      · exact sum_const_zero
    rw [h2, h3]
    split_ifs with hm
    · rw [← hm, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (Ne.symm hm), zero_kronecker]
  | k + 1, hk, m' => by
    have ih := state_noisy hT' hTT h1 k (Nat.le_of_succ_le hk)
    have hl : (noisy T' hT').locN k = (noisy T' hT').loc ⟨k, hk⟩ := dite_eq_left hk
    rw [CMCircuit.Realization.state_succ, hl]
    -- the step of the noisy circuit
    have e1 : ∀ (L G : Matrix (B → Lb) (B → Lb) ℂ), (L ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        (G ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (L ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ =
          (L * G * Lᴴ) ⊗ₖ 1 := fun L G => by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one]
    have e0 : ∀ (p : Prop) [Decidable p] (X : Matrix (B → Lb) (B → Lb) ℂ),
        (if p then X else 0) ⊗ₖ (1 : Matrix Unit Unit ℂ) = if p then X ⊗ₖ 1 else 0 := by
      intro p _ X
      split_ifs
      · rfl
      · exact zero_kronecker _
    set g := gram (chanSt T b (C.inputI _ b h₀) k) with hg
    have e2 : ((noisy T' hT').loc ⟨k, hk⟩).step ((noisy T' hT').state k) m' =
        (∑ m, ∑ a : (T' ⟨k, hk⟩ m).Index × A.O (C.prog.sh ⟨k, hk⟩),
          if C.prog.upd ⟨k, hk⟩ m (A.vis _ a.2) = m' then
            lift (C.prog.pos ⟨k, hk⟩) (outcomeOp (T' ⟨k, hk⟩ m) a.1 a.2) *
              (∑ o with C.runMem o k = m, g o) *
                (lift (C.prog.pos ⟨k, hk⟩) (outcomeOp (T' ⟨k, hk⟩ m) a.1 a.2))ᴴ else 0) ⊗ₖ
          (1 : Matrix Unit Unit ℂ) := by
      rw [← IndependentNoise.sum_kronecker_one]
      refine sum_congr rfl fun m _ => ?_
      rw [← IndependentNoise.sum_kronecker_one]
      refine sum_congr rfl fun a _ => ?_
      rw [e0]
      change (if C.prog.upd ⟨k, hk⟩ m (A.vis _ a.2) = m' then _ else _) = _
      refine if_congr Iff.rfl ?_ rfl
      rw [← e1, ← ih m]
      rfl
    rw [e2, sum_branch (fun m => (T' ⟨k, hk⟩ m).Index)
      (fun m a v => lift (C.prog.pos ⟨k, hk⟩) (outcomeOp (T' ⟨k, hk⟩ m) a v))
      (fun o => C.runMem o k) (fun m v => C.prog.upd ⟨k, hk⟩ m (A.vis _ v)) g m']
    refine congrArg (· ⊗ₖ (1 : Matrix Unit Unit ℂ)) ?_
    -- the step of the purification
    rw [sum_filter]
    have e3 : ∀ o : C.Rec, (if C.runMem o (k + 1) = m' then
        gram (chanSt T b (C.inputI _ b h₀) (k + 1)) o else 0) =
        if C.prog.upd ⟨k, hk⟩ (C.runMem (Function.update o ⟨k, hk⟩ (b ⟨k, hk⟩)) k)
          (A.vis _ (o ⟨k, hk⟩)) = m' then
          locMap T ⟨k, hk⟩ (C.runMem (Function.update o ⟨k, hk⟩ (b ⟨k, hk⟩)) k) (o ⟨k, hk⟩)
            (g (Function.update o ⟨k, hk⟩ (b ⟨k, hk⟩))) else 0 := by
      intro o
      have h3 : C.runMem (Function.update o ⟨k, hk⟩ (b ⟨k, hk⟩)) k = C.runMem o k :=
        C.runMem_congr fun j hj => Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hj)) _ _
      have h5 : C.runMem o (k + 1) =
          C.prog.upd ⟨k, hk⟩ (C.runMem (Function.update o ⟨k, hk⟩ (b ⟨k, hk⟩)) k)
            (A.vis _ (o ⟨k, hk⟩)) := by
        rw [h3]
        exact runMem_succ C o hk
      have h6 : gram (chanSt T b (C.inputI _ b h₀) (k + 1)) o =
          locMap T ⟨k, hk⟩ (C.runMem (Function.update o ⟨k, hk⟩ (b ⟨k, hk⟩)) k) (o ⟨k, hk⟩)
            (g (Function.update o ⟨k, hk⟩ (b ⟨k, hk⟩))) := by
        rw [chanSt_succ T b _ hk]
        exact gram_noisyOp T b ⟨k, hk⟩ _ o
      rw [h5, h6]
    have e4 := sum_update_blank (⟨k, hk⟩ : Fin (n + 2)) (b ⟨k, hk⟩) fun v (o : C.Rec) =>
      if C.prog.upd ⟨k, hk⟩ (C.runMem o k) (A.vis _ v) = m' then
        locMap T ⟨k, hk⟩ (C.runMem o k) v (g o) else 0
    refine Eq.trans ?_ ((sum_congr rfl fun o _ => e3 o).trans e4).symm
    refine sum_congr rfl fun v _ => ?_
    refine Eq.trans (sum_congr rfl fun o _ => ?_) (sum_filter_of_ne fun o _ ho => ?_).symm
    · exact if_congr Iff.rfl (sum_lift_conj (C.prog.pos ⟨k, hk⟩)
        (fun X => hTT ⟨k, hk⟩ (C.runMem o k) v X) _) rfl
    · by_contra h
      refine ho ?_
      have h4 : g o = 0 := gram_chanSt_eq_zero T b h1 k o (Nat.le_of_succ_le hk)
        ⟨⟨k, hk⟩, le_rfl, h⟩
      rw [h4, locMap_zero, ite_self]

variable [DecidableEq Out]

/-- **The purification has the outcome distribution of the noisy circuit** (Gottesman,
eqs. (15.33), (15.34)), from every normalized state of the environment. -/
theorem outDistQ_chanV (hT' : ∀ i m, (T' i m).IsTP)
    (hTT : ∀ i m o X, ∑ a, outcomeOp (T' i m) a o * X * (outcomeOp (T' i m) a o)ᴴ =
      ∑ a, outcomeOp (T i m) a o * X * (outcomeOp (T i m) a o)ᴴ)
    {h₀ : Bath T.Lab} (h1 : ‖h₀‖ = 1) :
    outDistQ C.readR (chanV T b (C.inputI _ b h₀)) = (noisy T' hT').out := by
  funext x
  rw [chanV_eq_chanSt]
  set Ψ := chanSt T b (C.inputI _ b h₀) (n + 2) with hΨ
  have h2 : ∀ (m : M) q, ∑ e : Unit, ((noisy T' hT').state (n + 2) m (q, e) (q, e)).re =
      ∑ o with C.runMem o (n + 2) = m, ‖Ψ (o, q)‖ ^ 2 := by
    intro m q
    rw [Fintype.sum_unique, state_noisy T b hT' hTT h1 (n + 2) le_rfl m, kroneckerMap_apply,
      Matrix.one_apply_eq, mul_one, Matrix.sum_apply, Complex.re_sum]
    exact sum_congr rfl fun o _ => gram_diag _ _ _
  have h3 : ∀ o : C.Rec, C.runMem o (n + 2) =
      C.prog.data.memL (C.visR o) (List.finRange (n + 2)) C.m0 := fun o => by
    rw [runMem, List.take_of_length_le (List.length_finRange).le]
  calc outDistQ C.readR Ψ x
      = ∑ o : C.Rec, ∑ q, if C.read (C.runMem o (n + 2)) (A.rdL ∘ q) = x then
          ‖Ψ (o, q)‖ ^ 2 else 0 := by
        rw [outDistQ, sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun o _ => sum_congr rfl fun q _ => ?_
        rw [h3]
        rfl
    _ = ∑ m, ∑ o with C.runMem o (n + 2) = m, ∑ q,
          if C.read m (A.rdL ∘ q) = x then ‖Ψ (o, q)‖ ^ 2 else 0 := by
        rw [← sum_fiberwise univ fun o => C.runMem o (n + 2)]
        refine sum_congr rfl fun m _ => sum_congr rfl fun o ho => ?_
        rw [(mem_filter.1 ho).2]
    _ = ∑ m, ∑ q with C.read m (A.rdL ∘ q) = x,
          ∑ o with C.runMem o (n + 2) = m, ‖Ψ (o, q)‖ ^ 2 := by
        refine sum_congr rfl fun m _ => ?_
        rw [sum_comm, sum_filter]
        refine sum_congr rfl fun q _ => ?_
        split_ifs <;> simp
    _ = (noisy T' hT').out x :=
        sum_congr rfl fun m _ => sum_congr rfl fun q _ => (h2 m q).symm

end ACircuit

end Kit

end HilbertMB
