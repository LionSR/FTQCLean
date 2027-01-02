/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.DecGadget
import FTQCLean.FT.Generic.Compiled.CompileFibre

/-!
# Families of Kraus operators as ideal locations

The operators of a compiled circuit along a list of locations are the products of the operators
along its parts. A trace-preserving family whose operators act on filtered inputs as the Kraus
operators of an instrument times syndrome operators acts as an ideal location (GCP, PCP, MCP),
and an ideal location followed by families that act as the logical identity on its filtered
outputs (ECCP) is an ideal location.

## Main statements

* `ViewRealization.pJoinEquiv`, `pOp_pJoin`: the paths through two lists of locations.
* `Compile.idealCM_of_kraus`: a family correct on filtered inputs, completed to an ideal family.
* `Compile.chanIdeal_of_kraus`: the gadget hypothesis from correctness of every Kraus operator.
* `Compile.chanIdealL_of_kraus`: the same with a logical input filter, for a location whose
  instrument commutes with the filter or is a reset.
* `Compile.idealCM_followK`, `Compile.sum_followK_frK_agree`: an ideal location followed by a
  family that is the logical identity on its filtered outputs, with registers of frames.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10–10.18, 14.5–14.8.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

/-- The outcomes along a list of locations form a finite type. -/
instance OPath.instFintype {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L]
    (C : CMCircuit n L M Out) : ∀ l, Fintype (C.OPath l)
  | [] => inferInstanceAs (Fintype Unit)
  | x :: l =>
    letI := OPath.instFintype C l
    inferInstanceAs (Fintype (C.O x × C.OPath l))

namespace ViewRealization

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] {C : CMCircuit n L M Out}
  {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))} (r : C.ViewRealization R F)

/-- The path through `l₁ ++ l₂` made of a path through `l₁` followed by a path through `l₂`. -/
def pJoin : ∀ l₁ l₂ : List (Fin (n + 2)), r.PIdx l₁ → r.PIdx l₂ → r.PIdx (l₁ ++ l₂)
  | [], _, _, p₂ => p₂
  | _ :: l₁, l₂, p₁, p₂ => (p₁.1, pJoin l₁ l₂ p₁.2 p₂)

/-- The parts through `l₁` and through `l₂` of a path through `l₁ ++ l₂`. -/
def pSplit : ∀ l₁ l₂ : List (Fin (n + 2)), r.PIdx (l₁ ++ l₂) → r.PIdx l₁ × r.PIdx l₂
  | [], _, p => ((), p)
  | _ :: l₁, l₂, p => ((p.1, (pSplit l₁ l₂ p.2).1), (pSplit l₁ l₂ p.2).2)

/-- **The paths through `l₁ ++ l₂` are the pairs of paths through `l₁` and through `l₂`.** -/
def pJoinEquiv (l₁ l₂ : List (Fin (n + 2))) : r.PIdx l₁ × r.PIdx l₂ ≃ r.PIdx (l₁ ++ l₂) where
  toFun p := r.pJoin l₁ l₂ p.1 p.2
  invFun := r.pSplit l₁ l₂
  left_inv p := by
    induction l₁ with
    | nil => rfl
    | cons x l₁ ih =>
      obtain ⟨⟨k, p₁⟩, p₂⟩ := p
      change ((k, (r.pSplit l₁ l₂ (r.pJoin l₁ l₂ p₁ p₂)).1),
        (r.pSplit l₁ l₂ (r.pJoin l₁ l₂ p₁ p₂)).2) = ((k, p₁), p₂)
      rw [ih (p₁, p₂)]
  right_inv p := by
    induction l₁ with
    | nil => rfl
    | cons x l₁ ih =>
      obtain ⟨k, p'⟩ := p
      exact Prod.ext rfl (ih p')

/-- **The Kraus operator of a path through `l₁ ++ l₂`** is that of its part through `l₂`, from
the memory after its part through `l₁`, times that of its part through `l₁`. -/
theorem pOp_pJoin (l₁ l₂ : List (Fin (n + 2))) (m : M) (p₁ : r.PIdx l₁) (p₂ : r.PIdx l₂) :
    r.pOp (l₁ ++ l₂) m (r.pJoin l₁ l₂ p₁ p₂) =
      r.pOp l₂ (r.pNxt l₁ m p₁) p₂ * r.pOp l₁ m p₁ := by
  induction l₁ generalizing m with
  | nil => exact (Matrix.mul_one _).symm
  | cons x l₁ ih =>
    obtain ⟨k, p₁⟩ := p₁
    change r.pOp (l₁ ++ l₂) (C.upd x m (r.outc x (C.gate x m) k)) (r.pJoin l₁ l₂ p₁ p₂) *
        r.op x (C.gate x m) k =
      r.pOp l₂ (r.pNxt l₁ (C.upd x m (r.outc x (C.gate x m) k)) p₁) p₂ *
        (r.pOp l₁ (C.upd x m (r.outc x (C.gate x m) k)) p₁ * r.op x (C.gate x m) k)
    rw [ih, Matrix.mul_assoc]

/-- The memory after a path through `l₁ ++ l₂`. -/
theorem pNxt_pJoin (l₁ l₂ : List (Fin (n + 2))) (m : M) (p₁ : r.PIdx l₁) (p₂ : r.PIdx l₂) :
    r.pNxt (l₁ ++ l₂) m (r.pJoin l₁ l₂ p₁ p₂) = r.pNxt l₂ (r.pNxt l₁ m p₁) p₂ := by
  induction l₁ generalizing m with
  | nil => rfl
  | cons x l₁ ih => exact ih _ p₁.2

/-- The outcomes of the part through `l₁` of a path through `l₁ ++ l₂`. -/
theorem left_pOut_pJoin (l₁ l₂ : List (Fin (n + 2))) (m : M) (p₁ : r.PIdx l₁)
    (p₂ : r.PIdx l₂) :
    OPath.left C (l₂ := l₂) (r.pOut (l₁ ++ l₂) m (r.pJoin l₁ l₂ p₁ p₂)) = r.pOut l₁ m p₁ := by
  induction l₁ generalizing m with
  | nil => rfl
  | cons x l₁ ih => exact Prod.ext rfl (ih _ p₁.2)

/-- The outcomes of the part through `l₂` of a path through `l₁ ++ l₂`. -/
theorem right_pOut_pJoin (l₁ l₂ : List (Fin (n + 2))) (m : M) (p₁ : r.PIdx l₁)
    (p₂ : r.PIdx l₂) :
    OPath.right C (l₁ := l₁) (r.pOut (l₁ ++ l₂) m (r.pJoin l₁ l₂ p₁ p₂)) =
      r.pOut l₂ (r.pNxt l₁ m p₁) p₂ := by
  induction l₁ generalizing m with
  | nil => rfl
  | cons x l₁ ih => exact ih _ p₁.2

/-- **The paths through a list are trace preserving.** -/
theorem sum_pOp_conjTranspose_mul (l : List (Fin (n + 2))) (m : M) :
    ∑ p : r.PIdx l, (r.pOp l m p)ᴴ * r.pOp l m p = 1 := by
  induction l generalizing m with
  | nil =>
    change ∑ _p : Unit, (1 : Matrix (L × R) (L × R) ℂ)ᴴ * 1 = 1
    simp
  | cons x l ih =>
    change ∑ p : r.I x × r.PIdx l, (r.pOp l _ p.2 * r.op x (C.gate x m) p.1)ᴴ *
      (r.pOp l _ p.2 * r.op x (C.gate x m) p.1) = 1
    rw [Fintype.sum_prod_type, ← r.tp x m]
    refine Finset.sum_congr rfl fun k _ => ?_
    set m' := C.upd x m (r.outc x (C.gate x m) k)
    set K := r.op x (C.gate x m) k
    calc ∑ p : r.PIdx l, (r.pOp l m' p * K)ᴴ * (r.pOp l m' p * K)
        = Kᴴ * (∑ p : r.PIdx l, (r.pOp l m' p)ᴴ * r.pOp l m' p) * K := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = Kᴴ * K := by rw [ih, Matrix.mul_one]

end ViewRealization

namespace ViewLocalRealization

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : CMCircuit n (B → Lb) M Out} {blk : Fin (n + 2) → Finset B} {Eb : Type} [Fintype Eb]
  [DecidableEq Eb] {F : Finset (Fin (n + 2))} (r : C.ViewLocalRealization blk Eb F)

/-- **A path through locations acting on the blocks of `T` acts on these blocks** and their
environments. -/
theorem isBlockLocal_pOp {T : Finset B} :
    ∀ l : List (Fin (n + 2)), (∀ x ∈ l, blk x ⊆ T) → ∀ (m : M) (p : r.toViewRealization.PIdx l),
      HilbertMB.IsBlockLocal (r.toViewRealization.pOp l m p) T
  | [], _, _, _ => HilbertMB.MemTower.isBlockLocal_one' T
  | x :: l, h, m, p =>
    (isBlockLocal_pOp l (fun y hy => h y (List.mem_cons_of_mem x hy)) _ p.2).mul
      (Matrix.IsSupportedOn.mono (r.loc_local x m p.1) (h x List.mem_cons_self))

end ViewLocalRealization

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip

namespace Compile

variable {n : ℕ} {B Lb M Out Lk S : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
  [DecidableEq Lb] [Fintype S] [DecidableEq S]

/-- **A family correct on filtered inputs, completed to an ideal instrument** (Gottesman,
Definitions 10.10–10.15 at the level of Kraus operators): let the operators `G i` of a
trace-preserving family act, on the inputs passing a filter `Fi`, as the Kraus operator of the
outcome `lab (gbr i)` of the instrument `g` times a syndrome operator, with outputs passing `Fo`.
The operators `G i * (1 ⊗ Fi)` on the branches `gbr i`, completed by `g a ⊗ (1 - Fi)` for every
outcome `a`, form an ideal family of `g` with outputs passing `Fo` on the inputs passing `Fi`;
the operators of the completion vanish on these inputs, the others have the outcome of their
branch, and on every Hermitian input passing `Fi` they agree with the family `G` branch by
branch. -/
theorem idealCM_of_kraus {L S O I X : Type} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] [Fintype O] [Fintype I] [DecidableEq X]
    {g : O → Matrix L L ℂ} (hg : (KFam.mk O g).IsProj) {Fi Fo : Matrix S S ℂ}
    (hFi : Fi.IsHermitian) (hFF : Fi * Fi = Fi) {G : I → Matrix (L × S) (L × S) ℂ}
    {gbr : I → X} {lab : X → O} (htp : ∑ i, (G i)ᴴ * G i = 1) (A : I → Matrix S S ℂ)
    (hA : ∀ i, G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi) = g (lab (gbr i)) ⊗ₖ A i)
    (hout : ∀ i, ((1 : Matrix L L ℂ) ⊗ₖ Fo) * (G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) =
      G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi))
    {K : I ⊕ O → Matrix (L × S) (L × S) ℂ}
    (hK : K = Sum.elim (fun i => G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) fun a => g a ⊗ₖ (1 - Fi))
    {kbr : I ⊕ O → Option X} (hkbr : kbr = Sum.elim (fun i => some (gbr i)) fun _ => none)
    {outc : I ⊕ O → O} (houtc : outc = Sum.elim (fun i => lab (gbr i)) id) :
    IdealCM (KFam.mk O g) ⟨I ⊕ O, K⟩ outc ∧
    (∀ k, ((1 : Matrix L L ℂ) ⊗ₖ Fo) * (K k * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) =
      K k * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) ∧
    (∀ k, kbr k = none → K k * ((1 : Matrix L L ℂ) ⊗ₖ Fi) = 0) ∧
    (∀ k x, kbr k = some x → outc k = lab x) ∧
    ∀ (x : X) (σ : Matrix (L × S) (L × S) ℂ),
      ((1 : Matrix L L ℂ) ⊗ₖ Fi) * σ = σ → σ.IsHermitian →
      ∑ k with kbr k = some x, K k * σ * (K k)ᴴ = ∑ i with gbr i = x, G i * σ * (G i)ᴴ := by
  classical
  subst hK hkbr houtc
  set Q := (1 : Matrix L L ℂ) ⊗ₖ Fi with hQdef
  have hQ : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hFi.eq]
  have hQQ : Q * Q = Q := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hFF]
  have hW : ∀ i, G i * Q = g (lab (gbr i)) ⊗ₖ (A i * Fi) := fun i => by
    rw [← hQQ, ← Matrix.mul_assoc, hA, ← mul_kronecker_mul, Matrix.mul_one]
  have hfib : ∀ a, ∑ i with lab (gbr i) = a, (A i * Fi)ᴴ * (A i * Fi) = Fi := by
    intro a
    have hsum : ∑ i, ((g (lab (gbr i)))ᴴ * g (lab (gbr i))) ⊗ₖ
        ((A i * Fi)ᴴ * (A i * Fi)) = Q := by
      have h1 : Q * (∑ i, (G i)ᴴ * G i) * Q = Q := by
        rw [htp, Matrix.mul_one, hQQ]
      rw [Matrix.mul_sum, Matrix.sum_mul] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : Q * ((G i)ᴴ * G i) * Q = (G i * Q)ᴴ * (G i * Q) := by
        rw [conjTranspose_mul, hQ.eq]
        simp only [Matrix.mul_assoc]
      rw [e, hW, conjTranspose_kronecker, ← mul_kronecker_mul]
    have hs : ∑ a, ((g a)ᴴ * g a) ⊗ₖ
        (∑ i with lab (gbr i) = a, (A i * Fi)ᴴ * (A i * Fi)) = Q := by
      rw [← hsum, ← Finset.sum_fiberwise univ fun i => lab (gbr i)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [HilbertExRec.kronecker_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    exact hg.eq_of_sum_kronecker (G := ⟨O, g⟩) hs a
  have hz : ∀ a, g a ⊗ₖ (1 - Fi) * Q = 0 := fun a => by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hFF, sub_self,
      kronecker_zero]
  refine ⟨⟨Sum.elim (fun i => A i * Fi) fun _ => 1 - Fi, fun k => ?_, fun a => ?_⟩,
    fun k => ?_, fun k hk => ?_, fun k x hk => ?_, fun x σ h1 h2 => ?_⟩
  · rcases k with i | a
    · exact hW i
    · rfl
  · rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id]
    have h1 := hfib a
    rw [Finset.sum_filter] at h1
    have h2 : ∀ a' : O, ∑ b : O, (if b = a' then (1 - Fi)ᴴ * (1 - Fi) else 0) = 1 - Fi := by
      intro a'
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [conjTranspose_sub, conjTranspose_one, hFi.eq, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hFF, sub_self, sub_zero]
    have h3 : Fi + (1 - Fi) = (1 : Matrix S S ℂ) := by abel
    refine (congrArg₂ (· + ·) ?_ ?_).trans h3
    · convert h1 using 1
      exact Finset.sum_congr rfl fun x _ => by congr
    · convert h2 a using 1
      exact Finset.sum_congr rfl fun x _ => by congr
  · rcases k with i | a
    · change (1 ⊗ₖ Fo) * (G i * Q * Q) = G i * Q * Q
      rw [Matrix.mul_assoc (G i), hQQ, hout]
    · change (1 ⊗ₖ Fo) * (g a ⊗ₖ (1 - Fi) * Q) = g a ⊗ₖ (1 - Fi) * Q
      rw [hz, Matrix.mul_zero]
  · rcases k with i | a
    · simp at hk
    · exact hz a
  · rcases k with i | a
    · simp only [Sum.elim_inl, Option.some.injEq] at hk
      rw [← hk]
      rfl
    · simp at hk
  · have h2' : σ * Q = σ := by
      have := congrArg conjTranspose h1
      rwa [conjTranspose_mul, hQ.eq, h2.eq] at this
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false, Finset.sum_const_zero,
      add_zero, Option.some.injEq]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [mul_mul_conjTranspose_eq_of_filter hQ h1 h2' (G i)]

/-- **The gadget hypothesis from correctness of every Kraus operator** (Gottesman, Definitions
10.10–10.15 at the level of Kraus operators): a trace-preserving block-local family whose
operators act, on the inputs passing a filter `Fi` on the blocks of `j`, as the Kraus operator
of the decoded outcome of their branch times a syndrome operator, with outputs passing `Fo`,
acts as an ideal location in the sense of `Compile.ChanIdeal`. -/
theorem chanIdeal_of_kraus {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
    (hgate : C.GateLocal Λ.blk) {j : Fin (n + 2)} {d : M} {Fi Fo : Matrix (B → S) (B → S) ℂ}
    (hFi : Fi.IsHermitian) (hFF : Fi * Fi = Fi)
    (hFl : Matrix.IsSupportedOn (X := fun _ : B => S) Fi (Λ.blk j))
    {I X : Type} [Fintype I] [DecidableEq X]
    {G : I → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ} {gbr : I → X}
    {lab : X → C.O j} (htp : ∑ i, (G i)ᴴ * G i = 1)
    (hloc : ∀ i, IsBlockLocal (G i) (Λ.blk j)) (A : I → Matrix (B → S) (B → S) ℂ)
    (hA : ∀ i, G i * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi) =
      C.gate j d (lab (gbr i)) ⊗ₖ A i)
    (hout : ∀ i, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) *
        (G i * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi)) =
      G i * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi)) :
    ChanIdeal C Λ j d Fi Fo G gbr lab := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    idealCM_of_kraus (C.gate_proj j d) hFi hFF htp A hA hout rfl rfl rfl
  refine ⟨hout, I ⊕ C.O j, inferInstance, Classical.decEq _, _, _, _, h1, fun k => ?_, h2, h3,
    fun k x hk d₂ _ => by rw [h4 k x hk], h5⟩
  rcases k with i | a
  · exact (hloc i).mul (HilbertMB.isBlockLocal_kronecker (Matrix.isSupportedOn_one _) hFl)
  · exact HilbertMB.isBlockLocal_kronecker (hgate j d a) ((Matrix.isSupportedOn_one _).sub hFl)

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype S] [DecidableEq S] in
/-- A Kronecker product with a nonzero left factor determines its right factor. -/
theorem kronecker_right_cancel {L R : Type} {X : Matrix L L ℂ} {Y Y' : Matrix R R ℂ}
    (hX : X ≠ 0) (h : X ⊗ₖ Y = X ⊗ₖ Y') : Y = Y' := by
  obtain ⟨l, l', hll⟩ : ∃ l l', X l l' ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hX (Matrix.ext hc)
  ext e e'
  have h1 := congrFun (congrFun h (l, e)) (l', e')
  simp only [kroneckerMap_apply] at h1
  exact mul_left_cancel₀ hll h1

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype S] [DecidableEq S] in
/-- Two operators agreeing up to a scalar `u` after a Hermitian filter `Q` agree up to `|u|²` on
the states passing `Q`. -/
theorem mul_mul_conjTranspose_eq_smul_of_filter {L R : Type} [Fintype L] [Fintype R]
    {Q K G σ : Matrix (L × R) (L × R) ℂ} (hQ : Q.IsHermitian) {u : ℂ} (hK : K * Q = u • (G * Q))
    (h1 : Q * σ = σ) (h2 : σ.IsHermitian) : K * σ * Kᴴ = (star u * u) • (G * σ * Gᴴ) := by
  have h2' : σ * Q = σ := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, hQ.eq, h2.eq] at this
  rw [mul_mul_conjTranspose_eq_of_filter hQ h1 h2' K, hK,
    mul_mul_conjTranspose_eq_of_filter hQ h1 h2' G, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]

open scoped Classical in
/-- `Compile.chanIdealL_of_kraus` when the logical input filter commutes with the initial
projections of the instrument. -/
theorem chanIdealL_of_kraus_commute {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
    (hgate : C.GateLocal Λ.blk) {j : Fin (n + 2)} {d : M}
    {Li : Matrix (B → Lb) (B → Lb) ℂ} {Fi Fo : Matrix (B → S) (B → S) ℂ}
    (hLi : Li.IsHermitian) (hLL : Li * Li = Li)
    (hFi : Fi.IsHermitian) (hFF : Fi * Fi = Fi)
    (hFl : Matrix.IsSupportedOn (X := fun _ : B => S) Fi (Λ.blk j))
    {I X : Type} [Fintype I]
    {G : I → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ} {gbr : I → X}
    {lab : X → C.O j} (At : I → Matrix (B → S) (B → S) ℂ)
    (hGQ : ∀ i, G i * (Li ⊗ₖ Fi) = (C.gate j d (lab (gbr i)) * Li) ⊗ₖ At i)
    (hAtF : ∀ i, At i * Fi = At i) (hAt0 : ∀ i, C.gate j d (lab (gbr i)) * Li = 0 → At i = 0)
    (hAtl : ∀ i, Matrix.IsSupportedOn (X := fun _ : B => S) (At i) (Λ.blk j))
    (hsum : ∑ i, ((C.gate j d (lab (gbr i)) * Li)ᴴ * (C.gate j d (lab (gbr i)) * Li)) ⊗ₖ
      ((At i)ᴴ * At i) = Li ⊗ₖ Fi)
    (hout : ∀ i, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) * (G i * (Li ⊗ₖ Fi)) =
      G i * (Li ⊗ₖ Fi))
    (hcomm : ∀ a, Commute Li ((C.gate j d a)ᴴ * C.gate j d a)) :
    ChanIdealL C Λ j d Li Fi Fo G gbr lab := by
  set g := C.gate j d with hg
  set Q := Li ⊗ₖ Fi with hQdef
  rw [hQdef] at hsum
  have hgp : (KFam.mk (C.O j) g).IsProj := C.gate_proj j d
  have hQ : Q.IsHermitian := by
    rw [IsHermitian, hQdef, conjTranspose_kronecker, hLi.eq, hFi.eq]
  have hFc : (1 - Fi) * Fi = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hFF, sub_self]
  have hFc2 : (1 - Fi)ᴴ * (1 - Fi) = 1 - Fi := by
    rw [conjTranspose_sub, conjTranspose_one, hFi.eq, Matrix.mul_sub, Matrix.mul_one, hFc,
      sub_zero]
  have hfib : ∀ a, g a * Li ≠ 0 → ∑ i with lab (gbr i) = a, (At i)ᴴ * At i = Fi := by
    intro a ha
    have hs : ∑ b, (Li * ((g b)ᴴ * g b) * Li) ⊗ₖ
        (∑ i with lab (gbr i) = b, (At i)ᴴ * At i) = Li ⊗ₖ Fi := by
      rw [← hsum, ← Finset.sum_fiberwise univ fun i => lab (gbr i)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [HilbertExRec.kronecker_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2, conjTranspose_mul, hLi.eq]
      simp only [Matrix.mul_assoc]
    have h1 := congrArg (fun Z => (((g a)ᴴ * g a) ⊗ₖ (1 : Matrix (B → S) (B → S) ℂ)) * Z) hs
    simp only [Matrix.mul_sum, ← mul_kronecker_mul, Matrix.one_mul] at h1
    have hz : ∀ b, b ≠ a → (g a)ᴴ * g a * (Li * ((g b)ᴴ * g b) * Li) = 0 := by
      intro b hb
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← (hcomm a).eq, Matrix.mul_assoc Li,
        hgp.orth a b (Ne.symm hb), Matrix.mul_zero, Matrix.zero_mul]
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [hz b hb, zero_kronecker])
      (fun h => absurd (mem_univ a) h)] at h1
    have eL : Li * ((g a)ᴴ * g a) * Li = (g a)ᴴ * g a * Li := by
      rw [(hcomm a).eq, Matrix.mul_assoc _ Li Li, hLL]
    have eG : (g a * Li)ᴴ * (g a * Li) = (g a)ᴴ * g a * Li := by
      rw [← eL, conjTranspose_mul, hLi.eq]
      simp only [Matrix.mul_assoc]
    have e1 : (g a)ᴴ * g a * (Li * ((g a)ᴴ * g a) * Li) = (g a * Li)ᴴ * (g a * Li) := by
      rw [eL, eG, ← Matrix.mul_assoc, hgp.idem a]
    rw [e1, ← eG] at h1
    exact kronecker_right_cancel (fun h => ha (Matrix.conjTranspose_mul_self_eq_zero.1 h)) h1
  set Bc : C.O j → Matrix (B → S) (B → S) ℂ := fun a => if g a * Li = 0 then 1 else 1 - Fi
    with hBc
  have hKr : ∀ a, (g a ⊗ₖ Bc a) * Q = 0 := by
    intro a
    rw [hQdef, ← mul_kronecker_mul]
    by_cases h0 : g a * Li = 0
    · rw [h0, zero_kronecker]
    · rw [show Bc a = 1 - Fi from ite_eq_right h0, hFc, kronecker_zero]
  have hKl : ∀ i, (g (lab (gbr i)) ⊗ₖ At i) * Q = G i * Q := by
    intro i
    rw [hQdef, ← mul_kronecker_mul, hAtF, ← hQdef, hGQ]
  have hid : IdealCM (KFam.mk (C.O j) g)
      ⟨I ⊕ C.O j, Sum.elim (fun i => g (lab (gbr i)) ⊗ₖ At i) fun a => g a ⊗ₖ Bc a⟩
      (Sum.elim (fun i => lab (gbr i)) id) := by
    refine ⟨Sum.elim At Bc, fun k => by rcases k with i | a <;> rfl, fun a => ?_⟩
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id]
    have h2 : ∑ b : C.O j, (if b = a then (Bc b)ᴴ * Bc b else 0) = (Bc a)ᴴ * Bc a := by
      rw [Finset.sum_ite_eq', ite_eq_left (mem_univ a)]
    have h1 : ∑ i, (if lab (gbr i) = a then (At i)ᴴ * At i else 0) =
        if g a * Li = 0 then 0 else Fi := by
      by_cases h0 : g a * Li = 0
      · rw [ite_eq_left h0]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases h : lab (gbr i) = a
        · rw [ite_eq_left h, hAt0 i (by rw [h]; exact h0),
            Matrix.mul_zero]
        · exact ite_eq_right h
      · rw [ite_eq_right h0, ← hfib a h0, Finset.sum_filter]
    have h3 : (if g a * Li = 0 then 0 else Fi) + (Bc a)ᴴ * Bc a = 1 := by
      by_cases h0 : g a * Li = 0
      · rw [ite_eq_left h0, show Bc a = 1 from ite_eq_left h0, conjTranspose_one,
          Matrix.mul_one, zero_add]
      · rw [ite_eq_right h0, show Bc a = 1 - Fi from ite_eq_right h0, hFc2]
        abel
    refine (congrArg₂ (· + ·) ?_ ?_).trans h3
    · convert h1 using 1
      exact Finset.sum_congr rfl fun x _ => by congr
    · convert h2 using 1
      exact Finset.sum_congr rfl fun x _ => by congr
  refine ⟨hout, I ⊕ C.O j, inferInstance, Classical.decEq _,
    Sum.elim (fun i => g (lab (gbr i)) ⊗ₖ At i) fun a => g a ⊗ₖ Bc a,
    Sum.elim (fun i => lab (gbr i)) id, Sum.elim (fun i => some (gbr i)) fun _ => none,
    hid, fun k => ?_, fun k => ?_, fun k hk => ?_, fun k x hk d₂ _ => ?_, fun x σ h1 h2 => ?_⟩
  · rcases k with i | a
    · exact isBlockLocal_kronecker (hgate j d _) (hAtl i)
    · refine isBlockLocal_kronecker (hgate j d a) ?_
      by_cases h0 : g a * Li = 0
      · rw [show Bc a = 1 from ite_eq_left h0]
        exact Matrix.isSupportedOn_one _
      · rw [show Bc a = 1 - Fi from ite_eq_right h0]
        exact (Matrix.isSupportedOn_one _).sub hFl
  · rcases k with i | a
    · exact (congrArg _ (hKl i)).trans ((hout i).trans (hKl i).symm)
    · change ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) * ((g a ⊗ₖ Bc a) * Q) =
        (g a ⊗ₖ Bc a) * Q
      rw [hKr, Matrix.mul_zero]
  · rcases k with i | a
    · exact absurd hk (Option.some_ne_none _)
    · exact hKr a
  · rcases k with i | a
    · rw [← Option.some.inj hk]
      rfl
    · exact absurd hk (Option.some_ne_none _).symm
  · rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false, Finset.sum_const_zero,
      add_zero, Option.some.injEq]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ite_congr rfl (fun _ => ?_) fun _ => rfl
    have hK : (g (lab (gbr i)) ⊗ₖ At i) * Q = (1 : ℂ) • (G i * Q) := by rw [hKl, one_smul]
    rw [mul_mul_conjTranspose_eq_smul_of_filter hQ hK h1 h2, star_one, one_mul, one_smul]

open scoped Classical in
/-- `Compile.chanIdealL_of_kraus` for a reset: the instrument maps the inputs passing the
logical filter to multiples of one operator, and the memory update ignores the outcome. -/
theorem chanIdealL_of_kraus_reset {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
    (hgate : C.GateLocal Λ.blk) {j : Fin (n + 2)} {d : M}
    {Li : Matrix (B → Lb) (B → Lb) ℂ} {Fi Fo : Matrix (B → S) (B → S) ℂ}
    (hLi : Li.IsHermitian) (hLL : Li * Li = Li)
    (hFi : Fi.IsHermitian) (hFF : Fi * Fi = Fi)
    (hFl : Matrix.IsSupportedOn (X := fun _ : B => S) Fi (Λ.blk j))
    {I X : Type} [Fintype I]
    {G : I → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ} {gbr : I → X}
    {lab : X → C.O j} (At : I → Matrix (B → S) (B → S) ℂ)
    (hGQ : ∀ i, G i * (Li ⊗ₖ Fi) = (C.gate j d (lab (gbr i)) * Li) ⊗ₖ At i)
    (hAtF : ∀ i, At i * Fi = At i)
    (hAtl : ∀ i, Matrix.IsSupportedOn (X := fun _ : B => S) (At i) (Λ.blk j))
    (hsum : ∑ i, ((C.gate j d (lab (gbr i)) * Li)ᴴ * (C.gate j d (lab (gbr i)) * Li)) ⊗ₖ
      ((At i)ᴴ * At i) = Li ⊗ₖ Fi)
    (hout : ∀ i, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) * (G i * (Li ⊗ₖ Fi)) =
      G i * (Li ⊗ₖ Fi))
    (hL0 : Li ≠ 0) (P : Matrix (B → Lb) (B → Lb) ℂ) (hP : ∀ a, ∃ c : ℂ, C.gate j d a * Li = c • P)
    (hupd : ∀ d₂, C.gate j d₂ = C.gate j d → ∀ a a', C.upd j d₂ a = C.upd j d₂ a') :
    ChanIdealL C Λ j d Li Fi Fo G gbr lab := by
  set g := C.gate j d with hg
  set Q := Li ⊗ₖ Fi with hQdef
  rw [hQdef] at hsum
  have hgp : (KFam.mk (C.O j) g).IsProj := C.gate_proj j d
  have hQ : Q.IsHermitian := by
    rw [IsHermitian, hQdef, conjTranspose_kronecker, hLi.eq, hFi.eq]
  have hFc : (1 - Fi) * Fi = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hFF, sub_self]
  have hFc2 : (1 - Fi)ᴴ * (1 - Fi) = 1 - Fi := by
    rw [conjTranspose_sub, conjTranspose_one, hFi.eq, Matrix.mul_sub, Matrix.mul_one, hFc,
      sub_zero]
  choose c hc using hP
  set Nc : ℂ := ∑ a, star (c a) * c a with hNc
  have hPP : Nc • (Pᴴ * P) = Li := by
    have h1 : ∑ a, (g a * Li)ᴴ * (g a * Li) = Li := by
      have e : ∀ a, (g a * Li)ᴴ * (g a * Li) = Li * ((g a)ᴴ * g a) * Li := fun a => by
        rw [conjTranspose_mul, hLi.eq]
        simp only [Matrix.mul_assoc]
      simp only [e, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hgp.tp, Matrix.mul_one, hLL]
    rw [← h1, hNc, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hN0 : Nc ≠ 0 := fun h => hL0 (by rw [← hPP, h, zero_smul])
  have hP0 : Pᴴ * P ≠ 0 := fun h => hL0 (by rw [← hPP, h, smul_zero])
  have hx : 0 ≤ ∑ a, Complex.normSq (c a) := Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _
  set s : ℂ := ((Real.sqrt (∑ a, Complex.normSq (c a)) : ℝ) : ℂ) with hs
  have hss : star s * s = Nc := by
    rw [hs, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hx, Complex.ofReal_sum, hNc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hs0 : s ≠ 0 := fun h => hN0 (by rw [← hss, h, mul_zero])
  have e : ∀ z : ℂ, star (z / s) * (z / s) = Nc⁻¹ * (star z * z) := fun z => by
    rw [← hss, star_div₀]
    field_simp
  have hfib : ∑ i, (star (c (lab (gbr i)) / s) * (c (lab (gbr i)) / s)) • ((At i)ᴴ * At i) =
      Fi := by
    have h1 : (Pᴴ * P) ⊗ₖ (∑ i, (star (c (lab (gbr i))) * c (lab (gbr i))) •
        ((At i)ᴴ * At i)) = (Pᴴ * P) ⊗ₖ (Nc • Fi) := by
      rw [HilbertExRec.kronecker_sum, kronecker_smul, ← smul_kronecker, hPP, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_kronecker,
        kronecker_smul]
    have h2 := kronecker_right_cancel hP0 h1
    calc ∑ i, (star (c (lab (gbr i)) / s) * (c (lab (gbr i)) / s)) • ((At i)ᴴ * At i)
        = ∑ i, Nc⁻¹ • ((star (c (lab (gbr i))) * c (lab (gbr i))) • ((At i)ᴴ * At i)) :=
          Finset.sum_congr rfl fun i _ => by rw [e, smul_smul]
      _ = Nc⁻¹ • (Nc • Fi) := by rw [← Finset.smul_sum, h2]
      _ = Fi := by rw [smul_smul, inv_mul_cancel₀ hN0, one_smul]
  have hu : ∑ a, star (c a / s) * (c a / s) = 1 := by
    simp only [e, ← Finset.mul_sum, ← hNc, inv_mul_cancel₀ hN0]
  have hKl : ∀ i a, (g a ⊗ₖ ((c (lab (gbr i)) / s) • At i)) * Q = (c a / s) • (G i * Q) := by
    intro i a
    rw [hQdef, ← mul_kronecker_mul, Matrix.smul_mul, hAtF, ← hQdef, hGQ, hc, hc, smul_kronecker,
      kronecker_smul, smul_kronecker, smul_smul, smul_smul]
    congr 1
    ring
  have hKr : ∀ a, (g a ⊗ₖ (1 - Fi)) * Q = 0 := by
    intro a
    rw [hQdef, ← mul_kronecker_mul, hFc, kronecker_zero]
  have hid : IdealCM (KFam.mk (C.O j) g)
      ⟨(I × C.O j) ⊕ C.O j,
        Sum.elim (fun q => g q.2 ⊗ₖ ((c (lab (gbr q.1)) / s) • At q.1)) fun a =>
          g a ⊗ₖ (1 - Fi)⟩ (Sum.elim Prod.snd id) := by
    refine ⟨Sum.elim (fun q => (c (lab (gbr q.1)) / s) • At q.1) fun _ => 1 - Fi,
      fun k => by rcases k with q | a <;> rfl, fun a => ?_⟩
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id]
    have h1 : ∑ x : I, ∑ y : C.O j, (if y = a then
        ((c (lab (gbr x)) / s) • At x)ᴴ * ((c (lab (gbr x)) / s) • At x) else 0) = Fi := by
      rw [← hfib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite_eq', ite_eq_left (mem_univ a), conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
    have h2 : ∑ b : C.O j, (if b = a then (1 - Fi)ᴴ * (1 - Fi) else 0) = 1 - Fi := by
      rw [Finset.sum_ite_eq', ite_eq_left (mem_univ a), hFc2]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (show Fi + (1 - Fi) = 1 by abel)
    · convert h1 using 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by congr
    · convert h2 using 1
      exact Finset.sum_congr rfl fun x _ => by congr
  refine ⟨hout, (I × C.O j) ⊕ C.O j, inferInstance, Classical.decEq _,
    Sum.elim (fun q => g q.2 ⊗ₖ ((c (lab (gbr q.1)) / s) • At q.1)) fun a => g a ⊗ₖ (1 - Fi),
    Sum.elim Prod.snd id, Sum.elim (fun q => some (gbr q.1)) fun _ => none, hid,
    fun k => ?_, fun k => ?_, fun k hk => ?_, fun k x hk d₂ hd₂ => ?_, fun x σ h1 h2 => ?_⟩
  · rcases k with q | a
    · exact isBlockLocal_kronecker (hgate j d _) ((hAtl q.1).smul _)
    · exact isBlockLocal_kronecker (hgate j d a) ((Matrix.isSupportedOn_one _).sub hFl)
  · rcases k with q | a
    · change ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) *
          ((g q.2 ⊗ₖ ((c (lab (gbr q.1)) / s) • At q.1)) * Q) =
        (g q.2 ⊗ₖ ((c (lab (gbr q.1)) / s) • At q.1)) * Q
      rw [hKl, Matrix.mul_smul, hout]
    · change ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) * ((g a ⊗ₖ (1 - Fi)) * Q) =
        (g a ⊗ₖ (1 - Fi)) * Q
      rw [hKr, Matrix.mul_zero]
  · rcases k with q | a
    · exact absurd hk (Option.some_ne_none _)
    · exact hKr a
  · rcases k with q | a
    · rw [← Option.some.inj hk]
      exact hupd d₂ hd₂ _ _
    · exact absurd hk (Option.some_ne_none _).symm
  · rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false, Finset.sum_const_zero,
      add_zero, Option.some.injEq]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [Finset.sum_congr rfl fun a _ =>
          mul_mul_conjTranspose_eq_smul_of_filter hQ (hKl i a) h1 h2, ← Finset.sum_smul,
        hu, one_smul]
    · exact Finset.sum_const_zero

open scoped Classical in
/-- **The gadget hypothesis with a logical input filter from correctness of every Kraus
operator** (Gottesman, Definitions 10.10–10.15 at the level of Kraus operators, with
Definitions 10.12–10.14 for a preparation): a trace-preserving block-local family whose
operators act, on the inputs passing `Li ⊗ Fi`, as the Kraus operator of the decoded outcome of
their branch after `Li` times a syndrome operator, with outputs passing `Fo`, acts as an ideal
location in the sense of `Compile.ChanIdealL`, provided either `Li` commutes with the initial
projections of the instrument, or the instrument maps the inputs passing `Li` to multiples of
one operator and every memory with the same instrument ignores its outcome (a reset). -/
theorem chanIdealL_of_kraus {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
    (hgate : C.GateLocal Λ.blk) {j : Fin (n + 2)} {d : M}
    {Li : Matrix (B → Lb) (B → Lb) ℂ} {Fi Fo : Matrix (B → S) (B → S) ℂ}
    (hLi : Li.IsHermitian) (hLL : Li * Li = Li)
    (hLl : Matrix.IsSupportedOn (X := fun _ : B => Lb) Li (Λ.blk j))
    (hFi : Fi.IsHermitian) (hFF : Fi * Fi = Fi)
    (hFl : Matrix.IsSupportedOn (X := fun _ : B => S) Fi (Λ.blk j))
    {I X : Type} [Fintype I]
    {G : I → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ} {gbr : I → X}
    {lab : X → C.O j} (htp : ∑ i, (G i)ᴴ * G i = 1)
    (hloc : ∀ i, IsBlockLocal (G i) (Λ.blk j)) (A : I → Matrix (B → S) (B → S) ℂ)
    (hA : ∀ i, G i * (Li ⊗ₖ Fi) = (C.gate j d (lab (gbr i)) * Li) ⊗ₖ A i)
    (hout : ∀ i, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) * (G i * (Li ⊗ₖ Fi)) =
      G i * (Li ⊗ₖ Fi))
    (hok : (∀ a, Commute Li ((C.gate j d a)ᴴ * C.gate j d a)) ∨
      ((∃ P : Matrix (B → Lb) (B → Lb) ℂ, ∀ a, ∃ c : ℂ, C.gate j d a * Li = c • P) ∧
        ∀ d₂, C.gate j d₂ = C.gate j d → ∀ a a', C.upd j d₂ a = C.upd j d₂ a')) :
    ChanIdealL C Λ j d Li Fi Fo G gbr lab := by
  set g := C.gate j d with hg
  set Q := Li ⊗ₖ Fi with hQdef
  have hQ : Q.IsHermitian := by
    rw [IsHermitian, hQdef, conjTranspose_kronecker, hLi.eq, hFi.eq]
  have hQQ : Q * Q = Q := by rw [hQdef, ← mul_kronecker_mul, hLL, hFF]
  set At : I → Matrix (B → S) (B → S) ℂ := fun i =>
    if g (lab (gbr i)) * Li = 0 then 0 else A i * Fi with hAt
  have hGQ : ∀ i, G i * Q = (g (lab (gbr i)) * Li) ⊗ₖ At i := by
    intro i
    have e : G i * Q = (g (lab (gbr i)) * Li) ⊗ₖ (A i * Fi) := by
      rw [← hQQ, ← Matrix.mul_assoc, hQdef, hA, ← mul_kronecker_mul, Matrix.mul_assoc, hLL]
    rw [e]
    by_cases h0 : g (lab (gbr i)) * Li = 0
    · rw [h0, zero_kronecker, zero_kronecker]
    · rw [show At i = A i * Fi from ite_eq_right h0]
  have hAtF : ∀ i, At i * Fi = At i := by
    intro i
    by_cases h0 : g (lab (gbr i)) * Li = 0
    · rw [show At i = 0 from ite_eq_left h0, Matrix.zero_mul]
    · rw [show At i = A i * Fi from ite_eq_right h0, Matrix.mul_assoc, hFF]
  have hAtl : ∀ i, Matrix.IsSupportedOn (X := fun _ : B => S) (At i) (Λ.blk j) := by
    intro i
    by_cases h0 : g (lab (gbr i)) * Li = 0
    · rw [show At i = 0 from ite_eq_left h0]
      exact Matrix.IsSupportedOn.zero _
    · have hl : IsBlockLocal ((g (lab (gbr i)) * Li) ⊗ₖ At i) (Λ.blk j) := by
        rw [← hGQ]
        exact (hloc i).mul (isBlockLocal_kronecker hLl hFl)
      exact hl.of_kronecker ((hgate j d _).mul hLl) h0
  have hsum : ∑ i, ((g (lab (gbr i)) * Li)ᴴ * (g (lab (gbr i)) * Li)) ⊗ₖ ((At i)ᴴ * At i) =
      Li ⊗ₖ Fi := by
    have h1 : Q * (∑ i, (G i)ᴴ * G i) * Q = Q := by rw [htp, Matrix.mul_one, hQQ]
    rw [Matrix.mul_sum, Matrix.sum_mul] at h1
    rw [← hQdef, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : Q * ((G i)ᴴ * G i) * Q = (G i * Q)ᴴ * (G i * Q) := by
      rw [conjTranspose_mul, hQ.eq]
      simp only [Matrix.mul_assoc]
    rw [e, hGQ, conjTranspose_kronecker, ← mul_kronecker_mul]
  have hAt0 : ∀ i, g (lab (gbr i)) * Li = 0 → At i = 0 := fun i h0 => ite_eq_left h0
  by_cases hcomm : ∀ a, Commute Li ((g a)ᴴ * g a)
  · exact chanIdealL_of_kraus_commute hgate hLi hLL hFi hFF hFl At hGQ hAtF hAt0 hAtl hsum hout
      hcomm
  · obtain ⟨⟨P, hP⟩, hupd⟩ := hok.resolve_left hcomm
    exact chanIdealL_of_kraus_reset hgate hLi hLL hFi hFF hFl At hGQ hAtF hAtl hsum hout
      (fun h => hcomm fun a => h ▸ Commute.zero_left _) P hP hupd

section Decoder

variable {B' W Lb' Rb Eb : Type} [Fintype B'] [DecidableEq B'] [Fintype W] [DecidableEq W]
  [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb] [Fintype Eb] [DecidableEq Eb]
  (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W) (e₀ : W → Eb)

omit [DecidableEq B] in
/-- Decoding is unital. -/
theorem dconj_one : dconj Q eb e₀ 1 = 1 := by
  rw [dconj, Matrix.mul_one, wd_mul_conjTranspose]

omit [DecidableEq B] in
/-- Decoding commutes with the adjoint. -/
theorem conjTranspose_dconj (X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    (dconj Q eb e₀ X)ᴴ = dconj Q eb e₀ Xᴴ := by
  simp only [dconj, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **Decoding keeps a trace-preserving family trace preserving.** -/
theorem sum_dconj_conjTranspose_mul {ι : Type} [Fintype ι]
    (X : ι → Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ)
    (h : ∑ i, (X i)ᴴ * X i = 1) :
    ∑ i, (dconj Q eb e₀ (X i))ᴴ * dconj Q eb e₀ (X i) = 1 := by
  simp only [conjTranspose_dconj, ← dconj_mul]
  rw [← dconj_sum, h, dconj_one]

end Decoder

/-- **Filtering a list sorted increasingly by `p || q`**, when every element satisfying `q`
follows every element satisfying `p` and no element satisfies both, keeps the elements
satisfying `p` and then those satisfying `q`. -/
theorem filter_or_eq_append_of_lt {α : Type} [Preorder α] :
    ∀ {l : List α}, l.Pairwise (· < ·) → ∀ p q : α → Bool,
      (∀ x ∈ l, ∀ y ∈ l, q x = true → p y = true → y < x) →
      (∀ x ∈ l, p x = true → q x = true → False) →
      l.filter (fun x => p x || q x) = l.filter p ++ l.filter q
  | [], _, _, _, _, _ => rfl
  | a :: l, hl, p, q, hpq, hd => by
    rw [List.pairwise_cons] at hl
    have ih := filter_or_eq_append_of_lt hl.2 p q
      (fun x hx y hy => hpq x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
      fun x hx => hd x (List.mem_cons_of_mem a hx)
    by_cases hqa : q a = true
    · have hpa : p a = false := by
        by_contra h
        exact hd a List.mem_cons_self (Bool.not_eq_false _ ▸ h) hqa
      have hnil : l.filter p = [] := List.filter_eq_nil_iff.2 fun y hy hpy =>
        lt_asymm (hl.1 y hy) (hpq a List.mem_cons_self y (List.mem_cons_of_mem a hy) hqa hpy)
      simp [hqa, hpa, ih, hnil]
    · have hqa' : q a = false := by simpa using hqa
      by_cases hpa : p a = true
      · simp [hpa, hqa', ih]
      · simp [hpa, hqa', ih]

/-- The number of faults of a list is monotone in its set of locations. -/
theorem nFaults_le_of_subset {n' : ℕ} (F' : Finset (Fin (n' + 2))) {l₁ l₂ : List (Fin (n' + 2))}
    (h : ∀ x ∈ l₁, x ∈ l₂) : nFaults F' l₁ ≤ nFaults F' l₂ :=
  Finset.card_le_card fun x hx => by
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, h x hx.2⟩

section Follow

variable {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

omit [Fintype L] [DecidableEq L] in
/-- **An ideal location on one fibre of a sigma type**: the family on `Σ d, J d` which is the
ideal location `K d₀` on the fibre of `d₀` and vanishes elsewhere is an ideal location. -/
theorem idealCM_sigma_ite {G : KFam L} {ι : Type} [Fintype ι] [DecidableEq ι] {J : ι → Type}
    [∀ d, Fintype (J d)] (K : ∀ d, J d → Matrix (L × R) (L × R) ℂ) (cl : ∀ d, J d → G.idx)
    (d₀ : ι) (h : IdealCM G ⟨J d₀, K d₀⟩ (cl d₀)) :
    IdealCM G ⟨Σ d, J d, fun q => if q.1 = d₀ then K q.1 q.2 else 0⟩ fun q => cl q.1 q.2 := by
  classical
  obtain ⟨A, hA, hs⟩ := h
  let W : ∀ d, J d → Matrix R R ℂ := fun d => if hd : d = d₀ then hd ▸ A else fun _ => 0
  have hW : W d₀ = A := by simp [W]
  refine ⟨fun q => W q.1 q.2, fun q => ?_, fun a => ?_⟩
  · obtain ⟨d, z⟩ := q
    by_cases hd : d = d₀
    · subst hd
      change (if d = d then K d z else 0) = G.op (cl d z) ⊗ₖ W d z
      simp only [↓reduceIte, hW]
      exact hA z
    · change (if d = d₀ then K d z else 0) = G.op (cl d z) ⊗ₖ W d z
      simp [W, hd]
  · rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single d₀]
    · have h1 := hs a
      rw [Finset.sum_filter] at h1
      simpa [hW] using h1
    · intro d _ hd
      simp [W, hd]
    · simp

end Follow

section FollowL

variable {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- **An ideal location followed by a family on the branches of its outcomes**: on the branch
`kbr k = some x` of the operator `K k`, the operators `Kx x p * ((1 ⊗ Fo) * K k)`, completed by
`(1 ⊗ (1 - Fo)) * K k`; the operator `K k` itself on the other branches. -/
noncomputable def followK {Ik X P : Type} (Fo : Matrix R R ℂ)
    (K : Ik → Matrix (L × R) (L × R) ℂ) (kbr : Ik → Option X)
    (Kx : X → P → Matrix (L × R) (L × R) ℂ) : (Ik × P) ⊕ Ik → Matrix (L × R) (L × R) ℂ :=
  Sum.elim (fun q => (kbr q.1).elim 0 fun x => Kx x q.2 * (((1 : Matrix L L ℂ) ⊗ₖ Fo) * K q.1))
    fun k => (kbr k).elim (K k) fun _ => ((1 : Matrix L L ℂ) ⊗ₖ (1 - Fo)) * K k

/-- **An ideal location followed by a logical identity on the outputs passing `Fo` is an ideal
location** (`Compile.followK`): if the operators `K k` form an ideal location of `G` and after
every branch `x` the trace-preserving family `Kx x` acts as the identity on the logical system
for the inputs passing `Fo`, the operators of `followK` form an ideal location of `G` with the
outcomes of `K`. -/
theorem idealCM_followK {G : KFam L} (hne : ∀ a, G.op a ≠ 0) {Ik X P : Type} [Fintype Ik]
    [Fintype P] {K : Ik → Matrix (L × R) (L × R) ℂ} {cl : Ik → G.idx}
    (hK : IdealCM G ⟨Ik, K⟩ cl) {Fo : Matrix R R ℂ} (hFo : Fo.IsHermitian)
    (hFoo : Fo * Fo = Fo) (kbr : Ik → Option X) (Kx : X → P → Matrix (L × R) (L × R) ℂ)
    (hKx : ∀ x, ∑ p, (Kx x p)ᴴ * Kx x p = 1)
    (hA : ∀ x p, ∃ A, Kx x p * ((1 : Matrix L L ℂ) ⊗ₖ Fo) = (1 : Matrix L L ℂ) ⊗ₖ A) :
    IdealCM G ⟨(Ik × P) ⊕ Ik, followK Fo K kbr Kx⟩ (Sum.elim (fun q => cl q.1) cl) := by
  classical
  obtain ⟨Sy, hSy, hSys⟩ := hK
  choose A hA using hA
  have hSy' : ∀ k, K k = G.op (cl k) ⊗ₖ Sy k := hSy
  have hQo : ((1 : Matrix L L ℂ) ⊗ₖ Fo)ᴴ = (1 : Matrix L L ℂ) ⊗ₖ Fo := by
    rw [conjTranspose_kronecker, conjTranspose_one, hFo.eq]
  have hAs : ∀ k x, ∑ p, (A x p)ᴴ * A x p = Fo := fun k x => by
    have h1 : (1 : Matrix L L ℂ) ≠ 0 := fun h =>
      hne (cl k) (by rw [← Matrix.mul_one (G.op (cl k)), h, Matrix.mul_zero])
    refine eq_of_kronecker_eq_left h1 ?_
    calc (1 : Matrix L L ℂ) ⊗ₖ ∑ p, (A x p)ᴴ * A x p
        = ∑ p, ((1 : Matrix L L ℂ) ⊗ₖ A x p)ᴴ * ((1 : Matrix L L ℂ) ⊗ₖ A x p) := by
          rw [HilbertExRec.kronecker_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
      _ = ((1 : Matrix L L ℂ) ⊗ₖ Fo) * (∑ p, (Kx x p)ᴴ * Kx x p) *
          ((1 : Matrix L L ℂ) ⊗ₖ Fo) := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← hA, conjTranspose_mul, hQo]
          simp only [Matrix.mul_assoc]
      _ = (1 : Matrix L L ℂ) ⊗ₖ Fo := by
          rw [hKx, Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul, hFoo]
  have hFc : (1 - Fo)ᴴ * (1 - Fo) = 1 - Fo := by
    rw [conjTranspose_sub, conjTranspose_one, hFo.eq, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hFoo, sub_self, sub_zero]
  refine ⟨Sum.elim (fun q => (kbr q.1).elim 0 fun x => A x q.2 * Sy q.1)
    fun k => (kbr k).elim (Sy k) fun _ => (1 - Fo) * Sy k, fun z => ?_, fun a => ?_⟩
  · rcases z with ⟨k, p⟩ | k
    · change (kbr k).elim 0 (fun x => Kx x p * (((1 : Matrix L L ℂ) ⊗ₖ Fo) * K k)) =
        G.op (cl k) ⊗ₖ (kbr k).elim 0 (fun x => A x p * Sy k)
      cases kbr k with
      | none => exact (kronecker_zero _).symm
      | some x =>
        change Kx x p * (((1 : Matrix L L ℂ) ⊗ₖ Fo) * K k) = G.op (cl k) ⊗ₖ (A x p * Sy k)
        rw [← Matrix.mul_assoc, hA, hSy', ← mul_kronecker_mul, Matrix.one_mul]
    · change (kbr k).elim (K k) (fun _ => ((1 : Matrix L L ℂ) ⊗ₖ (1 - Fo)) * K k) =
        G.op (cl k) ⊗ₖ (kbr k).elim (Sy k) (fun _ => (1 - Fo) * Sy k)
      cases kbr k with
      | none => exact hSy' k
      | some x =>
        change ((1 : Matrix L L ℂ) ⊗ₖ (1 - Fo)) * K k = G.op (cl k) ⊗ₖ ((1 - Fo) * Sy k)
        rw [hSy', ← mul_kronecker_mul, Matrix.one_mul]
  · have hk : ∀ k, ∑ p, ((kbr k).elim 0 fun x => A x p * Sy k)ᴴ *
        ((kbr k).elim 0 fun x => A x p * Sy k) +
        ((kbr k).elim (Sy k) fun _ => (1 - Fo) * Sy k)ᴴ *
          ((kbr k).elim (Sy k) fun _ => (1 - Fo) * Sy k) = (Sy k)ᴴ * Sy k := by
      intro k
      cases kbr k with
      | none => simp
      | some x =>
        change ∑ p, (A x p * Sy k)ᴴ * (A x p * Sy k) + ((1 - Fo) * Sy k)ᴴ * ((1 - Fo) * Sy k) =
          (Sy k)ᴴ * Sy k
        have h1 : ∑ p, (A x p * Sy k)ᴴ * (A x p * Sy k) = (Sy k)ᴴ * Fo * Sy k := by
          rw [← hAs k x, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        have h2 : ((1 - Fo) * Sy k)ᴴ * ((1 - Fo) * Sy k) = (Sy k)ᴴ * (1 - Fo) * Sy k := by
          rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Fo)ᴴ, hFc,
            Matrix.mul_assoc]
        rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have hs := hSys a
    rw [Finset.sum_filter] at hs ⊢
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hs
    by_cases h : cl k = a
    · simp only [Sum.elim_inl, Sum.elim_inr, h, ite_true]
      exact hk k
    · simp [h]

omit [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- **Agreement of two families on the filtered Hermitian inputs extends to the inputs filtered
on both sides.** -/
theorem sum_conj_eq_of_filter {ι κ : Type} (s : Finset ι) (t : Finset κ) {N : Type}
    [Fintype N] (Y : ι → Matrix N N ℂ) (Z : κ → Matrix N N ℂ) {P : Matrix N N ℂ}
    (hP : P.IsHermitian)
    (h : ∀ σ : Matrix N N ℂ, P * σ = σ → σ.IsHermitian →
      ∑ i ∈ s, Y i * σ * (Y i)ᴴ = ∑ i ∈ t, Z i * σ * (Z i)ᴴ)
    {σ : Matrix N N ℂ} (h1 : P * σ = σ) (h2 : σ * P = σ) :
    ∑ i ∈ s, Y i * σ * (Y i)ᴴ = ∑ i ∈ t, Z i * σ * (Z i)ᴴ := by
  have hA : (σ + σᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have hB : (Complex.I • (σ - σᴴ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hσH : P * σᴴ = σᴴ := by rw [← hP.eq, ← conjTranspose_mul, h2]
  have hA' : P * (σ + σᴴ) = σ + σᴴ := by rw [Matrix.mul_add, h1, hσH]
  have hB' : P * (Complex.I • (σ - σᴴ)) = Complex.I • (σ - σᴴ) := by
    rw [Matrix.mul_smul, Matrix.mul_sub, h1, hσH]
  have key : ∀ {ι' : Type} (u : Finset ι') (W : ι' → Matrix N N ℂ),
      (2 : ℂ) • ∑ i ∈ u, W i * σ * (W i)ᴴ = ∑ i ∈ u, W i * (σ + σᴴ) * (W i)ᴴ -
        Complex.I • ∑ i ∈ u, W i * (Complex.I • (σ - σᴴ)) * (W i)ᴴ := by
    intro ι' u W
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    module
  have e := key s Y
  rw [h _ hA' hA, h _ hB' hB, ← key t Z] at e
  exact smul_right_injective _ two_ne_zero e

end FollowL

section FrameFollow

variable {R Fr : Type} [Fintype R] [DecidableEq R] [Fintype Fr] [DecidableEq Fr]

/-- The embeddings in all the frames resolve the identity. -/
theorem sum_frEmb_mul_conjTranspose :
    ∑ f : B → Fr, frEmb (Lb := Lb) (R := R) f * (frEmb f)ᴴ = 1 := by
  calc ∑ f : B → Fr, frEmb (Lb := Lb) (R := R) f * (frEmb f)ᴴ
      = ∑ f : B → Fr, frK (1 : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
          (Matrix.single f f 1) :=
        Finset.sum_congr rfl fun f _ => by rw [← frEmb_mul_mul_conjTranspose, Matrix.mul_one]
    _ = 1 := by rw [← frK_sum_right, Matrix.sum_single_one, frK_one]

omit [DecidableEq Lb] [DecidableEq R] in
/-- **Agreement of two families on the filtered Hermitian inputs extends to the registers with
frames**, the two families acting trivially on the frames. -/
theorem sum_frK_conj_eq {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (Y : ι → Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    (Z : κ → Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    {P : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ} (hP : P.IsHermitian)
    (h : ∀ σ, P * σ = σ → σ.IsHermitian →
      ∑ i ∈ s, Y i * σ * (Y i)ᴴ = ∑ i ∈ t, Z i * σ * (Z i)ᴴ)
    {σ : Matrix ((B → Lb) × (B → R × Fr)) ((B → Lb) × (B → R × Fr)) ℂ}
    (hσ : frK P 1 * σ = σ) (hH : σ.IsHermitian) :
    ∑ i ∈ s, frK (Y i) 1 * σ * (frK (Y i) 1)ᴴ = ∑ i ∈ t, frK (Z i) 1 * σ * (frK (Z i) 1)ᴴ := by
  classical
  have hE : ∀ (W : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ) (f : B → Fr),
      frK W 1 * frEmb f = frEmb f * W := fun W f =>
    frK_mul_frEmb W fun τ => by rw [Matrix.one_apply]
  have hEs : ∀ (W : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ) (f : B → Fr),
      (frEmb f)ᴴ * frK W 1 = W * (frEmb f)ᴴ := fun W f => by
    have := congrArg conjTranspose (hE Wᴴ f)
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, frK_conjTranspose,
      conjTranspose_conjTranspose, conjTranspose_one] at this
  have hσ' : σ * frK P 1 = σ := by
    have := congrArg conjTranspose hσ
    rwa [conjTranspose_mul, hH.eq, frK_conjTranspose, hP.eq, conjTranspose_one] at this
  have hdec : ∀ (W : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ),
      frK W 1 * σ * (frK W 1)ᴴ = ∑ f : B → Fr, ∑ f' : B → Fr,
        frEmb f * (W * ((frEmb f)ᴴ * σ * frEmb f') * Wᴴ) * (frEmb f')ᴴ := fun W => by
    conv_lhs => rw [← Matrix.one_mul σ, ← Matrix.mul_one σ, ← sum_frEmb_mul_conjTranspose]
    simp only [Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => ?_
    rw [frK_conjTranspose, conjTranspose_one]
    simp only [← Matrix.mul_assoc]
    rw [hE W f, Matrix.mul_assoc _ (frEmb f')ᴴ, hEs]
    simp only [Matrix.mul_assoc]
  have h1 : ∀ f f' : B → Fr, P * ((frEmb f)ᴴ * σ * frEmb f') = (frEmb f)ᴴ * σ * frEmb f' :=
    fun f f' => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hEs, Matrix.mul_assoc _ (frK P 1), hσ]
  have h2 : ∀ f f' : B → Fr, (frEmb f)ᴴ * σ * frEmb f' * P = (frEmb f)ᴴ * σ * frEmb f' :=
    fun f f' => by
      rw [Matrix.mul_assoc, ← hE, ← Matrix.mul_assoc, Matrix.mul_assoc _ σ, hσ']
  calc ∑ i ∈ s, frK (Y i) 1 * σ * (frK (Y i) 1)ᴴ
      = ∑ f : B → Fr, ∑ f' : B → Fr, frEmb f *
          (∑ i ∈ s, Y i * ((frEmb f)ᴴ * σ * frEmb f') * (Y i)ᴴ) * (frEmb f')ᴴ := by
        simp only [hdec, Matrix.mul_sum, Matrix.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => Finset.sum_comm
    _ = ∑ f : B → Fr, ∑ f' : B → Fr, frEmb f *
          (∑ i ∈ t, Z i * ((frEmb f)ᴴ * σ * frEmb f') * (Z i)ᴴ) * (frEmb f')ᴴ := by
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => ?_
        rw [sum_conj_eq_of_filter s t Y Z hP h (h1 f f') (h2 f f')]
    _ = _ := by
        symm
        simp only [hdec, Matrix.mul_sum, Matrix.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => Finset.sum_comm

omit [Fintype Lb] [DecidableEq Lb] in
/-- **Ideal locations in given frames assemble to an ideal location on the registers with
frames**: if for every `g` the operators `N g z` form an ideal location of `G` and the frame
operators satisfy `(Φ g z)ᴴ * Φ g z = Pr g` with `∑ g, Pr g = 1`, the operators
`frK (N g z) (Φ g z)` form an ideal location of `G`. -/
theorem idealCM_frK {G : KFam (B → Lb)} {Γ : Type} [Fintype Γ] {J : Γ → Type}
    [∀ g, Fintype (J g)] (N : ∀ g, J g → Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    (cl : ∀ g, J g → G.idx) (hN : ∀ g, IdealCM G ⟨J g, N g⟩ (cl g))
    (Φ : ∀ g, J g → Matrix (B → Fr) (B → Fr) ℂ) (Pr : Γ → Matrix (B → Fr) (B → Fr) ℂ)
    (hΦ : ∀ g z, (Φ g z)ᴴ * Φ g z = Pr g) (hPr : ∑ g, Pr g = 1) :
    IdealCM G ⟨Σ g, J g, fun q => frK (N q.1 q.2) (Φ q.1 q.2)⟩ fun q => cl q.1 q.2 := by
  classical
  choose A hA hAs using hN
  have hA' : ∀ g k, N g k = G.op (cl g k) ⊗ₖ A g k := hA
  refine ⟨fun q => (A q.1 q.2 ⊗ₖ Φ q.1 q.2).submatrix (BlockCode.pairEquiv B R Fr)
    (BlockCode.pairEquiv B R Fr), fun q => ?_, fun a => ?_⟩
  · change frK (N q.1 q.2) (Φ q.1 q.2) = G.op (cl q.1 q.2) ⊗ₖ _
    rw [hA', frK_kronecker]
  · have e : ∀ g z, ((A g z ⊗ₖ Φ g z).submatrix (BlockCode.pairEquiv B R Fr)
        (BlockCode.pairEquiv B R Fr))ᴴ * (A g z ⊗ₖ Φ g z).submatrix (BlockCode.pairEquiv B R Fr)
        (BlockCode.pairEquiv B R Fr) = (((A g z)ᴴ * A g z) ⊗ₖ Pr g).submatrix
          (BlockCode.pairEquiv B R Fr) (BlockCode.pairEquiv B R Fr) := fun g z => by
      rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
        ← mul_kronecker_mul, hΦ]
    have hsub : ∀ {ι : Type} (u : Finset ι)
        (F : ι → Matrix ((B → R) × (B → Fr)) ((B → R) × (B → Fr)) ℂ),
        ∑ i ∈ u, (F i).submatrix (BlockCode.pairEquiv B R Fr) (BlockCode.pairEquiv B R Fr) =
          (∑ i ∈ u, F i).submatrix (BlockCode.pairEquiv B R Fr)
            (BlockCode.pairEquiv B R Fr) := fun u F => by
      ext x y
      simp only [Matrix.sum_apply, submatrix_apply]
    rw [Finset.sum_filter, Fintype.sum_sigma]
    have e2 : ∀ g, (∑ z : J g, if cl g z = a then ((A g z ⊗ₖ Φ g z).submatrix
        (BlockCode.pairEquiv B R Fr) (BlockCode.pairEquiv B R Fr))ᴴ *
        (A g z ⊗ₖ Φ g z).submatrix (BlockCode.pairEquiv B R Fr)
          (BlockCode.pairEquiv B R Fr) else 0) =
        ((1 : Matrix (B → R) (B → R) ℂ) ⊗ₖ Pr g).submatrix (BlockCode.pairEquiv B R Fr)
          (BlockCode.pairEquiv B R Fr) := fun g => by
      have h := hAs g a
      rw [Finset.sum_filter] at h
      simp only [e]
      rw [← h, ← Finset.sum_filter, ← Finset.sum_filter, hsub, ← sum_kronecker]
    simp only [e2]
    rw [hsub, ← HilbertExRec.kronecker_sum, hPr, one_kronecker_one, submatrix_one_equiv]

/-- **An ideal location followed by a family agrees, on the registers with frames, with the
gadget followed by that family** (`Compile.followK`). Let the outputs of `K` on the inputs
passing `Pin` pass `1 ⊗ Fo`, let `K` vanish on these inputs off the branches, and let it agree
with the gadget `G` branch by branch on the Hermitian inputs passing `Pin`. Then on a Hermitian
input passing `frK Pin 1` the operators of `followK`, followed on the frames by `Φ'`, act as the
paths `Kx (gbr i) p * G i` followed on the frames by `Φ (gbr i) p`, outcome by outcome. -/
theorem sum_followK_frK_agree {Ik X P Pg O : Type} [Fintype Ik] [Finite X] [DecidableEq X]
    [Fintype P] [Fintype Pg] {K : Ik → Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ}
    {Pin : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ} (hPin : Pin.IsHermitian)
    {Fo : Matrix (B → R) (B → R) ℂ} (hFoo : Fo * Fo = Fo)
    (hout : ∀ k, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) * (K k * Pin) = K k * Pin)
    (kbr : Ik → Option X) (hnone : ∀ k, kbr k = none → K k * Pin = 0)
    (Kx : X → P → Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
    (Φ : X → P → Matrix (B → Fr) (B → Fr) ℂ) (Φ' : (Ik × P) ⊕ Ik → Matrix (B → Fr) (B → Fr) ℂ)
    (hΦ : ∀ k p x, kbr k = some x → Φ' (Sum.inl (k, p)) = Φ x p)
    {G : Pg → Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ} {gbr : Pg → X}
    (hag : ∀ x σ', Pin * σ' = σ' → σ'.IsHermitian →
      ∑ k with kbr k = some x, K k * σ' * (K k)ᴴ = ∑ i with gbr i = x, G i * σ' * (G i)ᴴ)
    {σ : Matrix ((B → Lb) × (B → R × Fr)) ((B → Lb) × (B → R × Fr)) ℂ}
    (hσ : frK Pin 1 * σ = σ) (hH : σ.IsHermitian)
    (c : Ik → O) (Po : O → Prop) [DecidablePred Po] (Px : X → Prop) [DecidablePred Px]
    (hP : ∀ k x, kbr k = some x → (Po (c k) ↔ Px x)) :
    ∑ z with Po (Sum.elim (fun q : Ik × P => c q.1) c z),
      frK (followK Fo K kbr Kx z) (Φ' z) * σ * (frK (followK Fo K kbr Kx z) (Φ' z))ᴴ =
    ∑ i, ∑ p, if Px (gbr i) then
      frK (Kx (gbr i) p * G i) (Φ (gbr i) p) * σ *
        (frK (Kx (gbr i) p * G i) (Φ (gbr i) p))ᴴ else 0 := by
  classical
  have := Fintype.ofFinite X
  have hPf : (frK Pin (1 : Matrix (B → Fr) (B → Fr) ℂ))ᴴ = frK Pin 1 := by
    rw [frK_conjTranspose, hPin.eq, conjTranspose_one]
  have hσ' : σ * frK Pin 1 = σ := by
    have := congrArg conjTranspose hσ
    rwa [conjTranspose_mul, hH.eq, hPf] at this
  have hfil : ∀ (Y : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
      (Ψ : Matrix (B → Fr) (B → Fr) ℂ),
      frK Y Ψ * σ * (frK Y Ψ)ᴴ = frK (Y * Pin) Ψ * σ * (frK (Y * Pin) Ψ)ᴴ := fun Y Ψ => by
    have e : frK (Y * Pin) Ψ = frK Y Ψ * frK Pin 1 := by rw [frK_mul, Matrix.mul_one]
    rw [e, conjTranspose_mul, hPf]
    calc _ = frK Y Ψ * (frK Pin 1 * σ * frK Pin 1) * (frK Y Ψ)ᴴ := by rw [hσ, hσ']
      _ = _ := by simp only [Matrix.mul_assoc]
  have hsplit : ∀ (Y Y' : Matrix ((B → Lb) × (B → R)) ((B → Lb) × (B → R)) ℂ)
      (Ψ : Matrix (B → Fr) (B → Fr) ℂ),
      frK (Y * Y') Ψ * σ * (frK (Y * Y') Ψ)ᴴ =
        frK Y Ψ * (frK Y' 1 * σ * (frK Y' 1)ᴴ) * (frK Y Ψ)ᴴ := fun Y Y' Ψ => by
    have e : frK (Y * Y') Ψ = frK Y Ψ * frK Y' 1 := by rw [frK_mul, Matrix.mul_one]
    rw [e, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  let Ψ : X → Matrix ((B → Lb) × (B → R × Fr)) ((B → Lb) × (B → R × Fr)) ℂ →
      Matrix ((B → Lb) × (B → R × Fr)) ((B → Lb) × (B → R × Fr)) ℂ := fun x Y =>
    if Px x then ∑ p, frK (Kx x p) (Φ x p) * Y * (frK (Kx x p) (Φ x p))ᴴ else 0
  have hΨs : ∀ {ι : Type} (x : X) (s : Finset ι)
      (f : ι → Matrix ((B → Lb) × (B → R × Fr)) ((B → Lb) × (B → R × Fr)) ℂ),
      Ψ x (∑ i ∈ s, f i) = ∑ i ∈ s, Ψ x (f i) := fun x s f => by
    simp only [Ψ]
    split_ifs
    · simp only [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_comm
    · simp
  set T : (Ik × P) ⊕ Ik → Matrix ((B → Lb) × (B → R × Fr)) ((B → Lb) × (B → R × Fr)) ℂ :=
    fun z => frK (followK Fo K kbr Kx z) (Φ' z) * σ * (frK (followK Fo K kbr Kx z) (Φ' z))ᴴ
    with hT
  have hr : ∀ k, T (Sum.inr k) = 0 := fun k => by
    simp only [hT]
    rw [hfil]
    simp only [followK, Sum.elim_inr]
    cases hk : kbr k with
    | none =>
      rw [Option.elim, hnone k hk, frK_zero, Matrix.zero_mul, Matrix.zero_mul]
    | some x =>
      rw [Option.elim, Matrix.mul_assoc _ (K k) Pin, ← hout k, ← Matrix.mul_assoc,
        ← mul_kronecker_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, hFoo, sub_self,
        kronecker_zero, Matrix.zero_mul, frK_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hl : ∀ k p, T (Sum.inl (k, p)) = (kbr k).elim 0 fun x =>
      frK (Kx x p) (Φ x p) * (frK (K k) 1 * σ * (frK (K k) 1)ᴴ) * (frK (Kx x p) (Φ x p))ᴴ :=
    fun k p => by
      simp only [hT, followK, Sum.elim_inl]
      cases hk : kbr k with
      | none => simp only [Option.elim, frK_zero, Matrix.zero_mul]
      | some x =>
        simp only [Option.elim]
        rw [hΦ k p x hk, hfil, Matrix.mul_assoc (Kx x p),
          Matrix.mul_assoc ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) (K k) Pin, hout,
          ← Matrix.mul_assoc (Kx x p) (K k) Pin, ← hfil, hsplit]
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change ∑ k, ∑ p, (if Po (c k) then T (Sum.inl (k, p)) else 0) +
    ∑ k, (if Po (c k) then T (Sum.inr k) else 0) = _
  simp only [hr, ite_self, Finset.sum_const_zero, add_zero]
  calc _ = ∑ k, (kbr k).elim 0 (fun x => Ψ x (frK (K k) 1 * σ * (frK (K k) 1)ᴴ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hl]
        cases hk : kbr k with
        | none => simp
        | some x =>
          have hpx := hP k x hk
          simp only [Option.elim, Ψ]
          by_cases hx : Px x
          · simp only [hpx.2 hx, hx, ite_true]
          · simp only [mt hpx.1 hx, hx, ite_false, Finset.sum_const_zero]
    _ = ∑ x, Ψ x (∑ k with kbr k = some x, frK (K k) 1 * σ * (frK (K k) 1)ᴴ) := by
        simp_rw [hΨs]
        rw [← Finset.sum_fiberwise univ kbr, Fintype.sum_option]
        rw [Finset.sum_eq_zero fun k hk => by rw [(Finset.mem_filter.1 hk).2]; rfl, zero_add]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k hk => ?_
        rw [(Finset.mem_filter.1 hk).2]
        rfl
    _ = ∑ x, Ψ x (∑ i with gbr i = x, frK (G i) 1 * σ * (frK (G i) 1)ᴴ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sum_frK_conj_eq _ _ K G hPin (hag x) hσ hH]
    _ = ∑ i, Ψ (gbr i) (frK (G i) 1 * σ * (frK (G i) 1)ᴴ) := by
        simp_rw [hΨs]
        rw [← Finset.sum_fiberwise univ gbr]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.1 hi).2]
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Ψ]
        split_ifs
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [hsplit]
        · simp

end FrameFollow

end Compile

end HilbertMB
