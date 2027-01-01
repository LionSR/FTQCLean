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
* `Compile.idealCM_follow`, `Compile.sum_follow_agree`: an ideal location followed by a family
  that is the logical identity on its filtered outputs.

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

/-- **An ideal location followed by a logical identity on its filtered outputs is an ideal
location**: if the operators `K k` form an ideal location of `G` whose outputs on the inputs
passing `Fi` pass `Fo`, and after every branch `x` the trace-preserving family `Kx x` acts as
the identity on the logical system for the inputs passing `Fo`, then the operators
`Kx x p * K k * (1 ⊗ Fi)` on the branches `kbr k = some x`, completed by `K k * (1 ⊗ (1 - Fi))`,
form an ideal location of `G` with the same outcomes. -/
theorem idealCM_follow {G : KFam L} (hne : ∀ a, G.op a ≠ 0) {Ik X P : Type} [Fintype Ik]
    [Fintype P] {K : Ik → Matrix (L × R) (L × R) ℂ} {cl : Ik → G.idx}
    (hK : IdealCM G ⟨Ik, K⟩ cl) {Fi Fo : Matrix R R ℂ} (hFi : Fi.IsHermitian)
    (hFF : Fi * Fi = Fi) (hFo : Fo.IsHermitian) (hFoo : Fo * Fo = Fo) (kbr : Ik → Option X)
    (Kx : X → P → Matrix (L × R) (L × R) ℂ) (hKx : ∀ x, ∑ p, (Kx x p)ᴴ * Kx x p = 1)
    (hA : ∀ x p, ∃ A, Kx x p * ((1 : Matrix L L ℂ) ⊗ₖ Fo) = (1 : Matrix L L ℂ) ⊗ₖ A)
    (hout : ∀ k, ((1 : Matrix L L ℂ) ⊗ₖ Fo) * (K k * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) =
      K k * ((1 : Matrix L L ℂ) ⊗ₖ Fi))
    (hnone : ∀ k, kbr k = none → K k * ((1 : Matrix L L ℂ) ⊗ₖ Fi) = 0) :
    IdealCM G ⟨(Ik × P) ⊕ Ik, Sum.elim
      (fun q => (kbr q.1).elim 0 fun x => Kx x q.2 * K q.1 * ((1 : Matrix L L ℂ) ⊗ₖ Fi))
      fun k => K k * ((1 : Matrix L L ℂ) ⊗ₖ (1 - Fi))⟩ (Sum.elim (fun q => cl q.1) cl) := by
  classical
  obtain ⟨Sy, hSy, hSys⟩ := hK
  choose A hA using hA
  have hSy' : ∀ k, K k = G.op (cl k) ⊗ₖ Sy k := hSy
  have hY : ∀ k, Fo * (Sy k * Fi) = Sy k * Fi := fun k => by
    have h := hout k
    rw [hSy', ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at h
    exact eq_of_kronecker_eq_left (hne (cl k)) h
  have hN : ∀ k, kbr k = none → Sy k * Fi = 0 := fun k hk => by
    have h := hnone k hk
    rw [hSy', ← mul_kronecker_mul, Matrix.mul_one, ← kronecker_zero (G.op (cl k))] at h
    exact eq_of_kronecker_eq_left (hne (cl k)) h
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
  refine ⟨Sum.elim (fun q => (kbr q.1).elim 0 fun x => A x q.2 * (Sy q.1 * Fi))
    fun k => Sy k * (1 - Fi), fun z => ?_, fun a => ?_⟩
  · rcases z with ⟨k, p⟩ | k
    · change (kbr k).elim 0 (fun x => Kx x p * K k * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) =
        G.op (cl k) ⊗ₖ (kbr k).elim 0 (fun x => A x p * (Sy k * Fi))
      cases hk : kbr k with
      | none => exact (kronecker_zero _).symm
      | some x =>
        change Kx x p * K k * ((1 : Matrix L L ℂ) ⊗ₖ Fi) = G.op (cl k) ⊗ₖ (A x p * (Sy k * Fi))
        rw [Matrix.mul_assoc, ← hout, ← Matrix.mul_assoc, hA, hSy', ← mul_kronecker_mul,
          ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    · change K k * ((1 : Matrix L L ℂ) ⊗ₖ (1 - Fi)) = G.op (cl k) ⊗ₖ (Sy k * (1 - Fi))
      rw [hSy', ← mul_kronecker_mul, Matrix.mul_one]
  · have hk1 : ∀ k, ∑ p, ((kbr k).elim 0 fun x => A x p * (Sy k * Fi))ᴴ *
        ((kbr k).elim 0 fun x => A x p * (Sy k * Fi)) = (Sy k * Fi)ᴴ * (Sy k * Fi) := by
      intro k
      cases hk : kbr k with
      | none => simp [hN k hk]
      | some x =>
        change ∑ p, (A x p * (Sy k * Fi))ᴴ * (A x p * (Sy k * Fi)) = _
        calc ∑ p, (A x p * (Sy k * Fi))ᴴ * (A x p * (Sy k * Fi))
            = (Sy k * Fi)ᴴ * (∑ p, (A x p)ᴴ * A x p) * (Sy k * Fi) := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [conjTranspose_mul]
              simp only [Matrix.mul_assoc]
          _ = (Sy k * Fi)ᴴ * (Sy k * Fi) := by rw [hAs k, Matrix.mul_assoc, hY]
    have hk2 : ∀ k, (Sy k * Fi)ᴴ * (Sy k * Fi) + (Sy k * (1 - Fi))ᴴ * (Sy k * (1 - Fi)) =
        Fi * ((Sy k)ᴴ * Sy k) * Fi + (1 - Fi) * ((Sy k)ᴴ * Sy k) * (1 - Fi) := fun k => by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hFi.eq]
      simp only [Matrix.mul_assoc]
    have hs := hSys a
    rw [Finset.sum_filter] at hs ⊢
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    calc _ = ∑ k, if cl k = a then
          Fi * ((Sy k)ᴴ * Sy k) * Fi + (1 - Fi) * ((Sy k)ᴴ * Sy k) * (1 - Fi) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases h : cl k = a
          · simp only [Sum.elim_inl, Sum.elim_inr, h, ite_true]
            rw [← hk2, ← hk1]
          · simp [h]
      _ = Fi * (∑ k, if cl k = a then (Sy k)ᴴ * Sy k else 0) * Fi +
          (1 - Fi) * (∑ k, if cl k = a then (Sy k)ᴴ * Sy k else 0) * (1 - Fi) := by
          rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
      _ = 1 := by
          rw [hs, Matrix.mul_one, Matrix.mul_one, hFF, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_sub, Matrix.mul_one, hFF, sub_self, sub_zero, add_sub_cancel]

/-- **An ideal location followed by a family agrees with the gadget followed by that family**:
if on a Hermitian input passing `1 ⊗ Fi` the ideal location `K` agrees branch by branch with
the gadget `G`, then the operators `Kx x p * K k * (1 ⊗ Fi)` on the branches `kbr k = some x`,
completed by `K k * (1 ⊗ (1 - Fi))`, act on that input as the paths `Kx (gbr i) p * G i`,
outcome by outcome. -/
theorem sum_follow_agree {Ik X P Pg O : Type} [Fintype Ik] [Finite X] [DecidableEq X]
    [Fintype P] [Fintype Pg] {K : Ik → Matrix (L × R) (L × R) ℂ} {Fi : Matrix R R ℂ}
    (hFi : Fi.IsHermitian) (kbr : Ik → Option X) (Kx : X → P → Matrix (L × R) (L × R) ℂ)
    {G : Pg → Matrix (L × R) (L × R) ℂ} {gbr : Pg → X} {σ : Matrix (L × R) (L × R) ℂ}
    (hσ : ((1 : Matrix L L ℂ) ⊗ₖ Fi) * σ = σ) (hH : σ.IsHermitian)
    (hag : ∀ x, ∑ k with kbr k = some x, K k * σ * (K k)ᴴ =
      ∑ i with gbr i = x, G i * σ * (G i)ᴴ)
    (c : Ik → O) (Po : O → Prop) [DecidablePred Po] (Px : X → Prop) [DecidablePred Px]
    (hP : ∀ k x, kbr k = some x → (Po (c k) ↔ Px x)) :
    ∑ z with Po (Sum.elim (fun q : Ik × P => c q.1) c z),
      Sum.elim (fun q => (kbr q.1).elim 0 fun x => Kx x q.2 * K q.1 * ((1 : Matrix L L ℂ) ⊗ₖ Fi))
        (fun k => K k * ((1 : Matrix L L ℂ) ⊗ₖ (1 - Fi))) z * σ *
      (Sum.elim (fun q => (kbr q.1).elim 0 fun x => Kx x q.2 * K q.1 *
        ((1 : Matrix L L ℂ) ⊗ₖ Fi)) (fun k => K k * ((1 : Matrix L L ℂ) ⊗ₖ (1 - Fi))) z)ᴴ =
    ∑ i, ∑ p, if Px (gbr i) then Kx (gbr i) p * G i * σ * (Kx (gbr i) p * G i)ᴴ else 0 := by
  classical
  have := Fintype.ofFinite X
  set Q := (1 : Matrix L L ℂ) ⊗ₖ Fi
  have hQ : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hFi.eq]
  have hσ' : σ * Q = σ := by
    have := congrArg conjTranspose hσ
    rwa [conjTranspose_mul, hQ.eq, hH.eq] at this
  have hz : (1 : Matrix L L ℂ) ⊗ₖ (1 - Fi) * σ = 0 := by
    have e : (1 : Matrix L L ℂ) ⊗ₖ (1 - Fi) = 1 - Q := by
      rw [eq_sub_iff_add_eq, ← kronecker_add, sub_add_cancel, one_kronecker_one]
    rw [e, Matrix.sub_mul, Matrix.one_mul, hσ, sub_self]
  let Ψ : X → Matrix (L × R) (L × R) ℂ → Matrix (L × R) (L × R) ℂ := fun x Y =>
    if Px x then ∑ p, Kx x p * Y * (Kx x p)ᴴ else 0
  have hΨs : ∀ {ι : Type} (x : X) (s : Finset ι) (f : ι → Matrix (L × R) (L × R) ℂ),
      Ψ x (∑ i ∈ s, f i) = ∑ i ∈ s, Ψ x (f i) := fun x s f => by
    simp only [Ψ]
    split_ifs
    · simp only [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_comm
    · simp
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h0 : ∀ k, K k * ((1 : Matrix L L ℂ) ⊗ₖ (1 - Fi)) * σ *
      (K k * ((1 : Matrix L L ℂ) ⊗ₖ (1 - Fi)))ᴴ = 0 := fun k => by
    rw [Matrix.mul_assoc (K k), hz, Matrix.mul_zero, Matrix.zero_mul]
  simp only [Sum.elim_inl, Sum.elim_inr, h0, ite_self, Finset.sum_const_zero, add_zero]
  calc _ = ∑ k, (kbr k).elim 0 (fun x => Ψ x (K k * σ * (K k)ᴴ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        cases hk : kbr k with
        | none => simp
        | some x =>
          have hpx := hP k x hk
          simp only [Option.elim, Ψ]
          by_cases hx : Px x
          · simp only [hx, hpx.2 hx, ite_true]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← mul_mul_conjTranspose_eq_of_filter hQ hσ hσ' (Kx x p * K k),
              conjTranspose_mul]
            simp only [Matrix.mul_assoc]
          · simp [hx, mt hpx.1 hx]
    _ = ∑ x, Ψ x (∑ k with kbr k = some x, K k * σ * (K k)ᴴ) := by
        simp_rw [hΨs]
        rw [← Finset.sum_fiberwise univ kbr, Fintype.sum_option]
        rw [Finset.sum_eq_zero fun k hk => by rw [(Finset.mem_filter.1 hk).2]; rfl, zero_add]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k hk => ?_
        rw [(Finset.mem_filter.1 hk).2]
        rfl
    _ = ∑ x, Ψ x (∑ i with gbr i = x, G i * σ * (G i)ᴴ) := by simp_rw [hag]
    _ = ∑ i, Ψ (gbr i) (G i * σ * (G i)ᴴ) := by
        simp_rw [hΨs]
        rw [← Finset.sum_fiberwise univ gbr]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.1 hi).2]
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Ψ]
        split_ifs
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        · simp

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

end Compile

end HilbertMB
