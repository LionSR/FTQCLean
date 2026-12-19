/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.CompileLead
import FTQCLean.FT.Generic.DecGadget

/-!
# A level compiled from gadgets: Theorem 14.1

The rectangle of a location `j` that Procedure 14.1 leaves good is its gadget followed by the
EC gadgets of its outgoing links that are kept. On the inputs passing the filters of the leading
EC gadgets, the gadget acts as an ideal location with outputs in the filters of the number of
errors and faults so far (GPP and GCP, PPP and PCP, MCP), and the kept EC gadgets then act as
the logical identity (ECCP), the faults of the truncated exRec being at most `t`. With the
filters passed by the decoded state before `j`, this is Theorem 14.1 for the level: the good
rectangles are correct.

## Main statements

* `Compile.chanIdeal_of_kraus`: the gadget hypothesis from correctness of every Kraus operator.
* `SegLevel.kept_eccp`: the kept EC gadgets are the logical identity on filtered inputs.
* `SegLevel.exists_goodLoc`: a good rectangle is an ideal location on filtered inputs.
* `SegLevel.correctAt`, `SegLevel.decSim_correctBy`: **Theorem 14.1** for a compiled level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10–10.18, 14.4–14.8, Procedure 14.1, Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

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
  classical
  set Q := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi with hQdef
  have hQ : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hFi.eq]
  have hQQ : Q * Q = Q := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hFF]
  have hW : ∀ i, G i * Q = C.gate j d (lab (gbr i)) ⊗ₖ (A i * Fi) := fun i => by
    rw [← hQQ, ← Matrix.mul_assoc, hA, ← mul_kronecker_mul, Matrix.mul_one]
  have hfib : ∀ a, ∑ i with lab (gbr i) = a, (A i * Fi)ᴴ * (A i * Fi) = Fi := by
    intro a
    have hsum : ∑ i, ((C.gate j d (lab (gbr i)))ᴴ * C.gate j d (lab (gbr i))) ⊗ₖ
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
    have hs : ∑ a, ((C.gate j d a)ᴴ * C.gate j d a) ⊗ₖ
        (∑ i with lab (gbr i) = a, (A i * Fi)ᴴ * (A i * Fi)) = Q := by
      rw [← hsum, ← Finset.sum_fiberwise univ fun i => lab (gbr i)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [HilbertExRec.kronecker_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    exact (C.gate_proj j d).eq_of_sum_kronecker (G := ⟨C.O j, C.gate j d⟩) hs a
  have hz : ∀ a, C.gate j d a ⊗ₖ (1 - Fi) * Q = 0 := fun a => by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hFF, sub_self,
      kronecker_zero]
  refine ⟨hout, I ⊕ C.O j, inferInstance, inferInstance,
    Sum.elim (fun i => G i * Q) fun a => C.gate j d a ⊗ₖ (1 - Fi),
    Sum.elim (fun i => lab (gbr i)) id, Sum.elim (fun i => some (gbr i)) fun _ => none,
    ⟨Sum.elim (fun i => A i * Fi) fun _ => 1 - Fi, fun k => ?_, fun a => ?_⟩, fun k => ?_,
    fun k => ?_, fun k hk => ?_, fun k x hk d₂ _ => ?_, fun x σ h1 h2 => ?_⟩
  · rcases k with i | a
    · exact hW i
    · rfl
  · rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id]
    have h1 := hfib a
    rw [Finset.sum_filter] at h1
    have h2 : ∀ a' : C.O j, ∑ b : C.O j, (if b = a' then (1 - Fi)ᴴ * (1 - Fi) else 0) =
        1 - Fi := by
      intro a'
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [conjTranspose_sub, conjTranspose_one, hFi.eq, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hFF, sub_self, sub_zero]
    have h3 : Fi + (1 - Fi) = (1 : Matrix (B → S) (B → S) ℂ) := by abel
    refine (congrArg₂ (· + ·) ?_ ?_).trans h3
    · convert h1 using 1
      exact Finset.sum_congr rfl fun x _ => by congr
    · convert h2 a using 1
      exact Finset.sum_congr rfl fun x _ => by congr
  · rcases k with i | a
    · exact (hloc i).mul
        (HilbertMB.isBlockLocal_kronecker (Matrix.isSupportedOn_one _) hFl)
    · exact HilbertMB.isBlockLocal_kronecker (hgate j d a) ((Matrix.isSupportedOn_one _).sub hFl)
  · rcases k with i | a
    · change (1 ⊗ₖ Fo) * (G i * Q * Q) = G i * Q * Q
      rw [Matrix.mul_assoc (G i), hQQ, hout]
    · change (1 ⊗ₖ Fo) * (C.gate j d a ⊗ₖ (1 - Fi) * Q) = C.gate j d a ⊗ₖ (1 - Fi) * Q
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

omit [DecidableEq B] in
/-- Decoding is additive over finite sums. -/
theorem dconj_sum {ι : Type} (s : Finset ι)
    (X : ι → Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    dconj Q eb e₀ (∑ i ∈ s, X i) = ∑ i ∈ s, dconj Q eb e₀ (X i) := by
  simp only [dconj, Matrix.mul_sum, Matrix.sum_mul]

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

end Compile

open Compile

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) {t : ℕ} {frag : Fin (n + 2) → Finset Lg}

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The rectangle of a location outside the truncation is its gadget followed by its kept EC
gadgets. -/
theorem rectList_of_notMem {Bd : Finset (Fin (n + 2))} {j : Fin (n + 2)} (hj : j ∉ Bd) :
    rectList H.e Λ Bd j = gadList H.e j ++ keptList H.e Λ Bd j := by
  simp [rectList, movedList, hj]

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- A location of the compiled circuit belongs to the EC gadget of at most one link. -/
theorem isEC_unique {x : Fin (n' + 2)} {k k' : Lk} (hk : IsEC H.e x k) (hk' : IsEC H.e x k') :
    k = k' := by
  obtain ⟨a, ha⟩ := hk
  obtain ⟨a', ha'⟩ := hk'
  exact (DagExRec.Site.ec_injective2 (ha.symm.trans ha')).1

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The EC gadgets of a set of links leaving `j`, in time order, are the logical identity on
filtered inputs** (Gottesman, Definition 10.18): with `r₀` errors in each block of `j` and `r₀`
plus their faults at most `t`, every Kraus operator of their paths acts on the syndrome registers
only. -/
theorem eccp_ecs (hft : H.IsFTF t frag) (j : Fin (n + 2)) (Ks : Finset Lk)
    (hKs : ∀ k ∈ Ks, Λ.W.prod k = j) (l : List (Fin (n' + 2)))
    (hl : l = (List.finRange (n' + 2)).filter fun x => decide (∃ k ∈ Ks, IsEC H.e x k))
    (m : M') (r₀ : ℕ) (hr : r₀ + nFaults F' l ≤ t) (p : r.toViewRealization.PIdx l) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp l m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
            (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) fun _ => r₀) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  induction Ks using Finset.strongInduction generalizing l m p with
  | H Ks ih =>
  by_cases hne : l = []
  · subst hne
    refine ⟨(H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) fun _ => r₀, ?_⟩
    change dconj H.code H.eb e₀ 1 * _ = _
    rw [dconj_one, Matrix.one_mul]
  have hmem : ∀ x, x ∈ l ↔ ∃ k ∈ Ks, IsEC H.e x k := fun x => by
    rw [hl]
    simp
  have hlne : l.toFinset.Nonempty := ⟨l.head hne, List.mem_toFinset.2 (List.head_mem hne)⟩
  have hzl : l.toFinset.max' hlne ∈ l := List.mem_toFinset.1 (Finset.max'_mem _ _)
  have hle : ∀ y ∈ l, y ≤ l.toFinset.max' hlne := fun y hy =>
    Finset.le_max' _ y (List.mem_toFinset.2 hy)
  obtain ⟨k₀, hk₀, hz⟩ := (hmem _).1 hzl
  obtain ⟨l', hl'⟩ : ∃ l', l' = (List.finRange (n' + 2)).filter
      fun x => decide (∃ k ∈ Ks.erase k₀, IsEC H.e x k) := ⟨_, rfl⟩
  have hsplit : l = l' ++ ecList H.e k₀ := by
    rw [hl, hl', ecList, ← filter_or_eq_append_of_lt (List.pairwise_lt_finRange _)]
    · refine List.filter_congr fun x _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk, hx⟩
        by_cases hkk : k = k₀
        · exact Or.inr (hkk ▸ hx)
        · exact Or.inl ⟨k, Finset.mem_erase.2 ⟨hkk, hk⟩, hx⟩
      · rintro (⟨k, hk, hx⟩ | hx)
        · exact ⟨k, Finset.mem_of_mem_erase hk, hx⟩
        · exact ⟨k₀, hk₀, hx⟩
    · intro x _ y _ hx hy
      simp only [decide_eq_true_eq] at hx hy
      obtain ⟨k, hk, hy⟩ := hy
      have hkk : k ≠ k₀ := Finset.ne_of_mem_erase hk
      by_contra hxy
      have hxy' : x < y := lt_of_le_of_ne (not_lt.1 hxy) fun h =>
        hkk (H.isEC_unique (h ▸ hy) hx)
      have hyz : y < l.toFinset.max' hlne := lt_of_le_of_ne
        (hle y ((hmem y).2 ⟨k, Finset.mem_of_mem_erase hk, hy⟩)) fun h =>
          hkk (H.isEC_unique hy (h ▸ hz))
      exact hkk (H.ec_sep x y _ k₀ k hx hy hz
        ((hKs k₀ hk₀).trans (hKs k (Finset.mem_of_mem_erase hk)).symm) hxy' hyz).symm
    · intro x _ hx hx₀
      simp only [decide_eq_true_eq] at hx hx₀
      obtain ⟨k, hk, hx⟩ := hx
      exact Finset.ne_of_mem_erase hk (H.isEC_unique hx hx₀)
  revert p hr
  rw [hsplit]
  intro hr p
  obtain ⟨⟨p', p₀⟩, rfl⟩ := (r.toViewRealization.pJoinEquiv l' (ecList H.e k₀)).surjective p
  change ∃ A, dconj H.code H.eb e₀ (r.toViewRealization.pOp (l' ++ ecList H.e k₀) m
    (r.toViewRealization.pJoin l' (ecList H.e k₀) p' p₀)) * _ = _
  rw [CMCircuit.ViewRealization.pOp_pJoin, dconj_mul]
  have hnf' : nFaults F' l' ≤ nFaults F' (l' ++ ecList H.e k₀) :=
    nFaults_le_of_subset F' fun x hx => List.mem_append_left _ hx
  have hnf₀ : nFaults F' (ecList H.e k₀) ≤ nFaults F' (l' ++ ecList H.e k₀) :=
    nFaults_le_of_subset F' fun x hx => List.mem_append_right _ hx
  obtain ⟨A', hA'⟩ := ih (Ks.erase k₀) (Finset.erase_ssubset hk₀)
    (fun k hk => hKs k (Finset.mem_of_mem_erase hk)) l' hl' m (by omega) p'
  obtain ⟨A₀, hA₀⟩ := (hft.ec r e₀ k₀ (r.toViewRealization.pNxt l' m p') p₀).2 r₀ (by omega)
  refine ⟨A₀ * A', ?_⟩
  set Φ := H.code.envExt (W → Eb) e₀
  have hb₀ : Λ.lblk k₀ ∈ Λ.blk j := hKs k₀ hk₀ ▸ Λ.lblk_prod k₀
  have hP : Φ.gFilt (Λ.blk j) (fun _ => r₀) =
      BlockCode.place1 (Λ.lblk k₀) (Φ.filt r₀) * Φ.gFilt (Λ.blk j) fun _ => r₀ := by
    have e := MemTower.gFilt_insert Φ (Finset.notMem_erase (Λ.lblk k₀) (Λ.blk j)) fun _ => r₀
    rw [Finset.insert_erase hb₀] at e
    rw [e, ← Matrix.mul_assoc, BlockCode.place1_mul, Φ.filt_mul_self]
  have hloc : IsBlockLocal (dconj H.code H.eb e₀ (r.toViewRealization.pOp l' m p'))
      ((Ks.erase k₀).image Λ.lblk) := by
    refine isBlockLocal_dconj H.code H.eb e₀
      (T' := univ.filter fun q => (H.eb q).1 ∈ (Ks.erase k₀).image Λ.lblk)
      (fun q hq => (Finset.mem_filter.1 hq).2) (r.isBlockLocal_pOp l' (fun x hx q hq => ?_) m p')
    rw [hl', List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨k, hk, hxk⟩ := hx.2
    have h1 := H.blk_sub x q hq
    rw [H.fb_ec x k hxk, Finset.mem_singleton] at h1
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨k, hk, h1.symm⟩⟩
  have hcomm := MemTower.QSpec.commute_of_isBlockLocal hloc
    (isBlockLocal_kronecker (Matrix.isSupportedOn_one _)
      (BlockCode.isSupportedOn_place1 (Λ.lblk k₀) (Φ.filt r₀)))
    (Finset.disjoint_singleton_right.2 fun hb => by
      obtain ⟨k, hk, hkb⟩ := Finset.mem_image.1 hb
      exact Finset.ne_of_mem_erase hk (Λ.lblk_inj k k₀
        ((hKs k (Finset.mem_of_mem_erase hk)).trans (hKs k₀ hk₀).symm) hkb))
  have hG : ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt (Λ.blk j) fun _ => r₀) =
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k₀) (Φ.filt r₀)) *
        ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt (Λ.blk j) fun _ => r₀) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, ← hP]
  set Q₀ := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k₀) (Φ.filt r₀)
  set E := dconj H.code H.eb e₀
    (r.toViewRealization.pOp (ecList H.e k₀) (r.toViewRealization.pNxt l' m p') p₀)
  set P := dconj H.code H.eb e₀ (r.toViewRealization.pOp l' m p')
  calc E * P * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt (Λ.blk j) fun _ => r₀)
      = E * Q₀ * (P * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt (Λ.blk j) fun _ => r₀)) := by
        conv_lhs => rw [hG]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P Q₀, hcomm, Matrix.mul_assoc]
    _ = 1 ⊗ₖ (A₀ * A') := by
      rw [hA', hA₀, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The kept EC gadgets of a rectangle are the logical identity on filtered inputs**
(Gottesman, Definition 10.18): with `r₀` errors in each block of `j` and `r₀` plus the faults
of the kept EC gadgets at most `t`, every Kraus operator of their paths acts on the syndrome
registers only. -/
theorem kept_eccp (hft : H.IsFTF t frag) (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m : M')
    (r₀ : ℕ) (hr : r₀ + nFaults F' (keptList H.e Λ Bd j) ≤ t)
    (p : r.toViewRealization.PIdx (keptList H.e Λ Bd j)) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j) m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
            (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) fun _ => r₀) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  refine H.eccp_ecs r e₀ hft j (univ.filter fun k => Λ.W.prod k = j ∧ Λ.W.cons k ∉ Bd)
    (fun k hk => (Finset.mem_filter.1 hk).2.1) _ ?_ m r₀ hr p
  refine List.filter_congr fun x _ => decide_eq_decide.2 ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, h1, h2, h3⟩ => ⟨k, ⟨h2, h3⟩, h1⟩, fun ⟨k, ⟨h2, h3⟩, h1⟩ => ⟨k, h1, h2, h3⟩⟩

-- SKEL unit=g14.tc_rect size=L route=rectList_of_notMem; for a memory m of C take the chosen
--   memory m₀ = canon (rep j (gate j m)) and IsFTF.gad at m₀ with ρ = leadRho (budget from
--   nFaults_exRec_le): ideal operators K k in branches of gadget outcomes; the memory after
--   the gadget is runMem of the branch, so kept_eccp with r₀ = ∑ ρ + faults of the gadget
--   gives 1 ⊗ A x q after each branch x; the good location has the operators
--   gate (outc k) ⊗ (A x q * A k * Pf) for kbr k = some x, the K k with kbr k = none, and
--   gate a ⊗ (1 - Pf); completeness per outcome uses that the kept paths are trace
--   preserving and the output filter of K (choose the syndrome operators afresh for the
--   outcomes with gate a = 0); agree: sum over the branches, labels by the upd clause of
--   ChanIdeal and mdec_canon, gate_rep
omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **A good rectangle is an ideal location on the inputs passing the filters of its leading EC
gadgets** (Gottesman, Definitions 14.5–14.8 with the properties of Definitions 10.10–10.18): for
a location that Procedure 14.1 leaves good and none of whose fragile gadget locations is
faulty. -/
theorem exists_goodLoc (hft : H.IsFTF t frag) {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (hfr : j ∉ fragBad H.e frag F') :
    ∃ G : CMCircuit.GoodLoc (H.decRect r e₀ (H.bad t F')) j,
      G.Pf = (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) (H.leadRho F' j) := by
  sorry

omit [Fintype Out] in
/-- **Theorem 14.1 for a level compiled from gadgets** (Gottesman, Theorem 14.1): the rectangle
of a location that Procedure 14.1 leaves good, none of whose fragile gadget locations is faulty,
is correct. -/
theorem correctAt (hft : H.IsFTF t frag) {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (hfr : j ∉ fragBad H.e frag F') : (H.decWitness r e₀ (H.bad t F')).CorrectAt j := by
  obtain ⟨G, hG⟩ := H.exists_goodLoc r e₀ hft hj hfr
  refine ⟨G, fun m => ?_⟩
  rw [hG]
  exact H.decRect_state_filt r e₀ hft hj m

omit [Fintype Out] in
/-- **Theorem 14.1 for the decoded simulation of a level compiled from fault-tolerant gadgets**
(Gottesman, Theorem 14.1 with Definition 10.5): the exRecs with at most `t` faults are
correct. -/
theorem decSim_correctBy [Nonempty B'] (hft : H.IsFT t) :
    H.decSim.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) := by
  intro F' r j hj
  exact H.correctAt r.real _ hft hj (by simp [fragBad])

end SegLevel

end HilbertMB
