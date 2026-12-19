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

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The kept EC gadgets of `j` act on the blocks of `j` and their syndrome registers. -/
theorem isBlockLocal_dconj_kept (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m : M')
    (p : r.toViewRealization.PIdx (keptList H.e Λ Bd j)) :
    IsBlockLocal (dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j) m p))
      (Λ.blk j) := by
  refine isBlockLocal_dconj H.code H.eb e₀ (T' := univ.filter fun q => (H.eb q).1 ∈ Λ.blk j)
    (fun q hq => (Finset.mem_filter.1 hq).2) (r.isBlockLocal_pOp _ (fun x hx q hq => ?_) m p)
  rw [keptList, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨k, hxk, hkj, -⟩ := hx.2
  have h1 := H.blk_sub x q hq
  rw [H.fb_ec x k hxk, Finset.mem_singleton] at h1
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 ▸ hkj ▸ Λ.lblk_prod k⟩

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The paths through the rectangle of a location outside the truncation** are the paths
through its gadget followed by the paths through its kept EC gadgets, the decoded outcome being
that of the gadget part. -/
theorem sum_rect_ite {Bd : Finset (Fin (n + 2))} {j : Fin (n + 2)} (hj : j ∉ Bd) (m₀ : M')
    (P : C.O j → Prop) [DecidablePred P] {X : Type} [AddCommMonoid X]
    (f : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ → X) :
    ∑ p : r.toViewRealization.PIdx (rectList H.e Λ Bd j),
      (if P (H.dlab j (CMCircuit.OPath.right C' (l₁ := movedList H.e Λ Bd j)
          (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
            (r.toViewRealization.pOut (rectList H.e Λ Bd j) m₀ p)))) then
        f (r.toViewRealization.pOp (rectList H.e Λ Bd j) m₀ p) else 0) =
    ∑ pg : r.toViewRealization.PIdx (gadList H.e j),
      ∑ pk : r.toViewRealization.PIdx (keptList H.e Λ Bd j),
        if P (H.dlab j (r.toViewRealization.pOut (gadList H.e j) m₀ pg)) then
          f (r.toViewRealization.pOp (keptList H.e Λ Bd j)
            (r.toViewRealization.pNxt (gadList H.e j) m₀ pg) pk *
            r.toViewRealization.pOp (gadList H.e j) m₀ pg) else 0 := by
  have hmv : movedList H.e Λ Bd j = [] := by simp [movedList, hj]
  unfold rectList
  generalize movedList H.e Λ Bd j = mv at hmv ⊢
  subst hmv
  rw [← (r.toViewRealization.pJoinEquiv ([] ++ gadList H.e j) (keptList H.e Λ Bd j)).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pg _ => Finset.sum_congr rfl fun pk _ => ?_
  change (if P (H.dlab j (CMCircuit.OPath.right C' (l₁ := [])
      (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
        (r.toViewRealization.pOut ([] ++ gadList H.e j ++ keptList H.e Λ Bd j) m₀
          (r.toViewRealization.pJoin _ _ pg pk))))) then
      f (r.toViewRealization.pOp ([] ++ gadList H.e j ++ keptList H.e Λ Bd j) m₀
        (r.toViewRealization.pJoin _ _ pg pk)) else 0) = _
  rw [CMCircuit.ViewRealization.pOp_pJoin, CMCircuit.ViewRealization.left_pOut_pJoin]
  rfl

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
  classical
  have hbud := H.nFaults_exRec_le hj
  have hfrag : ∀ a ∈ frag j, ∀ x ∈ F', H.e x ≠ DagExRec.Site.gad (Lg := fun _ => Lg) j a :=
    fun a ha x hx he => hfr (Finset.mem_filter.2
      ⟨Finset.mem_univ _, a, ha, he ▸ Finset.mem_map_of_mem H.e hx⟩)
  have hci := fun d : M => hft.gad r e₀ j (H.canon d) (H.leadRho F' j) hfrag (by omega)
  choose Ik hIkF hIkD K outc kbr hK using fun d => (hci d).2
  set Φ := H.code.envExt (W → Eb) e₀
  set s := ∑ b ∈ Λ.blk j, H.leadRho F' j b + nFaults F' (gadList H.e j)
  set Fi := Φ.gFilt (Λ.blk j) (H.leadRho F' j)
  set Fo := Φ.gFilt (Λ.blk j) fun _ => s
  set Bd := H.bad t F'
  have hFiH : Fi.IsHermitian := Φ.gFilt_isHermitian _ _
  have hFoH : Fo.IsHermitian := Φ.gFilt_isHermitian _ _
  have hFF : Fi * Fi = Fi := Φ.gFilt_mul_self _ _
  have hFoo : Fo * Fo = Fo := Φ.gFilt_mul_self _ _
  have hFl : Matrix.IsSupportedOn (X := fun _ : B => Rb × (W → Eb)) Fi (Λ.blk j) :=
    Matrix.isSupportedOn_piKron_ite (Λ.blk j) fun b => Φ.filt (H.leadRho F' j b)
  let Kx : ∀ d : M, C'.OPath (gadList H.e j) →
      r.toViewRealization.PIdx (keptList H.e Λ Bd j) →
        Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
    fun d x pk => dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j)
      (C'.runMem (gadList H.e j) (H.canon d) x) pk)
  have hKtp : ∀ d x, ∑ pk, (Kx d x pk)ᴴ * Kx d x pk = 1 := fun d x =>
    sum_dconj_conjTranspose_mul H.code H.eb e₀ _
      (r.toViewRealization.sum_pOp_conjTranspose_mul _ _)
  have hA : ∀ d x pk, ∃ A, Kx d x pk * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) =
      (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := fun d x pk =>
    H.kept_eccp r e₀ hft Bd j (C'.runMem (gadList H.e j) (H.canon d) x) s hbud pk
  let J : M → Type := fun d => (Ik d × r.toViewRealization.PIdx (keptList H.e Λ Bd j)) ⊕ Ik d
  let nK : ∀ d, J d →
      Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
    fun d => Sum.elim (fun q => (kbr d q.1).elim 0 fun x =>
        Kx d x q.2 * K d q.1 * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi))
      fun k => K d k * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ (1 - Fi))
  let nO : ∀ d, J d → C.O j := fun d => Sum.elim (fun q => outc d q.1) (outc d)
  have hgd : ∀ m : M, C.gate j (H.mdec (H.canon (C.rep j (C.gate j m)))) = C.gate j m :=
    fun m => by rw [H.mdec_canon, C.gate_rep]
  refine ⟨{ Pf := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi
            I := Σ d : M, J d
            K := fun g q => if q.1 = C.rep j g then nK q.1 q.2 else 0
            outc := fun _ q => nO q.1 q.2
            ideal := fun m => ?_
            loc_local := fun m q => ?_
            agree := fun m m' σ hσ hH => ?_ }, rfl⟩
  · refine idealCM_sigma_ite (G := C.gateK j m) nK nO (C.rep j (C.gate j m)) ?_
    have hI := (hK (C.rep j (C.gate j m))).1
    unfold CMCircuit.gateK at hI ⊢
    rw [hgd m] at hI
    exact idealCM_follow (G := ⟨C.O j, C.gate j m⟩) (fun a => (C.gate_proj j m).ne a) hI hFiH
      hFF hFoH hFoo _ _ (hKtp _) (hA _) (hK _).2.2.1 (hK _).2.2.2.1
  · obtain ⟨d, z⟩ := q
    change IsBlockLocal (if d = C.rep j (C.gate j m) then nK d z else 0) (Λ.blk j)
    have hQl : IsBlockLocal ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi) (Λ.blk j) :=
      isBlockLocal_kronecker (Matrix.isSupportedOn_one _) hFl
    split_ifs
    · rcases z with ⟨k, pk⟩ | k
      · change IsBlockLocal ((kbr d k).elim 0 fun x =>
          Kx d x pk * K d k * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi)) (Λ.blk j)
        cases kbr d k with
        | none => exact CMCircuit.isBlockLocal_zero _
        | some x =>
          exact ((H.isBlockLocal_dconj_kept r e₀ Bd j _ pk).mul ((hK d).2.1 k)).mul hQl
      · exact ((hK d).2.1 k).mul (isBlockLocal_kronecker (Matrix.isSupportedOn_one _)
          ((Matrix.isSupportedOn_one _).sub hFl))
    · exact CMCircuit.isBlockLocal_zero _
  · set d₀ := C.rep j (C.gate j m)
    rw [Finset.sum_filter, Fintype.sum_sigma,
      Finset.sum_eq_single d₀ (fun d _ hd => by simp [hd]) (by simp)]
    simp only [↓reduceIte]
    rw [← Finset.sum_filter]
    refine (sum_follow_agree hFiH (kbr d₀) (Kx d₀) hσ hH ((hK d₀).2.2.2.2.2 · σ hσ hH)
      (outc d₀) (fun o => C.upd j m o = m') (fun x => C.upd j m (H.dlab j x) = m')
      fun k x hk => ?_).trans ?_
    · rw [(hK d₀).2.2.2.2.1 k x hk m (hgd m).symm]
    · symm
      rw [Finset.sum_filter]
      change ∑ a : M × r.toViewRealization.PIdx (rectList H.e Λ Bd j), _ = _
      rw [Fintype.sum_prod_type, Finset.sum_eq_single d₀ ?_ (by simp)]
      · change ∑ p, (if C.upd j m (H.dlab j (CMCircuit.OPath.right C' (l₁ := movedList H.e Λ Bd j)
            (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
              (r.toViewRealization.pOut (rectList H.e Λ Bd j) (H.canon d₀) p)))) = m' then
            (if d₀ = d₀ then dconj H.code H.eb e₀
              (r.toViewRealization.pOp (rectList H.e Λ Bd j) (H.canon d₀) p) else 0) * σ *
            (if d₀ = d₀ then dconj H.code H.eb e₀
              (r.toViewRealization.pOp (rectList H.e Λ Bd j) (H.canon d₀) p) else 0)ᴴ
            else 0) = _
        simp only [↓reduceIte]
        rw [H.sum_rect_ite r hj (H.canon d₀) (fun o => C.upd j m o = m')
          (fun Y => dconj H.code H.eb e₀ Y * σ * (dconj H.code H.eb e₀ Y)ᴴ)]
        refine Finset.sum_congr rfl fun pg _ => Finset.sum_congr rfl fun pk _ => ?_
        simp only [dconj_mul]
        rfl
      · intro d _ hd
        have hd' : d ≠ C.rep j (C.gate j m) := hd
        simp [decRect, rectOp, hd']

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
