/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.ParityErrors

/-!
# Bell pairs of blocks of a repetition code

A Bell pair of level `j` of the Fibonacci scheme, in which every qubit is a block of `n` qubits of
the repetition code. In the X picture the value of a block is the sum of its bits. In the Z picture
all bits of a block are equal, up to the errors of the block (`BiasedDirect.PartBits`). The values
of the blocks form codewords with errors as in the Fibonacci scheme
(`BiasedDirect.IsRepBell`).

The quality of a preparation (`BiasedDirect.RepGood`) under noise with two kinds of faults gives the
strengths of the errors of the codewords, which differ in the two pictures, and in the Z picture
also the weight of the marks and of the flips of the blocks.

## Main statements

* `BiasedDirect.RepGood.first_x`, `BiasedDirect.RepGood.first_z`: the errors of the first accepted
  one of several attempts. The factor of the attempts goes into the strengths of the codewords, the
  weight of a mark, and the constant of the flips of a block, once for a block.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V and Appendix D; P. Aliferis and J. Preskill, *Fibonacci scheme for
fault-tolerant quantum computation*, arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

open CSSTower FibonacciScheme

/-! ### The kinds of faults of a circuit -/

section Kinds

/-- **The kinds of faults of the locations of a circuit.** -/
noncomputable def circK {Out : Type} (C : Circuit Out) (l : C.L) : Bool → Set Fault :=
  opK (C.opAt l)

theorem opK_map {Q Q' : Type} (e : Q → Q') (he : Function.Injective e) (op : Op Q) :
    opK (op.map e he) = opK op := by
  cases op <;> rfl

theorem circK_eq {Out : Type} (C : Circuit Out) {x : C.L × Op C.Q} (hx : x ∈ C.prog) :
    circK C x.1 = opK x.2 := by rw [circK, C.opAt_eq hx]

theorem circK_transversal {Out Out' A : Type} [Fintype A] [DecidableEq A] (C : Circuit Out)
    (rd : (A × C.L → Bool) → Out') (l : A × C.L) :
    circK (C.transversal A rd) l = circK C l.2 := by
  have h : C.sliceLoc l.1 (l.2, C.opAt l.2) ∈ (C.transversal A rd).prog :=
    List.mem_flatMap.mpr ⟨l.1, mem_toList.mpr (mem_univ _), List.mem_map_of_mem (C.opAt_mem l.2)⟩
  exact (circK_eq _ h).trans (opK_map _ (Prod.mk_right_injective l.1) _)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : ι → Type} {S : ∀ i, SelectCircuit (O i)}
  {κ : ι → Type} [∀ i, Fintype (κ i)] {out : ∀ i, κ i → (S i).Q} {ok : ∀ i, O i → Bool} {M : ℕ}
  {Out : Type} {W : Circuit ((∀ i, O i) → Out)} {slot : (Σ i, κ i) → W.Q}

/-- **The kinds of the faults of a composed circuit** are those of its parts and of its own
locations. -/
theorem circK_compose : circK (SelectCircuit.compose S out ok W slot M).toCircuit =
    stageK (M := M) (fun i => circK (S i).toCircuit) (circK W) := by
  funext l
  rcases l with ⟨i, k, l⟩ | l
  · have h : SelectCircuit.liftLoc (M := M) (W := W) i k (l, (S i).opAt l) ∈
        (SelectCircuit.compose S out ok W slot M).prog :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, mem_toList.mpr (mem_univ i),
        List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map_of_mem ((S i).opAt_mem l)⟩⟩)
    exact (circK_eq _ h).trans (opK_map _ (SelectCircuit.inQ_injective i k) _)
  · have h : ((Sum.inr l, (W.opAt l).map Sum.inr Sum.inr_injective) :
        SelectCircuit.CL S M W × Op (SelectCircuit.CQ S M W)) ∈
          (SelectCircuit.compose S out ok W slot M).prog :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_, W.opAt_mem l, rfl⟩)
    exact (circK_eq _ h).trans (opK_map _ Sum.inr_injective _)

theorem circK_parCirc {β κ : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    {n r : ℕ} {S : κ → β → Bool} {fr mxd : β → Bool} {ord : List β} (hn : ord.Nodup)
    (ho : ∀ b, b ∈ ord) : circK (parCirc n r S fr mxd ord hn ho) = parK S fr mxd := by
  funext l
  exact circK_eq (parCirc n r S fr mxd ord hn ho)
    (x := (l, parOp S fr mxd l)) (List.mem_map_of_mem (mem_labList ho l))

end Kinds

/-! ### Blocks -/

section Pair

variable {O Y : Type} {n : ℕ}

/-- **The bits of blocks of `n` qubits** at the end of a circuit: in the X picture the sum of the
bits of the block `y` is `w false y`, in the Z picture every bit is `w true y`, up to the
errors `e`. -/
def PartBits (S : SelectCircuit O) (out : Y × Fin n → S.Q) (F : S.L → Fault) (ω : S.L → Bool)
    (w : Bool → Y → Bool) (e : Y → LErr n) : Prop :=
  (∀ y, ∑ i, (S.run F ω).1.v (out (y, i)) = w false y) ∧
    ∀ y i, (S.run F ω).2.v (out (y, i)) = w true y + (e y).2 i

variable {j : ℕ}

/-- **The circuit `S` prepares a Bell pair of level `j` of blocks of the repetition code** on the
qubits `out`, with the acceptance `acc`, the errors `N` of the codewords (by picture and half), the
common value `cb`, and the errors `e` of the blocks. -/
structure IsRepBell (S : SelectCircuit (Bool × Frame j)) (out : (Bool × Addr j) × Fin n → S.Q)
    (acc : (S.L → Fault) → Bool) (N : (S.L → Fault) → Bool → Bool → Noise j)
    (cb : (S.L → Fault) → (S.L → Bool) → Bool → Bool)
    (e : (S.L → Fault) → Bool × Addr j → LErr n) : Prop where
  /-- The circuit has locations. -/
  ne_nil : S.prog ≠ []
  /-- The acceptance bit. -/
  accept : ∀ F ω, (S.outcome F ω).1 = acc F
  /-- The bits of the blocks, whose corrected values are codewords. -/
  bits : ∀ F ω, ∃ w, PartBits S out F ω w (e F) ∧ ∀ m h, Carries m
    (fun a => w m (h, a) + (S.outcome F ω).2 h m a) (N F m h) (cb F ω m)
  /-- The common value is a uniform bit. -/
  flip : ∀ F m, ∃ δ, ∀ ω, cb F (ω + δ) m = cb F ω m + 1

/-- **The quality of a preparation** under noise with two kinds of faults of the rates `q`: the
errors of the codewords of accepted pairs have the strengths `x m` in the picture `m`, in the Z
picture a block has a mark with weight `β` and flips on a set `s` of its qubits with weight
`g λ ^ |s|`, and a pair is rejected with probability at most `ρ`. -/
structure RepGood {L : Type} (K : L → Bool → Set Fault) (q : Bool → ℝ≥0∞) (x : Bool → ℕ → ℝ≥0∞)
    (β g lam ρ : ℝ≥0∞) (acc : (L → Fault) → Bool) (N : (L → Fault) → Bool → Bool → Noise j)
    (e : (L → Fault) → Bool × Addr j → LErr n) : Prop where
  /-- The errors in the X picture. -/
  good_x : ∀ p : Bool → Pat j, CovK K q {F | acc F = true ∧ ∀ h, (p h).Match (N F false h)}
    (∏ h, (p h).wt (x false))
  /-- The errors in the Z picture. -/
  good_z : ∀ (p : Bool → Pat j) (s : Bool × Addr j → LPat n), CovK K q
    {F | acc F = true ∧ (∀ h, (p h).Match (N F true h)) ∧ ∀ y, (s y).Match (e F y)}
    ((∏ h, (p h).wt (x true)) * ∏ y, (s y).wt β g lam)
  /-- The probability of rejection. -/
  reject : CovK K q {F | acc F = false} ρ

/-- A product absorbs a factor if one of its terms does, or all terms are one. -/
theorem prod_absorb {ι : Type*} [Fintype ι] {γ : ℝ≥0∞} {u v : ι → ℝ≥0∞} (hm : ∀ i, u i ≤ v i)
    (h : ∀ i, v i = 1 ∨ γ * u i ≤ v i) : ∏ i, v i = 1 ∨ γ * ∏ i, u i ≤ ∏ i, v i := by
  classical
  by_cases h1 : ∀ i, v i = 1
  · exact Or.inl (prod_eq_one fun i _ => h1 i)
  · obtain ⟨i, hi⟩ := not_forall.mp h1
    right
    rw [← mul_prod_erase univ u (mem_univ i), ← mul_prod_erase univ v (mem_univ i), ← mul_assoc]
    exact mul_le_mul' ((h i).resolve_left hi) (prod_le_prod fun i _ => hm i)

variable {L : Type} {K : L → Bool → Set Fault} {q : Bool → ℝ≥0∞} {x : Bool → ℕ → ℝ≥0∞}
  {β g lam ρ γ : ℝ≥0∞} {acc : (L → Fault) → Bool} {N : (L → Fault) → Bool → Bool → Noise j}
  {e : (L → Fault) → Bool × Addr j → LErr n} {M : ℕ}

/-- **The errors of the chosen attempt in the X picture.** -/
theorem RepGood.first_x (h : RepGood K q x β g lam ρ acc N e) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (p : Bool → Pat j) :
    CovK (fun l : Fin (M + 1) × L => K l.2) q
      {F | acc (got acc F) = true ∧ got acc F ∈ {F | ∀ h, (p h).Match (N F false h)}}
        (∏ h, (p h).wt fun l => γ * x false l) := by
  rcases prod_wt_smul hγ1 (x false) p with h1 | h1
  · rw [h1]
    exact CovK.one
  · exact (covK_first (h.good_x p) h.reject hγ).mono le_rfl h1

/-- **The errors of the chosen attempt in the Z picture.** -/
theorem RepGood.first_z (h : RepGood K q x β g lam ρ acc N e) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (p : Bool → Pat j) (s : Bool × Addr j → LPat n) :
    CovK (fun l : Fin (M + 1) × L => K l.2) q
      {F | acc (got acc F) = true ∧ got acc F ∈ {F | (∀ h, (p h).Match (N F true h)) ∧
        ∀ y, (s y).Match (e F y)}}
          ((∏ h, (p h).wt fun l => γ * x true l) * ∏ y, (s y).wt (γ * β) (γ * g) lam) := by
  have h1 := prod_absorb (γ := γ) (u := Sum.elim (fun h => (p h).wt (x true))
      fun y => (s y).wt β g lam) (v := Sum.elim (fun h => (p h).wt fun l => γ * x true l)
        fun y => (s y).wt (γ * β) (γ * g) lam) (by
      rintro (h | y)
      · exact Pat.wt_mono (fun l _ => le_mul_of_one_le_left' hγ1) (p h)
      · exact LPat.wt_mono (le_mul_of_one_le_left' hγ1) (le_mul_of_one_le_left' hγ1) le_rfl (s y))
    (by
      rintro (h | y)
      · exact (Pat.wt_smul hγ1 (x true) (p h)).imp (fun h => h _) id
      · exact (LPat.wt_smul (s y)).imp id fun h => h.le)
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr] at h1
  rcases h1 with h1 | h1
  · rw [h1]
    exact CovK.one
  · exact (covK_first (E := {F | (∀ h, (p h).Match (N F true h)) ∧ ∀ y, (s y).Match (e F y)})
      (h.good_z p s) h.reject hγ).mono le_rfl h1

end Pair

end BiasedDirect
