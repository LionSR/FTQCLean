/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Universal.RefRuns
import FTQCLean.FT.Tower.Magic.InjectTower

/-!
# The state after the injection encoders

The magic states enter a level of the tower of a universal circuit through injection encoders
(`MInj.epre`): one encoder of the Steane code on every register block, with the register qubit at
one position of the block. This file computes the state after the encoders:

* `QHam.nprod_encProg`: for every record of its cells, one encoder without faults maps the bit
  `x` on its input qubit to a multiple of the codeword state of `x`, with a factor that does not
  depend on `x`.
* `QHam.exists_blockOp`: whatever the operators of one encoder, there is an operator on its block
  that maps the codeword states of both bits to the states after the encoder.
* `QHam.nprod_eblocks`: the encoders act block by block on a product state (`QHam.prodSt`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.2 (magic state injection) and Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MInj
  DistillTower

/-! ### One encoder -/

section Block

/-- The state of one block given by a set of words. -/
def indW (C : V7 → Bool) : V7 → ℂ := fun z => if C z then 1 else 0

/-- The set of words after a location of the encoder. -/
def stepW (x : Fin 18 × Op (Fin 7)) (C : V7 → Bool) : V7 → Bool :=
  match x.2 with
  | .prep q => if MInj.encBasis x.1 then fun z => C (Function.update z q 0) else C
  | .cnot a c _ => fun z => C (z + Pi.single c (z a))
  | _ => C

/-- The qubits prepared by the encoder are clear, and it has no measurement. -/
def okW : List (Fin 18 × Op (Fin 7)) → (V7 → Bool) → Bool
  | [], _ => true
  | x :: P, C => (match x.2 with
    | .prep q => decide (∀ z, C z = true → z q = 0)
    | .meas _ => false
    | _ => true) && okW P (stepW x C)

/-- The factor of a location of the encoder at the bit `b` of its cell. -/
noncomputable def facW (x : Fin 18 × Op (Fin 7)) (b : Bool) : ℂ :=
  match x.2 with
  | .prep _ => if MInj.encBasis x.1 then 1 / 2 else if b then 0 else 1
  | _ => if b then 0 else 1

/-- The ideal operators of the encoder. -/
noncomputable def encK (x : Fin 18 × Op (Fin 7)) (b : Bool) : Matrix V7 V7 ℂ :=
  skraus (MInj.encBasis x.1) false false false x.2 0 b

/-- One location of the encoder. -/
theorem encK_mulVec {x : Fin 18 × Op (Fin 7)} {P : List (Fin 18 × Op (Fin 7))} {C : V7 → Bool}
    (hx : ∀ a c h, x.2 = .cnot a c h → MInj.encBasis x.1 = false) (h : okW (x :: P) C = true)
    (b : Bool) : encK x b *ᵥ indW C = facW x b • indW (stepW x C) := by
  obtain ⟨k, op⟩ := x
  funext z
  have h0 := (Bool.and_eq_true _ _ ▸ h).1
  cases op with
  | prep q =>
    have hz : ZeroAt (indW C) q := fun z hz => ite_eq_right fun hC =>
      hz (of_decide_eq_true h0 z hC)
    have e1 : encK (k, .prep q) b = pkrS (!MInj.encBasis k) q b :=
      congrFun (QCoh.skraus_prep (MInj.encBasis k) false false false q) b
    rw [e1]
    cases hk : MInj.encBasis k
    · refine (prepZ_mulVec hz b z).trans ?_
      cases b <;> simp [facW, stepW, hk]
    · refine (prepX_mulVec hz b z).trans ?_
      simp [facW, stepW, hk, indW]
  | cnot a c hac =>
    have hk := hx a c hac rfl
    have e1 : encK (k, .cnot a c hac) b = if b then 0 else Clifford.cnot a c :=
      (congrFun (QCoh.skraus_cnot (MInj.encBasis k) false false false hac) b).trans (by
        have hk' : MInj.encBasis k = false := hk
        rw [hk']
        rfl)
    rw [e1]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [AncillaMeas.cnot_mulVec_apply hac]
      simp [facW, stepW, indW]
    · simp [facW]
  | meas q => exact absurd h0 Bool.false_ne_true
  | wait q =>
    have e1 : encK (k, .wait q) b = if b then 0 else 1 :=
      congrFun (QCoh.skraus_wait (MInj.encBasis k) false false false q) b
    rw [e1]
    cases b <;> simp [facW, stepW]

/-- The locations of the encoder in turn. -/
theorem nprod_encK {K : Fin 18 → Bool → Matrix V7 V7 ℂ} (s : Fin 18 → Bool) :
    ∀ (P : List (Fin 18 × Op (Fin 7))) (C : V7 → Bool), (∀ x ∈ P, K x.1 = encK x) →
      (∀ x ∈ P, ∀ a c h, x.2 = .cnot a c h → MInj.encBasis x.1 = false) → okW P C = true →
      nprod K P s *ᵥ indW C =
        (P.map fun x => facW x (s x.1)).prod • indW (P.foldl (fun C x => stepW x C) C)
  | [], C, _, _, _ => by
    rw [List.map_nil, List.prod_nil, one_smul]
    exact one_mulVec _
  | x :: P, C, hK, hP, h => by
    rw [nprod_cons, ← mulVec_mulVec, hK x List.mem_cons_self,
      encK_mulVec (hP x List.mem_cons_self) h, mulVec_smul,
      nprod_encK s P _ (fun y hy => hK y (List.mem_cons_of_mem _ hy))
        (fun y hy => hP y (List.mem_cons_of_mem _ hy)) (Bool.and_eq_true _ _ ▸ h).2,
      smul_smul, List.map_cons, List.prod_cons]
    rfl

/-- The word of one block with the bit `x` on the input qubit `2` and `0` elsewhere. -/
def inC (x : Bool) (z : V7) : Bool := decide (z = (Pi.single 2 (F2.ofBool x) : Fin 7 → F2))

/-- The words of the codeword state of `x`. -/
def cwC (x : Bool) (z : V7) : Bool := decide (Exact (fun i => F2.toBool (z i)) x)

/-- The conditions of the encoder hold at the input words. -/
theorem okW_encProg : ∀ x, okW encProg (inC x) = true := by
  decide +kernel

/-- The words after the encoder are the codewords. -/
theorem foldl_encProg : ∀ x z,
    encProg.foldl (fun C x => stepW x C) (inC x) z = cwC x z := by
  decide +kernel

/-- The `CNOT`s of the encoder have the plain basis. -/
theorem encBasis_of_cnot : ∀ x ∈ encProg, ∀ a c h, x.2 = .cnot a c h →
    MInj.encBasis x.1 = false := by
  intro x hx a c h hxe
  simp only [encProg, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases hxe

/-- **One encoder without faults** maps the bit `x` on its input qubit to a multiple of the codeword
state of `x`, for every record of its cells, with a factor that does not depend on `x`. -/
theorem nprod_encProg {K : Fin 18 → Bool → Matrix V7 V7 ℂ} (hK : ∀ x ∈ encProg, K x.1 = encK x)
    (s : Fin 18 → Bool) : ∃ a : ℂ, ∀ x,
      nprod K encProg s *ᵥ indW (inC x) = a • indW (cwC x) :=
  ⟨_, fun x => (nprod_encK s encProg _ hK encBasis_of_cnot (okW_encProg x)).trans
    (congrArg (fun C => _ • indW C) (funext (foldl_encProg x)))⟩

/-- The codeword states of the two bits have disjoint supports. -/
theorem cwC_ne {x x' : Bool} (h : x ≠ x') (z : V7) : cwC x z = true → cwC x' z = false := by
  intro hz
  refine decide_eq_false fun h' => h ?_
  exact (of_decide_eq_true hz).2.symm.trans h'.2

/-- A word of the codeword state of `x`. -/
def cw1 (x : Bool) : V7 := fun _ => F2.ofBool x

theorem cwC_cw1 : ∀ x, cwC x (cw1 x) = true := by
  decide +kernel

/-- **An operator on the block that maps the codeword states of the bits to given states.** -/
theorem exists_blockOp (v : Bool → V7 → ℂ) :
    ∃ L : Matrix V7 V7 ℂ, ∀ x, L *ᵥ indW (cwC x) = v x := by
  classical
  refine ⟨fun z z' => ∑ x, if z' = cw1 x then v x z else 0, fun x => funext fun z => ?_⟩
  change ∑ z', (∑ x', if z' = cw1 x' then v x' z else 0) * indW (cwC x) z' = _
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  rw [Fintype.sum_eq_single x]
  · rw [indW, ite_eq_left (cwC_cw1 x), mul_one]
  · intro x' hx'
    rw [indW, cwC_ne hx' _ (cwC_cw1 x'), ite_eq_right Bool.false_ne_true, mul_zero]

end Block

/-! ### The register blocks -/

section Blocks

variable {R B : Type} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B] {ι : R → B}

open Classical in
/-- **A product state on the register blocks**: the state `w r` on the block `ι r`, `|0⟩` on all
other blocks. -/
noncomputable def prodSt (ι : R → B) (w : R → V7 → ℂ) (y : B × Fin 7 → F2) : ℂ :=
  if ∀ b, b ∉ Set.range ι → ∀ i, y (b, i) = 0 then ∏ r, w r fun i => y (ι r, i) else 0

/-- The positions of a block. -/
def posB (ι : R → B) (r : R) (i : Fin 7) : B × Fin 7 := (ι r, i)

omit [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B] in
theorem posB_injective (r : R) : Function.Injective (posB ι r) := fun _ _ h =>
  congrArg Prod.snd h

/-- **An operator on a register block** acts on the factor of the block. -/
theorem liftM_mulVec_prodSt (hι : Function.Injective ι) (r : R) (A : Matrix V7 V7 ℂ)
    (w : R → V7 → ℂ) :
    liftM (posB ι r) A *ᵥ prodSt ι w = prodSt ι (Function.update w r (A *ᵥ w r)) := by
  classical
  funext y
  rw [liftM_mulVec (posB_injective r)]
  have h1 : ∀ z : V7, prodSt ι w (Function.extend (posB ι r) z y) =
      w r z * if ∀ b, b ∉ Set.range ι → ∀ i, y (b, i) = 0 then
        ∏ r' ∈ univ.erase r, w r' fun i => y (ι r', i) else 0 := by
    intro z
    have e1 : ∀ i, Function.extend (posB ι r) z y (ι r, i) = z i := fun i =>
      (posB_injective (ι := ι) r).extend_apply z y i
    have e2 : ∀ b i, b ≠ ι r → Function.extend (posB ι r) z y (b, i) = y (b, i) := fun b i hb =>
      extend_off _ _ fun ⟨j, hj⟩ => hb (congrArg Prod.fst hj).symm
    have e3 : (∀ b, b ∉ Set.range ι → ∀ i, Function.extend (posB ι r) z y (b, i) = 0) ↔
        ∀ b, b ∉ Set.range ι → ∀ i, y (b, i) = 0 :=
      forall_congr' fun b => forall_congr' fun hb => forall_congr' fun i => by
        rw [e2 b i fun h => hb ⟨r, h.symm⟩]
    unfold prodSt
    rw [if_congr e3 rfl rfl, mul_ite, mul_zero]
    refine if_congr Iff.rfl ?_ rfl
    rw [← mul_prod_erase univ _ (mem_univ r)]
    refine congrArg₂ (· * ·) (congrArg (w r) (funext e1)) (prod_congr rfl fun r' hr' => ?_)
    exact congrArg (w r') (funext fun i => e2 _ i fun h => (mem_erase.mp hr').1 (hι h))
  simp only [mulVec, dotProduct, h1, ← mul_assoc]
  rw [← sum_mul, mul_ite, mul_zero]
  unfold prodSt
  refine if_congr Iff.rfl ?_ rfl
  rw [← mul_prod_erase univ _ (mem_univ r), Function.update_self]
  refine congrArg₂ (· * ·) rfl (prod_congr rfl fun r' hr' => ?_)
  rw [Function.update_of_ne (mem_erase.mp hr').1]

omit [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B] in
/-- The encoder of the register qubit `r` is the encoder on the block `ι r`. -/
theorem eblock_eq (r : R) :
    eblock ι r = mapP (fun k => (r, k)) (posB ι r) (posB_injective r) encProg := by
  unfold eblock mapP mapL
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨k, op⟩ := x
  cases op <;> rfl

/-- **The encoders act block by block** on a product state. -/
theorem nprod_eblocks (hι : Function.Injective ι)
    {N : R × Fin 18 → Bool → Matrix (B × Fin 7 → F2) (B × Fin 7 → F2) ℂ}
    (K : R → Fin 18 → Bool → Matrix V7 V7 ℂ)
    (hN : ∀ r k b, N (r, k) b = liftM (posB ι r) (K r k b)) (s : R × Fin 18 → Bool)
    (w : R → V7 → ℂ) : ∀ rs : List R, rs.Nodup →
      nprod N (rs.flatMap (eblock ι)) s *ᵥ prodSt ι w = prodSt ι fun r =>
        if r ∈ rs then nprod (K r) encProg (fun k => s (r, k)) *ᵥ w r else w r := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil =>
    intro _
    refine (one_mulVec _).trans (congrArg (prodSt ι) (funext fun r => ?_))
    exact (ite_eq_right List.not_mem_nil).symm
  | append_singleton rs r ih =>
    intro hnd
    rw [List.nodup_append] at hnd
    have hr : r ∉ rs := fun h => hnd.2.2 r h r (List.mem_singleton_self r) rfl
    rw [List.flatMap_append, List.flatMap_singleton, nprod_append, ← mulVec_mulVec, ih hnd.1,
      eblock_eq, nprod_mapP (posB_injective r) (N := K r) (fun x _ b => hN r x.1 b),
      liftM_mulVec_prodSt hι]
    refine congrArg (prodSt ι) (funext fun r' => ?_)
    by_cases hrr : r' = r
    · subst hrr
      rw [Function.update_self, ite_eq_right hr,
        ite_eq_left (List.mem_append_right _ (List.mem_singleton_self r'))]
    · rw [Function.update_of_ne hrr]
      refine if_congr ⟨fun h => List.mem_append_left _ h, fun h => ?_⟩ rfl rfl
      exact (List.mem_append.mp h).resolve_right fun h => hrr (List.mem_singleton.mp h)

open Classical in
omit [DecidableEq R] in
/-- The product state of the states given by sets of words. -/
theorem prodSt_indW (C : R → V7 → Bool) (y : B × Fin 7 → F2) :
    prodSt ι (fun r => indW (C r)) y =
      if (∀ b, b ∉ Set.range ι → ∀ i, y (b, i) = 0) ∧ ∀ r, C r (fun i => y (ι r, i)) = true
      then 1 else 0 := by
  have h1 : ∏ r, indW (C r) (fun i => y (ι r, i)) =
      if ∀ r, C r (fun i => y (ι r, i)) = true then 1 else 0 := Fintype.prod_boole
  unfold prodSt
  rw [h1, ← ite_and]

end Blocks

end QHam
