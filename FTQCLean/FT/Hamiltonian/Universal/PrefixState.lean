/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.LiftX
import FTQCLean.FT.Hamiltonian.Universal.Prefix

/-!
# The state of the encoded entangled pairs

The simulation of the reference circuit (`QHam.refC`) of a circuit `E` with a register starts with
the encoded entangled pairs of the register blocks and their copies. For every record of this
prefix, the state after it without faults is a combination of the states

  `|x̄⟩ ⊗ |x̄⟩ ⊗ (a state of the ancillas of the prefix)`

with coefficients that depend on the ancillas and the record but not on `x`
(`QHam.preSt_apply`): `|x̄⟩` is the unnormalized codeword state of `x` (`QHam.encW`). For the
record `0` it does not vanish (`QHam.preSt_zero_ne_zero`).

## Main definitions

* `QHam.encW`: the unnormalized codeword state on the register blocks.
* `QHam.preSt`: the state after the prefix.

## Main statements

* `QHam.preSt_apply`, `QHam.preSt_zero_ne_zero`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63); Section 12.3.
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MInj
  DistillTower

variable {Out : Type}

/-! ### Words of blocks -/

section Words

/-- The word of seven bits of a configuration on a block. -/
def wdB {B : Type} (y : B × Fin 7 → F2) (b : B) : W7 := fun i => F2.toBool (y (b, i))

/-- The word of a block without bits. -/
theorem wdB_eq_zero {B : Type} {y : B × Fin 7 → F2} {b : B} :
    wdB y b = 0 ↔ ∀ i, y (b, i) = 0 := by
  refine ⟨fun h i => ?_, fun h => funext fun i => ?_⟩
  · rw [← F2.ofBool_decide (y (b, i))]
    exact congrArg F2.ofBool (congrFun h i)
  · change F2.toBool (y (b, i)) = false
    rw [h i]
    rfl

/-- The word of a sum with the qubit word of the words `x`. -/
theorem wdB_add {B : Type} (y : B × Fin 7 → F2) (x : B → W7) (b : B) :
    wdB (y + fun r => F2.ofBool (x r.1 r.2)) b = wdB y b + x b := by
  funext i
  change F2.toBool (y (b, i) + F2.ofBool (x b i)) = F2.toBool (y (b, i)) + x b i
  generalize y (b, i) = a
  generalize x b i = c
  revert a c
  decide

open Classical in
/-- **The unnormalized codeword state `|x̄⟩`** on the blocks of the register `ι`, with `|0⟩` on all
other qubits. -/
noncomputable def encW {Q L Lk R : Type} (ι : R → Q) (x : R → Bool)
    (y : BN Q L Lk × Fin 7 → F2) : ℂ :=
  if (∀ r, Exact (wdB y (Sum.inl (ι r))) (x r)) ∧
    ∀ b, b ∉ Set.range (fun r => (Sum.inl (ι r) : BN Q L Lk)) → wdB y b = 0 then 1 else 0

end Words

/-! ### Nonnegative operators -/

section Nonneg

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **An operator with nonnegative entries and a positive entry at `i₀`**. -/
def IsPosAt (i₀ : n) (M : Matrix n n ℂ) : Prop :=
  ∃ N : n → n → ℝ, (∀ i j, 0 ≤ N i j) ∧ 0 < N i₀ i₀ ∧ ∀ i j, M i j = (N i j : ℂ)

omit [DecidableEq n] in
/-- Operators with nonnegative entries and a positive entry at `i₀` multiply. -/
theorem IsPosAt.mul {i₀ : n} {M M' : Matrix n n ℂ} (h : IsPosAt i₀ M) (h' : IsPosAt i₀ M') :
    IsPosAt i₀ (M * M') := by
  obtain ⟨N, h0, h1, h2⟩ := h
  obtain ⟨N', h0', h1', h2'⟩ := h'
  refine ⟨fun i j => ∑ k, N i k * N' k j, fun i j => sum_nonneg fun k _ =>
    mul_nonneg (h0 i k) (h0' k j), ?_, fun i j => ?_⟩
  · exact lt_of_lt_of_le (mul_pos h1 h1')
      (single_le_sum (f := fun k => N i₀ k * N' k i₀)
        (fun k _ => mul_nonneg (h0 i₀ k) (h0' k i₀)) (mem_univ i₀))
  · rw [Matrix.mul_apply, Complex.ofReal_sum]
    exact sum_congr rfl fun k _ => by rw [h2, h2', Complex.ofReal_mul]

omit [Fintype n] [DecidableEq n] in
/-- An operator whose entries are `1` or `0`, with the entry `1` at `i₀`. -/
theorem isPosAt_of_ite {i₀ : n} {M : Matrix n n ℂ} (r : n → n → Prop) [∀ i j, Decidable (r i j)]
    (h0 : r i₀ i₀) (h : ∀ i j, M i j = if r i j then 1 else 0) : IsPosAt i₀ M := by
  refine ⟨fun i j => if r i j then 1 else 0, fun i j => ?_, ?_, fun i j => ?_⟩
  · beta_reduce
    split_ifs <;> norm_num
  · beta_reduce
    rw [ite_eq_left h0]
    exact one_pos
  · beta_reduce
    rw [h]
    split_ifs <;> simp

variable {L Q : Type} [Fintype Q] [DecidableEq Q]

/-- The projection on the value `0` of `X` or `Z` on a qubit. -/
theorem isPosAt_prj (t : Bool) (q : Q) :
    IsPosAt (0 : Q → F2) (prj (Pauli.toMatrix (sq t q)) 0) := by
  cases t
  · refine ⟨fun t s => 1 / 2 * ((if t = s then 1 else 0) +
      if t = s + Pi.single q 1 then 1 else 0), fun i j => ?_, ?_, fun i j => ?_⟩
    · beta_reduce
      split_ifs <;> norm_num
    · beta_reduce
      split_ifs <;> norm_num
      simp_all
    · change prj (xq q) 0 i j = _
      rw [prj, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, xq,
        pmat_apply, zero_dotProduct, F2.sign_zero, one_smul, smul_eq_mul]
      beta_reduce
      split_ifs <;> simp
  · refine ⟨fun t s => if t = s then (if s q = 0 then 1 else 0) else 0, fun i j => ?_, ?_,
      fun i j => ?_⟩
    · beta_reduce
      split_ifs <;> norm_num
    · simp
    · change prj (zq q) 0 i j = _
      rw [prj, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, zq,
        pmat_apply, add_zero, F2.sign_zero, one_smul, single_dotProduct, one_mul]
      beta_reduce
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
        rcases F2.eq_zero_or_eq_one (j q) with hs | hs <;> rw [hs] <;>
          simp [F2.sign_zero, F2.sign_one]
        norm_num
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
        simp

/-- A product of operators with nonnegative entries and a positive entry at `|0⟩`. -/
theorem isPosAt_nprod {N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {P : List (L × CSSTower.Op Q)} {s : L → Bool} (h : ∀ x ∈ P, IsPosAt 0 (N x.1 (s x.1))) :
    IsPosAt (0 : Q → F2) (nprod N P s) := by
  induction P using List.reverseRecOn with
  | nil => exact isPosAt_of_ite (· = ·) rfl fun i j => Matrix.one_apply
  | append_singleton P x ih =>
    rw [nprod_snoc]
    exact (h x (by simp)).mul (ih fun y hy => h y (by simp [hy]))

/-- **The ideal operator of a location without phase or Hadamard gate**, for the value `0`. -/
theorem isPosAt_skraus (β d : Bool) (op : Op Q) :
    IsPosAt (0 : Q → F2) (skraus β false false d op 0 false) := by
  cases op with
  | prep q =>
    rw [congrFun (QCoh.skraus_prep β false false d q) false]
    change IsPosAt 0 (mpow _ false * prj _ (F2.ofBool false))
    rw [show mpow (Pauli.toMatrix (sq (!!β) q)) false = 1 from rfl, Matrix.one_mul]
    exact isPosAt_prj _ q
  | meas q =>
    rw [congrFun (QCoh.skraus_meas β false false d q) false]
    exact isPosAt_prj _ q
  | cnot a c hac =>
    rw [congrFun (QCoh.skraus_cnot β false false d hac) false]
    have key : ∀ a c : Q, IsPosAt (0 : Q → F2) (Clifford.cnot a c) := fun a c =>
      isPosAt_of_ite (fun t s => t = Function.update s c (s c + s a)) (by simp) fun _ _ => rfl
    simp only [Bool.false_eq_true, ite_false]
    cases β
    · exact key a c
    · exact key c a
  | wait q =>
    rw [congrFun (QCoh.skraus_wait β false false d q) false]
    exact isPosAt_of_ite (· = ·) rfl fun i j => Matrix.one_apply

end Nonneg

/-! ### The words of one pair -/

section Pair

variable {Q₀ R L Lk : Type}

/-- The block of the copy of the register qubit `r`. -/
abbrev copyB (Q₀ L Lk : Type) (r : R) : BN (Q₀ ⊕ R) L Lk := Sum.inl (Sum.inr r)

/-- The block of the register qubit `r`. -/
abbrev regB (L Lk : Type) (ι : R → Q₀) (r : R) : BN (Q₀ ⊕ R) L Lk := Sum.inl (Sum.inl (ι r))

variable [DecidableEq Q₀] [DecidableEq R] [DecidableEq L]

/-- The words `w` on the copy and `w'` on the register block of the qubit `r`. -/
def pairW [DecidableEq Lk] (ι : R → Q₀) (r : R) (w w' : W7) : BN (Q₀ ⊕ R) L Lk → W7 :=
  Function.update (0 : BN (Q₀ ⊕ R) L Lk → W7) (copyB Q₀ L Lk r) w +
    Function.update (0 : BN (Q₀ ⊕ R) L Lk → W7) (regB L Lk ι r) w'

/-- The words of a stabilizer of one encoded pair. -/
theorem isBellWord_pair [Fintype R] {P : List (L × Op (Q₀ ⊕ R))} {ι : R → Q₀}
    (hι : Function.Injective ι) (r : R) {w w' : W7} (hw : syn w = 0)
    (hw' : syn w' = 0) (hp : par w = par w') :
    IsBellWord (P := P) ι (univ : Finset R).toList (pairW ι r w w') := by
  have hv : ∀ b, pairW (L := L) (Lk := Lnk P) ι r w w' b =
      (if b = copyB Q₀ L _ r then w else 0) + if b = regB L _ ι r then w' else 0 := fun b => by
    simp only [pairW, Pi.add_apply, Function.update_apply, Pi.zero_apply]
  refine ⟨fun q => ?_, fun a => ?_, fun r' => ?_, fun q hq => ?_⟩
  · rw [hv, syn_add]
    split_ifs <;> simp [hw, hw', syn_zero]
  · rw [hv, ite_eq_right (show Sum.inr a ≠ copyB Q₀ L (Lnk P) r from Sum.inr_ne_inl),
      ite_eq_right (show Sum.inr a ≠ regB L (Lnk P) ι r from Sum.inr_ne_inl), add_zero]
  · rw [hv, hv]
    have h1 : Sum.inl (Sum.inr r') ≠ regB L (Lnk P) ι r := fun e =>
      Sum.inr_ne_inl (Sum.inl_injective e)
    have h2 : Sum.inl (Sum.inl (ι r')) ≠ copyB Q₀ L (Lnk P) r := fun e =>
      Sum.inl_ne_inr (Sum.inl_injective e)
    rw [ite_eq_right h1, ite_eq_right h2, add_zero, zero_add]
    by_cases hr : r' = r
    · subst hr
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact hp
    · rw [ite_eq_right fun e => hr (Sum.inr_injective (Sum.inl_injective e)),
        ite_eq_right fun e => hr (hι (Sum.inl_injective (Sum.inl_injective e)))]
  · rw [hv] at hq
    refine ⟨r, mem_toList.mpr (mem_univ r), ?_⟩
    by_contra! hc
    refine hq ?_
    rw [ite_eq_right fun e => hc.1 (Sum.inl_injective e),
      ite_eq_right fun e => hc.2 (Sum.inl_injective e), add_zero]

/-- The qubit word of the words of one pair. -/
theorem bf_pairW [DecidableEq Lk] (ι : R → Q₀) (r : R) (w w' : W7) :
    (fun q : BN (Q₀ ⊕ R) L Lk × Fin 7 => F2.ofBool (pairW ι r w w' q.1 q.2)) =
      qubWord (fun i => (copyB Q₀ L Lk r, i)) w + qubWord (fun i => (regB L Lk ι r, i)) w' := by
  rw [copyB, regB, qubWord_inl, qubWord_inl]
  funext q
  exact bf_add _ _

/-- The sign of the words of one pair at a configuration. -/
theorem sg_pairW [Fintype Q₀] [Fintype R] [Fintype L] [Fintype Lk] [DecidableEq Lk] (ι : R → Q₀)
    (r : R) (w w' : W7) (y : BN (Q₀ ⊕ R) L Lk × Fin 7 → F2) :
    F2.sign ℂ ((fun q : BN (Q₀ ⊕ R) L Lk × Fin 7 => F2.ofBool (pairW ι r w w' q.1 q.2)) ⬝ᵥ y) =
      (pairing w (wdB y (copyB Q₀ L Lk r)) : ℂ) * pairing w' (wdB y (regB L Lk ι r)) := by
  rw [bf_pairW, dotProduct_comm, dotProduct_add, F2.sign_add,
    sg_dotProduct_qubWord y (fun i j h => congrArg Prod.snd h),
    sg_dotProduct_qubWord y (fun i j h => congrArg Prod.snd h)]
  rfl

end Pair

/-! ### The state after the prefix -/

/-- **A clean pass from the identity fixes the state after a prefix** of the program without
faults, for every record. -/
theorem mulVec_of_pas (D : STower.Circuit Out) (P₁ P₂ : List (D.L × Op D.Q))
    (hP : D.prog = P₁ ++ P₂) (T : Pauli D.Q) (h : Pas D.basis D.had D.ph D.dg P₁ 1 T)
    (s : D.L → Bool) :
    Pauli.toMatrix T *ᵥ (nprod (idealM D) P₁ s *ᵥ Pi.single 0 1) =
      nprod (idealM D) P₁ s *ᵥ Pi.single 0 1 := by
  classical
  have ha := act_of_pas D P₁ P₂ hP T h
  have hnd : (P₁.map Prod.fst).Nodup := by
    have := D.nodup
    rw [hP, List.map_append] at this
    exact (List.nodup_append.mp this).1
  set s' : D.L → Bool := fun l => if l ∈ P₁.map Prod.fst then s l else false with hs'
  have hrun : ∀ y, runC P₁ (idealM D) (s', y) =
      (nprod (idealM D) P₁ s *ᵥ (Pi.single 0 1 : (D.Q → F2) → ℂ)) y := by
    intro y
    have h0 : (cfg0 : Cfg D.L D.Q → ℂ) = cfgOf (Pi.single 0 1) := by
      funext p
      simp only [cfg0, cfgOf, Pi.single_apply, Prod.ext_iff]
      split_ifs <;> tauto
    have h1 := runF_cfgOf_apply (idealM D) (Pi.single 0 1) P₁ hnd (s', y)
    rw [← h0, ite_eq_left fun l hl => by simp only [hs']; exact ite_eq_right hl] at h1
    refine h1.trans ?_
    rw [nprod_congr_reg (s := s') (s' := s) _ fun x hx => by
      simp only [hs']; exact ite_eq_left (List.mem_map_of_mem hx)]
  funext y
  have e := congrFun ha (s', y)
  rw [hrun] at e
  refine Eq.trans ?_ e
  have hs0 : s' + 0 = s' := add_zero _
  simp only [PFrame.act, PFrame.ph, prod_const_one, one_mul, hs0, hrun]

section State

variable {R : Type} [Fintype R] [DecidableEq R] {E : STower.Circuit Out} {ι : R → E.Q}

/-- The simulation of the reference circuit. -/
noncomputable abbrev refS (E : STower.Circuit Out) (ι : R → E.Q) : STower.Circuit Out :=
  sft (refC E ι).fixC

/-- The program of the simulation of the prefix. -/
noncomputable def preP (E : STower.Circuit Out) (ι : R → E.Q) :
    List (Site (refC E ι).fixC.prog × Op (FQ (refC E ι).fixC.prog)) :=
  (bellProg E ι).flatMap (blockProg (refC E ι).fixC.prog)

/-- **The state after the prefix of the simulation** of the reference circuit, without faults, for
the record `s`. -/
noncomputable def preSt (E : STower.Circuit Out) (ι : R → E.Q) (s : (refS E ι).L → Bool) :
    ((refS E ι).Q → F2) → ℂ :=
  nprod (idealM (refS E ι)) (preP E ι) s *ᵥ Pi.single 0 1

/-- The program of the simulation of the reference circuit starts with that of the prefix. -/
theorem refS_prog (h : PrepFirstS (Set.range ι) E.prog) : (refS E ι).prog =
    List.append (preP E ι) (mapP (isTail_refC h).eSite (isTail_refC h).eFQ
      (isTail_refC h).eFQ_injective (ftProg E.prog)) :=
  (isTail_refC h).ftProg_eq

/-- **The stabilizers of the encoded pairs fix the state after the prefix.** -/
theorem toMatrix_mulVec_preSt (hι : Function.Injective ι)
    (h : PrepFirstS (Set.range ι) E.prog) (s : (refS E ι).L → Bool)
    {x z : BN (refC E ι).Q (refC E ι).L (Lnk (refC E ι).fixC.prog) → W7}
    (hx : IsBellWord ι (univ : Finset R).toList x) (hz : IsBellWord ι (univ : Finset R).toList z) :
    Pauli.toMatrix (bw x z 0) *ᵥ preSt E ι s = preSt E ι s := by
  have hp := pas_bells (P := (refC E ι).fixC.prog) (β₀ := (refC E ι).fixC.basis)
    (refC E ι).fixC.had (refC E ι).fixC.ph (refC E ι).fixC.dg hι (f := Sum.inl)
    (fun r => ⟨rfl, rfl, rfl⟩) _ (nodup_toList univ) x z hx hz
  exact mulVec_of_pas (refS E ι) (preP E ι) (mapP (isTail_refC h).eSite (isTail_refC h).eFQ
    (isTail_refC h).eFQ_injective (ftProg E.prog)) (refS_prog h) _ hp s

/-- The blocks of the register qubits of `E` in the simulation of the reference circuit. -/
theorem eFQ_regB (h : PrepFirstS (Set.range ι) E.prog) (r : R) (i : Fin 7) :
    (isTail_refC h).eFQ (Sum.inl (ι r), i) = (regB _ _ ι r, i) := rfl

/-- **The prefix acts on the pairs and on its own ancillas only**: the other blocks of the
simulation of `E` are `0` after it. -/
theorem preSt_zeroAt (h : PrepFirstS (Set.range ι) E.prog) (s : (refS E ι).L → Bool)
    {b : BN E.Q E.L (Lnk E.prog)} (hb : b ∉ Set.range fun r => Sum.inl (ι r)) (i : Fin 7) :
    ZeroAt (preSt E ι s) ((isTail_refC h).eFQ (b, i)) := by
  refine zeroAt_nprod_mulVec (fun a ha c v hv => ?_) s fun y hy => ?_
  · have hid : idealM (refS E ι) a.1 = idealK (refS E ι) a := by
      refine idealM_eq (refS E ι) ?_
      rw [refS_prog h]
      exact List.mem_append_left _ ha
    rw [hid]
    refine zeroAt_mulVec_of_isLocalMat (isLocalMat_skraus _ _ _ _ a.2 c) (fun hmem => ?_) hv
    obtain ⟨x, hx, hax⟩ := List.mem_flatMap.mp ha
    have hz : (isTail_refC h).eFQ (b, i) ∈ a.2.supp :=
      (mem_opSupp_iff (X := (refS E ι).Q) a.2 _).mp hmem
    obtain ⟨r, hxr⟩ := mem_bellProg.mp hx
    rcases supp_blockProg _ hax hz with ⟨q, hq, j, e⟩ | e
    · rcases b with q' | b'
      · have hq' : (Sum.inl q' : E.Q ⊕ R) = q := Sum.inl_injective (congrArg Prod.fst e)
        subst hq'
        refine hb ⟨r, ?_⟩
        have hq2 : (Sum.inl q' : E.Q ⊕ R) = Sum.inr r ∨ (Sum.inl q' : E.Q ⊕ R) = Sum.inl (ι r) := by
          rcases hxr with rfl | rfl | rfl
          · exact Or.inl (List.mem_singleton.mp hq)
          · exact Or.inr (List.mem_singleton.mp hq)
          · exact (List.mem_cons.mp hq).imp_right List.mem_singleton.mp
        rcases hq2 with e' | e'
        · exact absurd e' Sum.inl_ne_inr
        · exact congrArg Sum.inl (Sum.inl_injective e').symm
      · exact Sum.inr_ne_inl (congrArg Prod.fst e)
    · rcases b with q' | ⟨l, c⟩ | ⟨k, c⟩
      · cases e
      · have e' : (Sum.inr l : (refC E ι).L) = x.1 := Option.some_injective _ e
        rcases hxr with rfl | rfl | rfl <;> exact Sum.inr_ne_inl e'
      · have e' : (Sum.inr k.val.1 : (refC E ι).L) = x.1 := Option.some_injective _ e
        rcases hxr with rfl | rfl | rfl <;> exact Sum.inr_ne_inl e'
  · refine Pi.single_eq_of_ne (fun e => hy ?_) _
    rw [e]
    rfl

/-- **The words of the pairs after the prefix**: on the support of the state, the words of a
register block and of its copy are Hamming codewords of the same parity. -/
theorem words_of_preSt_ne_zero (hι : Function.Injective ι)
    (h : PrepFirstS (Set.range ι) E.prog) {s : (refS E ι).L → Bool}
    {y : FQ (refC E ι).fixC.prog → F2} (hy : preSt E ι s y ≠ 0) (r : R) :
    syn (wdB y (copyB _ _ _ r)) = 0 ∧
      Exact (wdB y (regB _ _ ι r)) (par (wdB y (copyB _ _ _ r))) := by
  have key : ∀ w w' : W7, syn w = 0 → syn w' = 0 → par w = par w' →
      (pairing w (wdB y (copyB _ _ _ r)) : ℂ) * pairing w' (wdB y (regB _ _ ι r)) = 1 := by
    intro w w' hw hw' hp
    have h0 : IsBellWord ι (univ : Finset R).toList (0 : BN (refC E ι).Q (refC E ι).L
        (Lnk (refC E ι).fixC.prog) → W7) :=
      ⟨fun _ => syn_zero, fun _ => rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
    have e := congrFun (toMatrix_mulVec_preSt hι h s h0
      (isBellWord_pair hι r hw hw' hp)) y
    set Z : FQ (refC E ι).fixC.prog → F2 := fun q =>
      F2.ofBool (pairW ι r w w' q.1 q.2) with hZ
    have e1 : Pauli.toMatrix (bw (0 : BN (refC E ι).Q (refC E ι).L
        (Lnk (refC E ι).fixC.prog) → W7) (pairW ι r w w') 0) = pmat 0 Z := by
      rw [toMatrix_eq_pmat]
      exact one_smul ℂ _
    have e3 := (pmat_mulVec_apply 0 Z (preSt E ι s) y).symm.trans
      ((congrFun (congrArg (fun K => K *ᵥ preSt E ι s) e1) y).symm.trans e)
    rw [add_zero] at e3
    have e4 : F2.sign ℂ (Z ⬝ᵥ y) = 1 := mul_right_cancel₀ hy (e3.trans (one_mul _).symm)
    exact (sg_pairW ι r w w' y).symm.trans e4
  have hrow : ∀ (v : W7), (∀ k, (pairing (rowW k) v : ℂ) = 1) → syn v = 0 := fun v hv =>
    syn_eq_zero_of_rows _ fun k => by
      have := hv k
      rw [pairing] at this
      split_ifs at this with hk
      · norm_num at this
      · simpa using hk
  have hs1 : syn (wdB y (copyB _ _ _ r)) = 0 := hrow _ fun k => by
    have := key (rowW k) 0 (syn_rowW k) syn_zero ((par_rowW k).trans par_zero.symm)
    rwa [pairing_zero_left, Int.cast_one, mul_one] at this
  have hs2 : syn (wdB y (regB _ _ ι r)) = 0 := hrow _ fun k => by
    have := key 0 (rowW k) syn_zero (syn_rowW k) (par_zero.trans (par_rowW k).symm)
    rwa [pairing_zero_left, Int.cast_one, one_mul] at this
  refine ⟨hs1, hs2, ?_⟩
  have := key lamW lamW syn_lamW syn_lamW rfl
  rw [pairing, pairing, par_lamW_and _ hs1, par_lamW_and _ hs2] at this
  revert this
  generalize par (wdB y (copyB _ _ _ r)) = a
  generalize par (wdB y (regB _ _ ι r)) = b
  cases a <;> cases b <;> intro this <;> first | rfl | norm_num at this

open Classical in
/-- **The part of a configuration on the ancillas of the prefix**: the configuration with `0` on
the copies and on the qubits of the simulation of `E`. -/
noncomputable def clrB (h : PrepFirstS (Set.range ι) E.prog)
    (y : FQ (refC E ι).fixC.prog → F2) : FQ (refC E ι).fixC.prog → F2 := fun q =>
  if (∃ r, q.1 = copyB _ _ _ r) ∨ q ∈ Set.range (isTail_refC h).eFQ then 0 else y q

/-- **The configurations of the encoded pairs**: a register block and its copy hold Hamming
codewords of the same parity, and the other qubits of the simulation of `E` are `0`. -/
def IsPat (h : PrepFirstS (Set.range ι) E.prog) (y : FQ (refC E ι).fixC.prog → F2) : Prop :=
  (∀ r, syn (wdB y (copyB _ _ _ r)) = 0 ∧
    Exact (wdB y (regB _ _ ι r)) (par (wdB y (copyB _ _ _ r)))) ∧
  ∀ b : BN E.Q E.L (Lnk E.prog), b ∉ (Set.range fun r => Sum.inl (ι r)) →
    ∀ i, y ((isTail_refC h).eFQ (b, i)) = 0

/-- The state after the prefix is constant along the codewords of the pairs. -/
theorem preSt_clrB (hι : Function.Injective ι) (h : PrepFirstS (Set.range ι) E.prog)
    (s : (refS E ι).L → Bool) {y : FQ (refC E ι).fixC.prog → F2} (hy : IsPat h y) :
    preSt E ι s (clrB h y) = preSt E ι s y := by
  classical
  let x : BN (refC E ι).Q (refC E ι).L (Lnk (refC E ι).fixC.prog) → W7 := fun b =>
    if ∃ r, b = copyB _ _ _ r ∨ b = regB _ _ ι r then wdB y b else 0
  have hx : IsBellWord ι (univ : Finset R).toList x := by
    refine ⟨fun q => ?_, fun a => ?_, fun r => ?_, fun q hq => ?_⟩
    · simp only [x]
      split_ifs with hb
      · obtain ⟨r, hr | hr⟩ := hb
        · rw [hr]
          exact (hy.1 r).1
        · rw [hr]
          exact (hy.1 r).2.1
      · exact syn_zero
    · simp only [x]
      exact ite_eq_right fun ⟨r, hr⟩ => hr.elim (fun e => Sum.inr_ne_inl e)
        fun e => Sum.inr_ne_inl e
    · simp only [x]
      rw [ite_eq_left ⟨r, Or.inl rfl⟩, ite_eq_left ⟨r, Or.inr rfl⟩]
      exact (hy.1 r).2.2.symm
    · simp only [x] at hq
      by_contra hc
      refine hq (ite_eq_right fun ⟨r, hr⟩ => hc ⟨r, mem_toList.mpr (mem_univ r), ?_⟩)
      exact hr.imp (fun e => Sum.inl_injective e) fun e => Sum.inl_injective e
  have h0 : IsBellWord ι (univ : Finset R).toList (0 : BN (refC E ι).Q (refC E ι).L
      (Lnk (refC E ι).fixC.prog) → W7) :=
    ⟨fun _ => syn_zero, fun _ => rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
  set X : FQ (refC E ι).fixC.prog → F2 := fun q => F2.ofBool (x q.1 q.2) with hX
  have e1 : Pauli.toMatrix (bw x (0 : BN (refC E ι).Q (refC E ι).L
      (Lnk (refC E ι).fixC.prog) → W7) 0) = pmat X 0 := by
    rw [toMatrix_eq_pmat]
    exact one_smul ℂ _
  have e := congrFun (toMatrix_mulVec_preSt hι h s hx h0) y
  have e3 := (pmat_mulVec_apply X 0 (preSt E ι s) y).symm.trans
    ((congrFun (congrArg (fun K => K *ᵥ preSt E ι s) e1) y).symm.trans e)
  rw [zero_dotProduct, F2.sign_zero, one_mul] at e3
  refine Eq.trans (congrArg (preSt E ι s) (funext fun q => ?_)) e3
  change (if _ then (0 : F2) else y q) = y q + F2.ofBool (x q.1 q.2)
  have hself : ∀ a : F2, a + F2.ofBool (F2.toBool a) = 0 := by decide
  by_cases hq : ∃ r, q.1 = copyB _ _ _ r ∨ q.1 = regB _ _ ι r
  · have e4 : x q.1 q.2 = F2.toBool (y q) := congrFun (ite_eq_left hq) q.2
    rw [e4, hself]
    refine ite_eq_left ?_
    obtain ⟨r, hr | hr⟩ := hq
    · exact Or.inl ⟨r, hr⟩
    · exact Or.inr ⟨(Sum.inl (ι r), q.2), Prod.ext hr.symm rfl⟩
  · have e4 : x q.1 q.2 = false := congrFun (ite_eq_right hq) q.2
    rw [e4]
    split_ifs with hc
    · rcases hc with ⟨r, hr⟩ | ⟨⟨b, i⟩, rfl⟩
      · exact absurd ⟨r, Or.inl hr⟩ hq
      · rw [hy.2 b (fun ⟨r, hr⟩ => hq ⟨r, Or.inr ?_⟩) i]
        · rfl
        · rw [← hr]
          rfl
    · exact (add_zero _).symm

open Classical in
/-- **The state after the prefix** (Lemma 15.7, for circuits with a register): at a configuration
whose copies hold codewords of the values `x`, it is the codeword state of `x` on the qubits of the
simulation of `E` times an amplitude that depends on the ancillas of the prefix only. -/
theorem preSt_apply (hι : Function.Injective ι) (h : PrepFirstS (Set.range ι) E.prog)
    (s : (refS E ι).L → Bool) (y : FQ (refC E ι).fixC.prog → F2) :
    preSt E ι s y = if ∀ r, syn (wdB y (copyB _ _ _ r)) = 0 then
      preSt E ι s (clrB h y) *
        encW ι (fun r => par (wdB y (copyB _ _ _ r))) (y ∘ (isTail_refC h).eFQ) else 0 := by
  have hw : ∀ b : BN E.Q E.L (Lnk E.prog), wdB (y ∘ (isTail_refC h).eFQ) b = 0 ↔
      ∀ i, y ((isTail_refC h).eFQ (b, i)) = 0 := fun b => wdB_eq_zero
  by_cases hp : IsPat h y
  · rw [ite_eq_left fun r => (hp.1 r).1, preSt_clrB hι h s hp, encW, ite_eq_left, mul_one]
    exact ⟨fun r => (hp.1 r).2, fun b hb => (hw b).mpr (hp.2 b hb)⟩
  · have h0 : preSt E ι s y = 0 := by
      by_contra hne
      refine hp ⟨fun r => words_of_preSt_ne_zero hι h hne r, fun b hb i => ?_⟩
      by_contra hz
      exact hne (preSt_zeroAt h s hb i y hz)
    rw [h0]
    split_ifs with hs
    · rw [encW, ite_eq_right, mul_zero]
      exact fun hc => hp ⟨fun r => ⟨hs r, hc.1 r⟩, fun b hb => (hw b).mp (hc.2 b hb)⟩
    · rfl

/-- **The state after the prefix does not vanish** at the record `0` and at `|0⟩`: all operators
of the prefix have nonnegative entries. -/
theorem preSt_zero_ne_zero (h : PrepFirstS (Set.range ι) E.prog) : preSt E ι 0 0 ≠ 0 := by
  have hpos : IsPosAt (0 : (refS E ι).Q → F2) (nprod (idealM (refS E ι)) (preP E ι) 0) := by
    refine isPosAt_nprod fun a ha => ?_
    have hid : idealM (refS E ι) a.1 = idealK (refS E ι) a := by
      refine idealM_eq (refS E ι) ?_
      rw [refS_prog h]
      exact List.mem_append_left _ ha
    obtain ⟨x, hx, hax⟩ := List.mem_flatMap.mp ha
    have hown : owner (refC E ι).fixC.prog a.1 = x.1 :=
      owner_of_mem_block (List.mem_map_of_mem hax)
    obtain ⟨y, hy⟩ : ∃ y, x.1 = Sum.inl y := by
      obtain ⟨r, rfl | rfl | rfl⟩ := mem_bellProg.mp hx <;> exact ⟨_, rfl⟩
    have hflag : ∀ g : (refC E ι).L → Bool, (∀ y, g (Sum.inl y) = false) →
        ftHad (refC E ι).fixC.prog g a.1 = false := by
      intro g hg
      rw [hy] at hown
      generalize a.1 = z at hown
      rcases z with ⟨k, e⟩ | ⟨l, p | ⟨_ | _, i⟩⟩
      · rfl
      · rfl
      · have hl : l = Sum.inl y := hown
        subst hl
        change (g (Sum.inl y) && _) = false
        rw [hg, Bool.false_and]
      · rfl
    rw [hid]
    have h1 : (refS E ι).had a.1 = false := hflag _ fun _ => rfl
    have h2 : (refS E ι).ph a.1 = false := hflag _ fun _ => rfl
    change IsPosAt 0 (skraus _ ((refS E ι).had a.1) ((refS E ι).ph a.1) _ a.2 0 false)
    rw [h1, h2]
    exact isPosAt_skraus _ _ _
  obtain ⟨N, -, h1, h2⟩ := hpos
  have e : preSt E ι 0 0 = nprod (idealM (refS E ι)) (preP E ι) 0 0 0 := by
    change (nprod (idealM (refS E ι)) (preP E ι) 0 *ᵥ Pi.single 0 1) 0 = _
    rw [mulVec_single_one]
    rfl
  rw [e, h2]
  exact Complex.ofReal_ne_zero.mpr h1.ne'

end State

end QHam
