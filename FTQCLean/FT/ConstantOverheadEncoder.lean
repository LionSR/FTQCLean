/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.CSSEncoding
import FTQCLean.FT.ConstantOverheadBranches
import FTQCLean.FT.Tower.WordMap

/-!
# Encoding words of a register of blocks

## Main statements

* `MagicRealize.IsEncoder`: what a word on one block must do to encode some of its qubits in a CSS
  code. `MagicRealize.exists_isEncoder`: there is one with at most `78 n ^ 2` gates.
* `MagicRealize.encAll`: the encoder of all blocks.
* `MagicRealize.encoded`: the encoded version of a word on the bare qubits.
  `MagicRealize.IsEncoder.encoded_mem`: it preserves the code, if the word acts on the qubits that
  are encoded. `MagicRealize.wordMat_encoded_mul`: it acts on encoded states as the word on the bare
  ones.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 6.
-/

open Finset Matrix STower ConstantOverheadTeleport

namespace MagicRealize

/-! ### Clifford words -/

section Cliff

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The operator maps Pauli operators to Pauli operators, in both directions. -/
def IsCliff (M : Matrix (Q → F2) (Q → F2) ℂ) : Prop :=
  (∀ P : Pauli Q, ∃ P', M * Pauli.toMatrix P = Pauli.toMatrix P' * M) ∧
    ∀ P : Pauli Q, ∃ P', Pauli.toMatrix P * M = M * Pauli.toMatrix P'

theorem IsCliff.one : IsCliff (1 : Matrix (Q → F2) (Q → F2) ℂ) :=
  ⟨fun P => ⟨P, by rw [Matrix.one_mul, Matrix.mul_one]⟩,
    fun P => ⟨P, by rw [Matrix.one_mul, Matrix.mul_one]⟩⟩

theorem IsCliff.mul {M N : Matrix (Q → F2) (Q → F2) ℂ} (hM : IsCliff M) (hN : IsCliff N) :
    IsCliff (M * N) := by
  refine ⟨fun P => ?_, fun P => ?_⟩
  · obtain ⟨P', h⟩ := hN.1 P
    obtain ⟨P'', h'⟩ := hM.1 P'
    exact ⟨P'', by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc]⟩
  · obtain ⟨P', h⟩ := hM.2 P
    obtain ⟨P'', h'⟩ := hN.2 P'
    exact ⟨P'', by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, h', ← Matrix.mul_assoc]⟩

theorem isCliff_of_aut {M : Matrix (Q → F2) (Q → F2) ℂ} (φ : PauliAut Q)
    (h : ∀ P, M * Pauli.toMatrix P = Pauli.toMatrix (φ P) * M) : IsCliff M :=
  ⟨fun P => ⟨φ P, h P⟩, fun P => ⟨φ⁻¹ P, by rw [h, PauliAut.apply_inv_apply]⟩⟩

theorem isCliff_gate (g : Gate Q) : IsCliff g.val.toMatrix :=
  isCliff_of_aut (CliffordCircuit.toPauliAut [g.val]) fun P => by
    rw [CliffordCircuit.toPauliAut_apply, CliffordGate.toMatrix_mul_toMatrix]
    rfl

theorem wordMat_eq_wordVec (W : List (RGate Q)) (v : (Q → F2) → ℂ) :
    wordMat W *ᵥ v = wordVec W v := by
  induction W generalizing v with
  | nil => rw [wordMat_nil, Matrix.one_mulVec]; rfl
  | cons g W ih => rw [wordMat_cons, ← Matrix.mulVec_mulVec, ih]; rfl

theorem wordMat_ofGate (g : Gate Q) : wordMat (ofGate g) = g.val.toMatrix :=
  Matrix.mulVec_injective (funext fun v => (wordMat_eq_wordVec _ v).trans (wordVec_ofGate g v))

theorem wordMat_ofGates (V : List (Gate Q)) : wordMat (V.flatMap ofGate) = gatesMat V :=
  Matrix.mulVec_injective (funext fun v => (wordMat_eq_wordVec _ v).trans (wordVec_ofGates V v))

variable {B : Type} [Fintype B] [DecidableEq B]

theorem isCliff_map_ofGate (j : Q ↪ B) (g : Gate Q) :
    IsCliff (wordMat ((ofGate g).map (RGate.map j))) := by
  obtain ⟨g, hg⟩ := g
  cases g with
  | H i =>
    have h := isCliff_gate (Q := B) ⟨.H (j i), trivial⟩
    rwa [← wordMat_ofGate] at h
  | S i =>
    have h := isCliff_gate (Q := B) ⟨.S (j i), trivial⟩
    rwa [← wordMat_ofGate] at h
  | CNOT c t h' =>
    have h := isCliff_gate (Q := B) ⟨.CNOT (j c) (j t) fun e => h' (j.injective e), trivial⟩
    rwa [← wordMat_ofGate] at h
  | CZ a b h => exact hg.elim
  | pauli P => exact hg.elim

theorem isCliff_map_ofGates (j : Q ↪ B) (V : List (Gate Q)) :
    IsCliff (wordMat ((V.flatMap ofGate).map (RGate.map j))) := by
  induction V with
  | nil => rw [List.flatMap_nil, List.map_nil, wordMat_nil]; exact .one
  | cons g V ih =>
    rw [List.flatMap_cons, List.map_append, wordMat_append]
    exact ih.mul (isCliff_map_ofGate j g)

/-! ### Pauli operators on a part -/

omit [Fintype Q] [Fintype B] [DecidableEq B] [DecidableEq Q] in
theorem eq_add_extend_iff (j : Q ↪ B) (x : Q → F2) (y s : B → F2) :
    y = s + Function.extend j x 0 ↔
      (∀ q, q ∉ Set.range j → y q = s q) ∧ y ∘ j = s ∘ j + x := by
  constructor
  · rintro rfl
    refine ⟨fun q hq => ?_, funext fun i => ?_⟩
    · rw [Pi.add_apply, Function.extend_apply' _ _ _ hq, Pi.zero_apply, add_zero]
    · simp [j.injective.extend_apply]
  · rintro ⟨h, h'⟩
    funext q
    by_cases hq : q ∈ Set.range j
    · obtain ⟨i, rfl⟩ := hq
      rw [Pi.add_apply, j.injective.extend_apply]
      exact congrFun h' i
    · rw [Pi.add_apply, Function.extend_apply' _ _ _ hq, Pi.zero_apply, add_zero, h q hq]

omit [DecidableEq B] [DecidableEq Q] in
theorem extend_dotProduct (j : Q ↪ B) (z : Q → F2) (s : B → F2) :
    Function.extend j z 0 ⬝ᵥ s = z ⬝ᵥ (s ∘ j) := by
  classical
  refine (Finset.sum_of_injOn j j.injective.injOn (fun _ _ => mem_univ _) (fun q _ hq => ?_)
    fun i _ => ?_).symm
  · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hq ⟨i, mem_coe.2 (mem_univ _), hi⟩,
      Pi.zero_apply, zero_mul]
  · rw [j.injective.extend_apply, Function.comp_apply]

theorem liftMat_ofX (j : Q ↪ B) (x : Q → F2) :
    liftMat j (Pauli.toMatrix (Pauli.ofX x)) =
      Pauli.toMatrix (Pauli.ofX (Function.extend j x 0)) := by
  classical
  ext y s
  rw [liftMat_apply, Pauli.toMatrix_apply, Pauli.toMatrix_apply, ← ite_and]
  exact if_congr (eq_add_extend_iff j x y s).symm (by simp) rfl

theorem liftMat_ofZ (j : Q ↪ B) (z : Q → F2) :
    liftMat j (Pauli.toMatrix (Pauli.ofZ z)) =
      Pauli.toMatrix (Pauli.ofZ (Function.extend j z 0)) := by
  classical
  ext y s
  rw [liftMat_apply, Pauli.toMatrix_apply, Pauli.toMatrix_apply, ← ite_and]
  refine if_congr ?_ (by simp [extend_dotProduct]) rfl
  have h := (eq_add_extend_iff j 0 y s).symm
  simpa [Function.extend_const] using h

end Cliff

/-! ### The encoder of a register of blocks -/

section Blocks

variable {β Q : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]

/-- The qubits of the block `b`. -/
def blk (b : β) : Q ↪ β × Q := ⟨fun q => (b, q), fun _ _ h => congrArg Prod.snd h⟩

/-- The word `W` on every block of the list. -/
def encW (W : List (RGate Q)) (l : List β) : List (RGate (β × Q)) :=
  l.flatMap fun b => W.map (RGate.map (blk b))

theorem wordMat_encW_cons (W : List (RGate Q)) (b : β) (l : List β) :
    wordMat (encW W (b :: l)) = wordMat (encW W l) * liftMat (blk b) (wordMat W) := by
  rw [encW, List.flatMap_cons, wordMat_append, wordMat_map]
  rfl

omit [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] in
theorem encW_append (W : List (RGate Q)) (l l' : List β) :
    encW W (l ++ l') = encW W l ++ encW W l' := List.flatMap_append

theorem wordMat_encW_perm (W : List (RGate Q)) {l l' : List β} (h : l.Perm l') :
    wordMat (encW W l) = wordMat (encW W l') := by
  induction h with
  | nil => rfl
  | cons b _ ih => rw [wordMat_encW_cons, wordMat_encW_cons, ih]
  | swap a b l =>
    rw [wordMat_encW_cons, wordMat_encW_cons, wordMat_encW_cons, wordMat_encW_cons,
      Matrix.mul_assoc, Matrix.mul_assoc]
    by_cases h : a = b
    · rw [h]
    · exact congrArg _ (liftMat_commute (blk a).injective (blk b).injective
        (fun q q' e => h (congrArg Prod.fst e)) _ _)
  | trans _ _ h1 h2 => exact h1.trans h2

theorem encW_commute (W : List (RGate Q)) {B : Type} [Finite B] (j : B ↪ β × Q)
    (M : Matrix (B → F2) (B → F2) ℂ) (l : List β) (h : ∀ a, (j a).1 ∉ l) :
    Commute (wordMat (encW W l)) (liftMat j M) := by
  induction l with
  | nil => rw [encW, List.flatMap_nil, wordMat_nil]; exact Commute.one_left _
  | cons b l ih =>
    rw [wordMat_encW_cons]
    refine (ih fun a ha => h a (List.mem_cons_of_mem _ ha)).mul_left
      (liftMat_commute (blk b).injective j.injective (fun q a e => h a ?_) _ _)
    rw [← e]
    exact List.mem_cons_self

/-- The encoder of all blocks. -/
noncomputable def encAll (W : List (RGate Q)) : List (RGate (β × Q)) :=
  encW W (univ : Finset β).toList

/-- The encoder of all blocks is that of the block `b` and one that commutes with the operators of
the block `b`. -/
theorem exists_encAll_eq (W : List (RGate Q)) (b : β) : ∃ R : Matrix (β × Q → F2) (β × Q → F2) ℂ,
    wordMat (encAll W) = R * liftMat (blk b) (wordMat W) ∧
      ∀ M : Matrix (Q → F2) (Q → F2) ℂ, Commute R (liftMat (blk b) M) := by
  refine ⟨wordMat (encW W ((univ : Finset β).toList.erase b)), ?_, fun M =>
    encW_commute W (blk b) M _ fun _ => ((nodup_toList _).not_mem_erase)⟩
  rw [← wordMat_encW_cons]
  exact wordMat_encW_perm W (List.perm_cons_erase (mem_toList.2 (mem_univ b)))

/-- An operator before the encoder of a block, on the register. -/
theorem encAll_conj {W : List (RGate Q)} {M N : Matrix (Q → F2) (Q → F2) ℂ}
    (h : N * wordMat W = wordMat W * M) (b : β) :
    liftMat (blk b) N * wordMat (encAll W) = wordMat (encAll W) * liftMat (blk b) M := by
  obtain ⟨R, hR, hc⟩ := exists_encAll_eq W b
  rw [hR, ← Matrix.mul_assoc, ← (hc N).eq, Matrix.mul_assoc, ← liftMat_mul (blk b).injective, h,
    liftMat_mul (blk b).injective, Matrix.mul_assoc]

theorem isCliff_encAll (V : List (Gate Q)) :
    IsCliff (wordMat (encAll (β := β) (V.flatMap ofGate))) := by
  rw [encAll]
  induction (univ : Finset β).toList with
  | nil => rw [encW, List.flatMap_nil, wordMat_nil]; exact .one
  | cons b l ih =>
    rw [encW, List.flatMap_cons, wordMat_append]
    exact ih.mul (isCliff_map_ofGates _ V)

omit [DecidableEq β] [Fintype Q] [DecidableEq Q] in
theorem sum_blk (x : β × Q → F2) :
    ∑ b, Function.extend (blk (Q := Q) b) (fun q => x (b, q)) 0 = x := by
  funext ⟨b, q⟩
  rw [Finset.sum_apply, sum_eq_single b (fun b' _ h => ?_) fun h => (h (mem_univ _)).elim]
  · exact (blk (Q := Q) b).injective.extend_apply _ _ q
  · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h (congrArg Prod.fst ha)

variable {κ : Type} {C : CSSCode Q} {W : List (RGate Q)} {l : κ → Q}

theorem exists_conj_of_blocks {T : (β × Q → F2) → Pauli (β × Q)} (hT0 : T 0 = 1)
    (hT : ∀ x y, T (x + y) = T x * T y) {T' : (Q → F2) → Pauli Q}
    (hTT : ∀ b x, liftMat (blk b) (Pauli.toMatrix (T' x)) =
      Pauli.toMatrix (T (Function.extend (blk b) x 0))) {V : Set (Q → F2)}
    (hX : ∀ x ∈ V, ∃ w : Q → F2, (∀ i, w (l i) = 0) ∧
      Pauli.toMatrix (T' x) * wordMat W = wordMat W * Pauli.toMatrix (Pauli.ofZ w))
    {x : β × Q → F2} (hx : ∀ b, (fun q => x (b, q)) ∈ V) :
    ∃ w : β × Q → F2, (∀ b i, w (b, l i) = 0) ∧
      Pauli.toMatrix (T x) * wordMat (encAll W) =
        wordMat (encAll W) * Pauli.toMatrix (Pauli.ofZ w) := by
  rw [← sum_blk x]
  refine Finset.sum_induction _ (fun x => ∃ w : β × Q → F2, (∀ b i, w (b, l i) = 0) ∧
      Pauli.toMatrix (T x) * wordMat (encAll W) =
        wordMat (encAll W) * Pauli.toMatrix (Pauli.ofZ w)) ?_ ?_ fun b _ => ?_
  · rintro x y ⟨w, hw, h⟩ ⟨w', hw', h'⟩
    refine ⟨w + w', fun b i => by rw [Pi.add_apply, hw, hw', add_zero], ?_⟩
    rw [hT, map_mul, Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← map_mul,
      GenPauli.ofZ_add]
  · exact ⟨0, fun _ _ => rfl, by
      rw [hT0, map_one, GenPauli.ofZ_zero, map_one, Matrix.one_mul, Matrix.mul_one]⟩
  · obtain ⟨w, hw, h⟩ := hX _ (hx b)
    refine ⟨Function.extend (blk b) w 0, fun b' i => ?_, ?_⟩
    · by_cases hb : b' = b
      · subst hb
        exact ((blk (Q := Q) b').injective.extend_apply _ _ (l i)).trans (hw i)
      · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb (congrArg Prod.fst ha).symm
    · rw [← hTT, ← liftMat_ofZ]
      exact encAll_conj h b

/-- What the word `W` must do to encode the qubits `l i` in the code `C`. -/
structure IsEncoder (C : CSSCode Q) (W : List (RGate Q)) (l : κ → Q) (g : κ → Q → F2) : Prop where
  inj : Function.Injective l
  dual : ∀ i, g i ∈ C.C_X.dual
  logZ : ∀ i, Pauli.toMatrix (Pauli.ofZ (g i)) * wordMat W =
    wordMat W * Pauli.toMatrix (Pauli.ofZ (Pi.single (l i) 1))
  stabX : ∀ x ∈ C.C_X, ∃ w : Q → F2, (∀ i, w (l i) = 0) ∧
    Pauli.toMatrix (Pauli.ofX x) * wordMat W = wordMat W * Pauli.toMatrix (Pauli.ofZ w)
  stabZ : ∀ z ∈ C.C_Z, ∃ w : Q → F2, (∀ i, w (l i) = 0) ∧
    Pauli.toMatrix (Pauli.ofZ z) * wordMat W = wordMat W * Pauli.toMatrix (Pauli.ofZ w)

/-- Every CSS code with `k` logical qubits has an encoding circuit of at most `78 n ^ 2` gates. -/
theorem exists_isEncoder (C : CSSCode Q) {k : ℕ} (hk : k ≤ C.toStabCode.numLogical) :
    ∃ (V : List (Gate Q)) (l : Fin k → Q) (g : Fin k → Q → F2),
      (V.flatMap ofGate).length ≤ 78 * Fintype.card Q ^ 2 ∧
        IsEncoder C (V.flatMap ofGate) l g := by
  obtain ⟨φ, l, g, hg, h1, h2, h3⟩ := C.exists_encoder hk
  obtain ⟨V, hV, h⟩ := exists_gates_toPauliAut φ
  refine ⟨V, l, g, by have := length_ofGates V; omega, l.injective, hg, fun i => ?_,
    fun x hx => ?_, fun z hz => ?_⟩
  · rw [wordMat_ofGates, h, ← h1]
    rfl
  · obtain ⟨w, hw, e⟩ := h2 x hx
    exact ⟨w, hw, by rw [wordMat_ofGates, h, e]⟩
  · obtain ⟨w, hw, e⟩ := h3 z hz
    exact ⟨w, hw, by rw [wordMat_ofGates, h, e]⟩

variable {g : κ → Q → F2}

/-- Each stabilizer of the block code comes from a `Z` operator off the logical qubits. -/
theorem IsEncoder.exists_stab (hE : IsEncoder C W l g) {P : Pauli (β × Q)}
    (hP : P ∈ (blockCSS β C).toStabCode) :
    ∃ w : β × Q → F2, (∀ b i, w (b, l i) = 0) ∧
      Pauli.toMatrix P * wordMat (encAll W) =
        wordMat (encAll W) * Pauli.toMatrix (Pauli.ofZ w) := by
  obtain ⟨hx, hz, hp⟩ := CSSCode.mem_toStabCode.1 hP
  obtain ⟨w, hw, h⟩ := exists_conj_of_blocks (β := β) (T := Pauli.ofX) GenPauli.ofX_zero
    GenPauli.ofX_add (fun b x => liftMat_ofX _ _) hE.stabX (mem_blockCSS_X.1 hx)
  obtain ⟨w', hw', h'⟩ := exists_conj_of_blocks (β := β) (T := Pauli.ofZ) GenPauli.ofZ_zero
    GenPauli.ofZ_add (fun b x => liftMat_ofZ _ _) hE.stabZ (mem_blockCSS_Z.1 hz)
  have e : P = Pauli.ofX P.x * Pauli.ofZ P.z := by
    ext <;> simp [hp]
  refine ⟨w + w', fun b i => by rw [Pi.add_apply, hw, hw', add_zero], ?_⟩
  rw [e, map_mul, Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← map_mul,
    GenPauli.ofZ_add]

omit [Fintype β] [DecidableEq β] in
theorem ofZ_mul_apply (z : Q → F2) (M : Matrix (Q → F2) (Q → F2) ℂ) (y x : Q → F2) :
    (Pauli.toMatrix (Pauli.ofZ z) * M) y x = (-1) ^ (z ⬝ᵥ y).val * M y x := by
  rw [Matrix.mul_apply, sum_eq_single y (fun a _ h => ?_) fun h => (h (mem_univ _)).elim]
  · rw [Pauli.toMatrix_apply, ite_eq_left (by simp)]
    simp
  · rw [Pauli.toMatrix_apply, ite_eq_right (by simpa using h.symm), zero_mul]

omit [Fintype β] [DecidableEq β] in
theorem mul_ofZ_apply (z : Q → F2) (M : Matrix (Q → F2) (Q → F2) ℂ) (y x : Q → F2) :
    (M * Pauli.toMatrix (Pauli.ofZ z)) y x = M y x * (-1) ^ (z ⬝ᵥ x).val := by
  rw [Matrix.mul_apply, sum_eq_single x (fun a _ h => ?_) fun h => (h (mem_univ _)).elim]
  · rw [Pauli.toMatrix_apply, ite_eq_left (by simp)]
    simp
  · rw [Pauli.toMatrix_apply, ite_eq_right (by simpa using h), mul_zero]

/-- The matrix elements of the encoder respect the logical `Z` operators. -/
theorem IsEncoder.apply_ne_zero (hE : IsEncoder C W l g) {y x : β × Q → F2}
    (h : wordMat (encAll W) y x ≠ 0) (b : β) (i : κ) :
    g i ⬝ᵥ (fun q => y (b, q)) = x (b, l i) := by
  have h1 := congrFun (congrFun (encAll_conj (hE.logZ i) b) y) x
  rw [liftMat_ofZ, liftMat_ofZ, ofZ_mul_apply, mul_ofZ_apply, extend_dotProduct,
    extend_dotProduct, single_dotProduct, one_mul, mul_comm] at h1
  have h2 := mul_left_cancel₀ h h1
  have h3 : ∀ a b : F2, (-1 : ℂ) ^ a.val = (-1) ^ b.val → a = b := by
    intro a b hab
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      first | rfl | norm_num [show (1 : F2).val = 1 from rfl] at hab
  exact h3 _ _ h2

/-- Diagonal operators off the support of a gate commute with it. -/
theorem commute_ofZ_of_disjoint {A B : Type} [Finite A] [Fintype B] [DecidableEq B]
    (j : A ↪ B) (M : Matrix (A → F2) (A → F2) ℂ) {w : B → F2}
    (hw : ∀ a, w (j a) = 0) : Commute (liftMat j M) (Pauli.toMatrix (Pauli.ofZ w)) := by
  classical
  let j' : {q // q ∉ Set.range j} ↪ B := Function.Embedding.subtype _
  have e : w = Function.extend j' (w ∘ j') 0 := by
    funext q
    by_cases hq : q ∈ Set.range j
    · obtain ⟨a, rfl⟩ := hq
      rw [hw, Function.extend_apply' _ _ _ fun ⟨q, e⟩ => q.property ⟨a, e.symm⟩]
      rfl
    · exact (j'.injective.extend_apply (w ∘ j') 0 ⟨q, hq⟩).symm
  rw [e, ← liftMat_ofZ]
  exact liftMat_commute j.injective j'.injective (fun a q e => q.property ⟨a, e⟩) _ _

/-- **An encoded word**: undo the encoder, act on the bare qubits, encode. -/
noncomputable def encoded (W : List (RGate Q)) (G : List (RGate (β × Q))) : List (RGate (β × Q)) :=
  invWord (encAll W) ++ G ++ encAll W

theorem wordMat_encoded_mul (W : List (RGate Q)) (G : List (RGate (β × Q))) :
    wordMat (encoded W G) * wordMat (encAll W) = wordMat (encAll W) * wordMat G := by
  rw [encoded, wordMat_append, wordMat_append, Matrix.mul_assoc, Matrix.mul_assoc,
    wordMat_invWord_mul, Matrix.mul_one]

/-- Encoded words on the logical qubits preserve the code. -/
theorem IsEncoder.encoded_mem (hE : IsEncoder C W l g) {A : Type} [Finite A]
    (j : A ↪ β × Q) (hj : ∀ a, ∃ b i, j a = (b, l i)) (G : List (RGate A))
    {χ : (β × Q → F2) → ℂ} (hχ : χ ∈ (blockCSS β C).toStabCode.codeSpace) :
    wordMat (encoded W (G.map (RGate.map j))) *ᵥ χ ∈ (blockCSS β C).toStabCode.codeSpace := by
  classical
  have := Fintype.ofFinite A
  refine StabCode.mem_codeSpace.2 fun P hP => ?_
  obtain ⟨w, hw, h⟩ := hE.exists_stab hP
  have h1 : Commute (wordMat (G.map (RGate.map j))) (Pauli.toMatrix (Pauli.ofZ w)) := by
    rw [wordMat_map]
    exact commute_ofZ_of_disjoint j _ fun a => by obtain ⟨b, i, e⟩ := hj a; rw [e, hw]
  have h2 : Commute (Pauli.toMatrix P) (wordMat (encoded W (G.map (RGate.map j)))) := by
    have e : wordMat (encoded W (G.map (RGate.map j))) =
        wordMat (encAll W) * wordMat (G.map (RGate.map j)) * wordMat (invWord (encAll W)) := by
      rw [encoded, wordMat_append, wordMat_append, Matrix.mul_assoc]
    have h3 : Pauli.toMatrix (Pauli.ofZ w) * wordMat (invWord (encAll W)) =
        wordMat (invWord (encAll W)) * Pauli.toMatrix P := by
      calc _ = wordMat (invWord (encAll W)) * (wordMat (encAll W) *
              Pauli.toMatrix (Pauli.ofZ w)) * wordMat (invWord (encAll W)) := by
            rw [← Matrix.mul_assoc, wordMat_invWord_mul, Matrix.one_mul]
        _ = _ := by
            rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, wordMat_mul_invWord, Matrix.mul_one]
    change _ * _ = _ * _
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc (wordMat (encAll W)),
      ← h1.eq, Matrix.mul_assoc, Matrix.mul_assoc, h3]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mulVec_mulVec, h2.eq, ← Matrix.mulVec_mulVec, StabCode.mem_codeSpace.1 hχ P hP]

end Blocks

end MagicRealize
