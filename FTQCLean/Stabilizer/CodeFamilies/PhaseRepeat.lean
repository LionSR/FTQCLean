/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP

/-!
# Phase repetition with explicit checks

Replace each qubit of an arbitrary CSS code by an `r`-qubit phase repetition
block. The construction is the CSS repetition concatenation in the spirit of
Shor's code (Gottesman, Section 2.2). Its rectangular inner code is the
fixed X gauge described by Piedrafita and Renes, arXiv:1704.05857, Section
2.2. We need its specific sparse generating
set and the effect of each generator on an arbitrary Pauli. In particular,
zero inner syndrome forces the phase label to be constant in each block.
-/

open Finset Matrix Module

namespace CSSCode.PhaseRepeat

variable {V : Type} {r d : ℕ}

/-- Repeat a phase label along the whole column. -/
def spread (r : ℕ) : (V → F2) →ₗ[F2] (Fin r × V → F2) where
  toFun z v := z v.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spread_apply (z : V → F2) (v : Fin r × V) : spread r z v = z v.2 := rfl

theorem spread_injective (r : ℕ) [NeZero r] : Function.Injective (spread (V := V) r) :=
  fun _ _ h => funext fun v => congrFun h (0, v)

/-- Parity of bit labels in a column. -/
def parity (x : Fin r × V → F2) (v : V) : F2 := ∑ i, x (i, v)

/-- Lift a bit label on the distinguished row. -/
def top (r : ℕ) [NeZero r] (x : V → F2) (v : Fin r × V) : F2 :=
  if v.1 = 0 then x v.2 else 0

theorem parity_top (r : ℕ) [NeZero r] (x : V → F2) : parity (top r x) = x := by
  funext v
  simp [parity, top]

variable [Fintype V]

theorem dot_spread (z : V → F2) (x : Fin r × V → F2) :
    spread r z ⬝ᵥ x = z ⬝ᵥ parity x := by
  simp only [dotProduct, Fintype.sum_prod_type, spread_apply, parity, mul_sum]
  rw [sum_comm]

theorem norm_spread (r : ℕ) (z : V → F2) :
    hammingNorm (spread r z) = r * hammingNorm z := by
  simp only [hammingNorm, card_filter, Fintype.sum_prod_type]
  change (∑ _ : Fin r, ∑ j, if z j ≠ 0 then (1 : ℕ) else 0) = _
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem norm_top (r : ℕ) [NeZero r] (x : V → F2) : hammingNorm (top r x) = hammingNorm x := by
  simp only [hammingNorm, card_filter, Fintype.sum_prod_type]
  rw [sum_eq_single (0 : Fin r)]
  · simp [top]
  · intro i _ hi
    simp [top, hi]
  · exact fun h => (h (mem_univ _)).elim

theorem norm_parity_le (x : Fin r × V → F2) : hammingNorm (parity x) ≤ hammingNorm x := by
  classical
  refine le_trans ?_ (card_image_le (s := {v | x v ≠ 0}) (f := Prod.snd))
  refine card_le_card fun v hv => ?_
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero ((mem_filter.mp hv).2 :
    ∑ i, x (i, v) ≠ 0)
  exact mem_image.mpr ⟨(i, v), mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

/-- Inner `XX` checks enforce equal phase labels. A bit label implements
its parity on the encoded qubit. -/
def code (r : ℕ) (C : CSSCode V) : CSSCode (Fin r × V) where
  C_X := LinearCode.dual (C.C_X.dual.map (spread r))
  C_Z := C.C_Z.map (spread r)
  orth := LinearCode.dual_anti (Submodule.map_mono C.C_Z_le_C_X_dual)

theorem mem_dual_spread (E : LinearCode F2 V) (x : Fin r × V → F2) :
    x ∈ LinearCode.dual (E.map (spread r)) ↔ parity x ∈ E.dual := by
  rw [LinearCode.mem_dual, LinearCode.mem_dual]
  constructor
  · intro h z hz
    rw [← dot_spread]
    exact h _ (Submodule.mem_map.mpr ⟨_, hz, rfl⟩)
  · intro h y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [dot_spread]
    exact h z hz

variable {C : CSSCode V}

theorem mem_x (x : Fin r × V → F2) :
    x ∈ (code r C).C_X ↔ parity x ∈ C.C_X := by
  rw [code, mem_dual_spread, LinearCode.dual_dual]

theorem dual_x (r : ℕ) (C : CSSCode V) :
    (code r C).C_X.dual = C.C_X.dual.map (spread r) :=
  LinearCode.dual_dual _

theorem mem_z (z : Fin r × V → F2) :
    z ∈ (code r C).C_Z ↔ ∃ u ∈ C.C_Z, spread r u = z :=
  Submodule.mem_map

theorem mem_dual_z (x : Fin r × V → F2) :
    x ∈ (code r C).C_Z.dual ↔ parity x ∈ C.C_Z.dual :=
  mem_dual_spread _ _

variable [NeZero r]

/-- The number of logical qubits is unchanged. -/
theorem numLogical (r : ℕ) [NeZero r] (C : CSSCode V) :
    (code r C).toStabCode.numLogical = C.toStabCode.numLogical := by
  have hd := LinearCode.finrank_dual_add_finrank (code r C).C_X
  have hc := (code r C).numLogical_toStabCode_add
  rw [dual_x, ← (Submodule.equivMapOfInjective _ (spread_injective r) _).finrank_eq] at hd
  rw [show (code r C).C_Z = C.C_Z.map (spread r) from rfl,
    ← (Submodule.equivMapOfInjective _ (spread_injective r) _).finrank_eq] at hc
  have := C.numLogical_toStabCode_add
  have := LinearCode.finrank_dual_add_finrank C.C_X
  omega

/-- The bit distance is preserved exactly, including for a stabilizer state. -/
theorem xDist_iff : (code r C).XDistGE d ↔ C.XDistGE d := by
  constructor
  · intro h x hx hd
    have he := h (top r x) ((mem_dual_z _).mpr (by rwa [parity_top])) (by rwa [norm_top])
    rwa [mem_x, parity_top] at he
  · intro h x hx hd
    exact (mem_x _).mpr (h _ ((mem_dual_z _).mp hx) ((norm_parity_le _).trans_lt hd))

theorem xDistance_eq (r : ℕ) [NeZero r] (C : CSSCode V) :
    (code r C).xDistance = C.xDistance :=
  ENat.eq_of_forall_natCast_le_iff fun _ => by
    rw [le_xDistance_iff, le_xDistance_iff, xDist_iff]

/-- Each nontrivial phase operator has to fill entire columns. This gives
equality even when the code is a stabilizer state and the distance is infinite. -/
theorem zDistance_eq (r : ℕ) [NeZero r] (C : CSSCode V) :
    (code r C).zDistance = r * C.zDistance := by
  apply le_antisymm
  · unfold CSSCode.zDistance
    rw [ENat.mul_iInf_of_ne (by exact_mod_cast NeZero.ne r)]
    refine le_iInf fun ⟨z, hz, hn⟩ => ?_
    have h : spread r z ∈ (code r C).C_X.dual := by
      rw [dual_x]
      exact Submodule.mem_map.mpr ⟨_, hz, rfl⟩
    have h' : spread r z ∉ (code r C).C_Z := by
      intro ht
      obtain ⟨u, hu, he⟩ := (mem_z _).mp ht
      exact hn (spread_injective r he ▸ hu)
    have hw := zDistance_le h h'
    rw [norm_spread, Nat.cast_mul] at hw
    exact hw
  · unfold CSSCode.zDistance
    refine le_iInf fun ⟨z, hz, hn⟩ => ?_
    rw [dual_x] at hz
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hz
    have hu' : u ∉ C.C_Z := fun h => hn ((mem_z _).mpr ⟨_, h, rfl⟩)
    change (r : ℕ∞) * C.zDistance ≤ ↑(hammingNorm (spread r u))
    rw [norm_spread, Nat.cast_mul]
    exact mul_le_mul_right (zDistance_le hu hu') _

section Matrices

variable {I X Z : Type} {R : Matrix I (Fin r) F2} {A : Matrix X V F2} {B : Matrix Z V F2}

/-- Only the kernel of the inner check matrix matters. The open chain
and the cycle are both allowed. -/
def Repetition (R : Matrix I (Fin r) F2) :=
  LinearCode.ofCheck R = Submodule.span F2 {fun _ : Fin r => (1 : F2)}

theorem Repetition.kernel (hR : Repetition R) (x : Fin r → F2) :
    R *ᵥ x = 0 ↔ ∀ i, x i = x 0 := by
  rw [← LinearCode.mem_ofCheck, hR, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩ i
    rfl
  · exact fun h => ⟨x 0, funext fun i => by simpa using (h i).symm⟩

/-- Adjacent checks on a line, including the length-one case. -/
def path : (r : ℕ) → Matrix (Fin (r - 1)) (Fin r) F2
  | 0 => 0
  | m + 1 => openRepCheck m

theorem path_rep (r : ℕ) [NeZero r] : Repetition (path r) := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact ofCheck_openRepCheck_eq_span n

/-- Lift every outer `Z` check across the full repetition block. -/
def phase (r : ℕ) (B : Matrix Z V F2) : Matrix Z (Fin r × V) F2 :=
  Matrix.of fun i => spread r (B.row i)

theorem phase_mul (r : ℕ) (B : Matrix Z V F2) (x : Fin r × V → F2) :
    phase r B *ᵥ x = B *ᵥ parity x :=
  funext fun i => dot_spread (B.row i) x

variable [DecidableEq V]

/-- Keep the original `X` checks on row zero. Add a copy of the repetition
matrix in each column. -/
def bit (R : Matrix I (Fin r) F2) (A : Matrix X V F2) :
    Matrix (X ⊕ I × V) (Fin r × V) F2 :=
  Matrix.of (Sum.elim (fun i => top r (A.row i))
    (fun iv u => if u.2 = iv.2 then R iv.1 u.1 else 0))

theorem bit_outer (R : Matrix I (Fin r) F2) (A : Matrix X V F2)
    (x : Fin r × V → F2) (i : X) : (bit R A *ᵥ x) (.inl i) = (A *ᵥ fun v => x (0, v)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, bit, Matrix.of_apply, Sum.elim_inl]
  rw [sum_eq_single (0 : Fin r)]
  · simp [top, row]
  · intro j _ hj
    simp [top, hj]
  · exact fun h => (h (mem_univ _)).elim

theorem bit_inner (R : Matrix I (Fin r) F2) (A : Matrix X V F2)
    (x : Fin r × V → F2) (i : I) (v : V) :
    (bit R A *ᵥ x) (.inr (i, v)) = (R *ᵥ fun j => x (j, v)) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, bit, ite_mul]

/-- Zero inner syndrome forces the phase labels to agree throughout each
column, even if outer checks have fired. -/
theorem Repetition.constant (hR : Repetition R) {x : Fin r × V → F2}
    (h : ∀ i v, (bit R A *ᵥ x) (.inr (i, v)) = 0) :
    spread r (fun v => x (0, v)) = x := by
  funext ⟨i, v⟩
  exact ((hR.kernel fun j => x (j, v)).mp
    (funext fun k => (bit_inner R A x k v).symm.trans (h k v)) i).symm

theorem Repetition.bit_spread (hR : Repetition R) (A : Matrix X V F2) (z : V → F2) :
    bit R A *ᵥ spread r z = Sum.elim (A *ᵥ z) 0 := by
  funext i
  rcases i with i | ⟨i, v⟩
  · exact bit_outer R A _ i
  · rw [bit_inner]
    exact congrFun ((hR.kernel _).mpr fun _ => rfl) i

theorem Repetition.ker_bit (hR : Repetition R) (A : Matrix X V F2) :
    LinearCode.ofCheck (bit R A) = (LinearCode.ofCheck A).map (spread r) := by
  ext x
  rw [LinearCode.mem_ofCheck, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨fun v => x (0, v), LinearCode.mem_ofCheck.mpr ?_, hR.constant (A := A) ?_⟩
    · exact funext fun i => (bit_outer R A x i).symm.trans (congrFun h (.inl i))
    · exact fun i v => congrFun h (.inr (i, v))
  · rintro ⟨z, hz, rfl⟩
    rw [hR.bit_spread, LinearCode.mem_ofCheck.mp hz]
    funext i
    cases i <;> rfl

omit [Fintype V] [DecidableEq V] [NeZero r] in
theorem generator_phase (r : ℕ) (B : Matrix Z V F2) :
    LinearCode.ofGenerator (phase r B) = (LinearCode.ofGenerator B).map (spread r) := by
  unfold LinearCode.ofGenerator
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem Repetition.orth (hR : Repetition R) (h : A * Bᵀ = 0) :
    bit R A * (phase r B)ᵀ = 0 := by
  rw [← LinearCode.ofGenerator_le_ofCheck_iff, hR.ker_bit, generator_phase]
  exact Submodule.map_mono (LinearCode.ofGenerator_le_ofCheck_iff.mpr h)

variable [Fintype X] [Fintype Z] [Fintype I]

/-- The explicit checks generate the repeated CSS code, with no independence
requirement on either the inner or the outer checks. -/
theorem Repetition.code_eq (hR : Repetition R) (h : A * Bᵀ = 0) :
    ofCheck (bit R A) (phase r B) (hR.orth h) = code r (ofCheck A B h) := by
  apply CSSCode.ext
  · rw [ofCheck_C_X, ← LinearCode.dual_ofCheck, hR.ker_bit, ← LinearCode.dual_ofGenerator A]
    rfl
  · rw [ofCheck_C_Z, generator_phase]
    rfl

omit [Fintype I] in
theorem Repetition.generated [Finite I] (hR : Repetition R) (h : A * Bᵀ = 0) :
    (code r (ofCheck A B h)).toStabCode.IsGeneratedBy
      (checkGenerators (bit R A) (phase r B)) := by
  let _ := Fintype.ofFinite I
  rw [← hR.code_eq h]
  exact ofCheck_isGeneratedBy _ _ _

variable {a b : ℕ}

omit [DecidableEq V] [NeZero r] [Fintype Z] in
theorem phase_rows (r : ℕ) (h : B.RowWeightLe a) : (phase r B).RowWeightLe (r * a) :=
  fun i => (norm_spread r (B.row i)).le.trans (Nat.mul_le_mul_left _ (h i))

omit [Fintype V] [DecidableEq V] [NeZero r] in
theorem phase_cols (r : ℕ) (h : B.ColWeightLe b) : (phase r B).ColWeightLe b :=
  fun v => h v.2

private theorem norm_pin {U : Type} [Fintype U] (v : V) (x : U → F2) :
    hammingNorm (fun p : U × V => if p.2 = v then x p.1 else 0) = hammingNorm x := by
  simp only [hammingNorm, card_filter, Fintype.sum_prod_type_right]
  rw [sum_eq_single v]
  · simp
  · intro j _ hj
    simp [hj]
  · exact fun h => (h (mem_univ _)).elim

omit [Fintype X] [Fintype I] in
theorem bit_rows (hR : R.RowWeightLe b) (hA : A.RowWeightLe a) :
    (bit R A).RowWeightLe (max a b) := by
  rintro (i | ⟨i, v⟩)
  · exact ((norm_top r (A.row i)).le.trans (hA i)).trans (le_max_left _ _)
  · exact ((norm_pin v (R.row i)).le.trans (hR i)).trans (le_max_right _ _)

theorem bit_cols (hR : R.ColWeightLe b) (hA : A.ColWeightLe a) :
    (bit R A).ColWeightLe (a + b) := by
  rintro ⟨j, v⟩
  have hinner : hammingNorm (fun iv : I × V => bit R A (.inr iv) (j, v)) ≤ b := by
    have he : (fun iv : I × V => bit R A (.inr iv) (j, v)) =
        fun iv => if iv.2 = v then R iv.1 j else 0 := by
      funext iv
      simp [bit, eq_comm]
    rw [he]
    exact (norm_pin v (R.col j)).le.trans (hR j)
  have houter : hammingNorm (fun i : X => bit R A (.inl i) (j, v)) ≤ a := by
    by_cases hj : j = 0
    · subst j
      simp only [bit, Matrix.of_apply, Sum.elim_inl, top, ite_true]
      exact hA v
    · simp [bit, top, hj, hammingNorm]
  have h := Nat.add_le_add houter hinner
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type] at h ⊢
  exact h

theorem path_rows (r : ℕ) : (path r).RowWeightLe 2 := by
  cases r with
  | zero => exact fun i => i.elim0
  | succ m => exact rowWeightLe_openRepCheck m

theorem path_cols (r : ℕ) : (path r).ColWeightLe 2 := by
  cases r with
  | zero => exact fun i => i.elim0
  | succ m => exact colWeightLe_openRepCheck m

end Matrices

section Rectangle

variable {w : ℕ} [NeZero w]

/-- Rectangular Shor blocks, with the outer check system retained.
The horizontal repetition is in the opposite basis to the vertical one. -/
def rectangle (r w : ℕ) (C : CSSCode V) : CSSCode (Fin r × Fin w × V) :=
  code r (code w C.dual).dual

/-- The two repetition directions can be tuned independently. -/
theorem parameters (r w : ℕ) [NeZero r] [NeZero w] (C : CSSCode V) :
    (rectangle r w C).toStabCode.numLogical = C.toStabCode.numLogical ∧
    (rectangle r w C).xDistance = w * C.xDistance ∧
    (rectangle r w C).zDistance = r * C.zDistance := by
  simp only [rectangle, numLogical, numLogical_dual, xDistance_eq, zDistance_eq,
    xDistance_dual, zDistance_dual, and_self]

variable [DecidableEq V] {X Z : Type} [Fintype X] [Fintype Z]
  {A : Matrix X V F2} {B : Matrix Z V F2}

/-- The horizontal repetition alone, given by check matrices. -/
theorem horizontal (w : ℕ) [NeZero w] (h : A * Bᵀ = 0) :
    ∃ ho : phase w A * (bit (path w) B)ᵀ = 0,
      ofCheck (phase w A) (bit (path w) B) ho = (code w (ofCheck A B h).dual).dual := by
  have ht : B * Aᵀ = 0 := by simpa using congrArg Matrix.transpose h
  have hh := (path_rep w).orth ht
  refine ⟨by simpa using congrArg Matrix.transpose hh, ?_⟩
  have he : ofCheck B A ht = (ofCheck A B h).dual := by apply CSSCode.ext <;> rfl
  rw [← he, ← (path_rep w).code_eq ht]
  apply CSSCode.ext <;> rfl

/-- The measured checks on the rectangular blocks. -/
def checks (r w : ℕ) [NeZero r] [NeZero w] (A : Matrix X V F2) (B : Matrix Z V F2) :=
  checkGenerators (bit (path r) (phase w A)) (phase r (bit (path w) B))

theorem generated (r w : ℕ) [NeZero r] [NeZero w] (h : A * Bᵀ = 0) :
    (rectangle r w (ofCheck A B h)).toStabCode.IsGeneratedBy (checks r w A B) := by
  obtain ⟨ho, he⟩ := horizontal w h
  rw [rectangle, ← he]
  exact (path_rep r).generated ho

/-- Linear row growth in the corresponding block dimension, and at most two
new checks of each type per physical site. -/
theorem sparsity (r w : ℕ) [NeZero r] [NeZero w] {a b c d : ℕ}
    (ha : A.RowWeightLe a) (hb : B.RowWeightLe b) (hc : A.ColWeightLe c)
    (hd : B.ColWeightLe d) :
    (bit (path r) (phase w A)).RowWeightLe (max (w * a) 2) ∧
    (phase r (bit (path w) B)).RowWeightLe (r * max b 2) ∧
    (bit (path r) (phase w A)).ColWeightLe (c + 2) ∧
    (phase r (bit (path w) B)).ColWeightLe (d + 2) :=
  ⟨bit_rows (path_rows _) (phase_rows _ ha), phase_rows _ (bit_rows (path_rows _) hb),
   bit_cols (path_cols _) (phase_cols _ hc), phase_cols _ (bit_cols (path_cols _) hd)⟩

end Rectangle

end CSSCode.PhaseRepeat
