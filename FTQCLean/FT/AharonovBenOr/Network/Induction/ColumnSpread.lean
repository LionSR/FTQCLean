/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Columns
import FTQCLean.Quantum.Register.Support
import FTQCLean.Circuit.ReversibleArithmetic

/-!
# Spread of errors along columns

Errors on a bounded set of columns, parallel recovery with a common column budget, and
semitransversal gates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

section

variable {S : Ports}

/-!
## Joint errors on a bounded set of columns

Within a single faulty column the channel may couple all rows.
Expand this joint operator into a linear combination of products
of individual matrix units. Columns outside the chosen set use
only identity factors.
-/

theorem weave_sum {J : Type} [Fintype J] (c : S → J → ℂ) (M : S → J → Act Q B A) :
    weave (fun i => ∑ j, c i j • M i j) =
      ∑ z : S → J, (∏ i, c i (z i)) • weave (fun i => M i (z i)) := by
  ext x y
  simp only [weave_entry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

abbrev Entry (A Q : Ports) := Option (Wire A Q × Wire A Q)

def entryWeight (M : Act Q A A) (b : Bool) : Entry A Q → ℂ
  | none => if b then 0 else 1
  | some (x, y) => if b then M x y else 0

def entryUnit (b : Bool) : Entry A Q → A → Mat Q Q
  | none, _ => 1
  | some (x, y), i => if b then Matrix.single (x i) (y i) 1 else 1

theorem entry_id (z : Entry A Q) (i : A) : entryUnit false z i = 1 := by
  cases z <;> rfl

theorem entry_sum (M : Act Q A A) (b : Bool) (h : b = false → M = 1) :
    ∑ z, entryWeight M b z • bank (entryUnit b z) = M := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  cases b with
  | false =>
    have hu : bank (A := A) (Q := Q) (X := Q) (entryUnit false none) = 1 := bank_one
    simp [entryWeight, h rfl, hu]
  | true =>
    simp only [entryWeight, ite_true, zero_smul, zero_add]
    refine Eq.trans ?_ (Matrix.matrix_eq_sum_single M).symm
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have he : bank (entryUnit true (some (x, y))) = Matrix.single x y (1 : ℂ) :=
      bank_single x y
    rw [he, Matrix.smul_single, smul_eq_mul, mul_one]

/-- Every term has the same allowed support. -/
theorem weave_expansion (M : S → Act Q A A) (s : Finset S)
    (hm : ∀ i ∉ s, M i = 1) :
    ∃ (c : (S → Entry A Q) → ℂ) (R : (S → Entry A Q) → S → A → Mat Q Q),
      (∀ z i, i ∉ s → ∀ a, R z i a = 1) ∧
      weave M = ∑ z, c z • weave (fun i => bank (R z i)) := by
  let f := fun i => decide (i ∈ s)
  let w := fun i => entryWeight (M i) (f i)
  let U := fun (i : S) => entryUnit (A := A) (Q := Q) (f i)
  refine ⟨fun z => ∏ i, w i (z i), fun z i => U i (z i), ?_, ?_⟩
  · intro z i hi a
    have hi' : f i = false := decide_eq_false hi
    exact (congrArg (fun b => entryUnit b (z i) a) hi').trans (entry_id _ _)
  refine Eq.trans ?_ (weave_sum w (fun i r => bank (U i r)))
  apply congrArg weave
  funext i
  exact (entry_sum _ _ (fun hi => hm i (of_decide_eq_false hi))).symm

/-!
## Local matrix units are precisely site errors

This ties the partial-trace test to the register support convention
used by the stabilizer and polynomial code developments.
-/

theorem placed_unit (s : Finset S) (d b : BadPart Q s) :
    patch (apart Q s) d b (1 : Mat (words S Q) (words S Q)) =
      Matrix.placeOn (X := fun _ : S => Q) s (Matrix.single d b (1 : ℂ)) := by
  let e := apart Q s
  ext x y
  obtain ⟨⟨x, u⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨y, v⟩, rfl⟩ := e.symm.surjective y
  have ht := Matrix.placeOn_cut_apply (X := fun _ : S => Q)
    s (Matrix.single d b (1 : ℂ)) x y u v
  refine Eq.trans ?_ ht.symm
  change (if (e (e.symm (x, u))).1 = d then
    (1 : Mat (words S Q) (words S Q)) (e.symm (b, (e (e.symm (x, u))).2)) (e.symm (y, v))
    else 0) = _
  simp only [Equiv.apply_symm_apply, Matrix.one_apply, e.symm.injective.eq_iff, Prod.mk.injEq,
    Matrix.single_apply]
  simp only [show d = x ↔ x = d from eq_comm]
  by_cases hx : x = d <;> by_cases hy : b = y <;>
    simp [hx, hy]

theorem patch_site (s : Finset S) (d b : BadPart Q s) (E : Mat (words S Q) Q) :
    patch (apart Q s) d b E =
      (show Mat (words S Q) (words S Q) from
        Matrix.placeOn (X := fun _ : S => Q) s (Matrix.single d b (1 : ℂ))) * E := by
  rw [← placed_unit, ← patch_mul, Matrix.one_mul]

theorem covers_of_siteErrors {c : Coding Q S} {ℓ : ℕ}
    (h : ∀ T : Mat (words S Q) (words S Q),
      T ∈ siteErrors (fun _ : S => Q) ℓ → c.cut.write (T * c.encode)) : Covers c ℓ := by
  intro s hs d b
  rw [patch_site]
  exact h _ ((Matrix.isSupportedOn_placeOn _ _).mem_siteErrors hs)

/-!
## Incoming and outgoing support on common physical columns

Each generator permits arbitrary joint positions but uses a
product of one-site operators. Membership is a coherent span.
The column set may vary with the summand.
-/

abbrev InputCols (Q S A : Ports) := Matrix (Wire A (words S Q)) (Wire A Q) ℂ

def insertErrors (E : Mat (words S Q) Q) (R : A → S → Mat Q Q) : InputCols Q S A :=
  bank (fun a => (show Mat (words S Q) (words S Q) from bank (R a)) * E)

def cleanBank (E : Mat (words S Q) Q) (A : Ports) := bank (fun _ : A => E)

def columnErrors (E : Mat (words S Q) Q) (A : Ports) (n : ℕ) : Submodule ℂ (InputCols Q S A) :=
  Submodule.span ℂ {V | ∃ (s : Finset S) (R : A → S → Mat Q Q),
    s.card ≤ n ∧ (∀ a i, i ∉ s → R a i = 1) ∧ V = insertErrors E R}

def siteImages (E : Mat (words S Q) Q) (n : ℕ) : Submodule ℂ (Mat (words S Q) Q) :=
  Submodule.span ℂ {V | ∃ (s : Finset S) (R : S → Mat Q Q),
    s.card ≤ n ∧ (∀ i, i ∉ s → R i = 1) ∧ V =
      (show Mat (words S Q) (words S Q) from bank R) * E}

def SiteCode (c : Coding Q S) (n : ℕ) : Prop :=
  ∀ R, c.cut.write R ↔ R ∈ siteImages c.encode n

theorem product_support {s : Finset S} {R : S → Mat Q Q} (h : ∀ i, i ∉ s → R i = 1) :
    Matrix.IsSupportedOn (X := fun _ : S => Q) (bank R) s := by
  have he : (fun i => if i ∈ s then R i else 1) = R := by
    funext i
    by_cases hi : i ∈ s
    · exact ite_eq_left hi
    exact (ite_eq_right hi).trans (h i hi).symm
  have hs := Matrix.isSupportedOn_piKron_ite (X := fun _ : S => Q) s R
  rwa [he] at hs

theorem site_images_local (E : Mat (words S Q) Q) (n : ℕ)
    {s : Finset S} (hs : s.card ≤ n) {R : Mat (words S Q) (words S Q)}
    (hr : Matrix.IsSupportedOn (X := fun _ : S => Q) R s) : R * E ∈ siteImages E n := by
  change R ∈ Subalgebra.toSubmodule
    (supportedOperators (fun _ : S => Q) s).toSubalgebra at hr
  rw [supportedOperators_eq_span_piKron] at hr
  let U := siteImages E n
  refine Submodule.span_induction (p := fun (T : Mat (words S Q) (words S Q)) _ => T * E ∈ U)
    ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨M, rfl⟩
    exact Submodule.subset_span ⟨s, _, hs, fun _ hi => ite_eq_right hi, rfl⟩
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact U.add_mem hm hn
  · intro a M _ hm
    exact (congrArg (fun X => X ∈ U)
      (Matrix.smul_mul a (show Mat (words S Q) (words S Q) from M) E)).mpr (U.smul_mem a hm)

theorem insert_initial (E : Mat (words S Q) Q) (A : Ports) :
    cleanBank E A = insertErrors E (fun _ : A => fun _ => 1) := by
  unfold cleanBank insertErrors
  apply congrArg bank
  funext a
  have h : (show Mat (words S Q) (words S Q) from bank (fun _ : S => (1 : Mat Q Q))) = 1 :=
    bank_one
  rw [h, Matrix.one_mul]

theorem cleanBank_mem (E : Mat (words S Q) Q) (A : Ports) (n : ℕ) :
    cleanBank E A ∈ columnErrors E A n :=
  Submodule.subset_span ⟨∅, _, by simp, fun _ _ _ => rfl, insert_initial E A⟩

end

/-!
## Spread for semitransversal isometries

Convert any changed physical columns to a joint outgoing error.
This argument applies to arbitrary operators at the marked gates.
For an input error on the very same columns it charges their union
just once. The logical alphabet and site set can have different sizes.
-/

section

variable {S : Ports} {ℓ n : ℕ} {c : Coding Q S}

theorem weave_before (R : A → S → Mat Q Q) (E : Mat (words S Q) Q) :
    insertErrors E R = blocks (weave (fun i => bank (fun a => R a i))) * cleanBank E A := by
  rw [weave_rows]
  exact (bank_mul (fun a => (show Mat (words S Q) (words S Q) from bank (R a)))
    (fun _ => E)).symm

theorem weave_after (E : Mat (words S Q) Q) {s : Finset S}
    (hs : s.card ≤ n) (M : S → Act Q B B) (hm : ∀ i ∉ s, M i = 1) :
    blocks (weave M) * cleanBank E B ∈ columnErrors E B n := by
  obtain ⟨a, R, hr, he⟩ := weave_expansion M s hm
  have hh : blocks (weave M) =
      ∑ z, a z • blocks (weave (fun i => bank (R z i))) := by
    rw [he]
    ext x y
    simp only [blocks, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [hh, Matrix.sum_mul]
  refine Submodule.sum_mem _ fun z _ => ?_
  rw [Matrix.smul_mul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨s, fun b i => R z i b, hs, fun b i hi => hr z i hi b, ?_⟩)
  exact (weave_before _ _).symm

theorem SiteCode.sent {V : Act Q B A} {U : Space Q B A} (hc : SiteCode c ℓ) (hv : V ∈ U)
    {M : InputCols Q S B} (hm : M ∈ columnErrors c.encode B ℓ) :
    M * V ∈ c.cut.sent U := by
  let W := c.cut.sent U
  refine Submodule.span_induction (p := fun (T : InputCols Q S B) _ => T * V ∈ W)
    ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨s, R, hs, hr, rfl⟩
    exact Submodule.subset_span ⟨_, _, fun b => (hc _).mpr (Submodule.subset_span
      ⟨s, R b, hs, hr b, rfl⟩), hv, rfl⟩
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact W.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.smul_mul]
    exact W.smul_mem a hm

structure Encodes (E : Mat (words S Q) Q) (L : S → Act Q B A) (V : Act Q B A) : Prop where
  gram : ∀ i, (L i)ᴴ * L i = 1
  clean : blocks (weave L) * cleanBank E A = cleanBank E B * V

namespace Encodes

variable {L : S → Act Q B A} {V : Act Q B A} {U : Space Q B A}

theorem factor (h : Encodes c.encode L V) (M : S → Act Q B A) {s : Finset S}
    (hs : s.card ≤ n) (hm : ∀ i ∉ s, M i = L i) :
    ∃ T ∈ columnErrors c.encode B n, blocks (weave M) * cleanBank c.encode A = T * V := by
  let D := fun i => if i ∈ s then M i * (L i)ᴴ else 1
  have hx : weave M = weave D * weave L := by
    rw [weave_mul]
    apply congrArg weave
    funext i
    by_cases hi : i ∈ s
    · rw [show D i = _ from ite_eq_left hi, Matrix.mul_assoc, h.gram, Matrix.mul_one]
    rw [show D i = 1 from ite_eq_right hi, Matrix.one_mul, hm i hi]
  rw [hx, blocks_mul, Matrix.mul_assoc, h.clean]
  exact ⟨_, weave_after _ hs D (fun _ hi => ite_eq_right hi), (Matrix.mul_assoc _ _ _).symm⟩

theorem spread (h : Encodes c.encode L V) (hc : SiteCode c ℓ) (hv : V ∈ U)
    (M : S → Act Q B A) {s : Finset S} (hm : ∀ i ∉ s, M i = L i)
    (hs : s.card + n ≤ ℓ) {Y : InputCols Q S A} (hy : Y ∈ columnErrors c.encode A n) :
    blocks (weave M) * Y ∈ c.cut.sent U := by
  let W := c.cut.sent U
  refine Submodule.span_induction (p := fun (T : InputCols Q S A) _ => blocks (weave M) * T ∈ W)
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨t, R, ht, hr, rfl⟩
    rw [weave_before, ← Matrix.mul_assoc, ← blocks_mul, weave_mul]
    have hu : (s ∪ t).card ≤ ℓ :=
      (card_union_le _ _).trans ((Nat.add_le_add_left ht _).trans hs)
    obtain ⟨D, hd, he⟩ := h.factor (fun i => M i * bank (fun a => R a i)) hu (by
      intro i hi
      have h₁ : i ∉ s := fun h => hi (mem_union_left _ h)
      have h₂ : i ∉ t := fun h => hi (mem_union_right _ h)
      rw [show (fun a => R a i) = fun _ => 1 from funext (fun a => hr a i h₂),
        bank_one, Matrix.mul_one, hm _ h₁])
    rw [he]
    exact hc.sent hv hd
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.mul_add]
    exact W.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.mul_smul]
    exact W.smul_mem a hm

end Encodes

end

/-!
## Column action on computational basis fibers

Two tests for the clean intertwining equation. Permutations pull
back the input labels. A diagonal gate must have constant phase on
each product fiber with nonzero amplitude.
-/

section

open ReversibleArithmetic

variable {S : Ports}

theorem forward_entry {Z : Type} [DecidableEq Z] (e : Equiv.Perm Z) (x y : Z) :
    forwardMatrix e x y = if e.symm x = y then 1 else 0 := by
  simp only [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]

theorem forward_gram {Z : Type} [DecidableEq Z] [Fintype Z] (e : Equiv.Perm Z) :
    (forwardMatrix e)ᴴ * forwardMatrix e = 1 := by
  simp only [forwardMatrix, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

def byColumn (f : S → Wire A Q → Wire A Q) (x : Wire A (words S Q)) :
    Wire A (words S Q) := fun a i => f i (fun b => x b i) a

theorem weave_forward (e : S → Equiv.Perm (Wire A Q)) (x y : Wire A (words S Q)) :
    blocks (weave fun i => forwardMatrix (e i)) x y =
      if byColumn (fun i => (e i).symm) x = y then 1 else 0 := by
  rw [blocks, Matrix.submatrix_apply, weave_entry]
  change (∏ i : S, forwardMatrix (e i) (fun a => x a i) (fun a => y a i)) = _
  have he : byColumn (fun i => (e i).symm) x = y ↔
      ∀ i, (e i).symm (fun a => x a i) = fun a => y a i :=
    ⟨fun h i => congrArg (fun w : Wire A (words S Q) => fun a => w a i) h,
      fun h => funext fun a => funext fun i => congrFun (h i) a⟩
  split
  · rename_i h
    exact prod_eq_one fun i _ => (forward_entry _ _ _).trans (ite_eq_left (he.mp h i))
  rename_i h
  obtain ⟨i, hi⟩ := not_forall.mp (mt he.mpr h)
  exact prod_eq_zero (mem_univ i) ((forward_entry _ _ _).trans (ite_eq_right hi))

theorem encodes_forward (E : Mat (words S Q) Q) (e : S → Equiv.Perm (Wire A Q))
    (g : Equiv.Perm (Wire A Q))
    (h : ∀ x y, cleanBank E A (byColumn (fun i => (e i).symm) x) y =
      cleanBank E A x (g y)) :
    Encodes E (fun i => forwardMatrix (e i)) (forwardMatrix g) := by
  refine ⟨fun _ => forward_gram _, ?_⟩
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [weave_forward, forward_entry, g.symm_apply_eq, ite_mul, mul_ite,
    one_mul, mul_one, zero_mul, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  exact h x y

theorem weave_diagonal (d : S → Wire A Q → ℂ) :
    blocks (weave fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun x => ∏ i : S, d i (fun a => x a i)) := by
  ext x y
  rw [blocks, Matrix.submatrix_apply, weave_entry]
  change (∏ i : S, Matrix.diagonal (d i) (fun a => x a i) (fun a => y a i)) = _
  by_cases h : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ h]
  have h' : ¬∀ i : S, (fun a => x a i) = fun a => y a i :=
    fun ha => h (funext fun a => funext fun i => congrFun (ha i) a)
  obtain ⟨i, hi⟩ := not_forall.mp h'
  exact prod_eq_zero (mem_univ i) (Matrix.diagonal_apply_ne _ hi)

theorem phase_gram {Z : Type} [DecidableEq Z] [Fintype Z] {d : Z → ℂ}
    (h : ∀ x, star (d x) * d x = 1) : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  by_cases he : x = y
  · subst y
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, h]
  rw [Matrix.diagonal_apply_ne _ (Ne.symm he), star_zero, zero_mul, Matrix.one_apply_ne he]

theorem encodes_diagonal (E : Mat (words S Q) Q) (d : S → Wire A Q → ℂ) (g : Wire A Q → ℂ)
    (hd : ∀ i x, star (d i x) * d i x = 1)
    (h : ∀ (x : Wire A (words S Q)) (y : Wire A Q), (∀ a, E (x a) (y a) ≠ 0) →
      (∏ i : S, d i (fun a => x a i)) = g y) :
    Encodes E (fun i => Matrix.diagonal (d i)) (Matrix.diagonal g) := by
  refine ⟨fun i => phase_gram (hd i), ?_⟩
  rw [weave_diagonal]
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  by_cases he : ∀ a, E (x a) (y a) ≠ 0
  · rw [h x y he]
  obtain ⟨a, ha⟩ := not_forall.mp he
  have hz : cleanBank E A x y = 0 :=
    prod_eq_zero (mem_univ a) (not_not.mp ha)
  rw [hz, zero_mul, zero_mul]

end

/-!
## A comparison decoder with a prescribed classical readout

Suppose each correctable column for logical letter a is supported
in the fiber of a. Retain the former decoder's output as a hidden
syndrome, swapping the predicted letter with a fixed reference
letter. This keeps trace preservation on arbitrary input words and
keeps the comparison on all correctable columns.
-/

section Align

variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (K : KrausFamily U V) (f : U → V) (z : V)

def aligned : KrausFamily U V :=
  ⟨K.Index × V, fun i => Matrix.of fun y x =>
    if f x = y then K.op i.1 (Equiv.swap y z i.2) x else 0⟩

omit [Fintype U] [DecidableEq U] in
theorem aligned_support (i : (aligned K f z).Index) (x : U) (y : V)
    (h : (aligned K f z).op i y x ≠ 0) : f x = y := by
  by_contra he
  exact h (ite_eq_right he)

omit [Fintype U] in
theorem aligned_tp (ht : K.IsTP) : (aligned K f z).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  ext x y
  rw [KrausFamily.effect, Matrix.sum_apply]
  change ∑ i : K.Index × V, _ = _
  rw [Fintype.sum_prod_type]
  by_cases h : f x = f y
  · have hh := congrArg (fun T : Matrix U U ℂ => T x y)
      (KrausFamily.isTP_iff_effect_eq_one.mp ht)
    refine Eq.trans ?_ hh
    rw [KrausFamily.effect, Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.swap (f y) z)]
    refine sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_apply, sum_eq_single (f y)]
    · simp [aligned, h]
    · intro a _ ha
      simp [aligned, ha.symm]
    simp
  rw [Matrix.one_apply_ne (show x ≠ y from fun he => h (congrArg f he))]
  refine sum_eq_zero fun i _ => sum_eq_zero fun t _ => ?_
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun a _ => ?_
  by_cases ha : f y = a
  · simp [aligned, ← ha, h]
  simp [aligned, ha]

omit [DecidableEq U] in
theorem aligned_read (i : (aligned K f z).Index) {E : Matrix U V ℂ}
    (he : ∀ x a, E x a ≠ 0 → f x = a)
    (h : ∃ c : ℂ, K.op i.1 * E = c • (1 : Matrix V V ℂ)) :
    ∃ c : ℂ, (aligned K f z).op i * E = c • (1 : Matrix V V ℂ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨if i.2 = z then c else 0, ?_⟩
  ext y a
  by_cases hy : y = a
  · subst y
    have hh : ((aligned K f z).op i * E) a a = (K.op i.1 * E) (Equiv.swap a z i.2) a := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : E x a = 0
      · simp [hx]
      simp [aligned, he x a hx]
    have hs : Equiv.swap a z i.2 = a ↔ i.2 = z := by
      constructor
      · intro h'
        exact (Equiv.swap a z).injective (h'.trans (Equiv.swap_apply_right a z).symm)
      intro h'
      rw [h', Equiv.swap_apply_right]
    rw [hh, hc, Matrix.smul_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.one_apply_eq]
    by_cases hi : i.2 = z
    · simp [hi]
    simp [hi, mt hs.mp hi]
  rw [Matrix.smul_apply, Matrix.one_apply_ne hy, smul_zero, Matrix.mul_apply]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : E x a = 0
  · simp [hx]
  simp [aligned, he x a hx, Ne.symm hy]

end Align

/-!
## Combining column supports for parallel recovery

A tensor of two summands disturbed on masks s and t is supported
on their union. A clean arm costs zero columns. Moving an entire
block preserves this column bound.
-/

section

variable {S : Ports} {E₀ : Mat (words S Q) Q} {a b n : ℕ}

theorem columnErrors_mono (h : a ≤ b) :
    columnErrors E₀ A a ≤ columnErrors E₀ A b := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, R, hs, hr, rfl⟩
  exact Submodule.subset_span ⟨s, R, hs.trans h, hr, rfl⟩

theorem combine_errors {M : InputCols Q S A} {N : InputCols Q S B}
    (hm : M ∈ columnErrors E₀ A a) (hn : N ∈ columnErrors E₀ B b) :
    beside M N ∈ columnErrors E₀ (side A B) (a + b) := by
  let W := columnErrors E₀ (side A B) (a + b)
  refine Submodule.span_induction₂ (p := fun (m : InputCols Q S A) (n : InputCols Q S B) _ _ =>
    beside m n ∈ W) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm hn
  · rintro _ _ ⟨s, R, hs, hr, rfl⟩ ⟨t, L, ht, hl, rfl⟩
    refine Submodule.subset_span ⟨s ∪ t, Sum.elim R L, (card_union_le _ _).trans
      (Nat.add_le_add hs ht), ?_, ?_⟩
    · rintro (x | x) i hi
      · exact hr x i (fun he => hi (mem_union_left _ he))
      exact hl x i (fun he => hi (mem_union_right _ he))
    unfold insertErrors
    rw [bank_side (A := A) (B := B)]
    rfl
  · intro x _
    simp [beside]
  · intro x _
    simp [beside]
  · intro a d e _ _ _ ha hd
    rw [beside, Matrix.add_kronecker, Matrix.submatrix_add]
    exact W.add_mem ha hd
  · intro a d e _ _ _ hd he
    rw [beside, Matrix.kronecker_add, Matrix.submatrix_add]
    exact W.add_mem hd he
  · intro c M N _ _ h
    rw [beside, Matrix.smul_kronecker, Matrix.submatrix_smul]
    exact W.smul_mem c h
  · intro c M N _ _ h
    rw [beside, Matrix.kronecker_smul, Matrix.submatrix_smul]
    exact W.smul_mem c h

theorem move_errors (e : B ≃ A) {M : InputCols Q S A} (hm : M ∈ columnErrors E₀ A n) :
    rename e e M ∈ columnErrors E₀ B n := by
  let W := columnErrors E₀ B n
  refine Submodule.span_induction (p := fun (m : InputCols Q S A) _ => rename e e m ∈ W)
    ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨s, R, hs, hr, rfl⟩
    exact Submodule.subset_span ⟨s, fun i => R (e i), hs, fun i => hr (e i), rename_bank e _⟩
  · exact W.zero_mem
  · intro M N _ _ hm hn
    exact W.add_mem hm hn
  · intro a M _ hm
    exact W.smul_mem a hm

theorem one_errors {R : Mat (words S Q) Q} (hr : R ∈ siteImages E₀ n) :
    bank (fun _ : one => R) ∈ columnErrors E₀ one n := by
  let W := columnErrors E₀ one n
  rw [one_bank]
  refine Submodule.span_induction (p := fun M _ =>
    M.submatrix (oneBasis (words S Q)) (oneBasis Q) ∈ W) ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨s, L, hs, hl, rfl⟩
    exact Submodule.subset_span ⟨s, fun _ => L, hs, fun _ => hl, (one_bank _).symm⟩
  · exact W.zero_mem
  · intro M N _ _ hm hn
    exact W.add_mem hm hn
  · intro a M _ hm
    exact W.smul_mem a hm

end

section

variable {S : Ports} {G : Alphabet Q} {m ℓ : ℕ} {c : Coding Q S}

/-!
## The outgoing support of a bank of one-block corrections

A single joint mark lies in at most one arm. A quiet correction
restores its input exactly on code, up to the scalar of the record.
All other arms therefore cost zero outgoing columns.
-/

def Leaves (c : Coding Q S) (u : Stage G m S A A) (h : Fin m → Bool) (n : ℕ) :=
  ∀ d i, blocks ((u.run h d).op i) * cleanBank c.encode A ∈ columnErrors c.encode A n

theorem clean_columns {T : Act (words S Q) A A}
    (ht : T ∈ onBlocks (Reset c.cut c.encode) A) :
    T * cleanBank c.encode A ∈ columnErrors c.encode A 0 := by
  let W := columnErrors c.encode A 0
  let L := cleanBank c.encode A
  refine Submodule.span_induction (p := fun M _ => M * L ∈ W) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨R, hr, rfl⟩
    choose a ha using fun i => (hr i).2 _ c.writes
    have he : bank R * L = (∏ i, a i) • L := by
      unfold L cleanBank
      rw [bank_mul, funext ha]
      ext x y
      simp only [bank, Matrix.piKron_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]
    rw [he]
    exact W.smul_mem _ (cleanBank_mem _ _ _)
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact W.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.smul_mul]
    exact W.smul_mem a hm

theorem Repair.zero {u : Stage G m S A A} {h : Fin m → Bool}
    (hu : Repair c u) (hh : u.Clear h) : Leaves c u h 0 := by
  intro d i
  have hi := blocks_mem (u.run_mem h d i)
  rw [u.path_clear hh] at hi
  exact clean_columns (hu.quiet hi)

theorem Repair.one_column_set {u : Stage G m S one one}
    (hu : Repair c u) (hc : SiteCode c ℓ) (h : Fin m → Bool) (ht : tally h ≤ 1) :
    Leaves c u h ℓ := by
  intro d i
  let W := columnErrors c.encode one ℓ
  let L := cleanBank c.encode one
  refine Submodule.span_induction (p := fun M _ => M * L ∈ W) ?_ ?_ ?_ ?_
    (hu.noisy h ht (blocks_mem (u.run_mem h d i)))
  · rintro _ ⟨R, hr, rfl⟩
    unfold L cleanBank
    rw [bank_mul]
    exact one_errors ((hc _).mp (hr () _ c.writes))
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact W.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.smul_mul]
    exact W.smul_mem a hm

theorem Leaves.pair {u : Stage G m S A A} {v : Stage G m S B B}
    {h : Fin m → Bool} {a b : ℕ} (hu : Leaves c u h a) (hv : Leaves c v h b) :
    Leaves c (pairStages u v) h (a + b) := by
  intro d i
  have hh := combine_errors (hu d i.1) (hv d i.2)
  rw [← beside_mul] at hh
  unfold cleanBank at hh
  rw [beside_bank] at hh
  have he : (Sum.elim (fun _ : A => c.encode) (fun _ : B => c.encode)) =
      fun _ => c.encode := by funext j; cases j <;> rfl
  rw [he] at hh
  exact hh

theorem Leaves.move {u : Stage G m S A A}
    {h : Fin m → Bool} (e : B ≃ A) (hu : Leaves c u h ℓ) :
    Leaves c (moveStage e u) h ℓ := by
  intro d i
  have hh := move_errors e (hu d i)
  unfold cleanBank at hh
  rw [← rename_mul e e e, rename_bank] at hh
  exact hh

/-!
## Correction banks with a common column budget

Every leaf is a paid one-block recovery circuit. Local checks at
the leaves suffice for a global column bound independent of the
number of input wires.
-/

section

inductive Banked (c : Coding Q S) : {A : Ports} → Stage G m S A A → Prop where
  | single {u : Stage G m S one one} (hu : Repair c u) : Banked c u
  | pair {A B : Ports} {u : Stage G m S A A} {v : Stage G m S B B}
      (hu : Banked c u) (hv : Banked c v) : Banked c (pairStages u v)
  | move {A B : Ports} {u : Stage G m S A A} (e : B ≃ A)
      (hu : Banked c u) : Banked c (moveStage e u)

variable {u : Stage G m S A A}

theorem Banked.repair (h : Banked c u) : Repair c u := by
  induction h with
  | single hu => exact hu
  | pair _ _ hu hv => exact hu.pair hv
  | move e _ hu => exact hu.move e

theorem PhysicalRepair.banked {p : Probes c ℓ} (h : PhysicalRepair p u)
    (hd : u.events.Nodup) : Banked c u := by
  induction h with
  | single u quiet noisy => exact .single (.of_marginals hd p quiet noisy)
  | pair _ _ a b =>
    have hs := List.nodup_append.mp hd
    exact .pair (a hs.1) (b hs.2.1)
  | move e _ a => exact .move e (a hd)

theorem Banked.columns (hu : Banked c u) (hc : SiteCode c ℓ) (hd : u.events.Nodup)
    (h : Fin m → Bool) (ht : tally h ≤ 1) : Leaves c u h ℓ := by
  induction hu with
  | single hu => exact hu.one_column_set hc h ht
  | @pair A B u v hu hv a b =>
    have hs := List.nodup_append.mp hd
    rcases Net.one_window_clear u v hd h ht with he | he
    · rw [← Nat.zero_add ℓ]
      exact (hu.repair.zero he).pair (b hs.2.1)
    exact (a hs.1).pair (hv.repair.zero he)
  | move e _ a => exact (a hd).move e

end

end

/-!
## Allocating addresses to copies of a recovery

An injection preserves the one-fault budget, including when only
a subset of the available addresses is actually used. No change of
the underlying record law or of the hardware is needed.
-/

section

variable {G : Alphabet Q} {m n : ℕ} {S : Ports} {c : Coding Q S}

theorem tally_index (e : Fin n ↪ Fin m) (h : Fin m → Bool) :
    tally (h ∘ e) ≤ tally h := by
  rw [tally_eq_filter_card, tally_eq_filter_card, ← Finset.card_map e]
  refine card_le_card ?_
  intro i hi
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩

theorem Repair.index {u : Stage G n S A A} (hu : Repair c u) (e : Fin n ↪ Fin m) :
    Repair c (u.index e) := by
  constructor
  · rw [Net.path_index]
    exact hu.quiet
  intro h ht
  rw [Net.path_index]
  exact hu.noisy _ ((tally_index e h).trans ht)

theorem Banked.index {u : Stage G n S A A} (hu : Banked c u) (e : Fin n ↪ Fin m) :
    Banked c (u.index e) := by
  induction hu with
  | single a => exact .single (a.index e)
  | pair _ _ a b => exact .pair a b
  | move d _ a => exact .move d a

theorem Net.only_once {u : Net G (Fin n) A B} {e : Fin n ↪ Fin m}
    (h : (u.index e).events.Nodup) : u.events.Nodup := by
  rw [events_index] at h
  exact List.Nodup.of_map e h

end

/-!
## Protected transversal gates with a charged primitive in every column

A mark in the last gate leaves both earlier passes clean. A mark
in the immediately preceding recovery leaves all gates clean.
Disjointness follows from the actual event lists. The additional
leading pass handles arbitrary incoming blocks.
-/

section

variable {S : Ports} {G : Alphabet Q} {m ℓ : ℕ} {c : Coding Q S}
    {j : S ↪ Fin m} {L : S → Act Q B A} {V : Act Q B A} {U : Space Q B A}
    {u : Stage G m S A B}

namespace Transverse

def marked (j : S ↪ Fin m) (h : Fin m → Bool) : Finset S :=
  univ.filter fun i => h (j i) = true

theorem mark_count (j : S ↪ Fin m) (h : Fin m → Bool) :
    (marked j h).card ≤ tally h := by
  rw [← Finset.card_map j, tally_eq_filter_card]
  refine card_le_card ?_
  intro i hi
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩

theorem quiet (hu : Transverse j L u) (h : Fin m → Bool) (he : u.Clear h)
    (d : Hardware G (Fin m)) (i : (u.run h d).Index) :
    (u.run h d).op i = weave L := by
  obtain ⟨M, hm, he'⟩ := hu.matrices h d i
  have heq : M = L := funext fun s => hm s (he _ ((hu.used _).mpr ⟨s, rfl⟩))
  rwa [heq] at he'

theorem ideal (hu : Transverse j L u) (h : Encodes c.encode L V) (hv : V ∈ U) :
    Stage.spread c u (fun _ => false) U := by
  intro d i
  rw [hu.quiet _ (fun _ _ => rfl)]
  exact Submodule.subset_span ⟨_, _, fun _ => c.writes, hv, h.clean⟩

theorem rectangle (hu : Transverse j L u) (h : Encodes c.encode L V) (hv : V ∈ U)
    (hc : SiteCode c ℓ) (hℓ : 1 ≤ ℓ) {y : Stage G m S A A}
    (hy : Banked c y) (hd : (y.events ++ u.events).Nodup)
    (a : Fin m → Bool) (ht : tally a ≤ 1) :
    Stage.spread c (y.thenDo u) a U := by
  intro d i
  change blocks ((u.run a d).op i.1 * (y.run a d).op i.2) * cleanBank c.encode A ∈ _
  rw [blocks_mul, Matrix.mul_assoc]
  rcases Net.one_window_clear y u hd a ht with he | he
  · obtain ⟨M, hm, heq⟩ := hu.matrices a d i.1
    rw [heq]
    refine h.spread hc hv M (s := marked j a) ?_ ?_ (hy.repair.zero he d i.2)
    · intro k hk
      exact hm k (Bool.eq_false_iff.mpr fun h => hk (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact (mark_count j a).trans (ht.trans hℓ)
  rw [hu.quiet _ he]
  exact h.spread hc hv L (s := ∅) (fun _ _ => rfl) (by simp)
    (hy.columns hc (List.nodup_append.mp hd).1 a ht d i.2)

theorem procedure (hu : Transverse j L u) (h : Encodes c.encode L V) (hv : V ∈ U)
    (hc : SiteCode c ℓ) (hℓ : 1 ≤ ℓ) {x y : Stage G m S A A}
    (hx : Repair c x) (hy : Banked c y) (hd : (y.events ++ u.events).Nodup) :
    Procedure c U (x.thenDo (y.thenDo u)) :=
  .of_repaired hx hy.repair hd (hu.ideal h hv) (hu.rectangle h hv hc hℓ hy hd)

end Transverse

end

end

end FTQCLean.AharonovBenOr.LevelReduction
