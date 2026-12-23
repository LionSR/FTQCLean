/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.RecursionDepth
import FTQCLean.FT.AharonovBenOr.Network.Channel.Observables
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Threshold from one-level procedures

The substitution rule derived from recovery and spread at one level, and the stochastic threshold of
a gate set that simulates itself.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

/-!
## From recovery on good inputs to a rule for arbitrary inputs

A clean recovery must have coded range on arbitrary inputs, and it
must restore the logical data on correctable inputs. A noisy recovery
only needs to preserve the correctable sector. In particular no noisy
arbitrary-input reset is assumed.
-/

section

/-- Include every linear decoder that is scalar on the sector.
No extra decoding operation is inserted at an internal cut. -/
def Boundary.full (b : Boundary Q X) : Boundary Q X where
  read L := ∀ E, b.write E → Scalar (L * E)
  write := b.write
  pair h g := h _ g

variable {S : Ports}

def Coding.full (c : Coding Q S) : Coding Q S where
  letter := c.letter
  cut := c.cut.full
  encode := c.encode
  gram := c.gram
  writes := c.writes
  decode := c.decode
  tp := c.tp
  reads i _ he := c.cut.pair (c.reads i) he
  report := c.report
  support := c.support

/-- The clean range condition from Definition 20. -/
def CodedRange (E : Mat X Q) (T : Mat X X) : Prop :=
  ∃ L : Mat Q X, T = E * L

/-- A clean correction restores logical data on correctable inputs. -/
def Restores (b : Boundary Q X) (E : Mat X Q) (T : Mat X X) : Prop :=
  ∀ R, b.write R → ∃ c : ℂ, T * R = c • E

/-- A faulty correction on a correctable input has correctable output. -/
def ContainsErrors (b : Boundary Q X) (T : Mat X X) : Prop :=
  ∀ R, b.write R → b.write (T * R)

def Reset (b : Boundary Q X) (E : Mat X Q) (T : Mat X X) : Prop :=
  CodedRange E T ∧ Restores b E T

theorem reset_reader {b : Boundary Q X} {E : Mat X Q} {T : Mat X X}
    (hg : Eᴴ * E = 1) (ht : Reset b E T) :
    ∃ L, b.full.read L ∧ T = E * L := by
  obtain ⟨⟨L, rfl⟩, hr⟩ := ht
  refine ⟨L, ?_, rfl⟩
  intro R hR
  obtain ⟨a, ha⟩ := hr _ hR
  have he := congrArg (fun M => Eᴴ * M) ha
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, Matrix.one_mul, Matrix.mul_smul, hg] at he
  exact ⟨a, he⟩

theorem contains_reader {b : Boundary Q X} {T : Mat X X} (ht : ContainsErrors b T)
    {L : Mat Q X} (hl : b.full.read L) : b.full.read (L * T) := by
  intro E he
  rw [Matrix.mul_assoc]
  exact hl _ (ht _ he)

/-- Correctable output on an exactly encoded input. The incoming
encoder is fixed, in contrast to the full arbitrary-input rule. -/
def Boundary.sent (b : Boundary Q X) (U : Space Q B A) :
    Submodule ℂ (Matrix (Wire B X) (Wire A Q) ℂ) :=
  Submodule.span ℂ {Y | ∃ (R : B → Mat X Q) (G : Act Q B A),
    (∀ j, b.write (R j)) ∧ G ∈ U ∧ Y = bank R * G}

def Boundary.onCode (b : Boundary Q X) (E : Mat X Q) (U : Space Q B A) (V : Space X B A) :
    Prop := ∀ T ∈ V, T * bank (fun _ : A => E) ∈ b.sent U

def onBlocks (P : Mat X X → Prop) (A : Ports) : Space X A A :=
  Submodule.span ℂ {T | ∃ R : A → Mat X X, (∀ i, P (R i)) ∧ T = bank R}

theorem sent_decoder {b : Boundary Q X} {U : Space Q B A}
    {Y : Matrix (Wire B X) (Wire A Q) ℂ} (hy : Y ∈ b.sent U)
    {L : A → Mat Q X} (hl : ∀ i, b.full.read (L i)) :
    Y * bank L ∈ b.full.through (Clean A) (Clean B) U := by
  let W := b.full.through (Clean A) (Clean B) U
  refine Submodule.span_induction (p := fun M _ => M * bank L ∈ W) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨R, G, hr, hg, rfl⟩
    exact b.full.factor (Allows.clean hl) (Allows.clean hr) hg
  · simp
  · intro T V _ _ ht hv
    rw [Matrix.add_mul]
    exact W.add_mem ht hv
  · intro a T _ ht
    rw [Matrix.smul_mul]
    exact W.smul_mem a ht

theorem clean_pass {b : Boundary Q X} {U : Space Q B A} {V : Space X B A} {E : Mat X Q}
    (hg : Eᴴ * E = 1) (hv : b.onCode E U V) {M : Act X B A} (hm : M ∈ V)
    {T : Act X A A} (ht : T ∈ onBlocks (Reset b E) A) :
    M * T ∈ b.full.through (Clean A) (Clean B) U := by
  let W := b.full.through (Clean A) (Clean B) U
  refine Submodule.span_induction (p := fun N _ => M * N ∈ W) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨R, hr, rfl⟩
    choose L hl he using fun i => reset_reader hg (hr i)
    have hh : bank R = bank (fun _ : A => E) * bank L := by rw [bank_mul, funext he]
    rw [hh, ← Matrix.mul_assoc]
    exact sent_decoder (hv _ hm) hl
  · simp
  · intro T V _ _ ht hv
    rw [Matrix.mul_add]
    exact W.add_mem ht hv
  · intro a T _ ht
    rw [Matrix.mul_smul]
    exact W.smul_mem a ht

end

/-!
## One of two paid corrections is clean

The first prefix can itself be faulty and receive an arbitrary state.
Only its action on correctable inputs is used in that case. The next
clean correction supplies the range restriction on the entire space.
-/

section

variable {b : Boundary Q X} {U : Space Q B A} {V : Space X B A} {E : Mat X Q}

theorem noisy_pass {M : Act X B A} (hm : M ∈ b.full.through (Clean A) (Clean B) U)
    {T : Act X A A} (ht : T ∈ onBlocks (ContainsErrors b) A) :
    M * T ∈ b.full.through (Clean A) (Clean B) U := by
  let W := b.full.through (Clean A) (Clean B) U
  refine Submodule.span_induction₂ (p := fun m n _ _ => m * n ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm ht
  · rintro _ _ ⟨L, R, G, hl, hr, hg, rfl⟩ ⟨N, hn, rfl⟩
    rw [Matrix.mul_assoc, bank_mul]
    exact b.full.factor (Allows.clean fun i => contains_reader (hn i) (hl i rfl)) hr hg
  · simp
  · simp
  · intro a d e _ _ _ ha hd
    rw [Matrix.add_mul]
    exact W.add_mem ha hd
  · intro a d e _ _ _ hd he
    rw [Matrix.mul_add]
    exact W.add_mem hd he
  · intro c M N _ _ h
    rw [Matrix.smul_mul]
    exact W.smul_mem c h
  · intro c M N _ _ h
    rw [Matrix.mul_smul]
    exact W.smul_mem c h

/-- Preparation has an empty input. No operation is inserted to stand
for a missing leading block. -/
theorem from_empty (ha : IsEmpty A) (hg : Eᴴ * E = 1) (hv : b.onCode E U V) :
    V ≤ b.full.through (Clean A) (Clean B) U := by
  have ht : (1 : Act X A A) ∈ onBlocks (Reset b E) A :=
    Submodule.subset_span ⟨fun _ => 1, fun i => (ha.false i).elim, bank_one.symm⟩
  intro M hm
  have h := clean_pass hg hv hm ht
  rwa [Matrix.mul_one] at h

theorem from_clean_prefix {R : Space X A A} (hg : Eᴴ * E = 1)
    (hv : b.onCode E U V) (hr : R ≤ onBlocks (Reset b E) A) :
    serial V R ≤ b.full.through (Clean A) (Clean B) U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, T, ht, rfl⟩
  exact clean_pass hg hv hm (hr ht)

theorem from_clean_body {R : Space X A A} {D : Space X A A} (hg : Eᴴ * E = 1)
    (hv : b.onCode E U V) (hd : D ≤ onBlocks (Reset b E) A)
    (hr : R ≤ onBlocks (ContainsErrors b) A) :
    serial (serial V D) R ≤ b.full.through (Clean A) (Clean B) U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, T, ht, rfl⟩
  exact noisy_pass (from_clean_prefix hg hv hd hm) (hr ht)

end

/-!
## Clean subcircuits are determined by their own locations

The same slot labelling drives every subcircuit. A disjoint pair of
windows cannot both contain the one allowed mark. Unused labels
and faults outside a subcircuit do not affect its path subspace.
-/

section

variable {G : Alphabet Q} {J : Type} {m : ℕ}

theorem serial_mono {U U' : Space Q C B} {V V' : Space Q B A}
    (hu : U ≤ U') (hv : V ≤ V') : serial U V ≤ serial U' V' := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, N, hn, rfl⟩
  exact serial_mem (hu hm) (hv hn)

namespace Net

def Clear (u : Net G J A B) (h : J → Bool) := ∀ j ∈ u.events, h j = false

theorem path_clear (u : Net G J A B) {h : J → Bool} (hu : u.Clear h) :
    u.path h = u.path (fun _ => false) := by
  induction u with
  | gate j g =>
    have hj := hu j (List.mem_singleton_self j)
    simp only [path, hj]
  | thenDo u v a b =>
    have ha := a (fun i hi => hu i (List.mem_append_left _ hi))
    have hb := b (fun i hi => hu i (List.mem_append_right _ hi))
    simp only [path, ha, hb]
  | both u v a b =>
    have ha := a (fun i hi => hu i (List.mem_append_left _ hi))
    have hb := b (fun i hi => hu i (List.mem_append_right _ hi))
    simp only [path, ha, hb]
  | wires u i o a => exact congrArg (route o i) (a hu)

theorem one_window_clear (u : Net G (Fin m) A B) (v : Net G (Fin m) C D)
    (hd : (u.events ++ v.events).Nodup) (h : Fin m → Bool) (ht : tally h ≤ 1) :
    u.Clear h ∨ v.Clear h := by
  rw [tally_eq_filter_card] at ht
  by_cases hu : u.Clear h
  · exact Or.inl hu
  right
  unfold Clear at hu
  push Not at hu
  obtain ⟨j, hj, hj'⟩ := hu
  intro i hi
  by_contra hi'
  have he := Finset.card_le_one.mp ht
    j (mem_filter.mpr ⟨mem_univ j, Bool.eq_true_of_not_eq_false hj'⟩)
    i (mem_filter.mpr ⟨mem_univ i, Bool.eq_true_of_not_eq_false hi'⟩)
  exact (List.nodup_append.mp hd).2.2 _ hj _ hi he

end Net

end

/-!
## Joining two choices of local channels on disjoint occurrences

These choices are witnesses inside the proof of a linear-span fact.
The actual device still uses the one global replacement table chosen
for the observed physical fault record.
-/

section

variable {G : Alphabet Q} {J : Type}

namespace Hardware

open scoped Classical in
def setGate (g : G.Symbol) (T : Device Q (G.input g) (G.output g))
    (ht : T.IsTP) : Hardware G J where
  replace _ a := if e : a = g then e.symm ▸ T else G.gate a
  complete _ a := by
    split
    · subst a
      exact ht
    exact G.complete a

theorem setGate_here (j : J) (g : G.Symbol) (T : Device Q (G.input g) (G.output g))
    (ht : T.IsTP) : (setGate g T ht).replace j g = T := by
  classical
  simp [setGate]

open scoped Classical in
def splice (d e : Hardware G J) (s : List J) : Hardware G J where
  replace j a := if j ∈ s then d.replace j a else e.replace j a
  complete j a := by
    split
    · exact d.complete j a
    exact e.complete j a

end Hardware

namespace Net

variable {h : J → Bool} {d e : Hardware G J}

theorem run_congr (u : Net G J A B) (he : ∀ j ∈ u.events, ∀ g,
    d.replace j g = e.replace j g) : u.run h d = u.run h e := by
  induction u with
  | gate j g => rw [run, run, he j (List.mem_singleton_self j)]
  | thenDo u v a b =>
    rw [run, run, a (fun j hj => he j (List.mem_append_left _ hj)),
      b (fun j hj => he j (List.mem_append_right _ hj))]
  | both u v a b =>
    rw [run, run, a (fun j hj => he j (List.mem_append_left _ hj)),
      b (fun j hj => he j (List.mem_append_right _ hj))]
  | wires u i o a => rw [run, run, a he]

theorem joint_installation (h : J → Bool) (u : Net G J A B) (v : Net G J C D)
    (hn : (u.events ++ v.events).Nodup) (d e : Hardware G J) :
    ∃ w, u.run h w = u.run h d ∧ v.run h w = v.run h e := by
  classical
  refine ⟨d.splice e u.events, u.run_congr ?_, v.run_congr ?_⟩
  · intro j hj g
    simp [Hardware.splice, hj]
  intro j hj g
  have hi : j ∉ u.events := fun he => (List.nodup_append.mp hn).2.2 j he j hj rfl
  simp [Hardware.splice, hi]

/-- All physical histories, allowing an arbitrary complete replacement
table at the marked locations. -/
def histories (u : Net G J A B) (h : J → Bool) : Set (Act Q B A) :=
  {M | ∃ d : Hardware G J, ∃ i, (u.run h d).op i = M}

theorem history_mem {u : Net G J A B} (i : (u.run h d).Index) :
    (u.run h d).op i ∈ u.histories h := ⟨d, i, rfl⟩

theorem histories_le (u : Net G J A B) (h : J → Bool) :
    Submodule.span ℂ (u.histories h) ≤ u.path h := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d, i, rfl⟩
  exact u.run_mem h d i

theorem gate_basis (j : J) (g : G.Symbol) (hj : h j = true)
    (x : Wire (G.input g) Q) (y : Wire (G.output g) Q) :
    Matrix.single y x (1 : ℂ) ∈ (gate (G := G) j g).histories h := by
  let K := SupportedChannel.compute (fun _ : Wire (G.input g) Q => y)
  let d : Hardware G J := .setGate g K.channel K.tp
  have he : (gate (G := G) j g).run h d = K.channel := by
    rw [run, ite_eq_left hj]
    exact Hardware.setGate_here _ _ _ _
  refine ⟨d, ?_⟩
  rw [he]
  exact ⟨x, rfl⟩

theorem gate_generated (h : J → Bool) (j : J) (g : G.Symbol) :
    (gate (G := G) j g).path h ≤ Submodule.span ℂ ((gate (G := G) j g).histories h) := by
  by_cases hj : h j = true
  · intro M _
    rw [Matrix.matrix_eq_sum_single M]
    refine Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun x _ => ?_
    have hu := Submodule.smul_mem (Submodule.span ℂ _)
      (M y x) (Submodule.subset_span (gate_basis j g hj x y))
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using hu
  rw [path, ite_eq_right hj]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨G.intact J, ?_⟩
  rw [run, ite_eq_right hj]
  exact ⟨i, rfl⟩

end Net

end

section

open scoped ComplexOrder

/-!
## Inferring operator support from channel equalities

Use the actual finite environmental indices. The rows can be
redundant, have different cardinalities, or be zero. In particular
the circuit and a compressed interpreter can keep different records.
-/

section

variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
/-- A column relation that vanishes for the right matrix vanishes
for the left matrix. Extend the induced map from its image. -/
theorem through_kernel (Y : Matrix ι μ ℂ) (X : Matrix κ μ ℂ)
    (hk : LinearMap.ker X.mulVecLin ≤ LinearMap.ker Y.mulVecLin) :
    ∃ L : Matrix ι κ ℂ, Y = L * X := by
  classical
  let U := X.mulVecLin
  let V := Y.mulVecLin
  let T := (LinearMap.ker U).liftQ V hk
  let R := T.comp U.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := R.exists_extend
  refine ⟨L.toMatrix', Matrix.mulVecLin_injective ?_⟩
  rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext
  intro x
  change V x = L (U x)
  have he := LinearMap.congr_fun hL ⟨U x, LinearMap.mem_range_self U x⟩
  change L (U x) = T (U.quotKerEquivRange.symm _) at he
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at he
  exact he.symm

omit [Fintype μ] in
theorem through_gram [Finite μ] (Y : Matrix ι μ ℂ) (X : Matrix κ μ ℂ) (hg : Yᴴ * Y = Xᴴ * X) :
    ∃ L : Matrix ι κ ℂ, Y = L * X := by
  let := Fintype.ofFinite μ
  apply through_kernel
  rw [← Matrix.ker_mulVecLin_conjTranspose_mul_self X,
    ← Matrix.ker_mulVecLin_conjTranspose_mul_self Y, hg]

def rowsOf (K : KrausFamily μ ν) : Matrix K.Index (ν × μ) ℂ :=
  fun i x => K.op i x.1 x.2

omit [Fintype ν] in
theorem rows_gram [DecidableEq μ] (K : KrausFamily μ ν) (a b : μ) (x y : ν) :
    ((rowsOf K)ᴴ * rowsOf K) (x, a) (y, b) =
      K.map (Matrix.single b a 1) y x := by
  rw [KrausFamily.map_matrixUnit_apply, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [Fintype ν] in
theorem channel_factor [Finite ν] {K J : KrausFamily μ ν} (he : K.map = J.map) :
    ∃ L : Matrix K.Index J.Index ℂ, ∀ i, K.op i = ∑ j, L i j • J.op j := by
  classical
  let := Fintype.ofFinite ν
  have hg : (rowsOf K)ᴴ * rowsOf K = (rowsOf J)ᴴ * rowsOf J := by
    ext ⟨x, a⟩ ⟨y, b⟩
    rw [rows_gram, rows_gram, he]
  obtain ⟨L, hL⟩ := through_gram _ _ hg
  refine ⟨L, fun i => ?_⟩
  ext x a
  rw [Matrix.sum_apply]
  exact congrFun (congrFun hL i) (x, a)

omit [Fintype ν] in
theorem channel_span [Finite ν] {K J : KrausFamily μ ν} (he : K.map = J.map)
    {U : Submodule ℂ (Matrix ν μ ℂ)} (hj : ∀ j, J.op j ∈ U) : ∀ i, K.op i ∈ U := by
  obtain ⟨L, hL⟩ := channel_factor he
  intro i
  rw [hL i]
  exact U.sum_mem fun j _ => U.smul_mem _ (hj j)

end

/-!
## Clean coded range and restoration as density-matrix checks

A single maximally mixed input tests whether all outputs lie in
the code. Agreement with the encoder channel on each correctable
isometry supplies the separate logical restoration condition.
-/

def stackedAdjoint (K : KrausFamily X Y) : Matrix (K.Index × X) Y ℂ :=
  fun i y => (K.op i.1)ᴴ i.2 y

theorem stackedAdjoint_gram (K : KrausFamily X Y) :
    (stackedAdjoint K)ᴴ * stackedAdjoint K = K.map 1 := by
  ext x y
  rw [Matrix.mul_apply, KrausFamily.map_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_one, Matrix.mul_apply]
  simp only [stackedAdjoint, Matrix.conjTranspose_apply, star_star]

theorem codedRange_of_mixed {K : KrausFamily X X} {E : Mat X Q} {ρ : Mat Q Q}
    (he : K.map 1 = E * ρ * Eᴴ) (i : K.Index) : CodedRange E (K.op i) := by
  have hk : LinearMap.ker Eᴴ.mulVecLin ≤ LinearMap.ker (stackedAdjoint K).mulVecLin := by
    rw [← Matrix.ker_mulVecLin_conjTranspose_mul_self (stackedAdjoint K),
      stackedAdjoint_gram, he,
      Matrix.mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp _ _
  obtain ⟨L, hL⟩ := through_kernel _ _ hk
  have hrow : (K.op i)ᴴ = L.submatrix (fun x => (i, x)) id * Eᴴ := by
    ext x y
    exact congrFun (congrFun hL (i, x)) y
  refine ⟨(L.submatrix (fun x => (i, x)) id)ᴴ, ?_⟩
  simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul] using
    congrArg Matrix.conjTranspose hrow

theorem restores_one {K : KrausFamily X X} {E R : Mat X Q}
    (he : (K.comp (KrausFamily.single R)).map = (KrausFamily.single E).map) (i : K.Index) :
    ∃ a : ℂ, K.op i * R = a • E := by
  have ht : K.op i * R ∈ Submodule.span ℂ ({E} : Set (Mat X Q)) :=
    channel_span he (fun _ => Submodule.subset_span (Set.mem_singleton E)) (i, ())
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ht
  exact ⟨a, ha.symm⟩

end

/-!
## Building a recovery layer out of disjoint single-block corrections

The property is checked separately on every block. This construction
carries it through coherent spans, parallel composition, and physical
wire regrouping.
-/

theorem parallel_blocks {P : Mat X X → Prop} {U : Space X A A} {V : Space X B B}
    (hu : U ≤ onBlocks P A) (hv : V ≤ onBlocks P B) :
    parallel U V ≤ onBlocks P (side A B) := by
  let W := onBlocks P (side A B)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, N, hn, rfl⟩
  refine Submodule.span_induction₂ (p := fun m n _ _ => beside m n ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hu hm) (hv hn)
  · rintro _ _ ⟨L, hl, rfl⟩ ⟨R, hr, rfl⟩
    refine Submodule.subset_span ⟨Sum.elim L R, ?_, beside_bank L R⟩
    rintro (i | i)
    · exact hl i
    exact hr i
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

theorem route_blocks {P : Mat X X → Prop} {U : Space X A A}
    (e : B ≃ A) (h : U ≤ onBlocks P A) :
    route e e U ≤ onBlocks P B := by
  let W := onBlocks P B
  rintro _ ⟨M, hm, rfl⟩
  refine Submodule.span_induction (p := fun T _ => rename e e T ∈ W) ?_ ?_ ?_ ?_ (h hm)
  · rintro _ ⟨L, hl, rfl⟩
    exact Submodule.subset_span ⟨_, fun i => hl (e i), rename_bank e L⟩
  · exact W.zero_mem
  · intro M N _ _ hm hn
    exact W.add_mem hm hn
  · intro c M _ hm
    exact W.smul_mem c hm

def stripOne (T : Act X one one) : Mat X X :=
  T.submatrix (oneBasis X).symm (oneBasis X).symm

theorem strip_one (T : Act X one one) :
    T = bank (fun _ : one => stripOne T) := by
  rw [one_bank]
  rfl

theorem one_block {P : Mat X X → Prop} {U : Space X one one}
    (h : ∀ T ∈ U, P (stripOne T)) :
    U ≤ onBlocks P one := fun T ht =>
  Submodule.subset_span ⟨_, fun _ => h T ht, strip_one T⟩

/-!
## An independent correction on each live block

The two properties concern a single correction circuit on one
level only. A bank of any number of such circuits inherits them.
Disjoint quantum tensors make no assertion about fault probabilities.
-/

section

variable {S : Ports} {G : Alphabet Q} {m : ℕ}
    {c : Coding Q S}

abbrev Stage (G : Alphabet Q) (m : ℕ) (S A B : Ports) :=
  Net G (Fin m) (grid A S) (grid B S)

structure Repair (c : Coding Q S) (u : Stage G m S A A) : Prop where
  quiet : grouping (u.path (fun _ => false)) ≤ onBlocks (Reset c.cut c.encode) A
  noisy : ∀ h : Fin m → Bool, tally h ≤ 1 →
    grouping (u.path h) ≤ onBlocks (ContainsErrors c.cut) A

theorem Repair.single {u : Stage G m S one one}
    (quiet : ∀ T ∈ grouping (u.path (fun _ => false)), Reset c.cut c.encode (stripOne T))
    (noisy : ∀ h : Fin m → Bool, tally h ≤ 1 →
      ∀ T ∈ grouping (u.path h), ContainsErrors c.cut (stripOne T)) : Repair c u :=
  ⟨one_block quiet, fun h hh => one_block (noisy h hh)⟩

def pairStages (u : Stage G m S A A) (v : Stage G m S B B) :
    Stage G m S (side A B) (side A B) :=
  .wires (.both u v) (splitGrid A B S) (splitGrid A B S)

theorem Repair.pair {u : Stage G m S A A} {v : Stage G m S B B}
    (hu : Repair c u) (hv : Repair c v) : Repair c (pairStages u v) where
  quiet := (grouping_parallel _).trans (parallel_blocks hu.quiet hv.quiet)
  noisy h ht := (grouping_parallel _).trans (parallel_blocks (hu.noisy h ht) (hv.noisy h ht))

def moveStage (e : B ≃ A) (u : Stage G m S A A) : Stage G m S B B :=
  .wires u (gridMove S e) (gridMove S e)

theorem Repair.move {u : Stage G m S A A} (e : B ≃ A)
    (hu : Repair c u) : Repair c (moveStage e u) where
  quiet := (grouping_route e e).trans (route_blocks e hu.quiet)
  noisy h ht := (grouping_route e e).trans (route_blocks e (hu.noisy h ht))

end

section

open PhysicalClock

/-!
## Connecting the threshold tree to the actual executed vertices

The circuit interpreter associates child addresses left to right.
The probability calculation uses a root and a right-associated tree.
The explicit equivalence below proves that every gate replacement
reads exactly its prescribed physical flag.
-/

section

variable {m k r : ℕ} {J L : Type}

def address (m : ℕ) : (r : ℕ) → (J : Type) → sites m r J ≃ J × Address m r
  | 0, _ => ⟨fun j => (j, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩
  | r + 1, J => (address m r (J × Fin m)).trans (Equiv.prodAssoc _ _ _)

theorem flatten_get (a : J → Labels m r) (x : sites m r J) :
    flatten m r a x = Address.get (a (address m r J x).1) (address m r J x).2 := by
  induction r generalizing J with
  | zero => rfl
  | succ r ih => exact ih (descendants a) x

variable [DecidableEq J]

def marks (F : Finset (J × Address m r)) (j : J) : Labels m r :=
  Address.faultLabels (slot m r j) F

theorem flatten_marks (F : Finset (J × Address m r)) (x : sites m r J) :
    flatten m r (marks F) x = decide (address m r J x ∈ F) := by
  rw [flatten_get, marks, Address.faultLabels, Address.get_label]
  rfl

variable [Fintype J]

theorem classified (F : Finset (J × Address m r)) :
    classify k F = ∅ ↔ ∀ j, Labels.Sparse k (marks F j) := by
  simp [classify, marks, Labels.Sparse, eq_empty_iff_forall_notMem]

variable [DecidableEq L]

theorem physical_hit (wire : J × Address m r → Option L) (F : Finset L) (x : sites m r J) :
    flatten m r (marks (pull wire F)) x = true ↔
      ∃ a ∈ F, wire (address m r J x) = some a := by
  rw [flatten_marks, decide_eq_true_eq, mem_pull]

end

/-!
## Error probability from the actual leaf draw

The device and its hidden records are not sampled again after
a level reduction. The microscopic inclusion law controls all
rectangle labels jointly, including physical addresses used more
than once.
-/

section

variable {G : Alphabet Q} {S : Ports} {m r k μ : ℕ} {J O L Ω : Type}
  [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
  [Fintype L] [DecidableEq L] [Fintype Ω]

def Book.average (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O) (wire : J × Address m r → Option L)
    (law : FaultRecordLaw L Ω) (d : Finset L × Ω → Hardware G (sites m r J)) : O → ℝ :=
  mix law fun x => P.output c r u f (marks (pull wire x.1)) (d x)

theorem Book.average_dist (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O) (wire : J × Address m r → Option L)
    (law : FaultRecordLaw L Ω) (d : Finset L × Ω → Hardware G (sites m r J)) :
    IsProbDist (P.average c r u f wire law d) :=
  mix_isProbDist law _ fun _ => P.output_dist _ _ _ _ _ _

variable {P : Book G S m} {c : Coding Q S}

theorem Book.LocalRule.accuracy (h : P.LocalRule c.cut k) (u : Net G J start B)
    (hp : u.Simple) (f : Wire B Q → O) (wire : J × Address m r → Option L)
    (hw : ReuseLE wire μ) (law : FaultRecordLaw L Ω)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : ∀ a, law.rates a ≤ q ^ μ)
    (d : Finset L × Ω → Hardware G (sites m r J)) :
    statDist (P.average c r u f wire law d) (u.expected f) ≤
      (Fintype.card J : ℝ) * bound m k q r := by
  refine mix_le law wire k hw hq hq1 hr
    (fun x => P.output c r u f (marks (pull wire x.1)) (d x))
    (fun _ => P.output_dist _ _ _ _ _ _) (u.expected_dist f) ?_
  intro x hx
  exact h.output_eq u hp f _ _ ((classified _).mp hx)

end

/-!
## Stochastic threshold for a self-simulating circuit alphabet

This is a theorem about a book of circuits satisfying the explicit
one-level operator rule. It does not construct such a book for
every published computation code. The gate counts are derived from
the recursively substituted syntax, and the depth is fixed before
the joint noise law and all physical replacements are quantified.
-/

section

variable {G : Alphabet Q} {S : Ports} {m r k w p : ℕ} {J O : Type}
    {P : Book G S m} {c : Coding Q S}

def allowance (k v : ℕ) (ε : ℝ) (u b : ℕ) : ℝ :=
  u * ((b : ℝ) ^ 2 * logTarget v ε ^ Real.logb (k + 1 : ℝ) b)

structure Book.Overhead (P : Book G S m) (w p k : ℕ) (ε : ℝ) (r : ℕ)
    (u : Net G J A B) : Prop where
  once : (P.compile r u).events.Nodup
  timed : (P.compile r u).Timed
  volume : ((P.compile r u).events.length : ℝ) ≤
    allowance k u.events.length ε u.events.length m
  time : ((P.compile r u).ticks : ℝ) ≤ allowance k u.events.length ε u.ticks w
  space : ((P.compile r u).space : ℝ) ≤ allowance k u.events.length ε u.space p

theorem Book.Schedule.overhead [Fintype J] (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p)
    (hm : 1 ≤ m) (hk : 0 < k) (ε : ℝ) (u : Net G J A B) (h : u.Numbered) (ht : u.Timed) :
    P.Overhead w p k ε (depth k u.events.length ε) u where
  once := hs.once_compile _ _ h.once
  timed := hs.timed_compile _ _ ht
  volume := by
    refine le_trans (Nat.cast_le.mpr (hs.volume_compile _ _ h.once)) ?_
    rw [← h.count]
    exact resource_at_depth _ hk _ _ _ hm
  time := by
    rw [hs.ticks_compile]
    exact resource_at_depth _ hk _ _ _ hw
  space := le_trans (Nat.cast_le.mpr (hs.space_compile _ _)) (resource_at_depth _ hk _ _ _ hp)

/-- No global fault-path or probability estimate is required as input.
The local rule quantifies only over a single substituted symbol.
Preparation, delays and any quantum operations used for readout are
ordinary vertices. The last step is ideal basis measurement followed
by the stated recursive classical postprocessing. -/
theorem Book.LocalRule.stochastic_threshold [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] (h : P.LocalRule c.cut k) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : u.Simple) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) (μ : ℕ) :
    let r := depth k u.events.length ε
    0 < cap m k ^ μ ∧ P.Overhead w p k ε r u ∧
    ∀ (L Ω : Type) [Fintype L] [DecidableEq L] [Fintype Ω]
      (wire : J × Address m r → Option L), ReuseLE wire μ →
      ∀ (law : FaultRecordLaw L Ω), (∀ a, law.rates a ≤ cap m k ^ μ) →
      ∀ (d : Finset L × Ω → Hardware G (sites m r J)),
        IsProbDist (P.average c r u f wire law d) ∧
          statDist (P.average c r u f wire law d) (u.expected f) ≤ ε := by
  intro r
  refine ⟨pow_pos (cap_pos _ _) _, hs.overhead hw hp hm hk ε u hn ht, ?_⟩
  intro L Ω _ _ _ wire hw law hr d
  refine ⟨P.average_dist _ _ _ _ _ _ _, ?_⟩
  refine (h.accuracy u hu f wire hw law (cap_pos m k).le (cap_le_one m k) hr d).trans ?_
  rw [← hn.count]
  exact bound_at_depth _ _ hk hε

end

/-!
## Draw the faults directly on the compiled circuit

The finite law is indexed by occurrences that actually appear in
the schedule. A missing address has no random variable. The padded
tree used in counting is eliminated from the measured result.
-/

section

variable {G : Alphabet Q} {S : Ports} {m r k w p : ℕ} {J O Ω : Type}
    [DecidableEq J] (P : Book G S m)

namespace Book

def locations (r : ℕ) (u : Net G J A B) : Finset (J × Address m r) :=
  ((P.compile r u).events.map (address m r J)).toFinset

abbrev Occurrence (r : ℕ) (u : Net G J A B) := ↥(P.locations r u)

theorem occurrence_count {u : Net G J A B} (hn : (P.compile r u).events.Nodup) :
    Fintype.card (P.Occurrence r u) = (P.compile r u).events.length := by
  rw [Fintype.card_coe, locations,
    List.toFinset_card_of_nodup (hn.map (address m r J).injective), List.length_map]

def locate (r : ℕ) (u : Net G J A B) (j : J × Address m r) : Option (P.Occurrence r u) :=
  if h : j ∈ P.locations r u then some ⟨j, h⟩ else none

theorem locate_iff (u : Net G J A B) (j : J × Address m r) (x : P.Occurrence r u) :
    P.locate r u j = some x ↔ j = x.val := by
  constructor
  · unfold locate
    split
    · exact fun he => congrArg Subtype.val (Option.some.inj he)
    simp
  rintro rfl
  simp [locate, x.property]

theorem locate_once [Fintype J] (r : ℕ) (u : Net G J A B) : ReuseLE (P.locate r u) 1 :=
  reuseLE_one _ fun i j a hi hj =>
    ((P.locate_iff u i a).mp hi).trans ((P.locate_iff u j a).mp hj).symm

def flag (u : Net G J A B) (F : Finset (P.Occurrence r u)) (i : sites m r J) : Bool :=
  decide (address m r J i ∈ F.image Subtype.val)

theorem flagged (u : Net G J A B) (F : Finset (P.Occurrence r u)) (i : sites m r J) :
    P.flag u F i = true ↔ ∃ a ∈ F, address m r J i = a.val := by
  simp only [flag, decide_eq_true_eq, mem_image]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem flag_eq [Fintype J] (u : Net G J A B) (F : Finset (P.Occurrence r u)) :
    P.flag u F = flatten m r (marks (pull (P.locate r u) F)) := by
  funext i
  rw [Bool.eq_iff_iff, P.flagged, physical_hit]
  exact exists_congr fun a => and_congr_right fun _ => (P.locate_iff u _ a).symm

variable [Fintype Ω] [DecidableEq O]

/-- Unaveraged quantum execution depends on the recorded fault set and
on any additional side information sampled in the very same draw. -/
def measured (c : Coding Q S) (r : ℕ) (u : Net G J start B) (f : Wire B Q → O)
    (law : FaultRecordLaw (P.Occurrence r u) Ω)
    (d : Finset (P.Occurrence r u) × Ω → Hardware G (sites m r J)) : O → ℝ :=
  mix law fun x => SupportedChannel.born (f ∘ c.outcome r B)
    (((P.compile r u).run (P.flag u x.1) (d x)).map 1)

theorem measured_eq [Fintype J] (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O)
    (law : FaultRecordLaw (P.Occurrence r u) Ω)
    (d : Finset (P.Occurrence r u) × Ω → Hardware G (sites m r J)) :
    P.measured c r u f law d = P.average c r u f (P.locate r u) law d := by
  unfold measured average output execute
  simp only [flag_eq]

end Book

end

end

/-!
## Deriving the substitution rule from one-level recovery and spread

For a preparation, the input is empty. For a gate, test the ideal
implementation on the code and test the singly damaged rectangle
only on the exact encoder. Both recovery passes are physical and
paid. The arbitrary-input rule follows, including every boundary
next to a nonsparse child.
-/

section

variable {G : Alphabet Q} {m : ℕ} {S : Ports}

/-- A one-level recipe criterion. The final test is for one
correction and the gate on an exactly encoded input. The additional
correction is used only in proving full input coverage. -/
inductive Procedure (c : Coding Q S) (U : Space Q B A) : Stage G m S A B → Prop where
  | fresh (v : Stage G m S A B) (empty : IsEmpty A)
      (spread : ∀ h : Fin m → Bool, tally h ≤ 1 →
        c.cut.onCode c.encode U (grouping (v.path h))) :
      Procedure c U v
  | repaired (x y : Stage G m S A A) (v : Stage G m S A B)
      (first : Repair c x) (second : Repair c y)
      (ideal : c.cut.onCode c.encode U (grouping (v.path (fun _ => false))))
      (spread : ∀ h : Fin m → Bool, tally h ≤ 1 →
        c.cut.onCode c.encode U (grouping ((y.thenDo v).path h))) :
      Procedure c U (x.thenDo (y.thenDo v))

variable {P : Book G S m} {c : Coding Q S} {U : Space Q B A}

theorem Procedure.local_inclusion {u : Stage G m S A B} (hu : Procedure c U u)
    (hd : u.events.Nodup) (h : Fin m → Bool) (ht : tally h ≤ 1) :
    grouping (u.path h) ≤ c.cut.full.through (Clean A) (Clean B) U := by
  cases hu with
  | fresh v empty spread => exact from_empty empty c.gram (spread h ht)
  | repaired x y v first second ideal spread =>
    rcases Net.one_window_clear x (y.thenDo v) hd h ht with hx | hv
    · change grouping (serial ((y.thenDo v).path h) (x.path h)) ≤ _
      rw [x.path_clear hx]
      exact (grouping_serial _).trans (from_clean_prefix c.gram (spread h ht) first.quiet)
    change grouping (serial ((y.thenDo v).path h) (x.path h)) ≤ _
    rw [Net.path_clear _ hv]
    exact (grouping_serial _).trans
      ((serial_mono (grouping_serial _) le_rfl).trans
        (from_clean_body c.gram ideal second.quiet (first.noisy h ht)))

/-- One local computation per symbol suffices. No fault history
of any larger circuit occurs among the hypotheses. -/
def Procedures (P : Book G S m) (c : Coding Q S) : Prop :=
  ∀ g, Procedure c (alphabetSpace G g) (P.recipe g)

theorem Procedures.local_rule {w p : ℕ} (h : Procedures P c) (hs : P.Schedule w p) :
    P.LocalRule c.full.cut 1 :=
  fun g flag => (h g).local_inclusion (hs.once g) flag

open PhysicalClock

/-- The positive stochastic result for the two-pass variant.
The rate is independent of the source, the requested precision
and the local stochastic law. -/
theorem Procedures.threshold {w p : ℕ} {J O : Type}
    [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (h : Procedures P c) (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (u : Net G J start B) (hu : u.Simple) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) (μ : ℕ) :
    let r := depth 1 u.events.length ε
    0 < cap m 1 ^ μ ∧ P.Overhead w p 1 ε r u ∧
    ∀ (L Ω : Type) [Fintype L] [DecidableEq L] [Fintype Ω]
      (wire : J × Address m r → Option L), ReuseLE wire μ →
      ∀ (law : FaultRecordLaw L Ω), (∀ a, law.rates a ≤ cap m 1 ^ μ) →
      ∀ (d : Finset L × Ω → Hardware G (sites m r J)),
        IsProbDist (P.average c.full r u f wire law d) ∧
          statDist (P.average c.full r u f wire law d) (u.expected f) ≤ ε :=
  (h.local_rule hs).stochastic_threshold hs hw hp hm (by decide) u hu hn ht f hε μ

end

end

end FTQCLean.AharonovBenOr.LevelReduction
