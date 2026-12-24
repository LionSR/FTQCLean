/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.Decoder
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.BlockCircuits
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ShieldedCircuit
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerCode

/-!
# Every code with exact circuits is a computation code of spread one

Let `C` be a block code that corrects `q` errors and has circuits, exact without faults, for its
recovery and for encoding and decoding one letter. Suppose that over the same gates there is a code
with one level of fault-tolerant gadgets. Then `C` is a computation code in the sense of
Definition 20 of Aharonov and Ben-Or, with `q` correctable errors and spread one, where the spread
is bounded for all faults together (`Spread`): `shieldedCode`.

The procedures are not those of the paper. Each one is an exact circuit protected as in
`Level.shield`: the second code is concatenated with itself until it tolerates `q` faults, and it is
used only inside the procedures.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

open Target PolynomialBase

noncomputable section

variable {Q A B F S X : Ports} {G : Alphabet Q} {c : Code Q S} {C : Code Q F} {m n q r : ℕ}

theorem Limited.card_le {s : Finset F} (h : Limited (oneBlock F) q s) : s.card ≤ q := by
  classical
  refine le_trans (card_le_card fun x hx => ?_) (h ())
  exact (@mem_filter _ _ (_) _ _).mpr ⟨hx, rfl⟩

/-- One level of the construction from circuits of the code and a library of gadgets. -/
def BlockCircuits.level (K : BlockCircuits G c 1) {P : Book G S m} (hP : P.LocalRule (cut c 1) 1)
    {t w : ℕ} (hs : P.Schedule t w) : Level G c m where
  book := P
  rule := hP
  time := t
  width := w
  schedule := hs
  recovery := K.recovery
  timed := K.recovery_timed
  corrects := K.corrects
  range := K.range

namespace Level

variable (L : Level G c m) [Nonempty S] {e : Script G one S} {d : Script G S one}

/-! ### The recovery -/

theorem shield_corrects [Nonempty Q] [Nonempty F] (he : Performs e 1 c.embed)
    (hd : ∀ M, Branch d 0 M → M ∈ Submodule.span ℂ (Set.range (logical c L.recovery).op))
    {v : Script G F F} (hv : Corrects C q v) : Corrects C q (L.shield e d r v) := by
  intro s hs D hD hsup i j M
  rw [← KrausFamily.map_comp]
  refine exact_channel ((L.shield e d r v).ideal_tp.comp hD) C.gram C.gram (fun ⟨a, b⟩ => ?_) _
  exact Eq.subst (motive := (· ∈ Submodule.span ℂ {C.embed})) (Matrix.mul_assoc _ _ _).symm
    (L.shield_clean he hd (hv.acts hs) (supported_hurt (hsup b)) a)

theorem shield_recovers [Nonempty Q] [Nonempty F] (he : Performs e 1 c.embed)
    (hd : ∀ M, Branch d 0 M → M ∈ Submodule.span ℂ (Set.range (logical c L.recovery).op))
    {v : Script G F F} (hv : RecoveryRange C v) : RecoveryRange C (L.shield e d r v) := by
  refine range_of_ops (L.shield_range he hd fun M hM => ?_)
  refine span_factor (R := (logical C v).op) (Submodule.span_mono ?_ (Net.path_clean_le _ hM))
  rintro _ ⟨i, rfl⟩
  exact ⟨i, hv.logical_eq i⟩

/-! ### Preparations -/

/-- The empty register, as the sites of blocks over it. -/
def startSites (S : Ports) (r : ℕ) : start ≃ region S r start :=
  have h₀ : IsEmpty start := ⟨fun x => Empty.elim x⟩
  have := region_empty S start r h₀
  Equiv.equivOfIsEmpty _ _

/-- The fault-tolerant version of a preparation, before the blocks are decoded. -/
def sourceFront (r : ℕ) (u : Script G start B) : Script G start (region S (r + 1) B) :=
  (compiled L.book (r + 1) u).wires (startSites S (r + 1)) (Equiv.refl _)

/-- A preparation, protected by `r + 1` levels of the code. -/
def source (d : Script G S one) (r : ℕ) (u : Script G start B) [Nonempty B] : Script G start B :=
  (L.sourceFront r u).thenDo (lower d r B)

omit [Nonempty S] in
theorem sourceFront_branch [Nonempty Q] {u : Script G start B} {V : Act Q B start}
    (hu : Acts u (fun _ => false) 1 V) (hn : n < 2 ^ (r + 1))
    {M : Act Q (region S (r + 1) B) start} (hm : Branch (L.sourceFront r u) n M)
    (T : Act Q start start) (i) :
    (repeatedRead c L.recovery (r + 1) B).op i * (M * T) ∈ Submodule.span ℂ {V} := by
  obtain ⟨M, hm, rfl⟩ := hm
  have h₀ : IsEmpty start := ⟨fun x => Empty.elim x⟩
  have h₁ : IsEmpty (region S (r + 1) start) := region_empty S start _ h₀
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (empty_span
    (T := rename (startSites S (r + 1)).symm (Equiv.refl _) T) (c.deep_gram (r + 1) start))
  have hT : T = rename (startSites S (r + 1)) (Equiv.refl _) (a • c.deep (r + 1) start) := by
    rw [ha]
    ext x y
    rw [Subsingleton.elim x isEmptyElim, Subsingleton.elim y isEmptyElim]
    exact congrArg₂ T (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have h := hu.compiled L.corrects le_rfl L.rule (Classical.arbitrary Q) hm hn
    (deep_input c 1 (r + 1) start fun _ => false) i
  rw [Matrix.mul_one, Matrix.mul_assoc] at h
  rw [hT, rename_mul, Matrix.mul_smul]
  exact (congrArg (· ∈ Submodule.span ℂ {V}) (Matrix.mul_smul _ a (M * _))).mpr
    (Submodule.smul_mem _ a h)

variable [Nonempty B] {u : Script G start B} {V : Act Q B start}

theorem source_timed (hd : d.Timed) (hu : u.Timed) : (L.sourceFront r u).Timed ∧
    (lower d r B).Timed :=
  ⟨compiled_timed L.schedule (r + 1) hu, lower_timed hd r B⟩

theorem source_performs [Nonempty Q]
    (hd : ∀ M, Branch d 0 M → M ∈ Submodule.span ℂ (Set.range (logical c L.recovery).op))
    (hu : Acts u (fun _ => false) 1 V) (hV : Vᴴ * V = 1) :
    Performs (L.source d r u) 1 V := by
  have h1 : (1 : Act Q B B) * V = V := Matrix.one_mul V
  have h := (lower_finish hd r B).performs (w := L.sourceFront r u) (E := (1 : Act Q start start))
    (V := V) (by rw [Matrix.mul_one, Matrix.conjTranspose_one]) (by rw [h1, hV]) fun M hM i =>
      L.sourceFront_branch hu (pow_pos two_pos _) hM 1 i
  rwa [h1] at h

/-- A protected preparation with `n ≤ q` faults damages at most `n` sites. -/
theorem source_spread [Nonempty Q] {J O : Type} (hdₜ : d.Timed)
    (hd : ∀ M, Branch d 0 M → M ∈ Submodule.span ℂ (Set.range (logical c L.recovery).op))
    (huₜ : u.Timed) (hu : Acts u (fun _ => false) 1 V) (hV : Vᴴ * V = 1) (hq : q < 2 ^ (r + 1))
    (partIn : start → J) (partOut : B → O) :
    Spread q 1 partIn partOut (1 : Act Q start start) (L.source d r u) := by
  classical
  have h1 : (1 : Act Q B B) * V = V := Matrix.one_mul V
  refine (lower_finish hd r B).spread (V := V)
    (splits_two (L.source_timed hdₜ huₜ).1 (L.source_timed (u := u) hdₜ huₜ).2)
    (by rw [Matrix.mul_one, Matrix.conjTranspose_one]) (by rw [h1, hV])
    (fun D => ?_) partIn partOut fun f n s hb hs M hM T hT i => ?_
  · rw [mul_one]
    exact card_le_card fun x hx => mem_blockSites.mp hx
  exact L.sourceFront_branch hu (by omega) hM (T * 1) i

end Level

/-! ### Definition 20 -/

/-- **Every code with exact circuits is a computation code of spread one.** Here `K` are the
circuits of the code `C`, which corrects `q` errors, and `K₀` those of a second code with a library
of gadgets `P` that tolerate one fault. -/
def shieldedCode [Nonempty Q] {G : Alphabet Q} {W : SetUp Q} (hW : W.Valid) (hG : Letters G W)
    (K : BlockCircuits G.clocked C q) (K₀ : BlockCircuits G.clocked c 1) {P : Book G.clocked S m}
    (hP : P.LocalRule (cut c 1) 1) {t w : ℕ} (hs : P.Schedule t w)
    {fresh : Script G.clocked start one} (hf : fresh.Timed)
    (hf' : Performs fresh (1 : Act Q start start) (loadWord (A := one) fun _ => W.blank))
    {play : W.letters → Script G.clocked W.arity W.arity} (hp : ∀ g, (play g).Timed)
    (hp' : ∀ g, Performs (play g) (1 : Act Q W.arity W.arity) g.val.val)
    (hq : q < 2 ^ (r + 1)) : Definition20 G W F q 1 :=
  letI : Nonempty W.arity := hW.fan_in.to_nonempty
  letI : Nonempty S := c.nonempty
  letI : Nonempty F := C.nonempty
  let L := K₀.level hP hs
  have hd : ∀ M, Branch K₀.read 0 M →
      M ∈ Submodule.span ℂ (Set.range (logical c L.recovery).op) := fun _ h => K₀.read_logical h
  have hprep : Acts (fresh.thenDo K.load) (fun _ => false) (1 : Act Q start start)
      (C.embed * loadWord (A := one) fun _ => W.blank) := hf'.acts.thenDo (by
    have h := K.loads.acts.right (loadWord (A := one) fun _ => W.blank)
    rwa [Matrix.one_mul] at h)
  have hst : (fresh.thenDo K.load).Timed := ⟨hf, K.load_timed⟩
  have hpg : (C.embed * loadWord (A := one) fun _ => W.blank)ᴴ *
      (C.embed * loadWord (A := one) fun _ => W.blank) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ C.embed, C.gram,
      Matrix.one_mul, Level.blank_gram]
  have hgg (g : W.letters) :
      (C.columns W.arity * g.val.val)ᴴ * (C.columns W.arity * g.val.val) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (C.columns _),
      C.columns_gram, Matrix.one_mul]
    exact Matrix.mem_unitaryGroup_iff'.mp g.val.property
  { code := C
    positive := one_pos
    universal := hW
    uses := hG
    recovery := L.shield K₀.load K₀.read r K.recovery
    repairTime := L.shield_timed K₀.load_timed K₀.read_timed K.recovery_timed
    corrects := L.shield_corrects K₀.loads hd K.corrects
    range := L.shield_recovers K₀.loads hd K.range
    prepare := L.source K₀.read r (fresh.thenDo K.load)
    zero := L.source_performs hd hprep hpg
    prepareSpread := L.source_spread K₀.read_timed hd hst hprep hpg hq _ _
    decode := L.shield K₀.load K₀.read r K.decode
    copies := L.shield_performs K₀.loads hd
      ((K.decode_acts (s := ∅) (Nat.zero_le _)).performs C.gram (repeat_gram Q F)) C.gram
      (repeat_gram Q F)
    readSpread := L.shield_spread K₀.load_timed K₀.loads K₀.read_timed hd K.decode_timed hq C.gram
      (repeat_gram Q F) _ _ fun s hs => K.decode_acts hs.card_le
    procedure := fun g => L.shield K₀.load K₀.read r (K.gate (play g))
    timed := fun g => L.shield_timed K₀.load_timed K₀.read_timed (K.gate_timed (hp g))
    realizes := fun g => L.shield_performs K₀.loads hd
      ((K.gate_acts (hp' g) (s := ∅) fun _ => by simp).performs (C.columns_gram _) (hgg g))
      (C.columns_gram _) (hgg g)
    repairSpread := fun _ => L.shield_spread K₀.load_timed K₀.loads K₀.read_timed hd
      K.recovery_timed hq C.gram C.gram _ _ fun s hs => K.corrects.acts hs.card_le
    gateSpread := fun _ g => L.shield_spread K₀.load_timed K₀.loads K₀.read_timed hd
      (K.gate_timed (hp g)) hq (C.columns_gram _) (hgg g) _ _ fun s hs => K.gate_acts (hp' g) hs
    rectangleSpread := fun h => absurd h (lt_irrefl 1) }

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
