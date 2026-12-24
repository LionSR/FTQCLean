/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Reservation
import FTQCLean.FT.AharonovBenOr.Computation.Supply.Hardware

/-!
# Threshold for a computation code of larger spread

Procedures with separate radii for input damage and faults, the library that contains the input
loader, and the recursive threshold with repeated inputs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## One charged fault and independent input and output radii
-/

section

variable {c : Code Q S} {Y : Space Q B A}

theorem scaled_cost (h : 0 < ℓ) (hn : n + b ≤ 1) : n * ℓ + b ≤ ℓ := by
  have ha := Nat.mul_le_mul_right ℓ hn
  rw [Nat.add_mul, one_mul] at ha
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h) _).trans ha

def Tile.scaled [Nonempty S] [Nonempty B]
    {u : Script G.clocked (grid A S) (grid B S)} (ht : u.Timed) (hl : 0 < ℓ)
    (h : ∀ {n}, n ≤ 1 → ∀ {M}, Branch u n M → blocks M ∈ rectangleSpace c ℓ (n * ℓ) Y) :
    Tile G.clocked c 1 Y ℓ := by
  refine ⟨u.ticks, padOutput u, pad_output_timed ht, trailing_ticks u, ?_⟩
  intro t n hn M hm
  cases t with
  | zero =>
    exact rectangleSpace.remove
      ((Nat.mul_le_mul_right ℓ hn).trans (one_mul ℓ).le) (h hn hm)
  | succ t =>
    obtain ⟨a, b, P, L, rfl, hp, hl', rfl⟩ := hm
    obtain ⟨w, H, rfl, hh, he⟩ := (parallel_runs _ B).split hl'
    rw [blocks_mul, he]
    exact trailing_writes (fun i => waits_limited t (hh i)) (scaled_cost hl hn)
      (h (by omega) hp)

def Tile.limit (v : Tile G c ℓ Y) (hl : 1 ≤ ℓ) : Tile G c 1 Y ℓ where
  duration := v.duration
  make := v.make
  timed := v.timed
  ticks := v.ticks
  protects t _ hn _ hm := v.protects t (hn.trans hl) hm

def Tile.finalTick (v : Tile G c 1 Y ℓ) : Tile G c 1 Y ℓ where
  duration := v.duration + 1
  make t := v.make (t + 1)
  timed t := v.timed _
  ticks t := by rw [v.ticks]; omega
  protects t := v.protects _

end

section

open Target

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

/-!
## Actual site damage after a charged preparation
-/

section

def startWide := h.prepare.wires (emptyInput S) (Panel.oneRow S)

theorem startWide_timed : h.startWide.Timed := h.prepareSpread.choose

local instance startEmpty : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

theorem startWide_step (hn : n ≤ 1) (hk : ℓ ≤ q)
    {Y : Space Q one start} (hg : loadWord (fun _ => W.blank) ∈ Y)
    {M : Act Q (grid one S) (grid start S)} (hm : Branch h.startWide n M) :
    blocks M ∈ rectangleSpace h.code ℓ (n * ℓ) Y := by
  obtain ⟨N, hN, rfl⟩ := hm
  let V := rectangleSpace h.code ℓ (n * ℓ) Y
  have hh := h.prepare_branch le_rfl
    ((Nat.mul_le_mul_right ℓ hn).trans (by simpa using hk)) hN
  refine Submodule.span_induction
    (p := fun R _ => blocks (rename (Panel.oneRow S) (emptyInput S) R) ∈ V)
    ?_ V.zero_mem (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a) hh
  rintro _ ⟨T, ht, rfl⟩
  exact Submodule.subset_span ⟨fun _ => 0, fun _ => T, _, fun i => isEmptyElim i,
    fun _ => ht, hg, one_blank T W.blank⟩

end

/-!
## Common duration for the entire supplied alphabet with larger spread
-/

section

variable (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)

local instance holdSlot : Nonempty one.Carrier := ⟨()⟩

def waitWide (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q) :
    Tile (alphabet W).clocked h.code 1
      (Submodule.span ℂ (Set.range (Alphabet.idle Q).op)) ℓ := by
  let _ := h.sites
  refine Tile.finalTick (Tile.scaled h.hold_timed h.positive ?_)
  intro n hn M hm
  exact h.hold_step hl hq (single_op_mem (1 : Act Q one one)) hn hm

def wideTiles (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q) :
    Recipes (alphabet W).clocked h.code 1 ℓ := by
  let _ := h.sites
  let _ := h.universal.fan_in
  have hk : ℓ ≤ q := (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq
  intro g
  rcases g with _ | (u | _ | _ | _)
  · exact h.waitWide hl hq
  · change Tile _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single u.val.val).op)) ℓ
    refine Tile.scaled (B := W.arity) (A := W.arity) (h.armed_timed u) h.positive ?_
    intro n hn M hm
    exact h.armed_step u hl hq (single_op_mem u.val.val) hn hm
  · exact h.waitWide hl hq
  · let x := loadWord (A := one) (Q := Q) (fun _ => W.blank)
    change Tile _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single x).op)) ℓ
    refine Tile.scaled (B := one) (A := start) h.startWide_timed h.positive ?_
    intro n hn M hm
    exact h.startWide_step hn hk (single_op_mem x) hm
  exact (h.discardTile hk).limit h.positive

theorem wide_tail (t : ℕ) : WaitTail ((h.wideTiles hl hq none).make t) := by
  let _ := h.sites
  exact tail_parallel (tail_delay (alphabet W) S t) one

def widePlan (hf : W.letters.Finite) (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q) :
    Prepared W h.code 1 ℓ :=
  let _ := clockedFinite hf
  Recipes.prepare (W := W) (h.wideTiles hl hq) (h.wide_tail hl hq)

end

/-!
## A decoder and damaged terminal symbols share one allowance
-/

theorem wide_reader {R : Reader (alphabet W).clocked S m} (hq : (ℓ + 1) * ℓ ≤ q)
    (hf : R.body.forget = h.decode) (hv : R.vote = Reader.voteRow S W.blank) :
    Consistent R h.code 1 ℓ := by
  let _ := h.universal.alphabet_size
  rintro a ha M hm _ ⟨T, ht, rfl⟩ x i hx y hy
  rw [Net.path_eq_span_histories _ _ R.once] at hm
  change (M * T) x ((oneBasis Q).symm i) ≠ 0 at hx
  let f : Act Q S S →ₗ[ℂ] ℂ :=
    { toFun := fun N => (N * T) x ((oneBasis Q).symm i)
      map_add' := fun _ _ => by rw [Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun _ _ => by rw [Matrix.smul_mul]; rfl }
  obtain ⟨_, ⟨d, j, rfl⟩, hj⟩ := contributing hm f hx
  have hn := scaled_cost h.positive ((R.shared a).trans ha)
  have hc : (R.body.fired a + ℓ) * ℓ + (R.damaged a).card ≤ q := by
    rw [add_mul, one_mul] at hq
    rw [Nat.add_mul]
    omega
  have hb := R.body.run_branch a d j
  rw [hf] at hb
  have hp := h.readSpread.input h.code.gram h.copies.channel hb
    (le_refl (R.body.fired a + ℓ)) (by omega) ht
  have he := copy_vote W.blank hp x ((oneBasis Q).symm i) hj y (R.damaged a)
    (fun s hs => hy s (by simpa [Reader.damaged] using hs)) (by have := h.margin; omega)
  rw [hv, he, Equiv.apply_symm_apply]

theorem wide_install (m : ℕ) (hq : (ℓ + 1) * ℓ ≤ q) :
    Consistent (Reader.install h.decode m h.readSpread.choose W.blank) h.code 1 ℓ := by
  apply h.wide_reader hq _ rfl
  change ((Script.place h.decode _).index (Reader.bodySlot h.decode m)).forget = _
  rw [Net.forget_index, Script.place_forget]

/-!
## A complete native book and reader from the larger-spread clause
-/

section

def wideAssemble (L : Prepared W h.code 1 ℓ) : NativeCompiler W S 1 := by
  let _ := h.sites
  let m := Reader.slots h.decode L.count
  have hm : L.count ≤ m := by unfold m Reader.slots; omega
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨m, L.time, L.width, L.matched hm,
    Reader.install h.decode L.count h.readSpread.choose W.blank,
    hs, L.time_pos, L.width_pos, L.schedule hm h.ports⟩

theorem wide_fit (L : Prepared W h.code 1 ℓ) (hq : (ℓ + 1) * ℓ ≤ q) :
    (h.wideAssemble L).Compatible h ℓ := by
  let _ := h.universal.alphabet_size
  have hm : L.count ≤ Reader.slots h.decode L.count := by unfold Reader.slots; omega
  have hk : ℓ ≤ q := (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq
  exact ⟨L.rule hm h.corrects h.range hk, h.wide_install L.count hq, L.aligned hm⟩

variable (hf : W.letters.Finite) (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)

def wide := h.wideAssemble (h.widePlan hf hl hq)

theorem wide_compatible : (h.wide hf hl hq).Compatible h ℓ :=
  h.wide_fit (h.widePlan hf hl hq) hq

end

/-!
## Selecting the supplied unit or larger-spread procedures
-/

section

def radiusPlan (hf : W.letters.Finite) (hq : (ℓ + 1) * ℓ ≤ q) :
    {D : NativeCompiler W S 1 // D.Compatible h ℓ} := by
  by_cases hl : ℓ = 1
  · subst ℓ
    have hu : 2 * 1 ≤ q := hq
    exact ⟨_, h.native_compatible hf hu⟩
  have hw : 1 < ℓ := by have := h.positive; omega
  exact ⟨_, h.wide_compatible hf hw hq⟩

variable (hf : W.letters.Finite) (hq : (ℓ + 1) * ℓ ≤ q)

def machine : NativeCompiler W S 1 := (h.radiusPlan hf hq).val

theorem machine_fits : (h.machine hf hq).Compatible h ℓ := (h.radiusPlan hf hq).property

theorem margin_radius (hq : (ℓ + 1) * ℓ ≤ q) (hl : 0 < ℓ) : ℓ + 1 ≤ q :=
  (Nat.le_mul_of_pos_right _ hl).trans hq

end

/-!
## From the supplied gates to a fixed physical circuit at the counted depth
-/

section

open PhysicalClock Entrance

variable (hf : W.letters.Finite) (hq : (ℓ + 1) * ℓ ≤ q)
    [Nonempty B] (u : Net (alphabet W).clocked J start B) (ht : u.Timed)

def radiusRun (ε : ℝ) : Execution W S B :=
  let _ := h.sites
  (h.machine hf hq).issue Nat.one_pos
    (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) ε

theorem radiusRun_level (ε : ℝ) :
    (h.radiusRun hf hq u ht ε).level = depth 1 (Release.volume u) (precision ε) := by
  change depth 1 (Release.volume (canonical u)) (precision ε) = _
  rw [Release.volume, canonical_length]
  rfl

theorem radiusRun_spec {ε : ℝ} (hε : 0 < ε) :
    let D := h.machine hf hq
    (h.radiusRun hf hq u ht ε).Simulates u D.budget D.rate ε := by
  let _ := h.sites
  exact ((h.machine hf hq).issue_simulates h (h.machine_fits hf hq) Nat.one_pos
    (margin_radius hq h.positive) (canonical u) (canonical_numbered u)
    ((canonical_timed u).mpr ht) hε).canonical

end

end Definition20

end

section

open Target PhysicalClock Entrance

section

variable {W : SetUp Q}

/-!
## Direct recursive threshold for a supplied computation code of positive spread
-/

/-- A physical implementation using the supplied code. One faulty location
can leave up to ℓ damaged sites in a good block. The radius assumption
is stronger than the arithmetic premise of Lemma 9 when ℓ exceeds one. -/
theorem Definition20.theorem12_13_radius
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : (ℓ + 1) * ℓ ≤ q) :
    ∃ (μ : ℝ) (C : Budget), 0 < μ ∧
    ∀ (J : Type) (B : Ports) [Nonempty B] (u : Net (alphabet W).clocked J start B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : Execution W S B,
      z.level = depth 1 (Release.volume u) (precision ε) ∧
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O)
        (η : ℝ), 0 ≤ η → η < μ →
      (∀ d : ∀ F, z.rows.Strategy F,
        let out := z.rows.sampled z.blank (f ∘ z.vote) η d
        IsProbDist out ∧ variation out (u.expected f) ≤ ε) ∧
      (∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
        let out := z.rows.net.noisy d.after (density z.blank) (f ∘ z.vote)
        IsProbDist out ∧ variation out (u.expected f) ≤ ε) := by
  let D := h.machine hf hq
  refine ⟨D.rate, D.budget, D.rate_pos, ?_⟩
  intro J B _ u ht ε hε
  have hs := h.radiusRun_spec hf hq u ht hε
  exact ⟨_, h.radiusRun_level hf hq u ht ε, hs.once, hs.timed, hs.cost,
    fun _ _ _ f _ => hs.experiments f D.rate_le⟩

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

/-!
## A single charge through damage to the repeated input and noisy loading
-/

section

variable (D : Control (alphabet W).clocked)

theorem radius_loader [Nonempty S] (m : ℕ) (hq : ℓ ≤ q) (hd : D.Acts h.code W.blank) :
    Loads (Reader.install (h.loader D) m (h.loader_time D) W.blank) h.code 1 ℓ := by
  refine Loads.install_loads (u := h.loader D) ?_ ?_
  · change ((Script.place (h.loader D) _).index (Reader.bodySlot (h.loader D) m)).forget = _
    rw [Net.forget_index, Script.place_forget]
  intro n s hn M hm x a hx
  exact h.loader_scaled D hd hq ((Nat.mul_le_mul_right ℓ hn).trans (one_mul ℓ).le) hm hx

end

/-!
## Widening the supplied code and input loader into a common slot register
-/

section

variable (D : Control (alphabet W).clocked) (hf : W.letters.Finite)
    (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)

def wideInputs : InputCompiler W S 1 := by
  let _ := h.sites
  let L := h.widePlan hf hl hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.decode b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨⟨m, L.time, L.width, L.matched hm, Reader.install h.decode b h.readSpread.choose W.blank,
    hs, L.time_pos, L.width_pos, L.schedule hm h.ports⟩,
    (Reader.install (h.loader D) L.count (h.loader_time D) W.blank).widen (widen hb)⟩

theorem wideInputs_verified (hd : D.Acts h.code W.blank) :
    (h.wideInputs D hf hl hq).Verified h ℓ := by
  let _ := h.universal.alphabet_size
  let _ := h.sites
  let L := h.widePlan hf hl hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.decode b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  have hk : ℓ ≤ q := (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq
  exact ⟨⟨L.rule hm h.corrects h.range hk, h.wide_install b hq, L.aligned hm⟩,
    (h.radius_loader D L.count hk hd).widen (widen hb)⟩

end

/-!
## A fixed repeated-input compiler, independent of the classical input and noise
-/

section

variable (D : Control (alphabet W).clocked) (hf : W.letters.Finite)
    (hq : (ℓ + 1) * ℓ ≤ q)

def radiusLibrary : InputCompiler W S 1 :=
  if hl : ℓ = 1 then
    (hl ▸ h : Definition20 (alphabet W) W S q 1).library D hf
      (show 2 * 1 ≤ q by simpa [hl] using hq)
  else
    h.wideInputs D hf (by have := h.positive; omega) hq

theorem radius_verified (hd : D.Acts h.code W.blank) :
    (h.radiusLibrary D hf hq).Verified h ℓ := by
  by_cases hl : ℓ = 1
  · subst ℓ
    rw [radiusLibrary, dite_eq_left rfl]
    exact h.library_verified D hf (show 2 * 1 ≤ q from hq) hd
  rw [radiusLibrary, dite_eq_right hl]
  exact h.wideInputs_verified D hf (by have := h.positive; omega) hq hd

end

end Definition20

end

/-!
## The charged repeated-input machine at its counted level
-/

section

variable {W : SetUp Q} {ε : ℝ}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ) (D : Control (alphabet W).clocked)
    (hf : W.letters.Finite) (hq : (ℓ + 1) * ℓ ≤ q)
    [Nonempty A] [Nonempty B] (u : Net (alphabet W).clocked J A B) (ht : u.Timed)

def external (ε : ℝ) : LoadedRun W S A B :=
  let _ := h.sites
  (h.radiusLibrary D hf hq).issue Nat.one_pos
    (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) ε

theorem external_level (ε : ℝ) :
    (h.external D hf hq u ht ε).level = depth 1 (volume u) (precision ε) := by
  change depth 1 (volume (canonical u)) (precision ε) = _
  rw [canonical_volume]

theorem external_spec (hd : D.Acts h.code W.blank) (hε : 0 < ε) :
    let Y := h.radiusLibrary D hf hq
    (h.external D hf hq u ht ε).Simulates u (Y.budget 0 0)
      (InputCompiler.copies W S 0 0) Y.rate ε := by
  let _ := h.sites
  intro Y
  have hn := canonical_numbered u
  have ht' := (canonical_timed u).mpr ht
  have hv := h.radius_verified D hf hq hd
  exact ⟨Y.issue_costed Nat.one_pos _ hn ht' hε (price_own u ε),
    (Y.issued_output Nat.one_pos _ hn ht' h hv (margin_radius hq h.positive) hε).canonical⟩

end Definition20

end

/-!
## Direct repeated-input threshold for positive spread
-/

section

variable {W : SetUp Q} {ε δ μ η : ℝ}

/-- The declared control is a fixed two-wire operation with a local
action on the encoded blank. The same schedule handles every basis input.
Copies supply the external input, without any quantum cloning step. -/
theorem Definition20.theorem12_13_external
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : (ℓ + 1) * ℓ ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank) :
    ∃ (μ : ℝ) (C : Budget) (E : Polylog), 0 < μ ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
      (u : Net (alphabet W).clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.level = depth 1 (volume u) (precision ε) ∧
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      (Fintype.card (region S z.level A) : ℝ) ≤ Fintype.card A * E.cost u.events.length ε ∧
      (Fintype.card (region S z.level B) : ℝ) ≤ Fintype.card B * E.cost u.events.length ε ∧
      ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O)
        (η : ℝ), 0 ≤ η → η < μ →
      (∀ d : ∀ F, z.rows.Strategy F,
        let out := z.rows.sampled (repetition S z.level x) (f ∘ z.vote) η d
        IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
      (∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
        let out := z.rows.net.noisy d.after (density (repetition S z.level x)) (f ∘ z.vote)
        IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  let Y := h.radiusLibrary D hf hq
  refine ⟨Y.rate, Y.budget 0 0, InputCompiler.copies W S 0 0, Y.rate_pos, ?_⟩
  intro J A B _ _ u ht ε hε
  have hs := h.external_spec D hf hq u ht hd hε
  exact ⟨_, h.external_level D hf hq u ht ε, hs.once, hs.timed, hs.cost,
    hs.registers A, hs.registers B, fun x _ _ _ f _ => hs.experiments x f Y.rate_le⟩

end

end

/-!
## Universal physical threshold from a supplied code with positive spread
-/

section

open PhysicalClock Entrance Target

variable {W : SetUp Q} {E : Ports} {V : Alphabet T}

attribute [local irreducible] SignedClock.limit

/-- The target hardware may use a different local dimension and a
different universal family from the computation code. Hardware receives
literal copies of the input letters. One execution and one ballot are
shared across all inputs, reports and noise experiments. -/
theorem Definition20.theorem14_radius
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : (ℓ + 1) * ℓ ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank)
    (V : Alphabet T) (hw : V.UniversalFamily) :
    let Y := h.radiusLibrary D hf hq
    ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q)) (μ : ℝ), 0 < μ ∧
      ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A T)) Q) (grid (region S r (grid B T)) Q)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        (Fintype.card (grid (region S r (grid A T)) Q) : ℝ) ≤
          Fintype.card A * E.cost u.events.length ε ∧
        (Fintype.card (grid (region S r (grid B T)) Q) : ℝ) ≤
          Fintype.card B * E.cost u.events.length ε ∧
        ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
          let x' := Entrance.copies S T Q r x
          let f' := f ∘ a.read ∘ Y.reader.ballot r (grid B T) ∘ g.read
          (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
            (∀ i, p.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.Strategy F,
            let out := z.law x' f' p d
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
          (∀ η : ℝ, 0 ≤ η → η < μ →
            ∀ d : PostGate V I, d.Within η →
            let out := z.net.noisy d.after (density x') f'
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  intro Y
  obtain ⟨g, a, μ, hp, hall⟩ :=
    Y.hardware h (h.radius_verified D hf hq hd)
      (Definition20.margin_radius hq h.positive) V hw.dimension hw.complete
  refine ⟨g, a, μ, hp, fun b => ?_⟩
  obtain ⟨C, E, hr⟩ := hall b
  refine ⟨C, E, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hn, ht', hc, hi, ho, hz⟩ := hr K hk J A B u ht ε he
  refine ⟨r, I, z, hn, ht', hc, hi, ho, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hl⟩ := hz x O f
  exact ⟨fun _ _ p => hs.recorded p, fun _ => hl.physical⟩

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
