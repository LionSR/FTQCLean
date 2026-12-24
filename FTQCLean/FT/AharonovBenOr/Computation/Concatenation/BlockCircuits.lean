/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.CircuitRows

/-!
# Circuits for a block code that are exact without faults

For a block code we consider a recovery that corrects a number of errors, circuits that encode and
decode one letter, and a circuit that copies a letter onto all sites of a block. No condition
concerns faults inside these circuits: `BlockCircuits`. We build from them exact circuits for the
procedures of a computation code, which decode the blocks, act on the letters and encode them again.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D F S X Y : Ports} {G : Alphabet Q} {n q : ℕ}

/-! ### Circuits with the same channel -/

/-- The correction clause depends only on the channel. -/
theorem Corrects.transfer {c : Code Q S} {q : ℕ} {H : Alphabet Q} {u : Script G S S}
    {v : Script H S S}
    (h : Corrects c q u) (he : v.ideal.map = u.ideal.map) : Corrects c q v := by
  unfold Corrects at h ⊢
  rwa [he]

/-- The range clause depends only on the channel. -/
theorem RecoveryRange.transfer {c : Code Q S} {H : Alphabet Q} {u : Script G S S}
    {v : Script H S S}
    (h : RecoveryRange c u) (he : v.ideal.map = u.ideal.map) : RecoveryRange c v := by
  unfold RecoveryRange at h ⊢
  rwa [he]

/-- The action on encoded operators depends only on the channel. -/
theorem Performs.transfer {E : Act Q A X} {V : Act Q B X} {H : Alphabet Q} {u : Script G A B}
    {v : Script H A B}
    (h : Performs u E V) (he : v.ideal.map = u.ideal.map) : Performs v E V := by
  unfold Performs at h ⊢
  rwa [he]

/-! ### Damage and clean paths -/

theorem acts_of_branch {u : Script G A B} {δ : A → Bool} {E : Act Q A X} {V : Act Q B X}
    (h : ∀ M, Branch u 0 M → ∀ N : A → Mat Q Q, Allows Scalar δ N →
      M * (bank N * E) ∈ Submodule.span ℂ {V}) : Acts u δ E V := by
  intro M hM N hN
  refine span_between (fun N hN => ?_) hN
  obtain ⟨N, hN, rfl⟩ := hN
  rw [Matrix.mul_assoc, ← Matrix.one_mul (M * _), ← Matrix.mul_assoc]
  refine span_between ?_ (Net.path_clean_le _ hM)
  rintro _ ⟨i, rfl⟩
  rw [Matrix.one_mul]
  exact h _ (ideal_branch u i) N hN

theorem Acts.branch {u : Script G A B} {δ : A → Bool} {E : Act Q A X} {V : Act Q B X}
    (h : Acts u δ E V) {M : Act Q B A} (hM : Branch u 0 M) {N : A → Mat Q Q}
    (hN : Allows Scalar δ N) : M * (bank N * E) ∈ Submodule.span ℂ {V} := by
  obtain ⟨i, rfl⟩ := clean_branch hM
  rw [← Matrix.mul_assoc]
  exact h _ (u.ideal_mem i) _ (hurt_bank hN)

/-- Damage of at most `k` sites of a code word. -/
theorem bank_sector (c : Code Q S) {s : Finset S} (hs : s.card ≤ n) {N : S → Mat Q Q}
    (hN : Allows Scalar (fun a => decide (a ∈ s)) N) : bank N * c.embed ∈ sector c n := by
  classical
  have h (a : S) : ∃ (z : ℂ) (L : Mat Q Q), N a = z • L ∧ (a ∉ s → L = 1) := by
    by_cases ha : a ∈ s
    · exact ⟨1, N a, (one_smul _ _).symm, fun h => absurd ha h⟩
    obtain ⟨z, hz⟩ := hN a (decide_eq_false ha)
    exact ⟨z, 1, hz, fun _ => rfl⟩
  choose z L hL h1 using h
  have he : bank N = (∏ a, z a) • bank L := by
    rw [show N = fun a => z a • L a from funext hL]
    ext x y
    exact prod_mul_distrib
  rw [he, Matrix.smul_mul]
  exact Submodule.smul_mem _ _ (supported_sector c hs (product_support h1))

/-- A recovery without faults removes damage of at most `q` sites. -/
theorem Corrects.acts [Nonempty Q] {c : Code Q S} {v : Script G S S} (hc : Corrects c q v)
    {s : Finset S} (hs : s.card ≤ q) : Acts v (fun a => decide (a ∈ s)) c.embed c.embed :=
  acts_of_branch fun _ hM _ hN => Submodule.mem_span_singleton.mpr
    ((hc.restored le_rfl hM (bank_sector c hs hN)).imp fun _ hz => hz.symm)

/-- The same exact circuit on every row. -/
theorem onRows_acts [Nonempty A] {u : Script G F C} {δ : grid A F → Bool} {E : Act Q F X}
    {V : Act Q C X} (h : ∀ a, Acts u (fun x => δ (a, x)) E V) :
    Acts (onRows u A) δ (tensorRows fun _ => E) (tensorRows fun _ => V) := by
  refine acts_of_branch fun M hM N hN => ?_
  obtain ⟨w, H, hw, hH, rfl⟩ := onRows_split hM
  have h0 (a) : w a = 0 := (sum_eq_zero_iff.mp hw) a (mem_univ a)
  have h₁ (a : A) : ∃ z : ℂ, H a * (bank (fun x => N (a, x)) * E) = z • V :=
    (Submodule.mem_span_singleton.mp ((h a).branch (h0 a ▸ hH a) (N := fun x => N (a, x))
      fun x hx => hN (a, x) hx)).imp fun _ hz => hz.symm
  choose z hz using h₁
  have he : bank N = tensorRows fun a => bank fun x => N (a, x) :=
    (tensorRows_bank fun a x => N (a, x)).symm
  rw [he, tensorRows_mul, tensorRows_mul, funext hz]
  refine Submodule.mem_span_singleton.mpr ⟨∏ a, z a, ?_⟩
  ext x y
  exact prod_mul_distrib.symm

theorem tensorRows_gram {T : Act Q F C} (hT : Tᴴ * T = 1) :
    (tensorRows (A := A) fun _ => T)ᴴ * tensorRows (A := A) (fun _ => T) = 1 := by
  have h : (tensorRows (A := A) fun _ => T)ᴴ = tensorRows fun _ => Tᴴ := by
    ext x y
    exact star_prod _ _
  rw [h, tensorRows_mul, funext fun _ => hT]
  refine (congrArg tensorRows (funext fun _ => bank_one.symm)).trans
    ((tensorRows_bank fun _ _ => 1).trans bank_one)

/-! ### Rewiring -/

theorem Acts.wires {u : Script G A B} {δ : A → Bool} {E : Act Q A X} {V : Act Q B X}
    (h : Acts u δ E V) (i : C ≃ A) (o : D ≃ B) (e : Y ≃ X) :
    Acts (u.wires i o) (δ ∘ i) (rename i e E) (rename o e V) := by
  refine acts_of_branch fun M hM N hN => ?_
  obtain ⟨M, hM, rfl⟩ := hM
  have hN' : Allows Scalar δ (N ∘ i.symm) := fun a ha => hN _ (by
    change δ (i (i.symm a)) = false
    rwa [Equiv.apply_symm_apply])
  have he : bank N = rename i i (bank (N ∘ i.symm)) := by
    rw [rename_bank]
    exact congrArg bank (funext fun a => congrArg N (i.symm_apply_apply a).symm)
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (h.branch hM hN')
  rw [he, rename_mul, rename_mul, ← hz]
  exact Submodule.mem_span_singleton.mpr ⟨z, rfl⟩

/-! ### The circuits of a block code -/

/-- Circuits for a block code that are exact without faults: a recovery for errors on `q` sites,
and circuits that encode, decode and copy one letter. -/
structure BlockCircuits (G : Alphabet Q) (c : Code Q F) (q : ℕ) where
  recovery : Script G F F
  recovery_timed : recovery.Timed
  corrects : Corrects c q recovery
  range : RecoveryRange c recovery
  load : Script G one F
  load_timed : load.Timed
  loads : Performs load (1 : Act Q one one) c.embed
  unload : Script G F one
  unload_timed : unload.Timed
  unloads : Performs unload c.embed (1 : Act Q one one)
  fan : Script G one F
  fan_timed : fan.Timed
  fans : Performs fan (1 : Act Q one one) (Code.repeat Q F)

/-- Exact implementations of the gates turn circuits for a code over one alphabet into circuits over
another. -/
def BlockCircuits.implement {H : Alphabet Q} {c : Code Q F} {s t w : ℕ} (K : BlockCircuits G c q)
    {L : Implementation G H s} (hL : L.Exact) (hl : L.Fits t w) : BlockCircuits H c q where
  recovery := L.script K.recovery
  recovery_timed := hl.script_timed K.recovery_timed
  corrects := K.corrects.transfer (hL.script_ideal _)
  range := K.range.transfer (hL.script_ideal _)
  load := L.script K.load
  load_timed := hl.script_timed K.load_timed
  loads := K.loads.transfer (hL.script_ideal _)
  unload := L.script K.unload
  unload_timed := hl.script_timed K.unload_timed
  unloads := K.unloads.transfer (hL.script_ideal _)
  fan := L.script K.fan
  fan_timed := hl.script_timed K.fan_timed
  fans := K.fans.transfer (hL.script_ideal _)

namespace BlockCircuits

variable {c : Code Q F} (K : BlockCircuits G c q)

/-- Correct a block and decode it. -/
def read : Script G F one := K.recovery.thenDo K.unload

theorem read_timed : K.read.Timed := ⟨K.recovery_timed, K.unload_timed⟩

theorem read_acts [Nonempty Q] {s : Finset F} (hs : s.card ≤ q) :
    Acts K.read (fun a => decide (a ∈ s)) c.embed (1 : Act Q one one) :=
  (K.corrects.acts hs).thenDo K.unloads.acts

/-- Without faults the reading is the logical action of the recovery. -/
theorem read_logical [Nonempty Q] {M : Act Q one F} (hM : Branch K.read 0 M) :
    M ∈ Submodule.span ℂ (Set.range (logical c K.recovery).op) := by
  obtain ⟨a, b, X, Y, hab, hX, hY, rfl⟩ := hM
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab
  obtain ⟨i, rfl⟩ := clean_branch hX
  have h := K.unloads.acts.branch hY (N := fun _ => 1) fun _ _ => ⟨1, (one_smul _ _).symm⟩
  rw [bank_one, Matrix.one_mul] at h
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp h
  rw [K.range.logical_eq i, ← Matrix.mul_assoc, ← hz, Matrix.smul_mul, Matrix.one_mul]
  exact Submodule.smul_mem _ z (Submodule.subset_span ⟨i, rfl⟩)

/-- Decode a block and copy its letter onto all sites, without a correction. -/
def copy : Script G F F := K.unload.thenDo K.fan

theorem copy_timed : K.copy.Timed := ⟨K.unload_timed, K.fan_timed⟩

/-- Without faults `copy` sends the encoded letter `a` to `|a, a, …, a⟩` coherently. -/
theorem copy_performs : Performs K.copy c.embed (Code.repeat Q F) := fun M =>
  (KrausFamily.map_comp _ _ _).trans ((congrArg _ (K.unloads M)).trans (K.fans M))

/-- Correct a block and copy its letter onto all sites. -/
def decode : Script G F F := K.read.thenDo K.fan

theorem decode_timed : K.decode.Timed := ⟨K.read_timed, K.fan_timed⟩

theorem decode_acts [Nonempty Q] {s : Finset F} (hs : s.card ≤ q) :
    Acts K.decode (fun a => decide (a ∈ s)) c.embed (Code.repeat Q F) :=
  (K.read_acts hs).thenDo K.fans.acts

/-- Correct and decode all blocks, act on their letters and encode them again. -/
def gate [Nonempty A] (u : Script G A A) : Script G (grid A F) (grid A F) :=
  (((onRows K.read A).wires (Equiv.refl _) (withOne A)).thenDo u).thenDo
    ((onRows K.load A).wires (withOne A) (Equiv.refl _))

theorem gate_timed [Nonempty A] {u : Script G A A} (hu : u.Timed) : (K.gate u).Timed :=
  ⟨⟨onRows_timed K.read_timed A, hu⟩, onRows_timed K.load_timed A⟩

/-- The circuit acts as `u` on the letters, also if up to `q` sites of each block are damaged. -/
theorem gate_acts [Nonempty Q] [Nonempty A] {u : Script G A A} {V : Act Q A A}
    (hu : Performs u (1 : Act Q A A) V) {s : Finset (grid A F)}
    (hs : Limited (blocksOf A F) q s) :
    Acts (K.gate u) (fun a => decide (a ∈ s)) (c.columns A) (c.columns A * V) := by
  classical
  have h1 : rename (withOne A) (withOne A) (tensorRows fun _ => (1 : Act Q one one)) =
      (1 : Act Q A A) := by
    rw [show (tensorRows fun _ : A => (1 : Act Q one one)) = 1 from
      (congrArg tensorRows (funext fun _ => bank_one.symm)).trans
        ((tensorRows_bank fun _ _ => 1).trans bank_one)]
    exact Matrix.submatrix_one_equiv _
  have hr : Acts ((onRows K.read A).wires (Equiv.refl _) (withOne A)) (fun a => decide (a ∈ s))
      (c.columns A) (1 : Act Q A A) := by
    have h := (onRows_acts (A := A) (δ := fun a => decide (a ∈ s)) (u := K.read) (E := c.embed)
      (V := (1 : Act Q one one)) fun a => ?_).wires (Equiv.refl _) (withOne A) (withOne A)
    · rw [h1] at h
      exact h
    let t : Finset F := univ.filter fun x => (a, x) ∈ s
    have ht : t.card ≤ q := by
      refine le_trans ?_ (hs a)
      rw [← card_map ⟨fun x : F => ((a, x) : grid A F), fun x y h => congrArg Prod.snd h⟩]
      refine card_le_card fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact (@mem_filter _ _ (_) _ _).mpr ⟨(@mem_filter _ _ (_) _ _).mp hy |>.2, rfl⟩
    intro M hM N hN
    refine K.read_acts ht M hM N (hurt_mono (fun x hx => decide_eq_true ?_) hN)
    refine mem_filter.mpr ⟨mem_univ x, ?_⟩
    exact @of_decide_eq_true _ (_) hx
  have hl : Acts ((onRows K.load A).wires (withOne A) (Equiv.refl _)) (fun _ => false)
      (1 : Act Q A A) (c.columns A) := by
    have h := (onRows_acts (A := A) (δ := fun _ => false) (u := K.load)
      (E := (1 : Act Q one one)) (V := c.embed) fun a => K.loads.acts).wires (withOne A)
        (Equiv.refl _) (withOne A)
    rw [h1] at h
    exact h
  have h₂ := hl.right V
  rw [Matrix.one_mul] at h₂
  exact (hr.thenDo hu.acts).thenDo h₂

end BlockCircuits

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
