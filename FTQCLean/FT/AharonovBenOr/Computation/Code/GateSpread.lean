/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Correction

/-!
# Gate procedures on damaged and correlated blocks

Spread of a scheduled gate on several encoded blocks entangled with a reference system, and the gate
rectangle for incoming blocks with errors.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## The common block boundary and the actual logical encoding
-/

section

def outputBlock (T : Act Q S one) : Mat (words S Q) Q :=
  T.submatrix (Equiv.refl _) (oneBasis Q).symm

def inputBlock (L : Act Q one S) : Mat Q (words S Q) :=
  L.submatrix (oneBasis Q).symm (Equiv.refl _)

theorem block_pair (L : Act Q one S) (T : Act Q S one) :
    inputBlock L * outputBlock T =
    (L * T).submatrix (oneBasis Q).symm (oneBasis Q).symm :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

theorem block_product (T : Act Q S one) (L : Act Q one S) :
    outputBlock T * inputBlock L = T * L :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

def cut (c : Code Q S) (k : ℕ) : Boundary Q (words S Q) where
  read L := ∃ R, Reads c k R ∧ L = inputBlock R
  write T := ∃ H, H ∈ sector c k ∧ T = outputBlock H
  pair := by
    rintro _ _ ⟨L, hl, rfl⟩ ⟨T, ht, rfl⟩
    obtain ⟨a, ha⟩ := hl T ht
    refine ⟨a, ?_⟩
    rw [block_pair, ha]
    ext i j
    simp [Matrix.one_apply]

variable (c : Code Q S)

theorem Code.block_gram : (outputBlock c.embed)ᴴ * outputBlock c.embed = 1 := by
  change inputBlock c.embedᴴ * outputBlock c.embed = _
  rw [block_pair, c.gram, Matrix.submatrix_one_equiv]

theorem Code.columns_gram (A : Ports) : (c.columns A)ᴴ * c.columns A = 1 := by
  let T := outputBlock c.embed
  let E := bank (fun _ : A => T)
  have h : Eᴴ * E = 1 := by
    unfold E T bank
    rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul, c.block_gram,
        Matrix.piKronecker_one]
  change (E.submatrix (collect A S Q) id)ᴴ * E.submatrix (collect A S Q) id = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h, Matrix.submatrix_id_id]

end

/-!
## Regrouping the actual sites before and after a procedure
-/

def groupOutputs (M : Act Q (grid A S) B) : Matrix (Wire A (words S Q)) (Wire B Q) ℂ :=
  M.submatrix (collect A S Q).symm id

def flattenOutputs (M : Matrix (Wire A (words S Q)) (Wire B Q) ℂ) : Act Q (grid A S) B :=
  M.submatrix (collect A S Q) id

theorem flat_group (M : Act Q (grid A S) B) : flattenOutputs (groupOutputs M) = M := by
  ext
  simp [groupOutputs, flattenOutputs]

theorem group_mul (M : Act Q (grid A S) (grid B S)) (N : Act Q (grid B S) C) :
    groupOutputs (M * N) = blocks M * groupOutputs N :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem group_right (M : Act Q (grid A S) B) (N : Act Q B C) :
    groupOutputs (M * N) = groupOutputs M * N :=
  (Matrix.submatrix_mul_equiv M N _ (Equiv.refl _) _).symm

theorem group_columns (c : Code Q S) (A : Ports) :
    groupOutputs (c.columns A) = bank (fun _ : A => outputBlock c.embed) := by
  ext
  simp [Code.columns, groupOutputs, outputBlock]

def onRow (L : grid A S → Mat Q Q) (i : A) : Mat (words S Q) (words S Q) :=
  bank (fun j : S => L (i, j))

theorem group_bank (L : grid A S → Mat Q Q) :
    blocks (bank L) = bank (onRow L) := by
  ext x y
  exact Fintype.prod_prod_type
    (fun i : A × S => L i (x i.1 i.2) (y i.1 i.2))

theorem group_error (c : Code Q S) (L : grid A S → Mat Q Q) :
    groupOutputs (bank L * c.columns A) =
      bank (fun i => onRow L i * outputBlock c.embed) := by
  rw [group_mul, group_bank, group_columns, bank_mul]

/-!
## Arbitrary supported input operators belong to the derived block sector
-/

theorem supported_sector (c : Code Q S) {s : Finset S} (hs : s.card ≤ k)
    {M : Act Q S S} (hm : ManyBody.IsSupportedOn (X := fun _ : S => Q) M s) :
    M * c.embed ∈ sector c k := by
  let L : Act Q S S →ₗ[ℂ] Act Q S one :=
    { toFun := fun N => N * c.embed
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun a N => Matrix.smul_mul a N _ }
  change M ∈ (sector c k).comap L
  refine Matrix.IsSupportedOn.mem_of_place_single_mem (fun d b => ?_) hm
  change (show Act Q S S from
    ManyBody.place (X := fun _ : S => Q) s (Matrix.single d b 1)) * c.embed ∈ sector c k
  have he : (show Act Q S S from
      ManyBody.place (X := fun _ : S => Q) s (Matrix.single d b 1)) = (overwrite s d).op (b, ()) :=
    (placed_unit s d b).symm.trans (overwrite_patch s d b).symm
  rw [he, overwrite_action]
  exact patch_mem c hs d b

theorem product_write (c : Code Q S) {s : Finset S} (hs : s.card ≤ k)
    {L : S → Mat Q Q} (hl : ∀ i ∉ s, L i = 1) :
    (cut c k).write ((show Mat (words S Q) (words S Q) from bank L) * outputBlock c.embed) := by
  refine ⟨bank L * c.embed, supported_sector c hs (product_support hl), ?_⟩
  exact Matrix.submatrix_mul_equiv (bank L) c.embed (Equiv.refl _) (Equiv.refl _)
    (oneBasis Q).symm

/-!
## Charging the output error of each block separately
-/

def rowSet (s : Finset (grid A S)) (i : A) : Finset S :=
  univ.filter (fun j : S => (show grid A S from (i, j)) ∈ s)

theorem row_mem {s : Finset (grid A S)} {i : A} {j : S} :
    j ∈ rowSet s i ↔ (i, j) ∈ s := by
  rw [rowSet, mem_filter, and_iff_right (mem_univ _)]
  rfl

theorem Limited.row {s : Finset (grid A S)} (h : Limited (blocksOf A S) k s)
    (i : A) : (rowSet s i).card ≤ k := by
  have aux (p : grid A S → Prop) [DecidablePred p] (hp : ∀ j : S, p (i, j)) :
      (rowSet s i).card ≤ (s.filter p).card := by
    refine card_le_card_of_injOn (fun j => (i, j)) ?_ ?_
    · exact fun j hj => mem_filter.mpr ⟨row_mem.mp hj, hp j⟩
    intro j _ l _ he
    exact congrArg Prod.snd he
  exact (@aux (fun j => blocksOf A S j = i) (fun _ => Classical.propDecidable _)
    (fun _ => rfl)).trans (h i)

theorem factors_write (c : Code Q S) {s : Finset (grid A S)}
    (h : Limited (blocksOf A S) k s) (d b : BadPart Q s) (i : A) :
    (cut c k).write (onRow (factors s d b) i * outputBlock c.embed) := by
  refine product_write c (h.row i) (L := fun j => factors s d b (i, j)) ?_
  intro j hj
  exact factors_off s d b _ (fun he => hj (row_mem.mpr he))

theorem grouped_neighborhood (c : Code Q S) {E : Act Q B A} {Y : Space Q B A}
    (he : E ∈ Y) {M : Act Q (grid B S) A}
    (hm : M ∈ neighborhood (blocksOf B S) k (KrausFamily.single (c.columns B * E))) :
    groupOutputs M ∈ (cut c k).sent Y := by
  let V := (cut c k).sent Y
  refine Submodule.span_induction (p := fun H _ => groupOutputs H ∈ V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨s, hs, d, b, _, rfl⟩
    rw [KrausFamily.single_op, patch_factor, ← Matrix.mul_assoc, group_right, group_error]
    exact Submodule.subset_span ⟨_, _, factors_write c hs d b, he, rfl⟩
  · exact V.zero_mem
  · exact fun _ _ _ _ => V.add_mem
  exact fun a _ _ => V.smul_mem a

/-!
## Joint block inputs with a total weight bound
-/

def localInputs (c : Code Q S) (n : ℕ) : Set (Mat (words S Q) Q) :=
  {T | ∃ (w : S → ℕ) (L : S → Mat Q Q), (∑ j, w j) ≤ n ∧
    (∀ j, w j = 0 → L j = 1) ∧ T =
      (show Mat (words S Q) (words S Q) from bank L) * outputBlock c.embed}

theorem localized {c : Code Q S} {T : Act Q S one} (ht : T ∈ sector c n) :
    outputBlock T ∈ Submodule.span ℂ (localInputs c n) := by
  let V := Submodule.span ℂ (localInputs c n)
  refine Submodule.span_induction (p := fun P _ => outputBlock P ∈ V) ?_ V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a) ht
  rintro _ ⟨s, hs, d, b, _, rfl⟩
  rw [KrausFamily.single_op, patch_factor]
  refine Submodule.subset_span ⟨expense s, factors s d b, ?_,
    fun j hj => factors_off _ _ _ _ (expense_zero hj), ?_⟩
  · rw [expense_sum]
    exact Limited.card hs
  exact (Matrix.submatrix_mul_equiv (bank (factors s d b)) c.embed
    (Equiv.refl _) (Equiv.refl _) (oneBasis Q).symm).symm

theorem total_weight {v : A → S → ℕ} {w : A → ℕ} (h : ∀ i, ∑ j, v i j ≤ w i) :
    ∑ x : grid A S, v x.1 x.2 ≤ ∑ i, w i :=
  le_trans (Fintype.sum_prod_type (fun x : A × S => v x.1 x.2)).le
    (sum_le_sum (fun i _ => h i))

theorem local_to_grid {c : Code Q S} {w : A → ℕ} {T : A → Mat (words S Q) Q}
    (ht : ∀ i, T i ∈ localInputs c (w i)) :
    ∃ (v : grid A S → ℕ) (L : grid A S → Mat Q Q), (∑ j, v j) ≤ ∑ i, w i ∧
      (∀ j, v j = 0 → L j = 1) ∧ bank T = groupOutputs (bank L * c.columns A) := by
  choose v L hv hl e using ht
  refine ⟨fun x => v x.1 x.2, fun x => L x.1 x.2, total_weight hv, fun x => hl x.1 x.2, ?_⟩
  rw [group_error, funext e]
  rfl

/-!
## Spread for several encoded blocks entangled with an arbitrary reference

The weight in this lemma is a sum over input blocks. It will be paid
by the actual faults in the leading correction procedures.
-/

section

variable {c : Code Q S}

theorem Spread.columns [Nonempty Q] {u : Script G (grid A S) (grid B S)}
    (h : Spread q ℓ (blocksOf A S) (blocksOf B S) (c.columns A) u)
    {E : Act Q B A} {Y : Space Q B A} (he : E ∈ Y)
    (hu : Performs u (c.columns A) (c.columns B * E))
    {M : Act Q (grid B S) (grid A S)} (hm : Branch u n M)
    {w : A → ℕ} {R : A → Act Q S one} (hr : ∀ i, R i ∈ sector c (w i))
    (hw : n + ∑ i, w i ≤ b) (hb : b * ℓ ≤ q) :
    blocks M * bank (fun i => outputBlock (R i)) ∈ (cut c (b * ℓ)).sent Y := by
  let V := (cut c (b * ℓ)).sent Y
  have hh := bank_span (D := fun i => localInputs c (w i)) (fun i => localized (hr i))
  refine Submodule.span_induction (p := fun N _ => blocks M * N ∈ V) ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨T, ht, rfl⟩
    obtain ⟨v, L, hv, hl, e⟩ := local_to_grid ht
    rw [e, ← group_mul]
    exact grouped_neighborhood c he
      (h.banked (c.columns_gram A) hu.channel hm L v hl
        ((Nat.add_le_add_left hv n).trans hw) hb)
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem a hx

theorem through_sent {Y : Space Q B A}
    {M : Matrix (Wire B (words S Q)) (Wire A Q) ℂ} (hm : M ∈ (cut c k).sent Y)
    {L : A → Act Q one S} (hl : ∀ i, Reads c k (L i)) :
    M * bank (fun i => inputBlock (L i)) ∈ (cut c k).through (Clean A) (Clean B) Y := by
  let V := (cut c k).through (Clean A) (Clean B) Y
  refine Submodule.span_induction
    (p := fun T _ => T * bank (fun i => inputBlock (L i)) ∈ V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨R, G, hr, hg, rfl⟩
    exact (cut c k).factor (Allows.clean (fun i => ⟨_, hl i, rfl⟩)) (Allows.clean hr) hg
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.smul_mul]
  exact V.smul_mem a hx

end

section

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

/-!
## A unit-spread gate rectangle with arbitrary incoming blocks

The compiler spends r extra recovery passes to get a comparison that
is valid on the whole input space, even along a bad adjacent rectangle.
-/

def guarded (r : ℕ) (g : W.letters) :=
  rectangle (passes h.recovery r) (h.procedure g) h.universal.fan_in

theorem parallel_reset (r : ℕ) (A : Ports) [Nonempty A]
    (hn : n ≤ r) (hk : k + n ≤ q) {M : Act Q (grid A S) (grid A S)}
    (hm : Branch (parallelRecovery (passes h.recovery r) A) n M) :
    ∃ (w : A → ℕ) (L : A → Act Q one S) (T : A → Act Q S one),
      (∑ i, w i) = n ∧ (∀ i, Reads h.code k (L i)) ∧ (∀ i, T i ∈ sector h.code (w i)) ∧
      blocks M = bank (fun i => outputBlock (T i)) * bank (fun i => inputBlock (L i)) := by
  let _ := h.universal.alphabet_size
  obtain ⟨w, H, rfl, hh, he⟩ := (parallel_runs _ A).split hm
  have lt : ∀ i, w i ≤ ∑ j, w j :=
    fun i => single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  choose L T hl ht e using fun i => h.noisy_reset ((lt i).trans hn)
    ((Nat.add_le_add_left (lt i) k).trans hk) (hh i)
  refine ⟨w, L, T, rfl, hl, ht, ?_⟩
  rw [he, bank_mul, funext e]
  exact congrArg (bank (A := A) (Q := words S Q) (X := words S Q))
    (funext fun i => (block_product _ _).symm)

theorem gate_branch (g : W.letters) (hr : k ≤ r) (hq : 2 * k ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) (hn : n ≤ k)
    {M : Act Q (grid W.arity S) (grid W.arity S)} (hm : Branch (h.guarded r g) n M) :
    blocks M ∈ (cut h.code k).through (Clean W.arity) (Clean W.arity) Y := by
  let _ := h.universal.alphabet_size
  let _ := h.universal.fan_in
  obtain ⟨a, b, P, R, rfl, hp, hr', rfl⟩ := hm
  obtain ⟨w, L, T, he, hl, ht, hv⟩ :=
    h.parallel_reset r W.arity (k := k) (n := a) (by omega) (by omega) hp
  rw [blocks_mul, hv, ← Matrix.mul_assoc]
  refine through_sent ?_ hl
  have hy := (h.gateSpread rfl g).columns hg (h.realizes g) hr' ht
    (show b + ∑ i, w i ≤ k by omega) (by omega)
  rwa [mul_one] at hy

/-!
## Gate handoff for physical row faults, with measured circuit resources
-/

theorem guarded_timed (r : ℕ) (g : W.letters) : (h.guarded r g).Timed := by
  let _ := h.universal.fan_in
  exact ⟨parallel_timed (passes_timed h.repairTime r) W.arity, h.timed g⟩

theorem guarded_size (r : ℕ) (g : W.letters) :
    (h.guarded r g).events.length =
      Fintype.card W.arity * ((r + 1) * h.recovery.events.length) +
        (h.procedure g).events.length := by
  let _ := h.universal.fan_in
  rw [guarded, rectangle, Net.events, List.length_append, (parallel_runs _ _).size, passes_size]

theorem guarded_time (r : ℕ) (g : W.letters) :
    (h.guarded r g).ticks = (r + 1) * h.recovery.ticks + (h.procedure g).ticks := by
  rw [guarded, rectangle, Net.ticks, parallel_time, passes_time]

theorem guarded_space (r : ℕ) (g : W.letters) :
    (h.guarded r g).space = max (Fintype.card W.arity * h.recovery.space)
      (h.procedure g).space := by
  rw [guarded, rectangle, Net.space, parallel_space, passes_space]

def gateRows (r : ℕ) (g : W.letters) := schedule (h.guarded r g) (h.guarded_timed r g)

theorem physical_gate (g : W.letters) (hr : k ≤ r) (hq : 2 * k ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) :
    let z := h.gateRows r g
    ∀ (F : Finset z.net.Live), F.card ≤ k →
    ∀ (d : z.Fault F) (i : (z.operate (z.flags F) d).Index),
      blocks ((z.operate (z.flags F) d).op i) ∈
        (cut h.code k).through (Clean W.arity) (Clean W.arity) Y := by
  intro z F hn d i
  let V := (cut h.code k).through (Clean W.arity) (Clean W.arity) Y
  refine Submodule.span_induction (p := fun M _ => blocks M ∈ V)
    (fun _ hm => h.gate_branch g hr hq hg hn hm) V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a)
    (operated_branch _ (h.guarded_timed r g) F d i)

end Definition20

end

section

variable {c : Code Q S} {u : Script G S S}

/-!
## Comparison channels for the block boundary

The decoder is quantum. There is no premise that a logical letter
can be read directly from an encoded computational basis string.
-/

def useBlock (c : Code Q S) (u : Script G S S) : KrausFamily (words S Q) Q :=
  (logical c u).reindex (Equiv.refl _) (oneBasis Q).symm

def compareBlocks (c : Code Q S) (u : Script G S S) (A : Ports) :
    Device Q (grid A S) A :=
  (ManyBody.prodFamily (fun _ : A => useBlock c u)).reindex (collect A S Q) (Equiv.refl _)

theorem RecoveryRange.use_tp [Nonempty Q] (hr : RecoveryRange c u) : (useBlock c u).IsTP :=
  hr.logical_tp.reindex _ _

theorem RecoveryRange.compare_tp [Nonempty Q] (hr : RecoveryRange c u) (A : Ports) :
    (compareBlocks c u A).IsTP :=
  (KrausFamily.IsTP.prodFamily (fun _ : A => hr.use_tp)).reindex _ _

theorem Corrects.use_reads (hc : Corrects c q u) (hk : k ≤ q) (i : (useBlock c u).Index) :
    (cut c k).read ((useBlock c u).op i) :=
  ⟨_, hc.logical_reads hk i, rfl⟩

theorem code_writes (c : Code Q S) (k : ℕ) : (cut c k).write (outputBlock c.embed) :=
  ⟨_, sector_own c k, rfl⟩

theorem compare_matrix (c : Code Q S) (u : Script G S S)
    (M : Act Q (grid B S) (grid A S)) (i : (compareBlocks c u B).Index)
    (T : Act Q (grid A S) A) :
    (compareBlocks c u B).op i * M * T =
    bank (fun a : B => (useBlock c u).op (i a)) * blocks M * groupOutputs T := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← group_mul]
  let L := bank (fun a : B => (useBlock c u).op (i a))
  let p := collect B S Q
  change L.submatrix (Equiv.refl _) p * (M * T) = L * groupOutputs (M * T)
  conv_lhs => rw [← flat_group (M * T)]
  rw [flattenOutputs, Matrix.submatrix_mul_equiv]
  rfl

theorem Corrects.at_cut (hc : Corrects c q u) (hk : k ≤ q)
    {Y : Space Q B A} {M : Act Q (grid B S) (grid A S)}
    (hm : blocks M ∈ (cut c k).through (Clean A) (Clean B) Y)
    (i : (compareBlocks c u B).Index) :
    (compareBlocks c u B).op i * M * c.columns A ∈ Y := by
  rw [compare_matrix, group_columns]
  let f := Fits.good (b := cut c k) (U := Y)
    (show (cut c k).through (Clean A) (Clean B) Y ≤
      (cut c k).through (Clean A) (Clean B) Y from le_rfl)
  exact f.remove (fun a => hc.use_reads hk (i a)) (fun _ => code_writes c k) hm

/-!
## Allow coherent combinations of damaged blocks at the gate input
-/

def correlated (c : Code Q S) (k : ℕ) (A : Ports) :
    Submodule ℂ (Matrix (Wire A (words S Q)) (Wire A Q) ℂ) :=
  Submodule.span ℂ {M | ∃ R : A → Mat (words S Q) Q,
    (∀ i, (cut c k).write (R i)) ∧ M = bank R}

theorem columns_correlated (c : Code Q S) (k : ℕ) (A : Ports) :
    groupOutputs (c.columns A) ∈ correlated c k A := by
  rw [group_columns]
  exact Submodule.subset_span ⟨_, fun _ => code_writes c k, rfl⟩

theorem supported_correlated (c : Code Q S)
    {s : Finset (grid A S)} (hs : Limited (blocksOf A S) k s)
    {M : Act Q (grid A S) (grid A S)}
    (hm : ManyBody.IsSupportedOn (X := fun _ : grid A S => Q) M s) :
    groupOutputs (M * c.columns A) ∈ correlated c k A := by
  let L : Act Q (grid A S) (grid A S) →ₗ[ℂ]
      Matrix (Wire A (words S Q)) (Wire A Q) ℂ :=
    { toFun := fun N => groupOutputs (N * c.columns A)
      map_add' := by intros; rw [Matrix.add_mul]; rfl
      map_smul' := by intros; rw [Matrix.smul_mul]; rfl }
  change M ∈ (correlated c k A).comap L
  refine Matrix.IsSupportedOn.mem_of_place_single_mem (fun d b => ?_) hm
  have he := (placed_unit s d b).symm.trans ((overwrite_patch s d b).symm.trans
    (overwrite_bank s d b).symm)
  change groupOutputs ((show Act Q (grid A S) (grid A S) from
    ManyBody.place (X := fun _ : grid A S => Q) s (Matrix.single d b 1)) *
    c.columns A) ∈ correlated c k A
  rw [he, group_error]
  exact Submodule.subset_span ⟨_, factors_write c hs d b, rfl⟩

theorem Corrects.correlated_cut (hc : Corrects c q u) (hk : k ≤ q)
    {Y : Space Q B A} {M : Act Q (grid B S) (grid A S)}
    (hm : blocks M ∈ (cut c k).through (Clean A) (Clean B) Y)
    (i : (compareBlocks c u B).Index)
    {T : Act Q (grid A S) A} (ht : groupOutputs T ∈ correlated c k A) :
    (compareBlocks c u B).op i * M * T ∈ Y := by
  rw [compare_matrix]
  let f := Fits.good (b := cut c k) (U := Y)
    (show (cut c k).through (Clean A) (Clean B) Y ≤
      (cut c k).through (Clean A) (Clean B) Y from le_rfl)
  let R := bank (fun a : B => (useBlock c u).op (i a)) * blocks M
  refine Submodule.span_induction (p := fun N _ => R * N ∈ Y) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨L, hl, rfl⟩
    exact f.remove (fun a => hc.use_reads hk (i a)) hl hm
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact Y.add_mem hx hy
  intro a x _ hx
  rw [Matrix.mul_smul]
  exact Y.smul_mem a hx

end

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
