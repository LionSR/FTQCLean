/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Definition
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerGadgets

/-!
# Quantum computation codes by concatenation

A code that corrects one site, with gadgets that tolerate one fault,
gives quantum computation codes in the sense of Definition 20 of
Aharonov and Ben-Or, by concatenation. The number of spreads that the
code corrects can be chosen as large as desired.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H K : Alphabet Q} {J O : Type} {m k q ρ n r t N : ℕ}

namespace ComputationCode

variable {c : Code Q S}

/-- The number of sites in `N` blocks with `t + 1` levels. -/
def spreadSize (S : Ports) (N t : ℕ) : ℕ := N * Fintype.card S ^ (t + 1)

theorem root_sites (t : ℕ) (B : Ports) (D : Finset B) :
    (blockSites (root S t B) D).card = D.card * Fintype.card S ^ t := by
  classical
  induction t generalizing B with
  | zero =>
    rw [pow_zero, Nat.mul_one]
    exact congrArg card (ext fun x => mem_blockSites)
  | succ t ih =>
    let D' : Finset (grid B S) := D ×ˢ (univ : Finset S)
    have h : blockSites (root S (t + 1) B) D = blockSites (root S t (grid B S)) D' :=
      ext fun x => (mem_blockSites.trans ⟨fun h => mem_product.mpr ⟨h, mem_univ _⟩,
        fun h => (mem_product.mp h).1⟩).trans mem_blockSites.symm
    have hc : D'.card = D.card * Fintype.card S := card_product D univ
    exact (congrArg card h).trans ((ih _ D').trans (by rw [hc, mul_assoc, pow_succ']))

open Target

namespace Level

variable (L : Level G c m) [Nonempty S]

omit L in
theorem spreadSize_pos (hN : 0 < N) : 0 < spreadSize S N t :=
  Nat.mul_pos hN (pow_pos Fintype.card_pos _)

omit L [Nonempty S] in
theorem root_bound {B : Ports} (D : Finset B) (hD : D.card ≤ N) :
    (blockSites (root S (t + 1) B) D).card ≤ spreadSize S N t := by
  rw [root_sites]
  exact Nat.mul_le_mul_right _ hD

/-! ### Gates -/

omit [Nonempty S] in
theorem gate_gram {V : Act Q A A} (hV : Vᴴ * V = 1) (t r : ℕ) :
    ((c.tower (t + 1) r).columns A * V)ᴴ * ((c.tower (t + 1) r).columns A * V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Code.columns _ A),
    Code.columns_gram, Matrix.one_mul, hV]

omit [Nonempty S] in
theorem gate_word (t r : ℕ) (V : Act Q A A) :
    rename (towerSites S (t + 1) r A).symm (Equiv.refl _)
      (c.deep (t + 1) (region S (r + 1) A)) * (c.deep (r + 1) A * V) =
        (c.tower (t + 1) r).columns A * V := by
  rw [tower_columns, ← Matrix.mul_assoc]
  rfl

theorem gateway_performs [Nonempty Q] [Nonempty A] {u : Script G A A} {V : Act Q A A}
    (hu : Acts u (fun _ => false) 1 V) (hV : Vᴴ * V = 1) (t r : ℕ) :
    Performs (L.gateway t r u) ((c.tower (t + 1) r).columns A)
      ((c.tower (t + 1) r).columns A * V) := by
  have hz := L.gateBack_finish t r A
  rw [← gate_word]
  refine hz.performs (w := L.gateFront t r u) (Code.columns_gram _ _) ?_ fun M hM i => ?_
  · rw [gate_word]
    exact gate_gram hV t r
  refine L.gateFront_branch hu (pow_pos two_pos _) (N := 0) (pow_pos two_pos _) hM
    (Submodule.subset_span ⟨∅, Nat.zero_le _, 1, one_hurt _, (Matrix.one_mul _).symm⟩) i

theorem gateway_stepwise [Nonempty Q] (hA : Nontrivial A) {u : Script G A A} (ht : u.Timed)
    {V : Act Q A A} (hu : letI := hA.to_nonempty; Acts u (fun _ => false) 1 V)
    (hV : Vᴴ * V = 1) (hN : 0 < N) (hNt : N < 2 ^ (t + 1))
    (hNr : Fintype.card A * N < 2 ^ (r + 1)) :
    letI := hA.to_nonempty
    StepwiseSpread (N * spreadSize S N t) (spreadSize S N t)
      (blocksOf A (region S (t + 1) (block S r)))
      (blocksOf A (region S (t + 1) (block S r))) ((c.tower (t + 1) r).columns A)
      (rectangle (L.towerRecovery t r) (L.gateway t r u) hA) := by
  let := hA.to_nonempty
  have hz := L.gateBack_finish t r A
  have hs := (splits_two (L.gateFront_timed t r ht) (L.gateBack_timed t r A)).before
    (parallel_timed (L.towerRecovery_timed t r) A)
  refine hz.stepwise (V := c.deep (r + 1) A * V) hs (Code.columns_gram _ _) ?_ hN ?_
    (spreadSize_pos hN) _ _ ?_
  · rw [gate_word]
    exact gate_gram hV t r
  · intro D hD
    refine le_trans (le_of_eq ?_) (root_bound (t := t) (S := S) D hD)
    rw [← card_map (towerSites S (t + 1) r A).symm.toEmbedding]
    refine congrArg card (ext fun x => ?_)
    rw [mem_map_equiv, mem_blockSites, mem_blockSites]
    simp
  have hc : 1 ≤ Fintype.card A := Fintype.card_pos
  rintro f n s hf hs M ⟨n₁, n₂, M₁, M₂, rfl, h₃, h₂, rfl⟩ T hT i
  have hle : Fintype.card A * f + (n₁ + n₂) ≤ Fintype.card A * N := by nlinarith
  have h₁ : ∀ (n : ℕ) (s : Finset (region S (t + 1) (block S r))),
      n ≤ n₁ → s.card + n ≤ Fintype.card A * f + n₁ → ∀ M, Branch (L.towerRecovery t r) n M →
      ∀ K ∈ hurt Q (fun x => decide (x ∈ s)), M * (K * (c.tower (t + 1) r).embed) ∈
        near (root S (t + 1) (block S r)) n (c.tower (t + 1) r).embed :=
    fun n s hn hs M hM K hK => L.towerRecovery_branch (by nlinarith) (by omega) hs hM hK
  rw [Matrix.mul_assoc]
  exact L.gateFront_branch hu (by omega) (N := n₁) (by nlinarith) h₂
    (parallel_near h₁ (by omega) h₃ hT) i

/-! ### Preparation -/

/-- The empty register, as the sites of blocks over it. -/
def emptySites (S : Ports) (t r : ℕ) : start ≃ region S (t + 1) (region S (r + 1) start) :=
  have h₀ : IsEmpty start := ⟨fun x => Empty.elim x⟩
  have := region_empty S _ (t + 1) (region_empty S start (r + 1) h₀)
  Equiv.equivOfIsEmpty _ _

/-- The preparation of a block of the tower code. -/
def towerPrepare (t r : ℕ) (u : Script G start one) :
    Script G start (region S (t + 1) (block S r)) :=
  (L.prepareFront t r (emptySites S t r) u).thenDo (L.repair t (block S r))

theorem prepareFront_timed (t r : ℕ) {u : Script G start one} (hu : u.Timed) :
    (L.prepareFront t r (emptySites S t r) u).Timed :=
  compiled_timed L.schedule (t + 1)
    ⟨compiled_timed L.schedule (r + 1) hu, repair_timed L.schedule L.timed r one⟩

omit [Nonempty S] in
theorem prepare_gram {V : Act Q one start} (hV : Vᴴ * V = 1) (t r : ℕ) :
    (c.deep (t + 1) (block S r) * (c.deep (r + 1) one * V))ᴴ *
      (c.deep (t + 1) (block S r) * (c.deep (r + 1) one * V)) = 1 := by
  have h := (c.tower (t + 1) r).gram
  rw [← Matrix.mul_assoc (c.deep (t + 1) (block S r))]
  change ((c.tower (t + 1) r).embed * V)ᴴ * ((c.tower (t + 1) r).embed * V) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Code.embed _), h,
    Matrix.one_mul, hV]

theorem towerPrepare_performs [Nonempty Q] {u : Script G start one} {V : Act Q one start}
    (hu : Acts u (fun _ => false) 1 V) (hV : Vᴴ * V = 1) (t r : ℕ) :
    Performs (L.towerPrepare t r u) 1 ((c.tower (t + 1) r).embed * V) := by
  have h : (c.tower (t + 1) r).embed * V =
      c.deep (t + 1) (block S r) * (c.deep (r + 1) one * V) := Matrix.mul_assoc _ _ _
  rw [h]
  refine (L.repair_finish t (block S r)).performs (w := L.prepareFront t r (emptySites S t r) u)
    (by rw [Matrix.mul_one, Matrix.conjTranspose_one]) (prepare_gram hV t r) fun M hM i => ?_
  exact L.prepareFront_branch hu (pow_pos two_pos _) hM 1 i

theorem towerPrepare_stepwise [Nonempty Q] {u : Script G start one} (ht : u.Timed)
    {V : Act Q one start} (hu : Acts u (fun _ => false) 1 V) (hV : Vᴴ * V = 1) (hN : 0 < N)
    (hNt : N < 2 ^ (t + 1)) (partIn : start → Unit)
    (partOut : region S (t + 1) (block S r) → Unit) :
    StepwiseSpread (N * spreadSize S N t) (spreadSize S N t) partIn partOut
      (1 : Act Q start start) (L.towerPrepare t r u) := by
  refine (L.repair_finish t (block S r)).stepwise
    (splits_two (L.prepareFront_timed t r ht) (repair_timed L.schedule L.timed t _))
    (by rw [Matrix.mul_one, Matrix.conjTranspose_one]) (prepare_gram hV t r) hN
    (root_bound (t := t)) (spreadSize_pos hN) partIn partOut fun f n s hf hs M hM T hT i => ?_
  exact L.prepareFront_branch hu (by omega) hM (T * 1) i

/-! ### Decoding -/

/-- The decoder of a block of the tower code. -/
def towerDecode (d : Script G S S) (t r : ℕ) :
    Script G (region S (t + 1) (block S r)) (region S (t + 1) (block S r)) :=
  (L.decodeFront d t r).thenDo (L.decodeBack d t r)

omit [Nonempty S] in
theorem decode_word (t r : ℕ) :
    fan Q (root S (t + 1) (block S r)) * fan Q (root S (r + 1) one) =
      Code.repeat Q (region S (t + 1) (block S r)) := fan_mul _ _

theorem copies_gram (t r : ℕ) :
    (Code.repeat Q (region S (t + 1) (block S r)))ᴴ *
      Code.repeat Q (region S (t + 1) (block S r)) = 1 :=
  have : Nonempty (region S (t + 1) (block S r)) := region_nonempty _
  fan_gram fun _ => ⟨Classical.arbitrary _, rfl⟩

theorem decodeFront_timed {d : Script G S S} (ht : d.Timed) (t r : ℕ) :
    (L.decodeFront d t r).Timed :=
  compiled_timed L.schedule (t + 1)
    ⟨repair_timed L.schedule L.timed r one, L.decoder_timed ht r one⟩

theorem decodeBack_timed {d : Script G S S} (ht : d.Timed) (t r : ℕ) :
    (L.decodeBack d t r).Timed :=
  ⟨repair_timed L.schedule L.timed t _, L.decoder_timed ht t _⟩

theorem towerDecode_performs [Nonempty Q] {d : Script G S S}
    (hd : Performs d c.embed (Code.repeat Q S)) (t r : ℕ) :
    Performs (L.towerDecode d t r) (c.tower (t + 1) r).embed
      (Code.repeat Q (region S (t + 1) (block S r))) := by
  rw [← decode_word]
  refine (L.decodeBack_finish hd t r).performs (w := L.decodeFront d t r) (Code.gram _) ?_
    fun M hM i => ?_
  · rw [decode_word]
    exact copies_gram t r
  have h := L.decodeFront_branch hd (pow_pos two_pos _) (s := ∅) (pow_pos two_pos _) hM
    (one_hurt _) i
  rwa [Matrix.one_mul] at h

theorem towerDecode_stepwise [Nonempty Q] {d : Script G S S} (ht : d.Timed)
    (hd : Performs d c.embed (Code.repeat Q S)) (hN : 0 < N) (hNt : N < 2 ^ (t + 1))
    (hNr : N < 2 ^ (r + 1)) (partOut : region S (t + 1) (block S r) → Unit) :
    StepwiseSpread (N * spreadSize S N t) (spreadSize S N t)
      (oneBlock (region S (t + 1) (block S r))) partOut (c.tower (t + 1) r).embed
      (L.towerDecode d t r) := by
  refine (L.decodeBack_finish hd t r).stepwise (V := fan Q (root S (r + 1) one))
    (splits_two (L.decodeFront_timed ht t r)
      (L.decodeBack_timed ht t r))
    (Code.gram _) ?_ hN (root_bound (t := t)) (spreadSize_pos hN) _ partOut
    fun f n s hf hs M hM T hT i => ?_
  · rw [decode_word]
    exact copies_gram t r
  rw [Fintype.card_unit, Nat.one_mul] at hs
  exact L.decodeFront_branch hd (by omega) (s := s) (by omega) hM hT i

/-! ### Definition 20 -/

theorem blank_gram (W : SetUp Q) : (loadWord (A := one) (Q := Q) fun _ => W.blank)ᴴ *
    loadWord (A := one) (Q := Q) (fun _ => W.blank) = 1 := by
  have h := loadWord_tp (A := one) (Q := Q) fun _ => W.blank
  rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single] at h

/-- The concatenated code is a quantum computation code: Definition 20 of Aharonov and Ben-Or.
The hypotheses are the one-level data. The code corrects `N` spreads, for every `N`, once the
numbers of levels `t` and `r` are large enough. -/
def towerCode [Nonempty Q] {G : Alphabet Q} {W : SetUp Q} (L : Level G.clocked c m)
    (hW : W.Valid) (hG : Letters G W) {fresh : Script G.clocked start one} (hf : fresh.Timed)
    (hf' : Performs fresh (1 : Act Q start start) (loadWord (A := one) fun _ => W.blank))
    {d : Script G.clocked S S} (hd : d.Timed) (hd' : Performs d c.embed (Code.repeat Q S))
    {play : W.letters → Script G.clocked W.arity W.arity} (hp : ∀ g, (play g).Timed)
    (hp' : ∀ g, Performs (play g) (1 : Act Q W.arity W.arity) g.val.val)
    (hN : 0 < N) (hNt : N < 2 ^ (t + 1)) (hNr : Fintype.card W.arity * N < 2 ^ (r + 1))
    (hq : N * spreadSize S N t < 2 ^ (r + 1)) :
    Definition20 G W (region S (t + 1) (block S r)) (N * spreadSize S N t) (spreadSize S N t) :=
  letI : Nonempty W.arity := hW.fan_in.to_nonempty
  have hg (g : W.letters) : (g.val.val)ᴴ * g.val.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.val.property
  have h1 : 1 < spreadSize S N t :=
    (Nat.one_lt_pow (Nat.succ_ne_zero t) c.longer).trans_le (Nat.le_mul_of_pos_left _ hN)
  have hNr' : N < 2 ^ (r + 1) :=
    (Nat.le_mul_of_pos_left N Fintype.card_pos).trans_lt hNr
  { code := c.tower (t + 1) r
    positive := spreadSize_pos hN
    universal := hW
    uses := hG
    recovery := L.towerRecovery t r
    repairTime := L.towerRecovery_timed t r
    corrects := L.towerRecovery_corrects hq
    range := L.towerRecovery_range
    prepare := L.towerPrepare t r fresh
    zero := L.towerPrepare_performs hf'.acts (blank_gram W) t r
    prepareSpread := (L.towerPrepare_stepwise hf hf'.acts (blank_gram W) hN hNt _ _).spread
    decode := L.towerDecode d t r
    copies := L.towerDecode_performs hd' t r
    readSpread := (L.towerDecode_stepwise hd hd' hN hNt hNr' _).spread
    procedure := fun g => L.gateway t r (play g)
    timed := fun g => L.gateway_timed t r (hp g)
    realizes := fun g => L.gateway_performs (hp' g).acts (hg g) t r
    repairSpread := fun h => absurd h h1.ne'
    gateSpread := fun h => absurd h h1.ne'
    rectangleSpread := fun _ g =>
      (L.gateway_stepwise hW.fan_in (hp g) (hp' g).acts (hg g) hN hNt hNr).spread }

/-- The concatenated code satisfies the spread clauses of Definition 20 as printed. -/
theorem towerCode_stepwise [Nonempty Q] {G : Alphabet Q} {W : SetUp Q} (L : Level G.clocked c m)
    (hW : W.Valid) (hG : Letters G W) {fresh : Script G.clocked start one} (hf : fresh.Timed)
    (hf' : Performs fresh (1 : Act Q start start) (loadWord (A := one) fun _ => W.blank))
    {d : Script G.clocked S S} (hd : d.Timed) (hd' : Performs d c.embed (Code.repeat Q S))
    {play : W.letters → Script G.clocked W.arity W.arity} (hp : ∀ g, (play g).Timed)
    (hp' : ∀ g, Performs (play g) (1 : Act Q W.arity W.arity) g.val.val)
    (hN : 0 < N) (hNt : N < 2 ^ (t + 1)) (hNr : Fintype.card W.arity * N < 2 ^ (r + 1))
    (hq : N * spreadSize S N t < 2 ^ (r + 1)) :
    (L.towerCode hW hG hf hf' hd hd' hp hp' hN hNt hNr hq).Stepwise :=
  let _ : Nonempty W.arity := hW.fan_in.to_nonempty
  have h1 : 1 < spreadSize S N t :=
    (Nat.one_lt_pow (Nat.succ_ne_zero t) c.longer).trans_le (Nat.le_mul_of_pos_left _ hN)
  { prepare := L.towerPrepare_stepwise hf hf'.acts (blank_gram W) hN hNt _ _
    read := L.towerDecode_stepwise hd hd' hN hNt
      ((Nat.le_mul_of_pos_left N Fintype.card_pos).trans_lt hNr) _
    repair := fun h => absurd h h1.ne'
    gate := fun h => absurd h h1.ne'
    rectangle := fun _ g => L.gateway_stepwise hW.fan_in (hp g) (hp' g).acts
      (Matrix.mem_unitaryGroup_iff'.mp g.val.property) hN hNt hNr }

end Level

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
