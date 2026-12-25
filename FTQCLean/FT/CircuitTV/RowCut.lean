/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Surgery
import FTQCLean.FT.CircuitTV.Multi

/-!
# Row-cut schedules: code deformation of the rectangular rotated surface code by rows

Lattice surgery, patch growth, patch shrinking and patch movement on the `R × C` rectangular
rotated surface code (`RotRect.rectSched R C`) all switch data rows on and off over time. A
*row-cut schedule* is given by a predicate `off ρ x`: the data row `x` is cut off in round `ρ`.
In round `ρ`

* every `X`-check loses its slots on the cut-off rows (it becomes a boundary check of the pieces);
* every `Z`-check touching a cut-off row is off.

The cut-off qubits idle. Every row-cut schedule is a valid time-varying extraction schedule: its
checks commute in every round, its `X`-checks meet every data row evenly and the hook of every
`X`-check gate meets one row only. The code algebra of all row-cut schedules is done once, here,
together with the two kinds of distance certificates used for them:

* **nested round cuts** (`TVRowCut.distGE_cutSched`): bands of `Z`-checks between two data rows,
  measured in pairwise distinct rounds, with strictly nested bands for later rounds;
* **readout cuts** (`TVRowCut.distGE_cutSched_readout`): rows that are logical representatives of
  a final readout through checks that are on in every round.

The detectors are all comparisons of consecutive outcomes except those where a check switches on
or off (`TVRowCut.chgE`) and the first outcomes of the checks random on the input.

## Main definitions

* `TVRowCut.cutSched`: the row-cut schedule.
* `TVRowCut.band`: the `Z`-checks between two data rows.
* `TVRowCut.chgE`: the excluded comparisons.

## Main results

* `TVRowCut.cut_horth`, `TVRowCut.cut_hX_dot_zrow`, `TVRowCut.cut_hook_row`: the code algebra.
* `TVRowCut.cut_constAt`, `TVRowCut.cut_detCond`: locality and determinism of the detectors.
* `TVRowCut.cut_identity_on`: round cuts as kept comparisons plus an in-flight observable.
* `TVRowCut.distGE_cutSched`, `TVRowCut.distGE_cutSched_readout`: the distance certificates.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect

namespace TVRowCut

/-- The data rows of the slots of an `X`-check on plaquette row `r`. -/
def slotRow (r : ℕ) (k : Fin 4) : ℕ := if k.val < 2 then r - 1 else r

theorem hookFlipT_add {V : Type} {T : ℕ} (S : TSched V T) (r : Fin (T + 1)) (z z' : V → F2)
    (a : Fin S.sh.nX) (k : Fin S.sh.W) (u v : F2) :
    hookFlipT S r (z + z') a k u v = hookFlipT S r z a k u v + hookFlipT S r z' a k u v := by
  simp only [hookFlipT, zAt_add, ite_add_zero, Finset.sum_add_distrib]
  ring

theorem rotZ_row {R C : ℕ} {r : Fin (R + 1)} {c : Fin (C + 1)} {k : Fin 4} {q : RQ R C}
    (h : rotZ R C r c k = some q) : q.1.val + 1 = r.val ∨ q.1.val = r.val := by
  simp only [rotZ, Option.ite_none_right_eq_some, qAt_eq_some] at h
  split_ifs at h <;> omega

/-- The cut coefficients: the comparisons of the checks of `B` after round `m` and of the other
checks of `U` up to round `n`. -/
def cutCoef {V : Type} {T : ℕ} {S : TSched V T} (B U : Finset (Fin S.sh.nZ)) (m n : ℕ)
    (c : Fin (T + 2) × Fin S.sh.nZ) : F2 :=
  if c.2 ∈ B then (if m < c.1.val ∧ c.1.val ≤ n then 1 else 0)
  else if c.2 ∈ U then (if c.1.val ≤ n then 1 else 0) else 0

/-- **A round cut is the observable plus kept comparisons.** -/
theorem cut_identity {V : Type} [DecidableEq V] [Fintype V] {T : ℕ} {S : TSched V T}
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) {B U : Finset (Fin S.sh.nZ)} (hBU : B ⊆ U)
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ T) (hE : ∀ c ∈ E, cutCoef B U m n c = 0) :
    ∑ c, cutCoef B U m n c • detRowE E c + rMask ⟨m, by omega⟩ B = rMask ⟨n, by omega⟩ U := by
  have h1 : ∀ c, cutCoef B U m n c • detRowE E c = cutCoef B U m n c • TVExtraction.detRow c := by
    intro c
    unfold detRowE
    split_ifs with hc
    · rw [hE c hc, zero_smul, zero_smul]
    · rfl
  have h2 : ∀ b, ∑ t : Fin (T + 2), cutCoef B U m n (t, b) • TVExtraction.detRow (t, b) =
      (if b ∈ U then mZ ⟨n, by omega⟩ b else 0) +
        (if b ∈ B then mZ ⟨m, by omega⟩ b else 0) := by
    intro b
    by_cases hb : b ∈ B
    · simp only [cutCoef, hb, ↓reduceIte, hBU hb]
      exact sum_detRow_window b hmn hn
    · by_cases hbU : b ∈ U
      · simp only [cutCoef, hb, hbU, ↓reduceIte, add_zero]
        exact sum_detRow_le b n hn
      · simp [cutCoef, hb, hbU]
  simp only [h1]
  rw [Fintype.sum_prod_type_right]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, rMask]
  rw [add_assoc, F2.vec_add_self, add_zero]

variable {R C T : ℕ}

/-- The coordinates of an `X`-plaquette. -/
def posX (a : Fin (rectSched R C).nX) : Fin (R + 1) × Fin (C + 1) := finProdFinEquiv.symm a

/-- The slots of the `X`-check on plaquette `(r, c)` without those on the cut-off rows. -/
def cutX (R C : ℕ) (o : ℕ → Bool) (r : Fin (R + 1)) (c : Fin (C + 1)) (k : Fin 4) :
    Option (RQ R C) :=
  if o (slotRow r.val k) = false then rotX R C r c k else none

/-- Whether the `Z`-check `b` touches a cut-off row. -/
def zOff (o : ℕ → Bool) (b : Fin (rectSched R C).nZ) : Bool :=
  o ((coordR b).1.val - 1) || o (coordR b).1.val

/-- **The row-cut schedule**: in round `ρ` the data rows `x` with `off ρ x` are cut off. -/
abbrev cutSched (R C T : ℕ) (off : ℕ → ℕ → Bool) : TSched (RQ R C) T where
  sh := rectSched R C
  tX ρ a k := cutX R C (off ρ.val) (posX a).1 (posX a).2 k
  tZ ρ b k := if zOff (off ρ.val) b then none else (rectSched R C).sZ b k

variable {off : ℕ → ℕ → Bool}

theorem rotX_row' {r : Fin (R + 1)} {c : Fin (C + 1)} {k : Fin 4} {q : RQ R C}
    (h : rotX R C r c k = some q) : q.1.val = slotRow r.val k := by
  simp only [rotX, Option.ite_none_right_eq_some, qAt_eq_some] at h
  unfold slotRow
  split_ifs at h ⊢ <;> omega

theorem cut_isSub : (cutSched R C T off).IsSub := by
  refine ⟨fun ρ a k q h => ?_, fun ρ b k q h => ?_⟩
  · have h' : cutX R C (off ρ.val) (posX a).1 (posX a).2 k = some q := h
    change (rectSched R C).sX a k = some q
    unfold cutX at h'
    split_ifs at h'
    exact h'
  · have h' : (if zOff (off ρ.val) b = true then none else (rectSched R C).sZ b k) = some q := h
    change (rectSched R C).sZ b k = some q
    split_ifs at h'
    exact h'

theorem cut_hZ (ρ : Fin (T + 1)) (b : Fin (rectSched R C).nZ) :
    (cutSched R C T off).hZ ρ b =
      if zOff (off ρ.val) b = true then 0 else (rectSched R C).hZ b := by
  funext q
  change (∑ k : Fin 4, if (if zOff (off ρ.val) b = true then none
    else (rectSched R C).sZ b k) = some q then (1 : F2) else 0) = _
  by_cases h : zOff (off ρ.val) b = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem cut_hX_dot (ρ : Fin (T + 1)) (a : Fin (rectSched R C).nX) (v : RQ R C → F2) :
    (cutSched R C T off).hX ρ a ⬝ᵥ v =
      ∑ k : Fin 4, zAt v (cutX R C (off ρ.val) (posX a).1 (posX a).2 k) := by
  rw [← sum_zAt_tX]
  rfl

/-- An on `Z`-check vanishes on the cut-off rows. -/
theorem hZ_off {o : ℕ → Bool} {b : Fin (rectSched R C).nZ} (hb : zOff o b = false)
    (q : RQ R C) (hq : o q.1.val = true) : (rectSched R C).hZ b q = 0 := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨x, y⟩ := q
  simp only [zOff, coordR_apply, Bool.or_eq_false_iff] at hb
  rw [hZ_apply]
  refine ite_eq_right fun h => ?_
  rcases h.2.2.2.1 with h1 | h1
  · rw [show r.val - 1 = x.val by omega] at hb
    simp_all
  · rw [← h1] at hb
    simp_all

/-- A cut `X`-check agrees with the full one on vectors vanishing on the cut-off rows. -/
theorem zAt_cutX {o : ℕ → Bool} {v : RQ R C → F2}
    (hv : ∀ q : RQ R C, o q.1.val = true → v q = 0) (r : Fin (R + 1)) (c : Fin (C + 1))
    (k : Fin 4) : zAt v (cutX R C o r c k) = zAt v (rotX R C r c k) := by
  unfold cutX
  by_cases h : o (slotRow r.val k) = false
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    rcases ho : rotX R C r c k with _ | q
    · rfl
    · exact (hv q (by rw [rotX_row' ho]; simpa using h)).symm

/-- **Orthogonality in every round.** -/
theorem cut_horth (ρ : Fin (T + 1)) (a : Fin (rectSched R C).nX) (b : Fin (rectSched R C).nZ) :
    (cutSched R C T off).hX ρ a ⬝ᵥ (cutSched R C T off).hZ ρ b = 0 := by
  rw [cut_hZ]
  split_ifs with hb
  · exact dotProduct_zero _
  · rw [cut_hX_dot]
    rw [Finset.sum_congr rfl fun k _ =>
      zAt_cutX (hZ_off (Bool.eq_false_iff.2 hb)) (posX a).1 (posX a).2 k]
    have e : a = finProdFinEquiv (posX a) := (finProdFinEquiv.apply_symm_apply a).symm
    rw [← hX_dot_eq, ← e]
    exact horth a b

/-- A cut `X`-check meets every row evenly. -/
theorem cutX_dot_zrow (o : ℕ → Bool) (r : Fin (R + 1)) (c : Fin (C + 1)) (i : ℕ) :
    ∑ k : Fin 4, zAt (zrow R C i) (cutX R C o r c k) = 0 := by
  rw [Fin.sum_univ_four]
  simp only [cutX, slotRow, rotX, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    Order.lt_two_iff, zero_le, ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero,
    Nat.reduceMod, lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one,
    RotatedMemory.zAt_ite_none, zAt_qAt, zrow]
  split_ifs <;> first | rfl | omega

theorem cut_hX_dot_zrow (ρ : Fin (T + 1)) (a : Fin (rectSched R C).nX) (i : ℕ) :
    (cutSched R C T off).hX ρ a ⬝ᵥ zrow R C i = 0 := by
  rw [cut_hX_dot]
  exact cutX_dot_zrow _ _ _ i

/-- The hook of a cut `X`-check flips only the row of its slot. -/
theorem cutX_hook_row (o : ℕ → Bool) (r : Fin (R + 1)) (c : Fin (C + 1)) (k : Fin 4) (u v : F2)
    (i : ℕ)
    (h : u * (∑ k' : Fin 4, if k < k' then zAt (zrow R C i) (cutX R C o r c k') else 0) +
      v * zAt (zrow R C i) (cutX R C o r c k) ≠ 0) :
    i = slotRow r.val k := by
  by_contra hne
  apply h
  unfold slotRow at hne
  fin_cases k <;>
    simp only [Order.lt_two_iff, zero_le, ↓reduceIte, Fin.zero_eta, Fin.isValue, cutX,
      slotRow, rotX,
      RotatedMemory.zAt_ite_none, zAt_qAt, zrow, Fin.sum_univ_four, lt_self_iff_false,
      zero_lt_one, Fin.coe_ofNat_eq_mod, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero,
      dite_eq_ite, zero_add, Fin.reduceLT, Nat.reduceMod, Nat.not_ofNat_le_one, Nat.mod_self,
      Nat.zero_mod, mul_ite, mul_dite, mul_one, mul_zero, Fin.mk_one, not_lt_zero, add_zero,
      Fin.reduceFinMk, Fin.lt_one_iff, Nat.reduceAdd, Fin.reduceEq] at hne ⊢ <;>
    split_ifs <;> first | omega | simp only [mul_zero, add_zero, zero_add, F2.add_self]

theorem cut_hook_row (ρ : Fin (T + 1)) (a : Fin (rectSched R C).nX) (k : Fin 4) (u v : F2)
    (i : ℕ) (h : hookFlipT (cutSched R C T off) ρ (zrow R C i) a k u v ≠ 0) :
    i = slotRow (posX a).1.val k :=
  cutX_hook_row (off ρ.val) (posX a).1 (posX a).2 k u v i h

/-! ### Bands -/

/-- The `Z`-checks between the data rows `lo` and `hi`: the plaquette rows `lo + 1, …, hi`. -/
def band (R C lo hi : ℕ) : Finset (Fin (rectSched R C).nZ) :=
  univ.filter fun b => lo < (coordR b).1.val ∧ (coordR b).1.val ≤ hi

/-- **The product of the checks of a band** is the pair of data rows bounding it. -/
theorem sum_band {lo hi : ℕ} (hlh : lo < hi) (hhi : hi < R) :
    ∑ b ∈ band R C lo hi, (rectSched R C).hZ b = zrow R C lo + zrow R C hi := by
  rw [CircuitSurgery.zrow_add_zrow _ _ (by omega) hhi, band, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [lamR]
  split_ifs <;> first | (exfalso; omega) |
    simp only [add_zero, zero_add, one_smul, zero_smul, F2.add_self]

/-- The checks of a band are on in a round where the rows of the band are. -/
theorem zOff_band {o : ℕ → Bool} {lo hi : ℕ} (hon : ∀ x, lo ≤ x → x ≤ hi → o x = false)
    {b : Fin (rectSched R C).nZ} (hb : b ∈ band R C lo hi) : zOff o b = false := by
  simp only [band, mem_filter, mem_univ, true_and] at hb
  simp only [zOff, Bool.or_eq_false_iff]
  exact ⟨hon _ (by omega) (by omega), hon _ (by omega) hb.2⟩

theorem zU_band {τ : Fin (T + 1)} {lo hi : ℕ}
    (hon : ∀ x, lo ≤ x → x ≤ hi → off τ.val x = false) (hlh : lo < hi) (hhi : hi < R) :
    zU (S := cutSched R C T off) τ (band R C lo hi) = zrow R C lo + zrow R C hi := by
  unfold zU
  rw [← sum_band hlh hhi]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [cut_hZ, zOff_band hon hb]
  rfl

/-! ### Detectors -/

/-- The excluded comparisons: the first outcomes of the checks of `Rnd` (random on the input)
and the comparisons where a check switches on or off. -/
def chgE (R C T : ℕ) (off : ℕ → ℕ → Bool) (Rnd : Finset (Fin (rectSched R C).nZ)) :
    Finset (Fin (T + 2) × Fin (rectSched R C).nZ) :=
  univ.filter fun c => (c.1.val = 0 ∧ c.2 ∈ Rnd) ∨
    (0 < c.1.val ∧ c.1.val ≤ T ∧ zOff (off c.1.val) c.2 ≠ zOff (off (c.1.val - 1)) c.2)

variable {Rnd : Finset (Fin (rectSched R C).nZ)}

theorem cut_constAt (c : Fin (T + 2) × Fin (rectSched R C).nZ) (hc : c ∉ chgE R C T off Rnd) :
    ConstAt (cutSched R C T off) c := by
  obtain ⟨t, b⟩ := c
  intro h0 hT
  dsimp only at h0 hT ⊢
  have e : zOff (off t.val) b = zOff (off (t.val - 1)) b := by
    by_contra hne
    exact hc (by simp only [chgE, mem_filter, mem_univ, true_and]; exact Or.inr ⟨h0, hT, hne⟩)
  rw [cut_hZ, cut_hZ]
  simp only
  rw [e]

/-- **The kept comparisons are deterministic** on every input on which the checks outside `Rnd`
that are on in the first round are. -/
theorem cut_detCond (A : LinearCode F2 (RQ R C))
    (hA : ∀ b ∉ Rnd, zOff (off 0) b = false → (rectSched R C).hZ b ∈ A.dual)
    (c : Fin (T + 2) × Fin (rectSched R C).nZ) (hc : c ∉ chgE R C T off Rnd) :
    DetCond (S := cutSched R C T off) A (TVExtraction.detRow c) := by
  obtain ⟨t, b⟩ := c
  have hc' : ¬ ((t.val = 0 ∧ b ∈ Rnd) ∨
      (0 < t.val ∧ t.val ≤ T ∧ zOff (off t.val) b ≠ zOff (off (t.val - 1)) b)) := by
    simpa only [chgE, mem_filter, mem_univ, true_and] using hc
  rcases Nat.lt_or_ge t.val (T + 1) with ht | ht
  · rcases Nat.eq_zero_or_eq_succ_pred t.val with h0 | h0
    · have e : t = 0 := Fin.ext h0
      subst e
      refine detCond_detRow_zero (S := cutSched R C T off) A b ?_ (fun a => cut_horth 0 a b)
      rw [cut_hZ]
      split_ifs with h
      · exact A.dual.zero_mem
      · exact hA b (fun hb => hc' (Or.inl ⟨rfl, hb⟩)) (Bool.eq_false_iff.2 h)
    · obtain ⟨n, hn⟩ : ∃ n, t.val = n + 1 := ⟨t.val.pred, h0⟩
      rw [show t = ⟨n + 1, by omega⟩ from Fin.ext hn]
      rw [hn] at hc'
      refine detCond_detRow_eq (S := cutSched R C T off) A n (by omega) b ?_
        (fun a => cut_horth _ a b)
      rw [cut_hZ, cut_hZ]
      have e : zOff (off (n + 1)) b = zOff (off n) b := by
        by_contra hne
        exact hc' (Or.inr ⟨by omega, by omega, by simpa using hne⟩)
      simp only
      rw [e]
  · have e : t = Fin.last (T + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    subst e
    exact detCond_detRow_last (S := cutSched R C T off) A b

/-- **A round cut is the in-flight observable plus kept comparisons**: if the checks of `B` are on
in the rounds `m, …, n` and the other checks of `U` are on in the rounds `0, …, n` and not random
on the input. -/
theorem cut_identity_on {B U : Finset (Fin (rectSched R C).nZ)} (hBU : B ⊆ U) {m n : ℕ}
    (hmn : m ≤ n) (hn : n ≤ T)
    (hB : ∀ b ∈ B, ∀ t, m ≤ t → t ≤ n → zOff (off t) b = false)
    (hU : ∀ b ∈ U, b ∉ B → b ∉ Rnd ∧ ∀ t ≤ n, zOff (off t) b = false) :
    ∑ c, cutCoef B U m n c • detRowE (S := cutSched R C T off) (chgE R C T off Rnd) c +
      rMask ⟨m, by omega⟩ B = rMask ⟨n, by omega⟩ U := by
  refine cut_identity _ hBU hmn hn fun c hc => ?_
  obtain ⟨t, b⟩ := c
  simp only [chgE, mem_filter, mem_univ, true_and] at hc
  simp only [cutCoef]
  split_ifs with h1 h2 h3 h4 <;> first | rfl | exfalso
  · rcases hc with hc | hc
    · omega
    · exact hc.2.2 ((hB b h1 _ (by omega) h2.2).trans (hB b h1 _ (by omega) (by omega)).symm)
  · obtain ⟨hR, hon⟩ := hU b h3 h1
    rcases hc with hc | hc
    · exact hR hc.2
    · exact hc.2.2 ((hon _ h4).trans (hon _ (by omega)).symm)

/-! ### Distance certificates -/

/-- **Nested round cuts.** Cut `i` is the band of `Z`-checks between the data rows `lo i < hi i`
in round `τ i`, where these rows are on. If the rounds are distinct, the bounding rows of distinct
cuts are distinct, and the band of a later cut strictly contains that of an earlier one, then
every undetected fault flipping the observable `w` has weight at least `D`. -/
theorem distGE_cutSched {D : ℕ} (E : Finset (Fin (T + 2) × Fin (rectSched R C).nZ))
    (w : Fin (circT (cutSched R C T off)).numMeas → F2)
    (a : Fin D → Fin (T + 2) × Fin (rectSched R C).nZ → F2) (τ : Fin D → Fin (T + 1))
    (lo hi : Fin D → ℕ) (hlh : ∀ i, lo i < hi i) (hR : ∀ i, hi i < R)
    (hon : ∀ i x, lo i ≤ x → x ≤ hi i → off (τ i).val x = false)
    (hm : ∀ i, ∑ c, a i c • detRowE (S := cutSched R C T off) E c + w =
      rMask (τ i) (band R C (lo i) (hi i)))
    (hτ : Function.Injective τ)
    (hsep : ∀ i j, (lo i = lo j ∨ lo i = hi j ∨ hi i = lo j ∨ hi i = hi j) → i = j)
    (hnest : ∀ i j, τ i < τ j → lo j < lo i ∧ hi i < hi j) :
    (memDemT (cutSched R C T off) E w).DistGE D := by
  have hz : ∀ i, zU (S := cutSched R C T off) (τ i) (band R C (lo i) (hi i)) =
      zrow R C (lo i) + zrow R C (hi i) := fun i => zU_band (hon i) (hlh i) (hR i)
  have hrow : ∀ i (q : RQ R C), zU (S := cutSched R C T off) (τ i) (band R C (lo i) (hi i)) q ≠ 0 →
      q.1.val = lo i ∨ q.1.val = hi i := by
    intro i q hq
    rw [hz] at hq
    simp only [zrow, Pi.add_apply] at hq
    by_contra h
    push Not at h
    rw [ite_eq_right fun e => h.1 e, ite_eq_right fun e => h.2 e, add_zero] at hq
    exact hq rfl
  have hhk : ∀ i r a k u v, hookFlipT (cutSched R C T off) r
      (zU (S := cutSched R C T off) (τ i) (band R C (lo i) (hi i))) a k u v ≠ 0 →
      lo i = slotRow (posX a).1.val k ∨ hi i = slotRow (posX a).1.val k := by
    intro i r a k u v h
    rw [hz, hookFlipT_add] at h
    by_cases h1 : hookFlipT (cutSched R C T off) r (zrow R C (lo i)) a k u v = 0
    · rw [h1, zero_add] at h
      exact Or.inr (cut_hook_row r a k u v _ h)
    · exact Or.inl (cut_hook_row r a k u v _ h1)
  refine distGE_memDemT_of_rMask (S := cutSched R C T off) (D := D) E w a τ
    (fun i => band R C (lo i) (hi i)) hm hτ (fun q i j hi hj => ?_)
    (fun r a k u v i j _ _ hi hj => ?_) (fun i r a _ => ?_) (fun i j hij b hb k q hq => ?_)
  · exact hsep i j (by have := hrow i q hi; have := hrow j q hj; omega)
  · exact hsep i j (by have := hhk i r a k u v hi; have := hhk j r a k u v hj; omega)
  · rw [hz, dotProduct_add, cut_hX_dot_zrow, cut_hX_dot_zrow, add_zero]
  · have hq1 : (rectSched R C).sZ b k = some q := by
      have hq' : (if zOff (off (τ i).val) b = true then none else (rectSched R C).sZ b k) =
          some q := hq
      split_ifs at hq'
      exact hq'
    have hq2 : rotZ R C (coordR b).1 (coordR b).2 k = some q := hq1
    have hr := rotZ_row hq2
    simp only [band, mem_filter, mem_univ, true_and] at hb
    obtain ⟨h1, h2⟩ := hnest i j hij
    rw [hz j]
    simp only [Pi.add_apply, zrow]
    rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), add_zero]

/-- The coefficients of the representative `zrow x` of the final readout of `zrow x₀`: the band
between them. -/
def readLam (R C x₀ x : ℕ) (b : Fin (rectSched R C).nZ) : F2 :=
  if b ∈ band R C (min x₀ x) (max x₀ x) then 1 else 0

/-- **Readout cuts.** The rows `x i` (pairwise distinct) are representatives of the final readout
of the row `x₀` through bands of checks that are on in every round and never random. Then every
undetected fault flipping the final readout of `zrow x₀` has weight at least `D`. -/
theorem distGE_cutSched_readout {D : ℕ} (x₀ : ℕ) (hx₀ : x₀ < R) (x : Fin D → ℕ)
    (hx : ∀ i, x i < R) (hinj : Function.Injective x)
    (hon : ∀ i, ∀ b ∈ band R C (min x₀ (x i)) (max x₀ (x i)),
      b ∉ Rnd ∧ ∀ t ≤ T, zOff (off t) b = false) :
    (memDemT (cutSched R C T off) (chgE R C T off Rnd)
      (TVExtraction.obsRow (zrow R C x₀))).DistGE D := by
  refine distGE_memDemT_readout (S := cutSched R C T off) (chgE R C T off Rnd) _
    (fun i => zrow R C (x i)) (fun i => readLam R C x₀ (x i))
    (fun i => ?_) (fun i c hc => ?_) (fun q i j hi hj => ?_)
    (fun r a k u v i j hi hj => ?_) (fun i r a => cut_hX_dot_zrow r a _)
  · have hs : ∑ b, readLam R C x₀ (x i) b • (cutSched R C T off).hZ (Fin.last T) b =
        ∑ b ∈ band R C (min x₀ (x i)) (max x₀ (x i)), (rectSched R C).hZ b := by
      rw [← Finset.sum_filter_add_sum_filter_not univ
        (fun b => b ∈ band R C (min x₀ (x i)) (max x₀ (x i)))]
      rw [Finset.sum_eq_zero (s := univ.filter fun b => b ∉ _) fun b hb => by
        simp only [mem_filter, mem_univ, true_and] at hb
        simp only [readLam, hb, ↓reduceIte, zero_smul], add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      refine Finset.sum_congr rfl fun b hb => ?_
      have h0 : zOff (off (Fin.last T).val) b = false := (hon i b hb).2 T le_rfl
      rw [readLam, ite_eq_left hb, one_smul, cut_hZ, h0]
      rfl
    rw [hs]
    rcases lt_trichotomy x₀ (x i) with h | h | h
    · rw [min_eq_left h.le, max_eq_right h.le, sum_band h (hx i), ← add_assoc, F2.vec_add_self,
        zero_add]
    · rw [← h, min_self, max_self]
      have : band R C x₀ x₀ = ∅ := by
        ext b; simp only [band, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [this, Finset.sum_empty, add_zero]
    · rw [min_eq_right h.le, max_eq_left h.le, sum_band h hx₀, add_comm (zrow R C (x i)),
        ← add_assoc, F2.vec_add_self, zero_add]
  · obtain ⟨t, b⟩ := c
    simp only [readLam]
    refine ite_eq_right fun hb => ?_
    obtain ⟨hR, hon'⟩ := hon i b hb
    simp only [chgE, mem_filter, mem_univ, true_and] at hc
    rcases hc with hc | hc
    · exact hR hc.2
    · exact hc.2.2 ((hon' _ hc.2.1).trans (hon' _ (by omega)).symm)
  · simp only [zrow] at hi hj
    split_ifs at hi hj with h1 h2
    · exact hinj (h1.symm.trans h2)
    all_goals exact absurd rfl ‹_›
  · exact hinj ((cut_hook_row r a k u v _ hi).trans (cut_hook_row r a k u v _ hj).symm)

end TVRowCut
