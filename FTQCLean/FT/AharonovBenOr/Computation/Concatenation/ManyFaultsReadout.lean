/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ManyFaultsGates

/-!
# Readout and loading of a concatenated code with several faults

The boundary for `k` faults becomes a `Coding` with a classical report. A block is read by the
decoder followed by a majority vote. A letter given in many copies is loaded by the loader of the
concatenated code followed by one recovery, which confines the damage to few inner blocks.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H : Alphabet Q} {e j k n l m N t r : ℕ}

/-- A word of a damaged operator differs from a word of the operator only in few blocks. -/
theorem near_word {p : F → B} {T M : Act Q F X} (hm : M ∈ near p n T) {x : Wire F Q}
    {a : Wire X Q} (hx : M x a ≠ 0) :
    ∃ (D : Finset B) (y : Wire F Q), D.card ≤ n ∧ (∀ i ∉ blockSites p D, x i = y i) ∧
      T y a ≠ 0 := by
  by_contra! h
  apply hx
  refine Submodule.span_induction (p := fun N _ => N x a = 0) ?_ rfl ?_ ?_ (near_banks hm)
  · rintro _ ⟨D, L, hD, hL, rfl⟩
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun y _ => ?_
    by_cases hy : bank L x y = 0
    · rw [hy, zero_mul]
    rw [h D y hD fun i hi => ?_, mul_zero]
    obtain ⟨z, hz⟩ := hL i fun hn => hi (mem_blockSites.mpr hn)
    by_contra hne
    refine hy (prod_eq_zero (mem_univ i) ?_)
    change L i (x i) (y i) = 0
    rw [hz, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]
  · intro M N _ _ hm hn
    rw [Matrix.add_apply, hm, hn, zero_add]
  intro z M _ hm
  rw [Matrix.smul_apply, hm, smul_zero]

theorem dist_of_agree {x y : Wire S Q} {s : Finset S} (h : ∀ i ∉ s, x i = y i) :
    hammingDist x y ≤ s.card :=
  card_le_card fun i hi => by_contra fun hn => (mem_filter.mp hi).2 (h i hn)

theorem dist_self (x : Wire S Q) : hammingDist x x ≤ 1 :=
  (hammingDist_self x).trans_le (Nat.zero_le 1)

/-! ### The coding -/

variable {d : Code Q S} {p : S → B} {v : Script G S S}

/-- Words of the boundary near which the letter is still determined. -/
theorem Tolerant.report (h : Tolerant d p v k N) (hs : Separates d.embed e) (he : 2 * (N + 1) < e)
    (o : Q) {R : Mat (words S Q) Q} (hR : (nearCut d p k).write R) {x : Wire S Q} {a : Q}
    (hx : R x a ≠ 0) {y : Wire S Q} (hy : hammingDist x y ≤ 1) :
    nearLetter d o (N + 1) y = a := by
  obtain ⟨H, hH, rfl⟩ := hR
  obtain ⟨D, z, hD, hz, hn⟩ := near_word hH (x := x) (a := (oneBasis Q).symm a) hx
  have := h.few D hD
  have h₁ := dist_of_agree hz
  have h₂ := hammingDist_triangle y x z
  rw [hammingDist_comm y x] at h₂
  exact nearLetter_eq hs he o (by omega) hn

variable [Nonempty Q]

/-- The coding of a recovery that tolerates `k` faults, for a code whose words of different letters
are far apart. -/
def nearCoding (h : Tolerant d p v k N) (hs : Separates d.embed e) (he : 2 * (N + 1) < e)
    (o : Q) : Coding Q S where
  letter := o
  cut := nearCut d p k
  encode := outputBlock d.embed
  gram := d.block_gram
  writes := ⟨_, near_own _ _ _, rfl⟩
  decode := reported ((logical d v).reindex (Equiv.refl _) (oneBasis Q).symm)
    (nearLetter d o (N + 1))
  tp := reported_tp (KrausFamily.IsTP.reindex h.range.logical_tp _ _)
  reads i := by
    refine nearCut_read fun T hT => ?_
    refine reported_reads (L := {T | (nearCut d p k).write T}) (fun i T hT => ?_)
      (fun T hT x a hx => h.report hs he o hT hx (dist_self x))
      i hT
    refine (nearCut d p k).pair ⟨(logical d v).op i, fun R hR => ?_, rfl⟩ hT
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp
      (near_none (h.keeps (Nat.zero_le _) le_rfl (ideal_branch v i) hR))
    refine ⟨z, ?_⟩
    change d.embedᴴ * v.ideal.op i * R = _
    rw [Matrix.mul_assoc, ← hz, Matrix.mul_smul, d.gram]
  report := nearLetter d o (N + 1)
  support := reported_support

theorem nearCoding_margin (h : Tolerant d p v k N) (hs : Separates d.embed e)
    (he : 2 * (N + 1) < e) (o : Q) : (nearCoding h hs he o).Margin where
  same _ hR x _ hx := h.report hs he o hR hx (dist_self x)
  extra _ hR _ _ hx _ hy := h.report hs he o hR hx (adjacent_dist hy)

theorem nearCoding_linear (h : Tolerant d p v k N) (hs : Separates d.embed e)
    (he : 2 * (N + 1) < e) (o : Q) : LinearWrites (nearCoding h hs he o) :=
  ⟨⟨0, Submodule.zero_mem _, rfl⟩,
    fun _ _ ⟨U, hU, h₁⟩ ⟨V, hV, h₂⟩ => ⟨U + V, Submodule.add_mem _ hU hV, by rw [h₁, h₂]; rfl⟩,
    fun a _ ⟨U, hU, h₁⟩ => ⟨a • U, Submodule.smul_mem _ a hU, by rw [h₁]; rfl⟩⟩

/-! ### Readout -/

variable {c : Code Q S}

namespace Level

variable (L : Level G c m) [Nonempty S]

theorem towerDecode_near (hk : k < 2 ^ (t + 1)) (hN : spreadSize S k t < 2 ^ (r + 1))
    {f : Script G S S} (hf : Performs f c.embed (Code.repeat Q S)) (hn : n ≤ k)
    {M : Act Q (region S (t + 1) (block S r)) (region S (t + 1) (block S r))}
    (hm : Branch (L.towerDecode f t r) n M) {T : Act Q (region S (t + 1) (block S r)) one}
    (ht : T ∈ near (root S (t + 1) (block S r)) k (c.tower (t + 1) r).embed) :
    M * T ∈ near (root S (t + 1) (block S r)) n
      (Code.repeat Q (region S (t + 1) (block S r))) := by
  obtain ⟨a, b, P, R, rfl, hp, hr, rfl⟩ := hm
  have hi (i) : (repeatedRead c L.recovery (t + 1) (block S r)).op i * (P * T) ∈
      Submodule.span ℂ {fan Q (root S (r + 1) one)} := by
    refine near_hurt (P := fun T => (repeatedRead c L.recovery (t + 1) (block S r)).op i *
      (P * T) ∈ Submodule.span ℂ {fan Q (root S (r + 1) one)}) ?_ ?_ ?_ (fun D hD K hK => ?_) ht
    · rw [Matrix.mul_zero, Matrix.mul_zero]
      exact Submodule.zero_mem _
    · intro x y hx hy
      rw [Matrix.mul_add, Matrix.mul_add]
      exact Submodule.add_mem _ hx hy
    · intro a x hx
      rw [Matrix.mul_smul, Matrix.mul_smul]
      exact Submodule.smul_mem _ a hx
    exact L.decodeFront_branch hf (by omega) ((root_bound D hD).trans_lt hN) hp hK i
  have h := (L.decodeBack_finish hf t r).near hr hi
  rw [decode_word] at h
  rw [Matrix.mul_assoc]
  exact near_mono (Nat.le_add_left _ _) h

/-- Majority vote after the decoder gives the letter, with `n` faults in the decoder and changes
of the outcome on `s`, if `s.card + n ≤ k`. -/
theorem towerDecode_vote [Nontrivial Q] (hk : k < 2 ^ (t + 1))
    (hN : spreadSize S k t + k < 2 ^ (r + 1)) {f : Script G S S}
    (hf : Performs f c.embed (Code.repeat Q S)) (o : Q)
    {s : Finset (region S (t + 1) (block S r))} (hn : s.card + n ≤ k)
    {M : Act Q (region S (t + 1) (block S r)) (region S (t + 1) (block S r))}
    (hm : Branch (L.towerDecode f t r) n M)
    {E : Matrix (Wire (region S (t + 1) (block S r)) Q) Q ℂ}
    (hE : (nearCut (c.tower (t + 1) r) (root S (t + 1) (block S r)) k).write E)
    {x : Wire (region S (t + 1) (block S r)) Q} {a : Q}
    (hx : (M * E) x a ≠ 0)
    {y : Wire (region S (t + 1) (block S r)) Q} (hy : ∀ i ∉ s, x i = y i) :
    Reader.voteRow (region S (t + 1) (block S r)) o y = a := by
  classical
  obtain ⟨T, hT, rfl⟩ := hE
  have h := L.towerDecode_near hk (by omega) hf (by omega : n ≤ k) hm hT
  have hx' : (M * T) x ((oneBasis Q).symm a) ≠ 0 := hx
  obtain ⟨D, z, hD, hz, hr⟩ := near_word h hx'
  have hz' : z = fun _ => a := by
    by_contra hne
    exact hr (ite_eq_right hne)
  have hs := (L.towerRecovery_corrects (t := t) hN).strict_margin
  have hc := (root_bound (S := S) (t := t) D (hD.trans (by omega : n ≤ k)))
  have hu := card_union_le (blockSites (root S (t + 1) (block S r)) D) s
  refine Reader.voted_row _ _ _ (blockSites (root S (t + 1) (block S r)) D ∪ s) (by omega) ?_
  intro i hi
  have hh := not_or.mp (mt mem_union.mpr hi)
  rw [← hy i hh.2, hz i hh.1, hz']

/-! ### Loading -/

/-- One recovery confines damage on few sites to few inner blocks. -/
theorem towerRecovery_sector (hN : N + n < 2 ^ (r + 1)) (hn : n < 2 ^ (t + 1))
    {M : Act Q (region S (t + 1) (block S r)) (region S (t + 1) (block S r))}
    (hm : Branch (L.towerRecovery t r) n M) {T : Act Q (region S (t + 1) (block S r)) one}
    (ht : T ∈ sector (c.tower (t + 1) r) N) :
    M * T ∈ near (root S (t + 1) (block S r)) n (c.tower (t + 1) r).embed := by
  refine on_sector (fun s hs x y => ?_) ht
  rw [patch_factor]
  refine L.towerRecovery_branch hN hn (s := s) (Nat.add_le_add_right hs n) hm
    (hurt_bank fun i hi => ?_)
  exact ⟨1, (factors_off s x y i (of_decide_eq_false hi)).trans (one_smul ℂ _).symm⟩

end Level

omit [Nonempty Q] in
theorem blanks_factor {c : Code Q S} {a : Q} {M : Act Q S start} (hm : M ∈ blanks c a N) :
    ∃ T ∈ sector c N, M = T * loadWord (A := one) fun _ => a := by
  induction hm using Submodule.span_induction with
  | mem M h => exact h
  | zero => exact ⟨0, Submodule.zero_mem _, (Matrix.zero_mul _).symm⟩
  | add X Y _ _ hx hy =>
    obtain ⟨T, hT, rfl⟩ := hx
    obtain ⟨U, hU, rfl⟩ := hy
    exact ⟨T + U, Submodule.add_mem _ hT hU, (Matrix.add_mul _ _ _).symm⟩
  | smul z X _ hx =>
    obtain ⟨T, hT, rfl⟩ := hx
    exact ⟨z • T, Submodule.smul_mem _ z hT, (Matrix.smul_mul _ _ _).symm⟩

omit [Nonempty Q] in
/-- The transversal shifts act on the words of the concatenated code as on one letter. -/
theorem columns_shift {U : Mat Q Q}
    (h : bank (fun _ : S => U) * c.embed = c.embed * bank fun _ : one => U) (A : Ports) :
    bank (fun _ : grid A S => U) * c.columns A = c.columns A * bank fun _ : A => U := by
  have hb (i : A) : onRow (fun _ : grid A S => U) i * outputBlock c.embed =
      outputBlock c.embed * U := by
    have e := congrArg outputBlock h
    refine Eq.trans ?_ (e.trans ?_)
    · rfl
    ext x a
    change ∑ z : Wire one Q, c.embed x z * (∏ i : one, U (z i) a) = ∑ b, _
    rw [← Equiv.sum_comp (oneBasis Q).symm]
    refine sum_congr rfl fun b _ => ?_
    exact congrArg (_ * ·) (Fintype.prod_unique (ι := Unit) fun _ => U b a)
  have he : groupOutputs (bank (fun _ : grid A S => U) * c.columns A) =
      groupOutputs (c.columns A * bank fun _ : A => U) := by
    rw [group_error, group_right, group_columns, bank_mul, funext hb]
  rw [← flat_group (bank (fun _ : grid A S => U) * c.columns A), he, flat_group]

omit [Nonempty Q] in
theorem deep_shift {U : Mat Q Q}
    (h : bank (fun _ : S => U) * c.embed = c.embed * bank fun _ : one => U) (r : ℕ) (A : Ports) :
    bank (fun _ : region S r A => U) * c.deep r A = c.deep r A * bank fun _ : A => U := by
  induction r generalizing A with
  | zero => exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  | succ r ih =>
    change bank (fun _ : region S r (grid A S) => U) * (c.deep r (grid A S) * c.columns A) =
      c.deep r (grid A S) * c.columns A * _
    rw [← Matrix.mul_assoc, ih, Matrix.mul_assoc, columns_shift h]
    exact (Matrix.mul_assoc _ _ _).symm

omit [Nonempty Q] in
theorem tower_shift {U : Mat Q Q}
    (h : bank (fun _ : S => U) * c.embed = c.embed * bank fun _ : one => U) (t r : ℕ) :
    bank (fun _ : region S t (block S r) => U) * (c.tower t r).embed =
      (c.tower t r).embed * bank fun _ : one => U := by
  change _ * (c.deep t (block S r) * c.deep (r + 1) one) = c.deep t (block S r) *
    c.deep (r + 1) one * _
  rw [← Matrix.mul_assoc, deep_shift h t, Matrix.mul_assoc, Matrix.mul_assoc]
  exact congrArg _ (deep_shift h (r + 1) one)

omit [Nonempty Q] in
theorem tower_acts {D : Control G} {o : Q}
    (h : ∀ a, bank (fun _ : S => (D.shift a).val) * c.embed =
      c.embed * bank fun _ : one => (D.shift a).val)
    (ho : ∀ a, ∃ z : ℂ, bank (fun _ : one => (D.shift a).val) *
      loadWord (A := one) (fun _ => o) = z • loadWord (A := one) fun _ => a) (t r : ℕ) :
    D.Acts (c.tower t r) o := by
  intro a
  obtain ⟨z, hz⟩ := ho a
  refine ⟨z, ?_⟩
  rw [← Matrix.mul_assoc, tower_shift (h a), Matrix.mul_assoc, hz, Matrix.mul_smul]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
