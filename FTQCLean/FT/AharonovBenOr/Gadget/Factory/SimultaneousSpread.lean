/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SimultaneousBackAction

/-!
# Earlier fill faults can exceed two sites of accepted spread

The suffix of the real fill can carry a faulty seed to a further
target. Opposite faults in the two probes hide the displacement
from the preliminary test. This construction uses the actual
coefficient block order and needs no chosen enumeration.
-/

open Matrix Finset
open FTQCLean.AharonovBenOr.ZeroLabelEncoder

namespace FTQCLean.AharonovBenOr.PreparedFactory


variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

private theorem cut_filter_tail_length {A : Type} (P : A → Bool) (l : List A)
    (k : ℕ) (h : k < (l.filter P).length) :
    ∃ (before : List A) (a : A) (after : List A), l = before ++ a :: after ∧
      P a ∧ (after.filter P).length = k := by
  induction l using List.reverseRecOn generalizing k with
  | nil => simp at h
  | append_singleton l a ih =>
    by_cases ha : P a
    · cases k with
      | zero => exact ⟨l, a, [], rfl, ha, rfl⟩
      | succ k =>
        have hk : k < (l.filter P).length := by
          simpa [List.filter_append, ha, Nat.add_comm, Nat.succ_eq_add_one] using h
        obtain ⟨before, b, after, he, hb, hn⟩ := ih k hk
        refine ⟨before, b, after ++ [a], ?_, hb, ?_⟩
        · rw [he, List.append_assoc]
          rfl
        · simp [List.filter_append, ha, hn]
    · have hk : k < (l.filter P).length := by simpa [List.filter_append, ha] using h
      obtain ⟨before, b, after, he, hb, hn⟩ := ih k hk
      refine ⟨before, b, after ++ [a], ?_, hb, ?_⟩
      · rw [he, List.append_assoc]
        rfl
      · simp [List.filter_append, ha, hn]

omit [DecidableEq I] in
private theorem coeff_nonzero_outside (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : Fin d) (t : Outside e) :
    coeff (encode α ha h₀ e) j t.val ≠ 0 := by
  classical
  let v := encode α ha h₀ e (Pi.single j 1)
  have hread (k : Fin d) : v (e k) = (Pi.single j (1 : ZMod p) : Seed d p) k :=
    congrFun (readSeeds_encode α ha h₀ e (Pi.single j 1)) k
  have hvn : v ≠ 0 := by
    intro h
    simpa [h] using hread j
  have hmin := zeroLabel_nonzero_weight p α ha h₀ (encode_mem α ha h₀ e (Pi.single j 1)) hvn
  change Fintype.card I < hammingNorm v + d at hmin
  change v t.val ≠ 0
  intro ht
  let Z := (univ : Finset (Fin d)).erase j |>.map e
  have hnot : t.val ∉ Z := by
    intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp h
    exact t.property ⟨k, hk⟩
  have hcard : (insert t.val Z).card = d := by
    rw [Finset.card_insert_of_notMem hnot]
    dsimp only [Z]
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    have hd : 0 < d := Fin.pos j
    omega
  have hle : (insert t.val Z).card ≤ (univ.filter fun i => v i = 0).card := by
    apply Finset.card_le_card
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact ht
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hmem
      rw [hread, Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1]
  have he := card_eq_card_filter_eq_zero_add_hammingNorm v
  rw [hcard] at hle
  omega

/-- A cut immediately after the penultimate coefficient block of
one seed. The only remaining coefficient block from that seed
writes to another target, regardless of the order of the other
seeds' coefficient blocks. -/
theorem nativeFill_three_word (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : Fin d)
    (hm : Fintype.card I = 3 * d + 1) :
    ∃ (before after : List (FeedbackGate I p)) (g : FeedbackGate I p) (u : Word I p),
      ZeroLabelEncoder.schedule e (encode α ha h₀ e) = before ++ g :: after ∧
      (∀ i ∉ g.ports, u i = 0) ∧ hammingNorm (FeedbackGate.schedulePerm after u) = 3 := by
  classical
  let L := encode α ha h₀ e
  let sites := (univ : Finset (Fin d × Outside e)).toList
  let P := fun a : Fin d × Outside e => decide (a.1 = j)
  have hOut : 1 < Fintype.card (Outside e) := by
    change 1 < Fintype.card (↥((Set.range e)ᶜ) : Type)
    rw [Fintype.card_compl_set, Fintype.card_range e, Fintype.card_fin, hm]
    have hd := Fin.pos j
    omega
  obtain ⟨t₁, t₂, ht⟩ := Fintype.one_lt_card_iff.mp hOut
  have hmem (t : Outside e) : (j, t) ∈ sites.filter P := by
    simp [sites, P]
  have hlen : 1 < (sites.filter P).length := by
    have hpos := List.length_pos_of_mem (hmem t₁)
    by_contra hn
    obtain ⟨a, he⟩ := List.length_eq_one_iff.mp (by omega : (sites.filter P).length = 1)
    have ht₁ : (j, t₁) = a := by simpa [he] using hmem t₁
    have ht₂ : (j, t₂) = a := by simpa [he] using hmem t₂
    exact ht (congrArg Prod.snd (ht₁.trans ht₂.symm))
  obtain ⟨pre, a, rest, hsites, ha₁, hn⟩ := cut_filter_tail_length P sites 1 hlen
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hn
  have haj : a.1 = j := of_decide_eq_true ha₁
  have hbj : b.1 = j := by
    have hmem : b ∈ rest.filter P := by simp [hb]
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  have ha_ne_b : a.2.val ≠ b.2.val := by
    intro he
    have hab : a = b := Prod.ext (haj.trans hbj.symm) (Subtype.ext he)
    have hnr : a ∉ rest := by
      have hs : sites.Nodup := Finset.nodup_toList _
      rw [hsites, List.nodup_append] at hs
      exact (List.nodup_cons.mp hs.2.1).1
    apply hnr
    rw [hab]
    have hbf : b ∈ rest.filter P := by rw [hb]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp hbf).1
  have hpre : coeff L a.1 a.2.val ≠ 0 := coeff_nonzero_outside p α ha h₀ e a.1 a.2
  have hpost : coeff L b.1 b.2.val ≠ 0 := coeff_nonzero_outside p α ha h₀ e b.1 b.2
  let g : FeedbackGate I p := .sum (e a.1) a.2.val (fun h => a.2.property ⟨a.1, h⟩)
  let before := fillSchedule e L pre ++ List.replicate ((coeff L a.1 a.2.val).val - 1) g
  let after := fillSchedule e L rest
  let u : Word I p := Pi.single (e j) 1 + Pi.single a.2.val 1
  have hcut : ZeroLabelEncoder.schedule e L = before ++ g :: after := by
    have hk : (coeff L a.1 a.2.val).val ≠ 0 := by
      intro h
      apply hpre
      rw [← ZMod.natCast_zmod_val (coeff L a.1 a.2.val), h, Nat.cast_zero]
    change fillSchedule e L sites = _
    rw [hsites, fillSchedule_append, fillSchedule_cons]
    change fillSchedule e L pre ++ (List.replicate (coeff L a.1 a.2.val).val g ++ after) = _
    rw [show (coeff L a.1 a.2.val).val = ((coeff L a.1 a.2.val).val - 1) + 1 by omega,
      List.replicate_add]
    simp [before, List.append_assoc]
  have hport (i : I) (hi : i ∉ g.ports) : u i = 0 := by
    have hne : i ≠ e j ∧ i ≠ a.2.val := by
      simpa [g, FeedbackGate.ports, haj] using hi
    simp [u, Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2]
  have hsource (k : Fin d) : u (e k) = if k = j then 1 else 0 := by
    have hne : e k ≠ a.2.val := fun h => a.2.property ⟨k, h⟩
    simp [u, Pi.single_apply, hne]
  have hs : FeedbackGate.schedulePerm after u = u + Pi.single b.2.val (coeff L b.1 b.2.val) := by
    funext i
    rw [show after = fillSchedule e L rest from rfl, fillSchedule_apply]
    let f := fun q : Fin d × Outside e => if i = q.2.val then coeff L q.1 q.2.val * u (e q.1)
      else 0
    have hsum (r : List (Fin d × Outside e)) :
        (r.map f).sum = ((r.filter P).map f).sum := by
      induction r with
      | nil => rfl
      | cons q r ih =>
        by_cases h : q.1 = j
        · simp [P, h, ih]
        · have hzero : f q = 0 := by simp [f, hsource, h]
          simp [P, h, ih, hzero]
    change u i + (rest.map f).sum = _
    rw [hsum, hb]
    simp [f, hsource, hbj, Pi.single_apply]
  refine ⟨before, after, g, u, hcut, hport, ?_⟩
  rw [hs]
  let v : Word I p := u + Pi.single b.2.val (coeff L b.1 b.2.val)
  have hsa : e j ≠ a.2.val := fun h => a.2.property ⟨j, h⟩
  have hsb : e j ≠ b.2.val := fun h => b.2.property ⟨j, h⟩
  have hv : Finset.univ.filter (fun i => v i ≠ 0) = {e j, a.2.val, b.2.val} := by
    ext i
    rcases eq_or_ne i (e j) with rfl | hs
    · simp [v, u, hsa, hsb, Pi.single_eq_of_ne]
    rcases eq_or_ne i a.2.val with rfl | hta
    · simp [v, u, hsa.symm, ha_ne_b, Pi.single_eq_of_ne]
    rcases eq_or_ne i b.2.val with rfl | htb
    · simp [v, u, hsb.symm, ha_ne_b.symm, hpost, Pi.single_eq_of_ne]
    · simp [v, u, hs, hta, htb]
  change (Finset.univ.filter fun i => v i ≠ 0).card = 3
  rw [hv]
  simp [hsa, hsb, ha_ne_b]

/-- An actual pair of independent local preparation replacements
can pass both predicates and leave the retained block at distance
three. This rules out a uniform radius-two budget, even with all
later operations fault free. -/
theorem simultaneousPreparation_distance_three (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 2 ≤ d)
    (hm : Fintype.card I = 3 * d + 1) :
    ∃ (loc : NativePreparationLocation p α ha h₀ e)
      (K₃ K₄ : Matrix (loc.Local p) (loc.Local p) ℂ) (o : TailOutput Unit I p),
      (∀ c ∈ zeroLabelCode α h₀ d, 3 ≤ hammingDist o.1.1.1.1.2 c) ∧
      (∃ c ∈ zeroLabelCode α h₀ d, hammingDist o.1.1.1.1.2 c = 3) ∧
      simultaneousPreparationBranch p Unit α ha h₀ e loc loc K₃ K₄ 0 o () ≠ 0 := by
  let j : Fin d := ⟨0, by omega⟩
  obtain ⟨before, after, g, u, cut, hport, hweight⟩ := nativeFill_three_word p α ha h₀ e j hm
  obtain ⟨K₃, K₄, o, ho, hn⟩ := oppositeFill_accepted_word p α ha h₀ e hm
    before after g cut u hport
  obtain ⟨hlo, hhi⟩ := oppositeWord_exact_distance p α ha h₀ hm
    (FeedbackGate.schedulePerm after u) (by omega)
  rw [hweight] at hlo hhi
  refine ⟨.fill before after g cut, K₃, K₄, o, ?_, ?_, hn⟩
  · rwa [ho]
  · rwa [ho]

end FTQCLean.AharonovBenOr.PreparedFactory
