/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Excursion
import FTQCLean.Machine.Transport.Rail.Layout
import FTQCLean.Machine.Transport.Rail.Gates

/-!
# Whole-row transport to remote entangling gates

The primary and all of its partner atoms always travel together
except for a short approach to the CZ. Only the second primary
in each pair takes the final two-unit step.
-/

open Finset

namespace AtomArray.Transport.Rail.Rows

variable {A B : Type} {params : Params} {F ticks : ℕ → ℕ} {u d t : ℕ}
  {W : Finset Point} (p : Rows A B t d)

def bundle : Bundle (A ⊕ B) A d where
  toFun i := (p.group i, ⟨p.offset i, p.offset_lt i⟩)
  inj' := fun _ _ h => p.distinct (Prod.mk.inj h).1 (congrArg Fin.val (Prod.mk.inj h).2)

theorem primary_zero {i : A ⊕ B} (h : p.offset i = 0) : i = .inl (p.group i) :=
  p.distinct rfl h

theorem index_lt (hd : d ≤ t + 1) (i : A) :
    p.x i / 2 ^ d < 2 ^ (t + 1 - d) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← pow_add, Nat.add_sub_of_le hd]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by positivity)) (p.width _)

def index (hd : d ≤ t + 1) (i : A) : Fin (2 ^ (t + 1 - d)) :=
  ⟨_,p.index_lt hd i⟩

theorem index_eq (hd : d ≤ t + 1) (i : A) :
    2 ^ d * (p.index hd i).val = p.x i :=
  Nat.mul_div_cancel' (p.aligned i)

theorem coords {i j : A} (hx : p.x i = p.x j) (hy : p.y i = p.y j) : i = j := by
  by_contra hne
  have := p.separate _ _ hne
  have : 0 < (2 : ℕ) ^ d := by positivity
  omega

def home (hd : d ≤ t + 1) : A ↪ Bundle.Bay (t + 1) d where
  toFun i := (p.index hd i, ⟨2 * p.y i, by have := p.height i; rw [pow_succ']; omega⟩)
  inj' := by
    intro i j h
    apply p.coords
    · rw [← p.index_eq hd i, ← p.index_eq hd j, (Prod.mk.inj h).1]
    · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (congrArg Fin.val (Prod.mk.inj h).2)

theorem aligned_home (hd : d ≤ t + 1) :
    p.bundle.place hd (p.home hd) = p.layout := by
  apply Function.Embedding.ext
  intro i
  refine Prod.ext (Fin.ext ?_) rfl
  exact congrArg (· + p.offset i) (p.index_eq hd (p.group i))

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {ps : List (A × A)}

theorem arrive (h : GridSpec params t u F ticks) (hw : square 0 (3 * 2 ^ (t + 1)) ⊆ W)
    (hd : d ≤ t + 1) (hm : (ps.flatMap fun e => [e.1, e.2]).Nodup) :
    ∃ (q : A ↪ Bundle.Bay (t + 1) d) (z : A ⊕ B → Point)
      (a : Leg params u F W (centre (p.bundle.place hd q)) z),
      a.ns = ticks 0 ∧
      (Machine params (A ⊕ B)).valid (Transport.layout params z)
        (.rydberg (edges B ps)) = true := by
  obtain ⟨r,hr,hr'⟩ := matching_owners hm
  let b (i : A) := if r i = i then 0 else 1
  have hb (i) : b i = 0 ∨ b i = 1 := by unfold b; split <;> simp
  have pair {i j} (hij : (i,j) ∈ ps) : b i = 0 ∧ b j = 1 := by
    obtain ⟨hne,hi,hj⟩ := hr i j hij
    simp [b, hi, hj, hne]
  have height (i) : 2 * p.y (r i) + b i < 2 ^ (t + 1) := by
    have := p.height (r i)
    have := hb i
    rw [pow_succ']
    omega
  let q : A ↪ Bundle.Bay (t + 1) d :=
    ⟨fun i => (p.index hd (r i), ⟨_,height i⟩), by
      intro i j he
      have hx : p.x (r i) = p.x (r j) := by
        rw [← p.index_eq hd, ← p.index_eq hd (r j), (Prod.mk.inj he).1]
      have hy : 2 * p.y (r i) + b i = 2 * p.y (r j) + b j :=
        congrArg Fin.val (Prod.mk.inj he).2
      have := hb i
      have := hb j
      by_contra hn
      rcases hr' i j hn (p.coords hx (by omega)) with he | he <;> have := pair he <;> omega⟩
  let X (i : A ⊕ B) := p.x (r (p.group i)) + p.offset i
  let Y (i : A ⊕ B) := p.y (r (p.group i))
  let step (i : A ⊕ B) := if p.offset i = 0 then b (p.group i) else 0
  let row (i : A ⊕ B) := 2 * Y i + b (p.group i)
  let centreAt := centre (p.bundle.place hd q)
  have pos (i) : centreAt i = (3 * (X i : ℤ) + 1, 3 * (row i : ℤ) + 1) := by
    refine Prod.ext ?_ rfl
    change 3 * ((2 ^ d * (p.index hd (r (p.group i))).val + p.offset i : ℕ) : ℤ) + 1 = _
    rw [p.index_eq]
  let z (i : A ⊕ B) : Point := (3 * (X i : ℤ) + 1,
    3 * (row i : ℤ) + 1 - 2 * step i)
  have dir (i) : step i = 0 ∨ step i = b (p.group i) := by unfold step; split <;> simp
  have rel (i) : step i = 0 ∨ step i = 1 := by have := dir i; have := hb (p.group i); omega
  have inj {i j} (hx : X i = X j) (hy : row i = row j) : i = j := by
    apply centre_injective (p.bundle.place hd q)
    change centreAt i = centreAt j
    rw [pos, pos, hx, hy]
  have hz (i) : z i ∈ square 0 (3 * 2 ^ (t + 1)) := by
    have hi := centre_mem (p.bundle.place hd q) i
    change centreAt i ∈ _ at hi
    rw [pos] at hi
    have := dir i
    have := hb (p.group i)
    simp only [square, mem_product, mem_Ico, Prod.fst_zero, Prod.snd_zero, z, row] at hi ⊢
    omega
  have hc := h.clock 0 (Nat.zero_lt_succ _)
  let a : Leg params u F W centreAt z := ⟨ticks 0,
    fun i => hw (centre_mem _ _), fun i => hw (hz i), hc.1, by
      intro i j hne
      have hxy : X i = X j → row i ≠ row j := fun hx hy => hne (inj hx hy)
      have := rel i
      have := rel j
      simp only [nonCrossingPairB, h.minSep, pos, z, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      omega, by
      intro i
      refine (Nat.mul_le_mul_left _ ?_).trans hc.2
      have := rel i
      simp only [span, z, pos, pow_zero]
      omega, by
      refine ⟨(0,-2), Or.inl rfl, fun i => ?_⟩
      rcases rel i with hi | hi
      · left
        simp [z, pos, hi]
      · right
        simp [z, pos, hi, Prod.ext_iff]
        omega⟩
  refine ⟨q,z,a,rfl,?_⟩
  simp only [Machine, validRydbergB, Bool.and_eq_true, nodupB_iff, List.all_eq_true,
    decide_eq_true_eq, Transport.layout, Function.comp_apply]
  refine ⟨⟨disjoint_edges hm,?_⟩,?_⟩
  · intro l hl
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp hl
    obtain ⟨_,hi,hj⟩ := hr i j hij
    obtain ⟨bi,bj⟩ := pair hij
    refine ⟨⟨h.zone _ (hz _),h.zone _ (hz _)⟩, le_trans (b := (1 : ℤ)) ?_ h.gate⟩
    simp [distSq, z, X, row, Y, step, offset, group, hi, hj, bi, bj]
    ring_nf
    exact le_rfl
  · intro i j hne _ _ hn
    refine h.safe.trans_le (distSq_of_gap ?_)
    have := dir i
    have := dir j
    have := hb (p.group i)
    have := hb (p.group j)
    by_cases hx : X i = X j
    · have hy : row i ≠ row j := fun hy => hne (inj hx hy)
      by_cases hy' : Y i = Y j
      · have ho : r (p.group i) = r (p.group j) := by
          by_contra g
          have := p.separate _ _ g
          have := p.offset_lt i
          have := p.offset_lt j
          unfold X at hx
          unfold Y at hy'
          omega
        have he : p.offset i = p.offset j := by
          unfold X at hx
          rw [ho] at hx
          omega
        by_cases h₀ : p.offset j = 0
        · have ei := p.primary_zero (he.trans h₀)
          have ej := p.primary_zero h₀
          have ne : p.group i ≠ p.group j := fun gg => hne (p.distinct gg he)
          have hit : inPairsB (edges B ps) i j = true := by
            rw [inPairsB, List.any_eq_true]
            rcases hr' _ _ ne ho with e | e
            · exact ⟨_,List.mem_map_of_mem e, by simp [← ei, ← ej]⟩
            · exact ⟨_,List.mem_map_of_mem e, by simp [← ei, ← ej]⟩
          exact (Bool.false_ne_true (hn.symm.trans hit)).elim
        · right
          simp only [z, step, he, h₀, ite_false]
          omega
      · right
        unfold row at hy
        simp only [z, row]
        omega
    · left
      simp only [z]
      omega

def remoteSteps (t d : ℕ) := 24 * (t + 1 - d + (t + 1)) + 3

def remoteTime (params : Params) (ticks : ℕ → ℕ) (t d : ℕ) :=
  24 * ((∑ i ∈ range (t + 1 - d), ticks (d + i)) + ∑ i ∈ range (t + 1), ticks i) +
    2 * ticks 0 + params.tRydberg

theorem remote (h : GridSpec params t u F ticks) (hw : square 0 (3 * 2 ^ (t + 1)) ⊆ W)
    (hd : d ≤ t + 1) (hm : (ps.flatMap fun e => [e.1, e.2]).Nodup) :
    ∃ x : Excursion params u F W p.bundle.peers (centre p.layout) (emitRydberg (edges B ps)),
      x.steps ≤ remoteSteps t d ∧ x.time ≤ remoteTime params ticks t d ∧
      x.short = 1 + ticks 0 := by
  obtain ⟨q,z,a,ha,hv⟩ := p.arrive h hw hd hm
  have hx := p.bundle.route hd hw h.minSep h.clock (p.home hd) q
  rw [p.aligned_home] at hx
  obtain ⟨v,hout,hback,hl,ht⟩ := hx
  refine ⟨⟨_,z,v,⟨_,_,.leg a⟩,hout,hback,.rydberg (edges B ps),hv,by simp,rfl⟩,?_,?_,?_⟩
  · change 2 * (v.out.ops.length + 1) + 1 ≤ _
    unfold remoteSteps
    omega
  · change 2 * (v.out.trace.totalDur + a.ns) + params.tRydberg ≤ _
    unfold remoteTime
    omega
  · change 1 + a.ns = _
    rw [ha]

end AtomArray.Transport.Rail.Rows
