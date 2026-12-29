/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import FTQCLean.ForMathlib.Combinatorics.SeparatedMoments
import FTQCLean.Machine.Transport.RailStack
import FTQCLean.Machine.Transport.RailMoments
import FTQCLean.Machine.Transport.RailRates

/-!
# Rigid rows with vanishing moments

A stencil specifies distinct seats around a primary for several
sets of partners. Each set has the same initial word. Polynomial
phases cancel separately in every set. The relative coordinates
refer to the configurations in the machine trace.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome Polynomial

namespace AtomArray.Transport.Rail

noncomputable section

open Cat (W)
open Cat.Contacts (Register Tips)

set_option synthInstance.maxSize 2048

/-- One pattern for each reuse class of a primary. The primary at
offset zero is common to all patterns and has coefficient +1. -/
structure Stencil (M : Type) [Fintype M] (n k : ℕ) where
  word : M → F2
  width : ℕ
  seat : Fin n → M → ℕ
  positive : ∀ i b, 0 < seat i b
  inside : ∀ i b, seat i b < width
  unique : ∀ i j b c, seat i b = seat j c → i = j ∧ b = c
  balanced : ∀ (p : ℝ[X]), p.degree < k → ∀ (x δ : ℝ) (i : Fin n),
    p.eval x + ∑ b, Collective.spin (word b) * p.eval (x + δ * seat i b) = 0

def Moment.stencil (k n : ℕ) : Stencil (Branch k) n k where
  word := initial
  width := spanWidth k n
  seat i := offset i.val
  positive i := Moment.positive i.val
  inside i := Moment.inside i.isLt
  unique _ _ _ _ h := ⟨Fin.ext (distinct h).2, (distinct h).1⟩
  balanced p h x δ i := Moment.balanced p h x δ i.val

variable {M Q U : Type} {n k s t d u : ℕ} [Fintype M]
  [Fintype Q] [Fintype U] [DecidableEq M] [DecidableEq Q] [DecidableEq U]

namespace Stack

abbrev SupplyOf (Q U : Type) (s : ℕ) (w : M → F2)
    [Fintype Q] [Fintype U] [DecidableEq Q] [DecidableEq U] : Supply Q U s :=
  ⟨M × Stock Q U s, inferInstance, inferInstance, Prod.snd, fresh w⟩

abbrev scheme (Q U : Type) (s : ℕ) (w : M → F2)
    [Fintype Q] [Fintype U] [DecidableEq Q] [DecidableEq U] : Scheme Q U s where
  stock := SupplyOf Q U s w
  Field := M × Stock Q U s → ℝ
  shield t := Stack.shield (allocate t) w
  word _ := rfl
  owner t a ha i := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    rfl
  m := Fintype.card M
  width _ := by simp [shield, all]

abbrev Atoms (Q U : Type) (s : ℕ) (M : Type) := (Q ⊕ W U s) ⊕ (M × Stock Q U s)

omit [DecidableEq M] [DecidableEq Q] [DecidableEq U] in
theorem count :
    Fintype.card (Atoms Q U s M) = (Fintype.card Q + (s + 2) * Fintype.card U) +
      Fintype.card M * (Fintype.card Q + (3 * s + 5) * Fintype.card U) := by
  simp only [Atoms, Stock, W, Wire, Cat.Record, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  ring

end Stack

namespace Stencil

section

variable {u v : Finset ℕ} {a : ℕ}

private theorem equal_signed (ha : a ∈ u) (hd : Disjoint u v)
    (hf : ∀ x ∈ u ∪ v, a ≤ x) (he : SeparatedMoments.Equal k u v)
    (p : ℝ[X]) (hp : p.degree < k) (z δ : ℝ) (m : ℕ) :
    p.eval z + ∑ b : ↥((u ∪ v).erase a),
      Collective.spin (if b.val ∈ u then 0 else 1) *
        p.eval (z + δ * ((m * (b.val - a) : ℕ) : ℝ)) = 0 := by
  let w (x : ℕ) : F2 := if x ∈ u then 0 else 1
  let f (x : ℕ) := p.eval ((z - δ * m * a) + δ * m * x)
  have hg : (∑ x ∈ u ∪ v, Collective.spin (w x) * f x) = 0 := by
    rw [sum_union hd]
    have hu : (∑ x ∈ u, Collective.spin (w x) * f x) = ∑ x ∈ u, f x :=
      sum_congr rfl fun x hx => by simp [w, hx, Collective.spin]
    have hv : (∑ x ∈ v, Collective.spin (w x) * f x) = ∑ x ∈ v, -f x :=
      sum_congr rfl fun x hx => by
        have hh : x ∉ u := fun g => disjoint_left.mp hd g hx
        simp [w, hh, Collective.spin]
    rw [hu, hv, sum_neg_distrib]
    have hh : ∑ i ∈ u, f i = ∑ i ∈ v, f i := he.affine p hp (z - δ * m * a) (δ * m)
    rw [hh, add_neg_cancel]
  have hm : a ∈ u ∪ v := mem_union_left _ ha
  rw [← add_sum_erase _ _ hm, ← sum_attach] at hg
  refine Eq.trans ?_ hg
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun b _ => ?_)
  · simp [f, w, ha, Collective.spin]
  · have hx := hf _ (mem_of_mem_erase b.property)
    rw [Nat.cast_mul, Nat.cast_sub hx]
    exact congrArg (Collective.spin (w b.val) * ·) (congrArg p.eval (by ring))

/-- Pack the positive differences from a common origin. Dilating
a finite set by m preserves its moment equations, and the sphere
prevents collisions with any of the other dilates. -/
def pack (ha : a ∈ u) (hd : Disjoint u v) {l : ℕ}
    (hf : ∀ x ∈ u ∪ v, a ≤ x ∧ x < 2 ^ l)
    (he : SeparatedMoments.Equal k u v) (hs : SeparatedMoments.Avoids n (u ∪ v)) :
    Stencil ↥((u ∪ v).erase a) n k where
  word b := if b.val ∈ u then 0 else 1
  width := n * 2 ^ l
  seat i b := (i.val + 1) * (b.val - a)
  positive i b := by
    obtain ⟨hne,hx⟩ := mem_erase.mp b.property
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt ((hf b.val hx).1.lt_of_ne hne.symm))
  inside i b := by
    have h := (hf _ (mem_of_mem_erase b.property)).2
    exact (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (Nat.sub_le _ _) h)
      (Nat.succ_pos i.val)).trans_le (Nat.mul_le_mul_right _ i.isLt)
  unique i j b c h := by
    obtain ⟨hb,hb'⟩ := mem_erase.mp b.property
    obtain ⟨hc,hc'⟩ := mem_erase.mp c.property
    obtain ⟨hi,hj⟩ := hs.separate (mem_union_left _ ha) hb' hc'
      ((hf _ hb').1.lt_of_ne hb.symm) ((hf _ hc').1.lt_of_ne hc.symm) i j h
    exact ⟨hi, Subtype.ext hj⟩
  balanced p hp x δ i :=
    equal_signed ha hd (fun y hy => (hf y hy).1) he p hp x δ _

/-- With n reuse classes per primary, a stencil exists with
near-quadratic width in the order k for every fixed n. The number
of active atoms includes the primary. -/
theorem sparse (hn : 0 < n) (hk : 0 < k) :
    let l := SeparatedMoments.bits n k
    ∃ (m : Finset ℕ) (S : Stencil m n k),
      m.card + 1 ≤ (l + 2) * k ^ 2 ∧ S.width = n * 2 ^ l := by
  obtain ⟨u,v,a,ha,hd,hc,hf,he,hs⟩ := SeparatedMoments.exists_pair hn hk
  refine ⟨_,pack ha hd hf he hs,?_,rfl⟩
  rw [card_erase_add_one (mem_union_left _ ha)]
  exact hc.trans (SeparatedMoments.count_le _ hk)

end

def bits (S : Stencil M n k) := max 2 (Nat.clog 2 S.width)

omit [DecidableEq M] in
theorem fits (S : Stencil M n k) : S.width ≤ 2 ^ S.bits :=
  (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

variable (S : Stencil M (s + 3) k)
local notation "A" => Q ⊕ W U s
local notation "B" => M × Stock Q U s
local notation "R" => Stack.Atoms Q U s M

def Placed (P : Rows A B t d) :=
  P.house = primaryOf ∘ Prod.snd ∧ P.seat = fun z => S.seat (level z.2) z.1

omit [DecidableEq Q] [DecidableEq U] [DecidableEq M] [Fintype Q] [Fintype U] in
theorem owner (P : Rows A B t d) (hp : S.Placed P) (i : Fin (s + 3)) (b : M) (j : A) :
    P.house (Stack.link (allocate i) b j) = j := by
  rw [hp.1]
  exact primaryOf_allocate i j

omit [DecidableEq Q] [DecidableEq U] [DecidableEq M] in
theorem place (hd : S.bits ≤ t + 1) (hn : 2 ^ S.bits * Fintype.card A ≤ 2 * 4 ^ t) :
    ∃ P : Rows A B t S.bits, S.Placed P := by
  apply Rows.place (primaryOf ∘ Prod.snd) (fun z => S.seat (level z.2) z.1)
    (fun z => S.positive _ _) (fun z => (S.inside _ _).trans_le S.fits) _ hd hn
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  obtain ⟨hi,hb⟩ := S.unique _ _ _ _ hy
  exact Prod.ext hb (fixed_layout (Prod.ext hx hi))

/-- Full coordinates, including all unselected atoms. -/
def Aligned (p : R → Point) :=
  ∀ b z, p (.inr (b,z)) - p (.inl (primaryOf z)) = (3 * (S.seat (level z) b : ℤ), 0)

omit [DecidableEq Q] [DecidableEq U] [DecidableEq M] [Fintype Q] [Fintype U] in
theorem home (P : Rows A B t d) (hp : S.Placed P) : S.Aligned (centre P.layout) := by
  intro b z
  rw [P.centre_eq, P.centre_eq]
  ext <;> simp [Rows.column, Rows.row, Rows.group, Rows.offset, hp.1, hp.2]
  ring

private theorem terminal {N : _root_.Machine} {σ : Schedule N} {c : N.Conf} {z : Trace N}
    (h : Schedule.run N c σ = some z) : Schedule.confAt N c σ σ.length = z.finalConf := by
  induction σ generalizing c z with
  | nil =>
    simp only [Schedule.run, Option.some.injEq] at h
    subst z
    rfl
  | cons a l ih =>
    obtain ⟨_,z',hz,rfl⟩ := Schedule.run_cons_eq_some h
    exact ih (z := z') hz

variable {params : Params} {F : ℕ → ℕ} {Z : Finset Point} {m : FlatCircuit (Stack.Atoms Q U s M)}

theorem trajectory (P : Rows A B t d) (hp : S.Placed P)
    (v : Excursion params u F Z P.bundle.peers (centre P.layout) m) (l : ℕ) :
    S.Aligned (Schedule.confAt (Machine params R) (layout params (centre P.layout))
      v.path.out.ops l).pos ∧
    S.Aligned (Schedule.confAt (Machine params R) (layout params v.bay) v.path.back.ops l).pos := by
  have he (b z) : P.bundle.peers (.inr (b,z)) (.inl (primaryOf z)) := by
    change P.house (b,z) = _
    rw [hp.1]
    rfl
  have ho (i : ℕ) : S.Aligned (Schedule.confAt (Machine params R)
      (layout params (centre P.layout)) v.path.out.ops i).pos :=
    fun b z => (v.outward.offset (he b z) i).trans (S.home P hp b z)
  have hb : S.Aligned v.bay := by
    have h := ho v.path.out.ops.length
    have hh : Schedule.confAt (Machine params R) (layout params (centre P.layout))
        v.path.out.ops v.path.out.ops.length = layout params v.bay :=
      (terminal v.path.out.run).trans v.path.out.final
    rw [hh] at h
    exact h
  exact ⟨ho _, fun b z => (v.inward.offset (he b z) l).trans (hb b z)⟩

/-- Integrated field on an entire array, with an independent
function of the horizontal coordinate on each row. -/
def sample (p : R → Point) (f : ℤ → ℝ → ℝ) : R → ℝ :=
  fun i => f (p i).2 (p i).1

/-- The unprotected part of a general angle profile. Every
secondary angle, even on dormant partners, is absorbed exactly. -/
def defect (i : Fin (s + 3)) (θ : R → ℝ) : A → ℝ :=
  fun a => θ (.inl a) + ∑ b, Collective.spin (S.word b) * θ (.inr (b, allocate i a))

omit [DecidableEq Q] [DecidableEq U] [DecidableEq M] [Fintype Q] [Fintype U] in
theorem split (i : Fin (s + 3)) (θ : R → ℝ) :
    θ = Sum.elim (S.defect i θ) 0 + Stack.profile (allocate i) S.word (θ ∘ Sum.inr) := by
  funext a
  rcases a with a | b <;> simp [defect, Stack.profile]

omit [DecidableEq Q] [DecidableEq U] [DecidableEq M] [Fintype Q] [Fintype U] in
theorem evaluate {p : R → Point} (hp : S.Aligned p)
    (i : Fin (s + 3)) (f : ℤ → ℝ → ℝ) (a : A) :
    let x := p (.inl a)
    S.defect i (sample p f) a = f x.2 x.1 +
      ∑ b, Collective.spin (S.word b) *
        f x.2 (x.1 + 3 * (S.seat (level (allocate i a)) b : ℝ)) := by
  dsimp only [defect, sample]
  refine congrArg (_ + ·) (sum_congr rfl fun b _ => ?_)
  have he := sub_eq_iff_eq_add.mp (hp b (allocate i a))
  rw [primaryOf_allocate, add_comm] at he
  simp [he]

omit [DecidableEq Q] [DecidableEq U] [DecidableEq M] [Fintype Q] [Fintype U] in
theorem reject {p : R → Point} (hp : S.Aligned p)
    (i : Fin (s + 3)) (f : ℤ → ℝ[X]) (hf : ∀ y, (f y).degree < k) :
    S.defect i (sample p fun y x => (f y).eval x) = 0 := by
  funext a
  rw [S.evaluate hp]
  exact S.balanced _ (hf _) _ _ _

theorem evolution (i : Fin (s + 3)) (θ : R → ℝ) :
    let e : A ↪ Stock Q U s := allocate i
    let t := θ ∘ Sum.inr
    Echo.rotation θ = Echo.rotation (Sum.elim (S.defect i θ) 0) *
      (Stack.scalar e S.word t • Stack.field e S.word t) := by
  dsimp only
  conv => lhs; rw [S.split i θ, Echo.rotation_add]
  rw [← Stack.wave_eq, ← Stack.diagonal_wave]

omit [DecidableEq Q] [DecidableEq U] in
theorem polynomial {p : R → Point} (hp : S.Aligned p)
    (i : Fin (s + 3)) (f : ℤ → ℝ[X]) (hf : ∀ y, (f y).degree < k) :
    let e : A ↪ Stock Q U s := allocate i
    let θ := sample p fun y x => (f y).eval x
    Echo.rotation θ =
      Stack.scalar e S.word (θ ∘ Sum.inr) • Stack.field e S.word (θ ∘ Sum.inr) := by
  classical
  dsimp only
  have hz : Sum.elim (0 : A → ℝ) (0 : B → ℝ) = 0 := by
    funext a
    cases a <;> rfl
  rw [S.evolution i, S.reject hp i f hf, hz, Echo.rotation_zero, Matrix.one_mul]

variable {J K V : Type} {nx nz : ℕ} [Fintype J] [Fintype K] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq V] {C : CSSCode Q}

local notation "Y" => Tips J K V
local notation "Primary" => Register J K Q V s

/-- The same schedule and cost bounds apply to every polynomial
rotation history and every allowed collective response. -/
theorem realize (D : Quantum.Design C J K V (s + 1)) (τ : Perm (Fin s))
    (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz)) (hτ : ∀ i, τ i ≠ i)
    {e h v : ℕ} (hz : Zoned params) (he : 0 < e) (hs : params.tMove ≤ h)
    (hr : 6 * u * 2 ^ (e - 1) ≤ v * h ^ e) :
    let d := S.bits
    let N := footprintSize d (Fintype.card Primary)
    let t := bitsPerSide e N
    let g := matchingCount s nx nz
    let m := Fintype.card M
    ∃ (P : Rows Primary (M × Stock Q Y s) t d)
      (L : Compiled (Stack.scheme Q Y s S.word) D τ cx cz params u (fun x => v * x ^ e)
        (footprint t) P.bundle.peers (centre P.layout)),
      S.Placed P ∧ L.SizedFor (ticks e h) t d ∧ Function.Injective (centre P.layout) ∧
      (footprint t).card ≤ 72 * (4 ^ e * N) ∧
      Implements params u (fun x => v * x ^ e) (footprint t)
        (centre P.layout) (centre P.layout) L.emits L.ops.length L.time ∧
      L.ops.length ≤ g * (48 * (t + 1) + 5) + 7 + additions g m * pairSteps d ∧
      L.time ^ (2 * e) ≤ timeScale params e h d g m ^ (2 * e) * (4 ^ e * N) ∧
      L.ticks ≤ L.ops.length + L.time + g * (2 * m) + (s + 4 + 2 * m) ∧
      L.localTicks ≤ localLimit params (ticks e h) d s nx nz m ∧
      L.pulses = unitaryCount s nx nz m := by
  let d := S.bits
  let N := footprintSize d (Fintype.card Primary)
  let t := bitsPerSide e N
  have h₂ : 2 ≤ d := le_max_left _ _
  have hd : 0 < d := by omega
  have hm : 0 < N := footprint_pos _ _
  obtain ⟨ha,hb⟩ := cells_bound he hm
  obtain ⟨ht,hn⟩ := footprint_fits hd ha
  obtain ⟨P,hP⟩ := S.place (Q := Q) (U := Y) ht hn
  let H := Stack.scheme Q Y s S.word
  have ha (i) : ∀ a ∈ (H.shield i).tracks, ∀ j, P.house (a j) = j := by
    intro a ha j
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact S.owner P hP i b j
  obtain ⟨L,hL⟩ := compile H D τ cx cz hτ (hz.array he hs hr t) P ht ha
  obtain ⟨h₁,h₂',h₃⟩ := L.totals hL
  exact ⟨P,L,hP,hL,centre_injective _,(card_footprint _).trans (Nat.mul_le_mul_left 72 hb),
    L.implements,(h₁.trans (more_steps _ _ _ _ _ _)).trans
      (Nat.add_le_add_right (step_saving _ _ _ ht h₂) _),
    (Nat.pow_le_pow_left h₂' _).trans (power_bound _ _ _ _ _ _ he hd hm ht),h₃⟩

end Stencil

end

end AtomArray.Transport.Rail
