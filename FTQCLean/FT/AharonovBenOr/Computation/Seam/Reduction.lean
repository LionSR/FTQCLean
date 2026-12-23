/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Radii

/-!
# Level reduction with charged boundary radii

Auxiliary gates with ideal behaviour, hidden labels, and the reduction of a circuit at spread two
without a condition on its external wires.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

section

variable {c : Code Q S} {P : Book G S m} {p : J → Bool}

/-!
## Restricting a charged circuit to actual labels
-/

section

def retain (p z : J → Bool) (j : J) : Bool := p j && z j

def child (p : J → Bool) (j : J × Fin m) : Bool := p j.1

theorem retain_on {j : J} (hp : p j) (a : Record J m) :
    retain (child p) a ∘ Prod.mk j = a ∘ Prod.mk j := by
  funext t
  simp [retain, child, hp]

theorem retain_off {j : J} (hp : p j = false) (a : Record J m) :
    retain (child p) a ∘ Prod.mk j = fun _ => false := by
  funext t
  simp [retain, child, hp]

variable [DecidableEq J]

structure Watch (P : Book G S m) (c : Code Q S) (ℓ w : ℕ) (u : Net G J A B)
    (p : J → Bool) (f : A → Rule J m 1) where
  out : B → Rule J m 1
  marks : J → Rule J m w
  charge : ∀ a, 2 * paid (flags marks a) (u.events.filter p).toFinset + heat out a ≤
    strikes a (u.events.filter p).toFinset + heat f a
  fits : ∀ (a : Record J m) (z : J → Bool), (∀ j ∈ u.events.filter p, z j = (marks j).run a) →
    {e : Fit c (level ℓ f a) (level ℓ out a) (u.path (retain p z))
      (grouping ((P.grow u).path (retain (child p) a))) //
      (∀ j, z j = false) → ∀ i, e.output i = false}

def Watch.full {u : Net G J A B} {f : A → Rule J m 1}
    (t : Watch P c ℓ w u (fun _ => true) f) : Trace P c ℓ w u f where
  out := t.out
  marks := t.marks
  charge a := by simpa using t.charge a
  fits a z hz := by
    have h := t.fits a z (by simpa using hz)
    have hz' : retain (fun _ => true) z = z := by funext j; simp [retain]
    have ha : retain (child (fun _ => true)) a = a := by funext j; simp [retain, child]
    rw [hz', ha] at h
    exact h

end

/-!
## An ideal auxiliary gate consumes any allowed incident radius without a new charge
-/

section

variable [DecidableEq J]

def seen (j : J) (g : G.Symbol) (f : G.input g → Rule J m 1) (hj : p j)
    (t : Trace P c ℓ w (.gate j g) f) : Watch P c ℓ w (.gate j g) p f where
  out := t.out
  marks := t.marks
  charge a := by simpa [Net.events, hj] using t.charge a
  fits a z hz := by
    have h := t.fits a z (by simpa [Net.events, hj] using hz)
    rw [Book.grow, Net.path_index, retain_on hj, Net.path, retain, hj, Bool.true_and]
    rw [Book.grow, Net.path_index, Net.path] at h
    exact h

theorem quiet (hp : Holds P c ℓ) (g : G.Symbol) :
    grouping ((P.recipe g).path (fun _ => false)) ≤
      lanes c ℓ (fun _ => 1) (alphabetSpace G g) := by
  obtain ⟨s, hn, hh⟩ := hp g (fun _ => false)
  rw [tally_false] at hn
  cases s with
  | quiet => exact hh (by simp [Signal.cost])
  | _ => simp [Signal.cost] at hn

def unseen (hl : 1 ≤ ℓ) (hp : Holds P c ℓ) (j : J)
    (g : G.Symbol) (f : G.input g → Rule J m 1) (hj : p j = false) :
    Watch P c ℓ w (.gate j g) p f where
  out := fun _ => Rule.zero
  marks := fun _ => Rule.zero
  charge a := by simp [Net.events, hj, paid, strikes, heat_zero]
  fits a z _ := by
    rw [Book.grow, Net.path_index, retain_off hj, Net.path, retain, hj]
    have ha (i : G.input g) : level ℓ f a i ≤ ℓ := by
      unfold level
      split <;> omega
    exact ⟨Fit.good ha (quiet hp g), fun _ _ => rfl⟩

end

/-!
## Labels of proof-only hardware can repeat and cannot introduce faults
-/

def watch [DecidableEq J] (x : Q) (hl : 1 < ℓ) (hp : Holds P c ℓ) (hw : Bounded G w)
    (u : Net G J A B) (p : J → Bool)
    (hd : (u.events.filter p).Nodup) (f : A → Rule J m 1) :
    Watch P c ℓ w u p f := by
  induction u with
  | gate j g =>
    by_cases hj : p j
    · exact seen j g f hj (atom x hl hp hw j g f)
    exact unseen hl.le hp j g f (Bool.eq_false_iff.mpr hj)
  | thenDo u v hu hv =>
    rw [Net.events, List.filter_append] at hd
    let l := hu (List.nodup_append.mp hd).1 f
    let r := hv (List.nodup_append.mp hd).2.1 l.out
    refine ⟨r.out, stitch (u.events.filter p) l.marks r.marks, ?_, ?_⟩
    · intro a
      rw [Net.events, List.filter_append, paid_stitch hd, strikes_append hd]
      have := l.charge a
      have := r.charge a
      omega
    intro a z hz
    rw [Net.events, List.filter_append] at hz
    rw [Book.grow, Net.path, Net.path]
    obtain ⟨x, _⟩ := l.fits a z (stitch_left hz)
    obtain ⟨y, hy⟩ := r.fits a z (stitch_right hd hz)
    exact ⟨(y.compose x).restrict (grouping_serial _), hy⟩
  | both u v hu hv =>
    rw [Net.events, List.filter_append] at hd
    let l := hu (List.nodup_append.mp hd).1 (f ∘ Sum.inl)
    let r := hv (List.nodup_append.mp hd).2.1 (f ∘ Sum.inr)
    refine ⟨Sum.elim l.out r.out, stitch (u.events.filter p) l.marks r.marks, ?_, ?_⟩
    · intro a
      have he : heat f a = heat (f ∘ Sum.inl) a + heat (f ∘ Sum.inr) a :=
        Fintype.sum_sum_type (fun i => ((f i).run a).toNat)
      rw [Net.events, List.filter_append, paid_stitch hd, heat_side, strikes_append hd, he]
      have := l.charge a
      have := r.charge a
      omega
    intro a z hz
    rw [Net.events, List.filter_append] at hz
    have he : level ℓ f a =
        Sum.elim (level ℓ (f ∘ Sum.inl) a) (level ℓ (f ∘ Sum.inr) a) := by
      funext i
      cases i <;> rfl
    rw [Book.grow, Net.path, Net.path, Net.path, level_side, he]
    obtain ⟨x, hx⟩ := l.fits a z (stitch_left hz)
    obtain ⟨y, hy⟩ := r.fits a z (stitch_right hd hz)
    refine ⟨(x.tensor y).restrict (grouping_parallel _), ?_⟩
    rintro h (i | j)
    · exact hx h i
    exact hy h j
  | wires u i o hu =>
    let l := hu hd (f ∘ i.symm)
    refine ⟨l.out ∘ o, l.marks, ?_, ?_⟩
    · intro a
      rw [Net.events, heat_comp]
      exact (l.charge a).trans_eq (congrArg (_ + ·) (heat_comp _ _ _))
    intro a z hz
    rw [Book.grow, Net.path, Net.path]
    have he : level ℓ (f ∘ i.symm) a ∘ i = level ℓ f a := by
      funext j
      simp [level]
    rw [← he]
    obtain ⟨x, hx⟩ := l.fits a z hz
    exact ⟨(x.reroute o i).restrict (grouping_route o i), fun h j => hx h (o j)⟩

/-!
## The physical occurrences stay injective after hiding auxiliary labels
-/

theorem parent_active (P : Book G S m) (u : Net G J A B) (x : J × Fin m)
    (h : x ∈ (P.grow u).events.filter (child p)) : x.1 ∈ u.events.filter p := by
  obtain ⟨hx, he⟩ := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨P.parent_mem u x hx, he⟩

private theorem combine (P : Book G S m) (u : Net G J A B) (v : Net G J C F)
    (h : ((u.events ++ v.events).filter p).Nodup)
    (hu : (u.events.filter p).Nodup → ((P.grow u).events.filter (child p)).Nodup)
    (hv : (v.events.filter p).Nodup → ((P.grow v).events.filter (child p)).Nodup) :
    (((P.grow u).events ++ (P.grow v).events).filter (child p)).Nodup := by
  rw [List.filter_append, List.nodup_append] at h ⊢
  refine ⟨hu h.1, hv h.2.1, ?_⟩
  intro x hx y hy he
  exact h.2.2 _ (parent_active P _ _ hx) _ (parent_active P _ _ hy) (congrArg Prod.fst he)

theorem grow_active (hs : P.Schedule d b) (u : Net G J A B)
    (hu : (u.events.filter p).Nodup) :
    ((P.grow u).events.filter (child p)).Nodup := by
  induction u with
  | gate j g =>
    exact (hs.once_grow (Net.gate (G := G) j g) (List.nodup_singleton _)).filter _
  | thenDo u v a b => exact combine P u v hu a b
  | both u v a b => exact combine P u v hu a b
  | wires u i o a => exact a hu

def scope (m : ℕ) : (r : ℕ) → {J : Type} → (J → Bool) → sites m r J → Bool
  | 0, _, p => p
  | r + 1, _, p => scope m r (child p)

end

/-!
## Physical substitutions propagate their own boundary radii through an arbitrary network
-/

section

variable {W : Target.SetUp Q} {c : Code Q S}

variable [DecidableEq J] {P : Book G S m}

def trace (x : Q) (hl : 1 < ℓ) (hp : Holds P c ℓ) (hw : Bounded G w)
    (u : Net G J A B) (hd : u.events.Nodup) (f : A → Rule J m 1) :
    Trace P c ℓ w u f :=
  (watch x hl hp hw u (fun _ => true) (by simpa using hd) f).full

end

/-!
## Removing comparison maps even on broken external wires
-/

section

variable {c : Code Q S} {a : A → ℕ} {b : B → ℕ} {d : C → ℕ} {f : F → ℕ}

variable {U : Space Q B A} {V : Space (words S Q) B A}

theorem Fit.remove (h : Fit c a b U V) {L : B → Mat Q (words S Q)} {R : A → Mat (words S Q) Q}
    (hl : ∀ j, (cut c (b j)).read (L j)) (hr : ∀ i, (cut c (a i)).write (R i))
    {T : Act (words S Q) B A} (ht : T ∈ V) :
    bank L * T * bank R ∈ U := by
  refine Submodule.span_induction (p := fun S _ => bank L * S * bank R ∈ U) ?_ ?_ ?_ ?_
    (h.inside ht)
  · rintro _ ⟨D, E, G, hd, he, hg, rfl⟩
    obtain ⟨a, m, ha, hm, hom⟩ :=
      splice (β := h.output) (α := Clean B) (fun j _ => hl j) he
    obtain ⟨n, c, hn, hc, him⟩ := splice (β := Clean A) hd (fun i _ => hr i)
    obtain ⟨x, hx⟩ := scalar_bank ha
    obtain ⟨y, hy⟩ := scalar_bank hc
    have hm' := h.before (h.after hg hm) hn
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hom, Matrix.mul_assoc _ (bank D),
      him, hx, hy, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact U.smul_mem _ (U.smul_mem _ hm')
  · simp
  · intro S T _ _ hs ht
    rw [Matrix.mul_add, Matrix.add_mul]
    exact U.add_mem hs ht
  · intro c T _ ht
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact U.smul_mem _ ht

def Fit.uniform (h : Fit c a b U V) (ha : ∀ i, k ≤ a i) (hb : ∀ i, b i ≤ k) :
    Fits (cut c k) U V where
  input := h.input
  output := h.output
  before := h.before
  after := h.after
  inside := by
    refine h.inside.trans (Submodule.span_mono ?_)
    rintro _ ⟨L, T, F, hL, hT, hF, rfl⟩
    refine ⟨L, T, F, ?_, ?_, hF, rfl⟩
    · intro i hi
      obtain ⟨D, hd, he⟩ := hL i hi
      exact ⟨D, fun _ ht => hd _ (sector_mono c (ha i) ht), he⟩
    intro i hi
    obtain ⟨D, hd, he⟩ := hT i hi
    exact ⟨D, sector_mono c (hb i) hd, he⟩

theorem upper (hl : 1 ≤ ℓ) (g : B → Rule J m 1) (r : Record J m) (i : B) :
    level ℓ g r i ≤ ℓ := by
  unfold level
  split <;> omega

end

section

variable {W : Target.SetUp Q} {c : Code Q S}

/-!
## Unconditional reduction with charges shared along intermediate wires
-/

section

variable [DecidableEq J] {P : Book G S m} {v : Script H S S} {u : Net G J A B}
    {f : A → Rule J m 1}

theorem Trace.reduce (t : Trace P c ℓ w u f)
    (hc : Corrects c q v) (hl : 1 ≤ ℓ) (hk : ℓ ≤ q)
    (a : Record J m) (z : J → Bool) (hz : ∀ j ∈ u.events, z j = (t.marks j).run a)
    {M : Act Q (grid B S) (grid A S)} (hm : M ∈ (P.grow u).path a)
    (i : (compareBlocks c v B).Index) :
    (compareBlocks c v B).op i * M * c.columns A ∈ u.path z := by
  rw [compare_matrix, group_columns]
  exact (t.fits a z hz).val.remove
    (fun j => hc.use_reads ((upper hl _ _ _).trans hk) (i j))
    (fun _ => code_writes _ _) (blocks_mem hm)

theorem Trace.calm (t : Trace P c ℓ w u (fun _ => Rule.zero)) (a : Record J m) :
    2 * paid (flags t.marks a) u.events.toFinset + heat t.out a ≤
      strikes a u.events.toFinset := by
  simpa only [heat_zero, Nat.add_zero] using t.charge a

theorem Trace.single (t : Trace P c ℓ w u (fun _ => Rule.zero)) (a : Record J m)
    (ha : strikes a u.events.toFinset ≤ 1) :
    ∀ j ∈ u.events, (t.marks j).run a = false := by
  intro j hj
  have hn := (t.calm a).trans ha
  have hs : ((t.marks j).run a).toNat ≤ paid (flags t.marks a) u.events.toFinset :=
    single_le_sum (f := fun i => (flags t.marks a i).toNat) (fun _ _ => Nat.zero_le _)
      (List.mem_toFinset.mpr hj)
  cases he : (t.marks j).run a
  · rfl
  rw [he] at hs
  change 1 ≤ _ at hs
  omega

end

/-!
## The supplied code at the printed two-spread bound for one physical level
-/

section

open Target

variable (h : Definition20 (alphabet W) W S q ℓ)

variable (hf : W.letters.Finite) (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)

include hf hl hq in
theorem one_level :
    ∃ (m d p w : ℕ) (P : Book (alphabet W).clocked S m),
      0 < m ∧ 0 < d ∧ 0 < p ∧ P.Schedule d p ∧ P.Aligned (counterpart W) ∧
      ∀ (J : Type) [DecidableEq J] (A B : Ports) (u : Net (alphabet W).clocked J A B),
        u.events.Nodup →
        ∃ z : J → Rule J m w, ∀ a : Record J m,
          2 * paid (flags z a) u.events.toFinset ≤ strikes a u.events.toFinset ∧
          ∀ M ∈ (P.grow u).path a, ∀ i,
            (compareBlocks h.code h.recovery B).op i * M * h.code.columns A ∈
              u.path (flags z a) := by
  let _ := h.sites
  let _ := clockedFinite hf
  let L := prepared h hf hl hq
  let m := L.count + 1
  have hm : L.count ≤ m := Nat.le_succ _
  obtain ⟨w, hw⟩ := finite_width (G := (alphabet W).clocked)
  refine ⟨m, L.time, L.width, w, L.matched hm, Nat.succ_pos _, L.time_pos, L.width_pos,
    L.schedule hm h.ports, L.aligned hm, ?_⟩
  intro J _ A B u hn
  let t := trace W.blank hl (prepared_holds h hl hq hf hm) hw u hn (fun _ => Rule.zero)
  refine ⟨t.marks, fun a => ⟨(Nat.le_add_right _ _).trans (t.calm a), ?_⟩⟩
  exact fun _ hM i => t.reduce h.corrects hl.le (by omega) a _ (fun _ _ => rfl) hM i

end

end

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
