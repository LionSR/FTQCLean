/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Locality.Renew
import FTQCLean.FT.Generic.Locality.PlaneTime
import FTQCLean.FT.Generic.Stabilizer.Adaptive
import FTQCLean.FT.NearestNeighbor.TwoLines.Parallel

/-!
# Circuits on two lines whose qubits are used again, over the alphabet of a kit (Section 15.2.2)

A circuit of the qubit family placed on two lines (`MemTower.SiteSpec.Placed`) has one qubit in use
at a time at every site: a qubit is in use from a preparation to its last location before the next
preparation. This file makes every such use a system of its own (`Kit.KSpec.renew`) and gives every
location the direction of its two sites as its label. The result is a circuit over the qubit
alphabet with labels that is placed in time (`Kit.KSpec.PlacedInTime`) and tolerates the same faults
of the preparations of magic states, so it is an input of the tower of a kit on the square grid.

## Main definitions

* `Kit.KSpec.withTag`: a circuit with labels at its locations.
* `MemTower.QSpec.InjFirst`: every injection is the first location on its qubit.
* `SteaneKit.reuse`: the circuit over the qubit alphabet with a new system for every use of a qubit.

## Main statements

* `Kit.KSpec.placedInTime_renew`: the circuit with a new system for every use is placed in time.
* `SteaneKit.reuse_placedInTime`, `SteaneKit.reuse_fragTol`: the circuit `SteaneKit.reuse` is placed
  in time, and it tolerates the faults that the circuit tolerates.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 13.5, Section 15.2.2.
-/

open Finset

namespace HilbertMB

open HilbertStrip

/-! ### Labels and uses -/

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type}

/-- **A circuit with labels at its locations.** -/
def KSpec.withTag (s : KSpec A Out) {D : Type} (d : Fin (s.n + 2) → D) :
    KSpec (A.tag D) Out where
  n := s.n
  B := s.B
  M := s.M
  circ :=
    { prog :=
        { sh := fun i => (s.circ.prog.sh i, d i)
          pos := s.circ.prog.pos
          sel := s.circ.prog.sel
          upd := s.circ.prog.upd }
      input := s.circ.input
      input_norm := s.circ.input_norm
      m0 := s.circ.m0
      read := s.circ.read }

/-- Labels do not change the faults that a circuit tolerates. -/
theorem KSpec.FragTol.withTag [Fintype Out] [DecidableEq Out] {s : KSpec A Out}
    {fr : A.Sh → Bool} {x η : ℝ} {τ : Out → ℝ} (h : s.FragTol fr x η τ) {D : Type}
    (d : Fin (s.n + 2) → D) : (s.withTag d).FragTol (fun σ => fr σ.1) x η τ := h

variable [Inhabited Lb]

/-- **The circuit with a new system for every use is placed in time** (Gottesman, Section 15.2.2)
if every system has a location in the step before each of its locations that is not marked, two
systems in use at the same time are at different sites, where a use ends before the next marked
location, and the systems of a location have the relative positions of its shape. -/
theorem KSpec.placedInTime_renew {bs : ∀ σ, Fin (A.ar σ) → ℕ × ℕ} {s : KSpec A Out}
    {rs : Fin (s.n + 2) → Bool} {site : s.B → ℕ × ℕ} {τ : Fin (s.n + 2) → ℕ}
    (h : s.circ.prog.IsSched id τ)
    (hf : ∀ i j x, x ∈ s.circ.prog.blk i → x ∈ s.circ.prog.blk j → i < j → rs j = false →
      ∃ k, i ≤ k ∧ k < j ∧ x ∈ s.circ.prog.blk k ∧ τ k + 1 = τ j)
    (hl : ∀ x y q, (∃ i j, x ∈ s.circ.prog.blk i ∧ x ∈ s.circ.prog.blk j ∧ i ≤ j ∧ τ i ≤ q ∧
        q ≤ τ j ∧ ∀ k, i < k → k ≤ j → x ∈ s.circ.prog.blk k → rs k = false) →
      (∃ i j, y ∈ s.circ.prog.blk i ∧ y ∈ s.circ.prog.blk j ∧ i ≤ j ∧ τ i ≤ q ∧
        q ≤ τ j ∧ ∀ k, i < k → k ≤ j → y ∈ s.circ.prog.blk k → rs k = false) →
      site x = site y → x = y)
    (hp : ∀ i, ∃ o, ∀ c, site (s.circ.prog.pos i c) = o + bs (s.circ.prog.sh i) c) :
    (s.renew rs).PlacedInTime bs fun x => site x.1 := by
  -- two locations on one system are at the steps of their order
  have hlt : ∀ i j x, x ∈ s.circ.prog.blk i → x ∈ s.circ.prog.blk j → i < j → τ i < τ j := by
    intro i j x hi hj hij
    by_contra hle
    have hd := (h i j hij (not_lt.1 hle)).1
    rw [image_id, image_id] at hd
    exact disjoint_left.1 hd hi hj
  have hle : ∀ i j x, x ∈ s.circ.prog.blk i → x ∈ s.circ.prog.blk j → τ i ≤ τ j → i ≤ j :=
    fun i j x hi hj hij => not_lt.1 fun hji => absurd (hlt j i x hj hi hji) (not_lt.2 hij)
  have hmem : ∀ {i : Fin (s.n + 2)} {y : s.B × Fin (s.n + 3)},
      y ∈ (s.circ.renew rs).prog.blk i ↔
        y.1 ∈ s.circ.prog.blk i ∧ y.2 = s.circ.uses rs (i + 1) y.1 := ACircuit.mem_blk_renew
  -- no marked location acts on a system between two locations of one use
  have hun : ∀ {i j : Fin (s.n + 2)} {x : s.B}, s.circ.uses rs (i + 1) x =
      s.circ.uses rs (j + 1) x → ∀ k, i < k → k ≤ j → x ∈ s.circ.prog.blk k → rs k = false := by
    intro i j x he k hik hkj hk
    by_contra hr
    have h1 := ACircuit.uses_lt_uses_succ (C := s.circ) (rs := rs) (by simpa using hr) hk
    have h2 := s.circ.uses_mono rs (show i.val + 1 ≤ k.val from hik) x
    have h3 := s.circ.uses_mono rs (Nat.succ_le_succ (show k.val ≤ j.val from hkj)) x
    exact absurd (h1.trans_le (h3.trans (he.symm.le.trans h2))) (lt_irrefl _)
  refine ⟨⟨τ, fun i j hij hji => ?_, fun i j x hi hj hij => ?_, ?_⟩, hp⟩
  · obtain ⟨hd, h1⟩ := h i j hij hji
    refine ⟨?_, h1⟩
    rw [image_id, image_id] at hd ⊢
    exact disjoint_left.2 fun x hx hx' => disjoint_left.1 hd (hmem.1 hx).1 (hmem.1 hx').1
  · obtain ⟨hi1, hi2⟩ := hmem.1 hi
    obtain ⟨hj1, hj2⟩ := hmem.1 hj
    have hij' := (hle i j _ hi1 hj1 hij.le).lt_of_ne fun e => absurd hij (e ▸ lt_irrefl _)
    obtain ⟨k, hik, hkj, hk, hkt⟩ := hf i j _ hi1 hj1 hij'
      (hun (hi2.symm.trans hj2) j hij' le_rfl hj1)
    refine ⟨k, hmem.2 ⟨hk, le_antisymm ?_ ?_⟩, hkt⟩
    · exact hi2.le.trans (s.circ.uses_mono rs (Nat.succ_le_succ hik) _)
    · exact (s.circ.uses_mono rs (Nat.succ_le_succ hkj.le) _).trans hj2.symm.le
  · -- the uses of one system do not overlap
    have key : ∀ (b : s.B) (u u' : Fin (s.n + 3)) q, (s.circ.renew rs).prog.InUse τ (b, u) q →
        (s.circ.renew rs).prog.InUse τ (b, u') q → u' ≤ u := by
      rintro b u u' q ⟨i, j, hi, hj, hi', hj'⟩ ⟨i₂, j₂, hi₂, hj₂, hi₂', hj₂'⟩
      obtain ⟨hj1, hj2⟩ := hmem.1 hj
      obtain ⟨hi1, hi2⟩ := hmem.1 hi₂
      have h1 := hle i₂ j b hi1 hj1 (hi₂'.trans hj')
      exact hi2.le.trans ((s.circ.uses_mono rs (Nat.succ_le_succ h1) _).trans hj2.symm.le)
    have live : ∀ (x : s.B × Fin (s.n + 3)) q, (s.circ.renew rs).prog.InUse τ x q →
        ∃ i j, x.1 ∈ s.circ.prog.blk i ∧ x.1 ∈ s.circ.prog.blk j ∧ i ≤ j ∧ τ i ≤ q ∧
          q ≤ τ j ∧ ∀ k, i < k → k ≤ j → x.1 ∈ s.circ.prog.blk k → rs k = false := by
      rintro x q ⟨i, j, hi, hj, hi', hj'⟩
      obtain ⟨hi1, hi2⟩ := hmem.1 hi
      obtain ⟨hj1, hj2⟩ := hmem.1 hj
      exact ⟨i, j, hi1, hj1, hle i j _ hi1 hj1 (hi'.trans hj'), hi', hj', hun (hi2.symm.trans hj2)⟩
    rintro ⟨b, u⟩ ⟨b', u'⟩ q hx hy hxy
    obtain rfl : b = b' := hl b b' q (live _ q hx) (live _ q hy) hxy
    exact Prod.ext rfl (le_antisymm (key b u' u q hy hx) (key b u u' q hx hy))

end Kit

/-! ### Injections come first -/

namespace MemTower

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **Every preparation of a magic state is the first location on its qubit.** -/
def InjFirst (A : QSpec Q n Out) : Prop :=
  ∀ i j q, i < j → q ∈ A.blk i → q ∈ A.blk j → ¬ (A.kind j).IsInj

variable {A : QSpec Q n Out}

/-- Wait locations do not change this. -/
theorem InjFirst.wfill (h : A.InjFirst) (τ : Fin (n + 2) → ℕ) : (A.wfill τ).InjFirst := by
  intro y y' q hy hq hq' hi
  obtain ⟨⟨j, t⟩, rfl⟩ := (A.wEq τ).surjective y
  obtain ⟨⟨j', t'⟩, rfl⟩ := (A.wEq τ).surjective y'
  by_cases ht : t'.val < (A.wcells τ j').length
  · rw [A.wfill_kind_wait τ j' t' ht] at hi
    exact QK.not_isInj_idle _ hi
  · obtain rfl := A.eq_wlast_of_not_lt τ ht
    rw [wfill_kind_last] at hi
    rcases (A.wEq_lt_iff τ).1 hy with hj | ⟨he, ht'⟩
    · exact h j j' q hj (A.blk_wfill_subset τ j t hq) (A.blk_wfill_subset τ j' _ hq') hi
    · have h1 := A.wlen_of_isReset τ hi.isReset
      have h2 := (A.wlast τ j').isLt
      simp only at ht'
      omega

/-- Routes for the `CNOT`s do not change this. -/
theorem InjFirst.rconv (h : A.InjFirst) {R K : ℕ} (rt : Routes Q R K) : (A.rconv rt).InjFirst := by
  intro y y' q hy hq hq' hi
  obtain ⟨⟨j, t⟩, rfl⟩ := (A.rEq rt).surjective y
  obtain ⟨⟨j', t'⟩, rfl⟩ := (A.rEq rt).surjective y'
  cases j' using Fin.cases with
  | zero =>
    obtain ⟨q', l', he⟩ := A.rconv_kind_zero rt t'
    rw [he] at hi
    exact hi
  | succ j' =>
    have hm := A.rconv_kind_mem_succ rt j' t'
    have hi' := (isInj_iff_of_mem_rblock hm).1 hi
    have hl : (A.rblockI rt j'.succ).length = 1 := length_rblock_of_isInj rt hi'
    rcases (A.rEq_lt_iff rt).1 hy with hj | ⟨he, ht'⟩
    · cases j using Fin.cases with
      | zero =>
        obtain ⟨q', l', he⟩ := A.rconv_kind_zero rt t
        change q ∈ ((A.rconv rt).kind _).supp at hq
        rw [he] at hq
        obtain rfl := mem_singleton.1 hq
        change (q', some l') ∈ ((A.rconv rt).kind _).supp at hq'
        generalize (A.rconv rt).kind (A.rEq rt ⟨j'.succ, t'⟩) = a at hm hq'
        cases hk : A.kind j' with
        | inj q =>
          rw [hk] at hm
          obtain rfl := List.mem_singleton.1 hm
          exact absurd (mem_singleton.1 hq') (by simp)
        | _ => exact absurd hi' (by rw [hk]; exact id)
      | succ j =>
        exact h j j' q.1 (Fin.succ_lt_succ_iff.1 hj)
          (fst_mem_supp_of_mem_rblock (A.rconv_kind_mem_succ rt j t) hq)
          (fst_mem_supp_of_mem_rblock hm hq') hi'
    · have h2 := t'.isLt
      simp only at ht'
      omega

/-- The circuit on two lines has this property. -/
theorem InjFirst.lineBase (h : A.InjFirst) (τ : Fin (n + 2) → ℕ) (col : Q → ℕ) (H : ℕ) :
    (A.lineBase τ col H).spec.InjFirst :=
  ((h.wfill _).rconv _).wfill _

end QSpec

end MemTower

/-! ### The circuit over the alphabet -/

namespace SteaneKit

open KitMeas MemEC MemTower Kit

/-- The site of the square grid of a site of two lines: the first two rows. -/
def ladderPos (u : ℕ × Bool) : ℕ × ℕ := (u.1, u.2.toNat)

theorem ladderPos_injective : Function.Injective ladderPos := by
  rintro ⟨x, b⟩ ⟨x', b'⟩ h
  cases b <;> cases b' <;> simp_all [ladderPos]

/-- **Two neighbours on two lines have a direction.** -/
theorem exists_dirPos {u v : ℕ × Bool} (h : LadderAdj u v) :
    ∃ (d : Fin 4) (o : ℕ × ℕ), ladderPos u = o + dirPos d 0 ∧ ladderPos v = o + dirPos d 1 := by
  obtain ⟨x, b⟩ := u
  obtain ⟨x', b'⟩ := v
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3 | h3⟩
  · obtain rfl : x = x' := h1
    cases b <;> cases b'
    · exact absurd rfl h2
    · exact ⟨2, (x, 0), rfl, rfl⟩
    · exact ⟨3, (x, 0), rfl, rfl⟩
    · exact absurd rfl h2
  · obtain rfl : b = true := h1
    obtain rfl : b' = true := h2
    obtain rfl : x + 1 = x' := h3
    exact ⟨0, (x, 1), rfl, rfl⟩
  · obtain rfl : b = true := h1
    obtain rfl : b' = true := h2
    obtain rfl : x' + 1 = x := h3
    exact ⟨1, (x', 1), rfl, rfl⟩

variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {Out : Type}

/-- The location is a preparation of `|0⟩`. -/
def isPrep : QK Q → Bool
  | .prep _ => true
  | _ => false

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem isReset_iff {a : QK Q} : a.IsReset ↔ isPrep a = true ∨ a.IsInj := by
  cases a <;> simp [QK.IsReset, isPrep, QK.IsInj]

open Classical in
/-- **The direction of a location** on two lines: its two qubits are at two sites with this
direction. -/
noncomputable def ladderDir (T : SiteSpec (ℕ × Bool) Q Out) (i : Fin (T.n + 2)) : Fin 4 :=
  if h : ∃ (d : Fin 4) (o : ℕ × ℕ), ∀ c, ladderPos (T.site ((ofQSpec T.spec).circ.prog.pos i c)) =
    o + dirPos d c.val then h.choose else 0

/-- **A circuit on two lines over the qubit alphabet**, its locations with their directions as
labels. The final readout uses the memory only. -/
noncomputable def ladderSpec (T : SiteSpec (ℕ × Bool) Q Out) :
    KSpec ((alph True fun _ => ()).tag (Fin 4)) Out :=
  ((ofQSpec T.spec).withRd (fun _ => ()) fun m _ => T.spec.read m 0).withTag (ladderDir T)

/-- The locations of the circuit act on the qubits of the locations of the family. -/
theorem blk_ladderSpec (T : SiteSpec (ℕ × Bool) Q Out) (i : Fin (T.n + 2)) :
    (ladderSpec T).circ.prog.blk i = T.spec.blk i :=
  congrFun (blk_ofQSpec T.spec) i

/-- **The circuit over the qubit alphabet with a new system for every use of a qubit** (Gottesman,
Section 15.2.2): the locations of the circuit `T` on two lines, with their directions as labels; a
preparation of `|0⟩` starts a new use of its qubit. -/
noncomputable def reuse (T : SiteSpec (ℕ × Bool) Q Out) :
    KSpec ((alph True fun _ => ()).tag (Fin 4)) Out :=
  (ladderSpec T).renew fun i => isPrep (T.spec.kind i)

theorem reuse_n (T : SiteSpec (ℕ × Bool) Q Out) : (reuse T).n = T.n := rfl

/-- The relative positions of the qubits of a location on two lines. -/
theorem exists_pos_ladderDir {T : SiteSpec (ℕ × Bool) Q Out} (h : T.Placed LadderAdj)
    (i : Fin (T.n + 2)) : ∃ o, ∀ c, ladderPos (T.site ((ofQSpec T.spec).circ.prog.pos i c)) =
      o + dirPos (ladderDir T i) c.val := by
  have key : ∃ (d : Fin 4) (o : ℕ × ℕ), ∀ c,
      ladderPos (T.site ((ofQSpec T.spec).circ.prog.pos i c)) = o + dirPos d c.val := by
    have hc := h.1 i
    change ∃ (d : Fin 4) (o : ℕ × ℕ), ∀ c, ladderPos (T.site (posF (T.spec.kind i).op
      (injOK_true _) c)) = o + dirPos d c.val
    generalize T.spec.kind i = a at hc
    cases a with
    | cx q q' =>
      obtain ⟨d, o, h1, h2⟩ := exists_dirPos (hc q q' rfl)
      refine ⟨d, o, fun (c : Fin 2) => ?_⟩
      fin_cases c
      · exact h1
      · exact h2
    | prep q | had q | measZ q | measX q | pauli q f | phase q f | inj q =>
      refine ⟨0, ladderPos (T.site q), fun (c : Fin 1) => ?_⟩
      fin_cases c
      rfl
  unfold ladderDir
  rw [dite_eq_left key]
  exact key.choose_spec

/-- **The circuit with a new system for every use of a qubit is placed in time** (Gottesman,
Section 15.2.2): a site of the first two rows of the square grid holds one system in use at a
time. -/
theorem reuse_placedInTime {T : SiteSpec (ℕ × Bool) Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) (hI : T.spec.InjFirst) (hP : T.Placed LadderAdj) :
    ∃ site, (reuse T).PlacedInTime (dirBs (alph True fun _ => ())) site := by
  have hb := blk_ladderSpec T
  have hr : ∀ (i k : Fin (T.n + 2)) q, i < k → q ∈ T.spec.blk i → q ∈ T.spec.blk k →
      isPrep (T.spec.kind k) = false → ¬ (T.spec.kind k).IsReset := fun i k q hik hi hk h h' => by
    rcases isReset_iff.1 h' with h1 | h1
    · rw [h] at h1
      exact Bool.noConfusion h1
    · exact hI i k q hik hi hk h1
  refine ⟨_, KSpec.placedInTime_renew (s := ladderSpec T) (τ := T.time)
    (rs := fun i => isPrep (T.spec.kind i)) (site := fun q : Q => ladderPos (T.site q))
    (isSched_ofQSpec hS) (fun i j x hi hj hij hrs => ?_) (fun x y q hx hy hxy => ?_)
    (exists_pos_ladderDir hP)⟩
  · have hi' : x ∈ T.spec.blk i := (hb i).le hi
    have hj' : x ∈ T.spec.blk j := (hb j).le hj
    cases hp : T.spec.prev j x with
    | none => exact absurd hi' (T.spec.prev_eq_none_iff.1 hp i hij)
    | some k =>
      obtain ⟨h1, h2, h3⟩ := T.spec.prev_eq_some_iff.1 hp
      exact ⟨k, h3 i hij hi', h1, (hb k).ge h2,
        (hF j x hj' (hr i j x hij hi' hj' hrs) k hp).symm⟩
  · have key : ∀ x : Q, (∃ i j : Fin (T.n + 2), x ∈ (ladderSpec T).circ.prog.blk i ∧
        x ∈ (ladderSpec T).circ.prog.blk j ∧ i ≤ j ∧ T.time i ≤ q ∧ q ≤ T.time j ∧
          ∀ k, i < k → k ≤ j → x ∈ (ladderSpec T).circ.prog.blk k →
            isPrep (T.spec.kind k) = false) → T.spec.Live T.time x q := by
      rintro x ⟨i, j, hi, hj, hij, hi', hj', h⟩
      exact ⟨i, j, hij, (hb i).le hi, (hb j).le hj, hi', hj', fun k hik hkj hk =>
        hr i k x hik ((hb i).le hi) hk (h k hik hkj ((hb k).ge hk))⟩
    by_contra hne
    exact hP.2 x y q hne (key x hx) (key y hy) (ladderPos_injective hxy)

/-- The preparation of `|0⟩` leaves its qubit in `|0⟩`. -/
theorem place1_ket0bra_eq_zero (o : F2) {x : Fin 1 → F2} (h : x ≠ fun _ => default)
    (y : Fin 1 → F2) : BlockCode.place1 (0 : Fin 1) (Matrix.single (0 : F2) o (1 : ℂ)) x y = 0 := by
  have hx : x 0 ≠ 0 := fun h0 => h (funext fun c => by
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact h0)
  rw [CompiledEC.place1_apply]
  simp [Ne.symm hx]

/-- The preparation of `|0⟩` is a reset. -/
theorem isReset_prep : (alph True fun _ => ()).IsReset (SSh.prep : SSh True) where
  gate _ o _ y hxy := place1_ket0bra_eq_zero o hxy y
  vis _ _ := rfl

variable [Fintype Out] [DecidableEq Out]

/-- **The circuit with a new system for every use of a qubit tolerates the faults that the circuit
tolerates** (Gottesman, Sections 13.5, 15.2.2), if it starts on `|0…0⟩` and its readout uses the
memory only. -/
theorem reuse_fragTol {T : SiteSpec (ℕ × Bool) Q Out} {x η : ℝ} {τ : Out → ℝ}
    (hin : T.spec.input = Pi.single 0 1) (hrd : ∀ m r, T.spec.read m r = T.spec.read m 0)
    (h : ∀ (I : Type) [Fintype I] (ν : AdvNoise (T.spec.circuit.noisyViewAny T.spec.layout.blk) I),
      (∀ L, ν.rate L ≤ if T.spec.injKind L = true then x else 0) → statDist ν.out τ ≤ η) :
    (reuse T).FragTol (fun σ => isInj σ.1) x η τ := by
  have hT : (ofQSpec T.spec).FragTol isInj x η τ := by
    have h1 : (fun L => isInj ((ofQSpec T.spec).circ.prog.sh L)) = T.spec.injKind :=
      funext (isInj_sh_ofQSpec T.spec)
    unfold KSpec.FragTol
    rw [noisy_ofQSpec, h1]
    exact .of_forall_rate
      ⟨Unit, CMCircuit.trivialViewLocalRealization T.spec.gateLocal Unit fun _ => ()⟩ h
  refine KSpec.FragTol.renew ((hT.withRd (fun _ => ())
    (fun m _ => T.spec.read m 0) fun m r => (hrd m _).symm).withTag (ladderDir T)) hin
    (fun i hi => ?_) fun i hi => ?_
  · change isPrep (T.spec.kind i) = true at hi
    change Alphabet.IsReset ((alph True fun _ => ()).tag (Fin 4))
      (shOf (T.spec.kind i).op (injOK_true _), ladderDir T i)
    generalize T.spec.kind i = a at hi
    cases a <;> first
      | exact ⟨isReset_prep.gate, isReset_prep.vis⟩
      | exact absurd hi Bool.false_ne_true
  · change isPrep (T.spec.kind i) = true at hi
    change isInj (shOf (T.spec.kind i).op (injOK_true _)) = false
    generalize T.spec.kind i = a at hi
    cases a <;> first | rfl | exact absurd hi Bool.false_ne_true

end SteaneKit

end HilbertMB
