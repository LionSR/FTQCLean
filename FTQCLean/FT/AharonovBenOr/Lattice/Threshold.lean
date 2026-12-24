/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.Backend

/-!
# The threshold theorem for circuits on a lattice

Theorem 15 of Aharonov and Ben-Or: a circuit on the lattice `ℤ^(d+1)` whose gates act on
neighbouring sites of a line is simulated by a noisy circuit on the same lattice, stretched in one
direction by a polylogarithmic factor.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

theorem Implementation.expand_index {Q A B : Ports} {G H : Alphabet Q} {I J : Type} {s : ℕ}
    (L : Implementation G H s) (f : I → J) (u : Net G I A B) :
    (L.expand (u.index f)).forget = (L.expand u).forget := by
  induction u with
  | gate j g => exact (Net.forget_index _ _).trans (Net.forget_index _ _).symm
  | thenDo u v hu hv => exact congrArg₂ Net.thenDo hu hv
  | both u v hu hv => exact congrArg₂ Net.both hu hv
  | wires u i o hu => exact congrArg (fun u => Net.wires u i o) hu

theorem Implementation.expand_forget {Q A B : Ports} {G H : Alphabet Q} {I J : Type} {s : ℕ}
    (L : Implementation G H s) {u : Net G I A B} {v : Net G J A B} (h : u.forget = v.forget) :
    (L.expand u).forget = (L.expand v).forget := by
  rw [← L.expand_index (fun _ => ()) u, ← L.expand_index (fun _ => ()) v]
  exact congrArg (fun u => (L.expand u).forget) h

namespace Lattice

/-- The entry `j` of `f x` is a function of the entries of `x` at the labels `i` with
`near i j`. -/
def DependsOn {A B X T : Ports} (f : Wire A X → Wire B T) (near : A → B → Prop) : Prop :=
  ∀ x y j, (∀ i, near i j → x i = y i) → f x j = f y j

section

variable {A B C X Y Z E F S Q : Ports}

theorem DependsOn.comp {f : Wire A X → Wire B Y} {g : Wire B Y → Wire C Z} {r : A → B → Prop}
    {s : B → C → Prop} (hg : DependsOn g s) (hf : DependsOn f r) :
    DependsOn (g ∘ f) fun i k => ∃ j, r i j ∧ s j k :=
  fun _ _ _ h => hg _ _ _ fun j hj => hf _ _ _ fun i hi => h i ⟨j, hi, hj⟩

theorem DependsOn.mono {f : Wire A X → Wire B Y} {r s : A → B → Prop} (h : DependsOn f r)
    (hr : ∀ i j, r i j → s i j) : DependsOn f s :=
  fun x y j h' => h x y j fun i hi => h' i (hr i j hi)

theorem load_dependsOn (a : Adapter X (words E Y)) :
    DependsOn (a.load : Wire A X → _) fun i j => i = j.1 :=
  fun _ _ j h => congrArg (fun z => a.embed z j.2) (h j.1 rfl)

theorem read_dependsOn (a : Adapter X (words E Y)) :
    DependsOn (a.read : _ → Wire B X) fun i j => i.1 = j :=
  fun _ _ _ h => congrArg a.report (funext fun k => h (_, k) rfl)

theorem repetition_dependsOn (S : Ports) (r : ℕ) :
    DependsOn (Entrance.repetition S r : Wire A Q → _) fun i j => i = region.owner r j := by
  induction r generalizing A with
  | zero => exact fun _ _ j h => h j rfl
  | succ r ih =>
    intro x y j h
    exact ih _ _ j fun i hi => h i.1 (congrArg Prod.fst hi)

theorem ballot_dependsOn {G : Alphabet Q} {m : ℕ} (R : Reader G S m) (r : ℕ) :
    DependsOn (R.ballot r B) fun i j => region.owner r i = j := by
  induction r generalizing B with
  | zero => exact fun _ _ j h => h j rfl
  | succ r ih =>
    intro x y j h
    exact congrArg R.vote (funext fun k => ih x y (j, k) fun i hi => h i (congrArg Prod.fst hi))

end

section

variable {d M N : ℕ}

theorem tile_trans (hM : 0 < M) (hN : 0 < N) {x y z : Lattice d} (hy : y ∈ tile M x)
    (hz : z ∈ tile N y) : z ∈ tile (N * M) x := by
  rw [mem_tile_iff hM] at hy
  rw [mem_tile_iff hN] at hz
  rw [mem_tile_iff (Nat.mul_pos hN hM), ← coarse_coarse, hz, hy]

theorem iUnion_tile_tile (hM : 0 < M) (hN : 0 < N) (R : Set (Lattice d)) :
    ⋃ y ∈ ⋃ x ∈ R, tile M x, tile N y = ⋃ x ∈ R, tile (N * M) x := by
  rw [iUnion_tile hM, iUnion_tile hN, iUnion_tile (Nat.mul_pos hN hM)]
  ext z
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, coarse_coarse]

end

open Target Program Entrance PhysicalClock

/-- What Theorem 15 says of the circuit `z` for the circuit `u`, laid out on `R` with inputs at `p`
and outputs at `q`: the circuit `z` is laid out on `R`, stretched by `N` in the direction `0`; the
input of `z` at a site is a function of the input letter of `u` whose segment contains the site; an
output letter of `u` is a function of the output of `z` on its segment; and the output distribution
of `z` with noise below `η` is close to that of `u`. -/
structure Simulates {X T A B A' B' : Ports} {J I : Type} [DecidableEq I] {d : ℕ} {K : Alphabet X}
    (u : Net K J A B) (R : Set (Lattice d)) (p : A → Lattice d) (q : B → Lattice d)
    {V : SetUp T} (z : Rows (latticeAlphabet V d) I A' B') (N : ℕ)
    (p' : A' → Lattice d) (q' : B' → Lattice d) (load : Wire A X → Wire A' T)
    (read : Wire B' T → Wire B X) (η ε : ℝ) : Prop where
  once : z.net.events.Nodup
  timed : z.net.Timed
  laid : LaidOut (lines V d).shape z.net (⋃ x ∈ R, tile N x) p' q'
  input : DependsOn load fun i j => p' j ∈ tile N (p i)
  output : DependsOn read fun i j => q' i ∈ tile N (q j)
  robust : ∀ (x : Wire A X) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B X → O),
    z.Accurate (load x) (f ∘ read) (expected u x f) η ε ∧
    z.net.LocalOutput (load x) (f ∘ read) (expected u x f) η ε

/-- The factor of the stretching is polylogarithmic. -/
theorem stretch_bound {w k m v b : ℕ} {ε : ℝ} (hn : m ≤ v * scale w k v (min (ε / 2) 1))
    (hv : 0 < v) (hε : 0 < ε) (hb : 0 < b) (a c : ℕ) :
    ((a * (b ^ depth 1 m (min (ε / 2) 1 / 2 / 2) * c) : ℕ) : ℝ) ≤
      (charge w k b (a * c)).increase.cost v ε := by
  have hε₂ : 0 < ε / 2 := by positivity
  have h₁ := (resource_at_depth m one_pos (min (ε / 2) 1 / 2 / 2) 1 b hb).trans
    (overhead_bound hn (flat_bound w k v 1 _) (lt_min hε₂ zero_lt_one) hb)
  have h₂ := absorb hv hε₂ w k b (a * c) 1
  have h₃ := Polylog.half (charge w k b (a * c)) hv hε
  rw [one_mul] at h₁
  rw [Nat.cast_one, one_mul] at h₂
  refine le_trans ?_ (h₂.trans h₃)
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (a * c)))
  push_cast
  ring

variable {Q T S : Ports} {W : SetUp Q} {V : SetUp T} {d : ℕ}

theorem threshold_of_code (hW : W.Valid) (hw : W.letters.Finite) (hV : V.Valid)
    (hRW : ∀ M, spread W ≤ M → ∀ n, 0 < n → ∀ μ, CellRouting W d n M μ)
    (hRV : ∀ M, spread V ≤ M → ∀ n, 0 < n → ∀ μ, CellRouting V d n M μ)
    {c : Coding Q S} (hc : ComputationCode.Tolerates W (spread W) S c) :
    ∃ η : ℝ, 0 < η ∧ ∀ (X : Ports) [Nonempty X] (b : ℕ), ∃ (C : Budget) (σ : Polylog),
      ∀ (K : Alphabet X) (ℓ : Lines K d), (∀ g, 0 < ℓ.len g ∧ ℓ.len g ≤ b) →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B), u.Timed →
      ∀ (R : Set (Lattice d)) p q, LaidOut ℓ.shape u R p q → ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (I A' B' : Ports) (z : Rows (latticeAlphabet V d) I A' B') (p' : A' → Lattice d)
        (q' : B' → Lattice d) (load : Wire A X → Wire A' T) (read : Wire B' T → Wire B X),
        Simulates u R p q z N p' q' load read η (ε / 2) ∧
        0 < N ∧ (N : ℝ) ≤ σ.cost u.events.length ε ∧ C.Holds u z.net u.space ε := by
  let : Nonempty Q := ⟨W.blank⟩
  let : Nonempty S := hc.1
  let : Nonempty W.arity := hW.fan_in.to_nonempty
  have ha : 0 < Fintype.card W.arity := Fintype.card_pos
  obtain ⟨D⟩ := exists_latticeCode (d := d) hw ha hRW hc
  obtain ⟨g⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter Q T hV.alphabet_size
  obtain ⟨M₃, hM₃, e₃, Y, hY⟩ := exists_backend hV hRV g (lines_len (d := d) ha) D.slots
  refine ⟨Y.threshold, Y.positive, fun X _ b => ?_⟩
  obtain ⟨a⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter X Q hW.alphabet_size
  obtain ⟨M₁, hM₁, e₁, w, k, hw₀, hlib⟩ := exists_library hW hRW X b (2 * spread W + 1)
  refine ⟨(charges w k (workspace D.encoder D.decoder D.space)
    (cycleTime D.encoder D.decoder D.time) D.slots
    (Fintype.card X * (Fintype.card Q * Y.width)) Y.ticks Y.slots).increase,
    (charge w k D.side (M₃ * M₁)).increase, ?_⟩
  intro K ℓ hb J A B _ _ u ht R p q hu ε hε
  let x := a.expand u
  have hε₂ : 0 < ε / 2 := by positivity
  have hε₁ : 0 < min (ε / 2) 1 := lt_min hε₂ zero_lt_one
  have hx : x.events.length = u.events.length := congrArg List.length (a.events u)
  obtain ⟨L, hf, happ, hsize, hL⟩ := hlib a K ℓ hb
    (tolerance x.events.length (min (ε / 2) 1)) (tolerance_pos _ hε₁) (tolerance_one _ _)
  have tr := translation_of (u := x) ((a.timed u).mpr ht) hε₁ hf happ
  let v : Net (latticeAlphabet W d) (Ports.of (L.expand (canonical x)).Live) (grid A X)
      (grid B X) :=
    L.compile (canonical x)
  have hn : volume v ≤ x.events.length * scale w k x.events.length (min (ε / 2) 1) := by
    let F := factor w k x.events.length (min (ε / 2) 1)
    let c := 2 * spread W + 1
    have h₁ : volume v ≤ c * v.events.length := volume_le (Lines.bounded (lines_len ha)) v
    have h₂ : v.events.length ≤ x.events.length * (F / c) := by
      have h := L.expand_length (n := F / c)
        (fun g => (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
          ((Nat.mul_comm _ _).trans_le (hsize g))) (canonical x)
      rw [canonical_length] at h
      rwa [show v.events.length = _ from Net.packed_length _]
    have h₃ := factor_scale w k x.events.length (min (ε / 2) 1)
    calc
      _ ≤ c * (x.events.length * (F / c)) := h₁.trans (Nat.mul_le_mul_left _ h₂)
      _ = x.events.length * (c * (F / c)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_div_le _ _).trans (by omega))
  have sim := simulate D.rule hc.2.1 D.writes D.correct D.aligned D.schedule D.time_pos
    D.space_pos D.slots_pos (completed (front v)) hε₂ tr hn
  let r := depth 1 (volume v) (min (ε / 2) 1 / 2 / 2)
  let Z := Y.clock (g.expand (physical D.book D.encoder D.decoder r v))
    ((g.timed _).mpr sim.clock) (by rw [g.events]; exact sim.packed.once)
  have J := sim.deploy_both D.rule hc.2.1 D.writes D.correct D.aligned
    (completed (front v)) hε₂ Y Z
  have hv : LaidOut (lines W d).shape v ((tiles M₁ hM₁ e₁).cover R) ((tiles M₁ hM₁ e₁).place p)
      ((tiles M₁ hM₁ e₁).place q) := by
    refine laidOut_packed.mpr (laidOut_forget.mp ?_)
    rw [L.expand_forget (canonical_forget x)]
    exact laidOut_forget.mpr (hu.expand hL)
  have hz := LaidOut.schedule D.book_laid D.encoder_laid D.decoder_laid hY r hv Z
  let N := M₃ * (D.side ^ r * M₁)
  have hr : 0 < D.side ^ r := Nat.pow_pos D.positive
  have site {C : Ports} (p : C → Lattice d) (i : grid (region S r (grid C X)) Q) :
      (tiles M₃ hM₃ e₃).place ((tiles D.side D.positive D.place).places r
        ((tiles M₁ hM₁ e₁).place p)) i ∈ tile N (p (region.owner r i.1).1) := by
    refine tile_trans (Nat.mul_pos hr hM₁) hM₃ (tile_trans hM₁ hr
      ((tiles M₁ hM₁ e₁).mem (p (region.owner r i.1).1) (region.owner r i.1).2) ?_)
      ((tiles M₃ hM₃ e₃).mem _ i.2)
    have h := (tiles D.side D.positive D.place).places_mem_owner r
      ((tiles M₁ hM₁ e₁).place p) i.1
    rw [tiles_covers, Set.biUnion_singleton] at h
    exact h
  have region : (tiles M₃ hM₃ e₃).cover ((tiles D.side D.positive D.place).covers r
      ((tiles M₁ hM₁ e₁).cover R)) = ⋃ x ∈ R, tile N x := by
    rw [← iUnion_tile_tile (Nat.mul_pos hr hM₁) hM₃, ← iUnion_tile_tile hM₁ hr, tiles_covers]
    rfl
  rw [region] at hz
  refine ⟨N, Ports.of (Occurrence D.book D.encoder D.decoder r v × Fin Y.slots), _, _, Z.rows,
    _, _, _, _, ⟨J.once, J.timed, hz, ?_, ?_, J.robust⟩,
    Nat.mul_pos hM₃ (Nat.mul_pos hr hM₁), ?_, (J.cost.budget hε₂).half hε⟩
  · refine ((load_dependsOn g).comp ((repetition_dependsOn S r).comp (load_dependsOn a))).mono ?_
    rintro i j ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
    exact site p j
  · refine ((read_dependsOn a).comp ((ballot_dependsOn D.decoder r).comp
      (read_dependsOn g))).mono ?_
    rintro i j ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
    exact site q i
  · exact hx ▸ stretch_bound hn (hx ▸ u.events_pos) hε D.positive M₃ M₁

end Lattice

end

end FTQCLean.AharonovBenOr.LevelReduction
