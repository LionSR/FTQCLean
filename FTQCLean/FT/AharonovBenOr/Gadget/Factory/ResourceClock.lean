/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.BlankAllocation
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.EarlyLifetimes
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ResourceInitialization

/-!
# The native resource preparation clock

A resource first allocates each dit, then runs the serial seed Fourier
layer and the real fill SUM list. During allocation the active block
can wait only on dits that already exist and are outside the initializer.
Preparation blocks are independent, so a completed block can wait
while another block is allocated or prepared.
-/

open Matrix
open FTQCLean.BlankAllocation (zeroColumn)
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryResourceClock

open PreparedFactory
open ElementaryReplacement (coordinates)
open AddressedFaultSupport (eval eval_append)
open AddressedOnsiteClock (run run_eq)
open ZeroLabelEncoder (encode schedule)

variable {I R : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "WordOp" => Matrix W W ℂ

/-- The seed order in the native schedule, expressed in site coordinates. -/
noncomputable def seedSites (e : Fin d ↪ I) : List I :=
  (Finset.univ : Finset (Fin d)).toList.map e

omit [Fintype I] [DecidableEq I] in
private theorem seedSites_nodup (e : Fin d ↪ I) : (seedSites e).Nodup :=
  (Finset.nodup_toList _).map e.injective

omit [Fintype I] [DecidableEq I] in
private theorem mem_seedSites (e : Fin d ↪ I) (i : I) :
    i ∈ seedSites e ↔ i ∈ Set.range e := by
  simp [seedSites, Set.mem_range]

private noncomputable abbrev seedRun (sites : List I) : WordOp :=
  run (fun _ : I => weightedFourier p 1) sites

private theorem seedRun_full (e : Fin d ↪ I) :
    seedRun p (seedSites e) = (FifthPreparation.seedFourier p e).op := by
  rw [seedRun, run_eq _ _ (seedSites_nodup e), FifthPreparation.seedFourier,
    QuantumCircuit.UnitaryCircuit.op_onsite]
  congr 1
  funext i
  exact if_congr (mem_seedSites e i) rfl rfl

private theorem seedRun_split (e : Fin d ↪ I) (pre post : List I)
    (h : pre ++ post = seedSites e) :
    seedRun p post * seedRun p pre = (FifthPreparation.seedFourier p e).op := by
  have hz : (pre ++ post).Nodup := h ▸ seedSites_nodup e
  obtain ⟨ha, hb, hd⟩ := List.nodup_append.mp hz
  rw [← seedRun_full p e]
  simp only [seedRun]
  rw [run_eq _ _ hb, run_eq _ _ ha, Matrix.piKronecker_mul, run_eq _ _ (seedSites_nodup e)]
  congr 1
  funext i
  rw [← h]
  simp only [List.mem_append]
  by_cases hp : i ∈ pre
  · have hs : i ∉ post := fun hs => hd i hp i hs rfl
    simp [hp, hs]
  · by_cases hs : i ∈ post <;> simp [hp, hs]

private theorem seedRun_ne_commute (sites : List I) (hn : sites.Nodup)
    (s : I) (hs : s ∉ sites) (K : DitOp) :
    Commute (seedRun p sites) (ManyBody.placeAt (X := fun _ : I => ZMod p) s K) := by
  change _ * _ = _ * _
  simp only [seedRun]
  rw [run_eq _ _ hn, ManyBody.placeAt_eq_piKronecker, Matrix.piKronecker_mul,
    Matrix.piKronecker_mul]
  congr 1
  funext i
  by_cases hi : i = s
  · subst i
    simp [hs]
  · simp [Function.update_of_ne hi]

private theorem seed_wait (e : Fin d ↪ I) (pre post : List I)
    (h : pre ++ post = seedSites e) (j : Fin d) (K : DitOp) :
    (seedRun p post * ManyBody.placeAt (X := fun _ : I => ZMod p) (e j) K * seedRun p pre) *ᵥ
      (Pi.single (0 : W) 1) =
      seedReplacementColumn p e j
        (if e j ∈ pre then K * weightedFourier p 1 else weightedFourier p 1 * K) := by
  have hn : (pre ++ post).Nodup := h ▸ seedSites_nodup e
  obtain ⟨ha, hb, hd⟩ := List.nodup_append.mp hn
  funext x
  simp only [seedRun]
  rw [Matrix.mulVec_single_one, Matrix.col_apply, seedReplacementColumn_eq,
    run_eq _ _ hb, run_eq _ _ ha, ManyBody.placeAt_eq_piKronecker,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 2
  funext i
  have hh : i ∈ Set.range e ↔ i ∈ pre ∨ i ∈ post := by
    rw [← mem_seedSites, ← h, List.mem_append]
  by_cases hi : i = e j
  · subst i
    rcases hh.mp ⟨j, rfl⟩ with hp | hs
    · have hn' : e j ∉ post := fun hs => hd _ hp _ hs rfl
      simp [hp, hn']
    · have hn' : e j ∉ pre := fun hp => hd _ hp _ hs rfl
      simp [hs, hn']
  · by_cases hp : i ∈ pre
    · have hs : i ∉ post := fun hs => hd i hp i hs rfl
      simp [hi, hp, hs, hh]
    · by_cases hs : i ∈ post <;> simp [hi, hp, hs, hh]

/-- Sites that really exist after the designated number of dit
initializers. Fresh sites outside this set are absent. -/
@[irreducible]
noncomputable def live (n : ℕ) : Finset I := ((coordinates I).take n).toFinset

abbrev Partial (n : ℕ) := {i : I // i ∈ live n} → ZMod p

/-- Allocate precisely the missing sites in their blank basis state. -/
noncomputable def extendBlank (n : ℕ) : Partial (I := I) p n ↪ W :=
  BlankAllocation.appendZero (fun i : I => i ∈ live n)

private theorem extendBlank_apply (n : ℕ) (x : Partial (I := I) p n) (i : I) :
    extendBlank p n x i = if h : i ∈ live n then x ⟨i, h⟩ else 0 := rfl

/-- The physical cut in one block, including partially allocated
initializers. Order within each stage is the corresponding native list. -/
inductive Cut (e : Fin d ↪ I) (gs : List (FeedbackGate I p)) where
  | allocate (n : Fin ((coordinates I).length + 1))
  | seed (n : Fin ((seedSites e).length + 1))
  | fill (n : Fin (gs.length + 1))

abbrev Cut.Basis {e : Fin d ↪ I} {gs : List (FeedbackGate I p)} : Cut p e gs → Type
  | .allocate n => Partial (I := I) p n.val
  | .seed _ | .fill _ => W

noncomputable instance {e : Fin d ↪ I} {gs : List (FeedbackGate I p)} (c : Cut p e gs) :
    Fintype (c.Basis p) := by cases c <;> exact inferInstanceAs (Fintype _)

noncomputable instance {e : Fin d ↪ I} {gs : List (FeedbackGate I p)} (c : Cut p e gs) :
    DecidableEq (c.Basis p) := by cases c <;> exact inferInstanceAs (DecidableEq _)

/-- Completing a blank register leaves the whole word blank. -/
theorem extendBlank_zero (n : ℕ) : extendBlank (I := I) p n 0 = 0 := by
  funext i
  rw [extendBlank_apply]
  split_ifs <;> rfl

/-- The exact preparation prefix from the empty new register. -/
noncomputable def Cut.before {e : Fin d ↪ I} {gs : List (FeedbackGate I p)} (c : Cut p e gs) :
    Matrix (c.Basis p) Unit ℂ :=
  match c with
  | .allocate n => zeroColumn (Partial (I := I) p n.val)
  | .seed t => Matrix.of fun y _ => seedRun p ((seedSites e).take t.val) y 0
  | .fill t => Matrix.of fun y _ =>
    (eval ((gs.take t.val).map FeedbackGate.addressed) * (FifthPreparation.seedFourier p e).op) y 0

/-- The actual suffix from the cut's live basis, including any still
unperformed dit allocations at an initialization tick. -/
noncomputable def Cut.after {e : Fin d ↪ I} {gs : List (FeedbackGate I p)} (c : Cut p e gs) :
    Matrix W (c.Basis p) ℂ :=
  let U := eval (gs.map FeedbackGate.addressed)
  match c with
  | .allocate n => U * (FifthPreparation.seedFourier p e).op *
      Matrix.basisInclusion (extendBlank p n)
  | .seed t => U * seedRun p ((seedSites e).drop t.val)
  | .fill t => eval ((gs.drop t.val).map FeedbackGate.addressed)

private noncomputable def idealColumn (e : Fin d ↪ I) (gs : List (FeedbackGate I p)) :
    Matrix W Unit ℂ :=
  Matrix.of fun y _ =>
    (eval (gs.map FeedbackGate.addressed) * (FifthPreparation.seedFourier p e).op) y 0

theorem Cut.compose {e : Fin d ↪ I} {gs : List (FeedbackGate I p)} (c : Cut p e gs) :
    c.after p * c.before p = idealColumn p e gs := by
  cases c with
  | allocate n =>
    ext y u
    let M : WordOp := eval (gs.map FeedbackGate.addressed) * (FifthPreparation.seedFourier p e).op
    let J : Matrix W (Partial (I := I) p n.val) ℂ :=
      Matrix.basisInclusion (extendBlank (I := I) p n.val)
    change ((M * J) * zeroColumn (Partial (I := I) p n.val)) y u = M y 0
    rw [zeroColumn, Matrix.mul_basisInclusion_apply]
    change (M * Matrix.basisInclusion (extendBlank (I := I) p n.val)) y 0 = M y 0
    rw [Matrix.mul_basisInclusion_apply, extendBlank_zero]
  | seed n =>
    ext y u
    change ((eval (gs.map FeedbackGate.addressed) * seedRun p ((seedSites e).drop n.val)) *
        seedRun p ((seedSites e).take n.val)) y 0 = _
    rw [Matrix.mul_assoc, seedRun_split p e _ _ (List.take_append_drop _ _)]
    rfl
  | fill n =>
    ext y u
    change (eval ((gs.drop n.val).map FeedbackGate.addressed) *
      (eval ((gs.take n.val).map FeedbackGate.addressed) * (FifthPreparation.seedFourier p e).op))
      y 0 = _
    rw [← Matrix.mul_assoc, ← eval_append, ← List.map_append, List.take_append_drop]
    rfl

/-- A wire is eligible only after its initializer has executed. -/
def Cut.Live {e : Fin d ↪ I} {gs : List (FeedbackGate I p)} (c : Cut p e gs) (s : I) : Prop :=
  match c with
  | .allocate n => s ∈ live n.val
  | .seed _ | .fill _ => True

/-- The matrix at the named physical wire in the cut's allocated basis. -/
noncomputable def Cut.onWire {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (c : Cut p e gs) (s : I) (h : c.Live p s) (K : DitOp) : Matrix (c.Basis p) (c.Basis p) ℂ :=
  match c with
  | .allocate n => ManyBody.placeAt (X := fun _ : {i : I // i ∈ live n.val} => ZMod p) ⟨s, h⟩ K
  | .seed _ | .fill _ => ManyBody.placeAt (X := fun _ : I => ZMod p) s K

/-- The exact rectangular local column with one in-lifetime idle replaced. -/
noncomputable def Cut.waitColumn {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (c : Cut p e gs) (s : I) (h : c.Live p s) (K : DitOp) : Matrix W Unit ℂ :=
  match c with
  | .allocate n =>
    let M : WordOp := eval (gs.map FeedbackGate.addressed) * (FifthPreparation.seedFourier p e).op
    BlankAllocation.waitColumn M (extendBlank (I := I) p n.val) ⟨s, h⟩ K
  | .seed n => (Cut.seed n : Cut p e gs).after p * (Cut.seed n : Cut p e gs).onWire p s h K *
      (Cut.seed n : Cut p e gs).before p
  | .fill n => (Cut.fill n : Cut p e gs).after p * (Cut.fill n : Cut p e gs).onWire p s h K *
      (Cut.fill n : Cut p e gs).before p

private theorem extendBlank_update_zero (n : ℕ) (s : {i : I // i ∈ live n}) (a : ZMod p) :
    extendBlank p n (Function.update (0 : Partial (I := I) p n) s a) =
      Function.update (0 : W) s.val a := by
  have h := BlankAllocation.appendZero_update (fun i : I => i ∈ live n)
    (0 : Partial (I := I) p n) s a
  change extendBlank p n (Function.update (0 : Partial (I := I) p n) s a) =
    Function.update (extendBlank p n 0) s.val a at h
  simpa only [extendBlank_zero] using h

/-- A wait on an allocated dit has the same full output column as
applying that operator at the start of the seed layer. -/
theorem Cut.allocate_wait_eq {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (n : Fin ((coordinates I).length + 1)) (s : I) (h : s ∈ live n.val) (K : DitOp) :
    (Cut.allocate (p := p) (e := e) (gs := gs) n).waitColumn p s h K =
      (Cut.seed (p := p) (e := e) (gs := gs) 0).waitColumn p s trivial K := by
  let M : WordOp := eval (gs.map FeedbackGate.addressed) * (FifthPreparation.seedFourier p e).op
  calc
    _ = Matrix.of (fun y (_ : Unit) =>
        (M * ManyBody.placeAt (X := fun _ : I => ZMod p) s K) y 0) := by
      simp only [Cut.waitColumn]
      exact BlankAllocation.transport_zero_column (S := {i : I // i ∈ live n.val})
        M (extendBlank (I := I) p n.val) ⟨s, h⟩ s K (extendBlank_update_zero p n.val ⟨s, h⟩)
    _ = _ := by
      ext y u
      simp only [Cut.waitColumn, Cut.before, Cut.after, Cut.onWire, Fin.val_zero,
        List.take_zero, List.drop_zero, seedRun_full, run, Matrix.one_apply]
      change _ = ((M * ManyBody.placeAt (X := fun _ : I => ZMod p) s K) * (1 : WordOp)) y 0
      rw [Matrix.mul_one]
      rfl

/-- The identity wait recovers the original preparation column. -/
theorem Cut.waitColumn_one {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (c : Cut p e gs) (s : I) (h : c.Live p s) : c.waitColumn p s h 1 = idealColumn p e gs := by
  cases c with
  | allocate n =>
    rw [Cut.allocate_wait_eq (e := e) (gs := gs) p n s h 1]
    simp only [Cut.waitColumn, Cut.onWire, ManyBody.placeAt_one, Matrix.mul_one]
    exact (Cut.seed (e := e) (gs := gs) 0).compose p
  | seed n =>
    simp only [Cut.waitColumn, Cut.onWire, ManyBody.placeAt_one, Matrix.mul_one]
    exact (Cut.seed (e := e) (gs := gs) n).compose p
  | fill n =>
    simp only [Cut.waitColumn, Cut.onWire, ManyBody.placeAt_one, Matrix.mul_one]
    exact (Cut.fill (e := e) (gs := gs) n).compose p

private theorem fill_wait_resolve (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hd : 1 ≤ d) (s : I) (K : DitOp)
    (pre post : List (FeedbackGate I p)) (h : pre ++ post = schedule e (encode α ha h₀ e)) :
    ∃ loc : NativePreparationLocation p α ha h₀ e,
      ∃ F : Matrix (loc.Local p) (loc.Local p) ℂ,
        (eval (post.map FeedbackGate.addressed) *
          ManyBody.placeAt (X := fun _ : I => ZMod p) s K * eval (pre.map FeedbackGate.addressed) *
          (FifthPreparation.seedFourier p e).op) *ᵥ Pi.single 0 1 =
        locatedPreparation p α ha h₀ e loc F := by
  let E := ManyBody.placeAt (X := fun _ : I => ZMod p) s K
  have hE : E ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) {s} :=
    ManyBody.placeAt_mem_supportedOperators _ _
  by_cases hs : ∃ g ∈ pre ++ post, s ∈ g.addressed.ports
  · obtain ⟨r, hr⟩ := AddressedIdle.relocate FeedbackGate.addressed pre post hE hs
    obtain ⟨F, hF⟩ := (Matrix.isSupportedOn_iff_exists_placeOn
      (X := fun _ : I => ZMod p)).mp (ManyBody.mem_supportedOperators_iff.mp r.supported)
    refine ⟨.fill r.before r.after r.gate (h.symm.trans r.cut), F, ?_⟩
    change (_ * E * _ * _) *ᵥ _ = _
    rw [← hr]
    change (eval (r.after.map FeedbackGate.addressed) * r.op *
      eval (r.before.map FeedbackGate.addressed) * (FifthPreparation.seedFourier p e).op) *ᵥ _ = _
    change _ = fourthReplacement p e r.before r.after r.gate F
    rw [hF]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one]
    rfl
  · have hseed : s ∈ Set.range e := by
      by_contra hn
      exact hs (h.symm ▸ FactoryInitialization.nonseed_touched p α ha h₀ e hd s hn)
    obtain ⟨j, rfl⟩ := hseed
    refine ⟨.seed j, K * weightedFourier p 1, ?_⟩
    have hgap : Commute (eval (pre.map FeedbackGate.addressed)) E :=
      AddressedIdle.commute_gap FeedbackGate.addressed pre hE fun g hg hgs =>
        hs ⟨g, List.mem_append_left _ hg, hgs⟩
    change (_ * E * _ * _) *ᵥ _ = _
    rw [Matrix.mul_assoc (eval (post.map FeedbackGate.addressed)) E
      (eval (pre.map FeedbackGate.addressed)), ← hgap.eq,
      ← Matrix.mul_assoc (eval (post.map FeedbackGate.addressed))
        (eval (pre.map FeedbackGate.addressed)),
      ← eval_append, ← List.map_append, h]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← seedRun_full p e]
    have hh := seed_wait p e (seedSites e) [] (List.append_nil _) j K
    have hj : e j ∈ seedSites e := (mem_seedSites e _).mpr ⟨j, rfl⟩
    simp only [seedRun, AddressedOnsiteClock.run, Matrix.one_mul, ite_eq_left hj] at hh
    change eval ((schedule e (encode α ha h₀ e)).map FeedbackGate.addressed) *ᵥ
      ((E * run (fun _ : I => weightedFourier p 1) (seedSites e)) *ᵥ Pi.single 0 1) = _
    rw [hh]
    rfl

private theorem resolve_gates (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hd : 1 ≤ d) (c : Cut p e (schedule e (encode α ha h₀ e)))
    (s : I) (hs : c.Live p s) (K : DitOp)
    (hg : match c with | .allocate _ => False | .seed _ | .fill _ => True) :
    ∃ loc : NativePreparationLocation p α ha h₀ e,
      ∃ F : Matrix (loc.Local p) (loc.Local p) ℂ,
        ∀ y : W, c.waitColumn p s hs K y () = locatedPreparation p α ha h₀ e loc F y := by
  let gs := schedule e (encode α ha h₀ e)
  let E := ManyBody.placeAt (X := fun _ : I => ZMod p) s K
  cases c with
  | allocate _ => exact False.elim hg
  | seed n =>
    let pre := (seedSites e).take n.val
    let post := (seedSites e).drop n.val
    have h : pre ++ post = seedSites e := List.take_append_drop _ _
    have hn : (pre ++ post).Nodup := h ▸ seedSites_nodup e
    obtain ⟨ha', hb', _⟩ := List.nodup_append.mp hn
    have hnorm : ∀ y : W, (Cut.seed (p := p) (e := e) (gs := gs) n).waitColumn p s hs K y () =
        (eval (gs.map FeedbackGate.addressed) * (seedRun p post * E * seedRun p pre)) y 0 := by
      intro y
      simp only [Cut.waitColumn, Cut.before, Cut.after, Cut.onWire]
      change ((eval (gs.map FeedbackGate.addressed) * seedRun p post) * E * seedRun p pre)
        y 0 = _
      simp only [Matrix.mul_assoc]
    by_cases hseed : s ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hseed
      refine ⟨.seed j, if e j ∈ pre then K * weightedFourier p 1 else weightedFourier p 1 * K,
        fun y => ?_⟩
      rw [hnorm]
      have hh := seed_wait p e pre post h j K
      simp only [Matrix.mulVec_single_one] at hh
      change (eval (gs.map FeedbackGate.addressed) *ᵥ
        (seedRun p post * E * seedRun p pre).col 0) y = _
      rw [hh]
      rfl
    · have hno : s ∉ pre ++ post := fun hmem => hseed ((mem_seedSites e _).mp (h ▸ hmem))
      have hc := seedRun_ne_commute p post hb' s (fun hmem => hno (List.mem_append_right _ hmem)) K
      obtain ⟨loc, F, hF⟩ := fill_wait_resolve p α ha h₀ e hd s K [] gs rfl
      refine ⟨loc, F, fun y => ?_⟩
      rw [hnorm, hc.eq, Matrix.mul_assoc E, seedRun_split p e pre post h, ← Matrix.mul_assoc]
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply, List.map_nil, eval, Matrix.mul_one]
        using congrFun hF y
  | fill n =>
    obtain ⟨loc, F, hF⟩ := fill_wait_resolve p α ha h₀ e hd s K
      (gs.take n.val) (gs.drop n.val) (List.take_append_drop _ _)
    refine ⟨loc, F, fun y => ?_⟩
    simp only [Cut.waitColumn, Cut.before, Cut.after, Cut.onWire]
    change (eval ((gs.drop n.val).map FeedbackGate.addressed) * E *
      (eval ((gs.take n.val).map FeedbackGate.addressed) * (FifthPreparation.seedFourier p e).op))
      y 0 = _
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_assoc] using congrFun hF y

/-- At positive degree each initialized site has a scheduled use.
Route a live idle to an actual seed Fourier or fill gate. -/
theorem Cut.resolve (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hd : 1 ≤ d) (c : Cut p e (schedule e (encode α ha h₀ e)))
    (s : I) (hs : c.Live p s) (K : DitOp) :
    ∃ loc : NativePreparationLocation p α ha h₀ e,
      ∃ F : Matrix (loc.Local p) (loc.Local p) ℂ,
        ∀ y : W, c.waitColumn p s hs K y () = locatedPreparation p α ha h₀ e loc F y := by
  cases c with
  | allocate n =>
    rw [Cut.allocate_wait_eq p n s hs K]
    exact resolve_gates p α ha h₀ e hd (.seed 0) s trivial K trivial
  | seed n => exact resolve_gates p α ha h₀ e hd (.seed n) s hs K trivial
  | fill n => exact resolve_gates p α ha h₀ e hd (.fill n) s hs K trivial

/-- A native active occurrence. Each layer index is bounded by the
actual initializer, seed, or fill list. -/
inductive Tick (e : Fin d ↪ I) (gs : List (FeedbackGate I p)) where
  | allocate (n : Fin (coordinates I).length)
  | seed (n : Fin (seedSites e).length)
  | fill (n : Fin gs.length)

/-- The wait runs after the active operation at this tick. -/
def Tick.cut {e : Fin d ↪ I} {gs : List (FeedbackGate I p)} : Tick p e gs → Cut p e gs
  | .allocate n => .allocate ⟨n.val + 1, Nat.succ_lt_succ n.isLt⟩
  | .seed n => .seed ⟨n.val + 1, Nat.succ_lt_succ n.isLt⟩
  | .fill n => .fill ⟨n.val + 1, Nat.succ_lt_succ n.isLt⟩

def Tick.touches {e : Fin d ↪ I} {gs : List (FeedbackGate I p)} :
    Tick p e gs → I → Prop
  | .allocate t, i => i = (coordinates I)[t.val]
  | .seed t, i => i = (seedSites e)[t.val]
  | .fill t, i => i ∈ gs[t.val].addressed.ports

/-- The current initializer is the unique site added to the live prefix. -/
theorem mem_live_succ_and_ne_iff (n : Fin (coordinates I).length) (s : I) :
    s ∈ live (n.val + 1) ∧ s ≠ (coordinates I)[n.val] ↔ s ∈ live n.val := by
  have ht := List.take_succ_eq_append_getElem n.isLt
  have hn : (coordinates I).Nodup := Finset.nodup_toList _
  have hp := hn.sublist ((coordinates I).take_sublist (n.val + 1))
  rw [ht] at hp
  have hdisj := (List.nodup_append.mp hp).2.2
  unfold live
  simp only [List.mem_toFinset, ht, List.mem_append, List.mem_singleton]
  exact ⟨fun ⟨h, hne⟩ => h.resolve_right hne,
    fun h => ⟨Or.inl h, fun eq => hdisj s h _ (by simp) eq⟩⟩

/-- During an initializer tick, the idle sites are exactly the
previously allocated sites. The new site is the active port. -/
theorem Tick.allocation_idle_iff {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (n : Fin (coordinates I).length) (s : I) :
    let t := Tick.allocate (p := p) (e := e) (gs := gs) n
    (t.cut p).Live p s ∧ ¬ t.touches p s ↔ s ∈ live n.val :=
  mem_live_succ_and_ne_iff n s

/-- The same block traversal as the native schedule. Completion is
ordered by actual list position, with no assumed numeric ordering. -/
noncomputable abbrev resourceOrder : List (Fin 5) :=
  (Finset.univ : Finset (Fin 5)).toList

/-- A same-block allocated and untouched idle, or a wait by a fully prepared earlier block
during a later block's active occurrence. The latter includes the
later block's initialization ticks, even while its basis is growing. -/
inductive Slot (e : Fin d ↪ I) (gs : List (FeedbackGate I p)) where
  | onBlock (block : Fin 5) (tick : Tick p e gs) (wire : I)
      (present : (tick.cut p).Live p wire) (idle : ¬ tick.touches p wire)
  | earlier (block active : Fin 5) (order : resourceOrder.idxOf block < resourceOrder.idxOf active)
      (tick : Tick p e gs) (wire : I)

private noncomputable def completedWait (e : Fin d ↪ I) (gs : List (FeedbackGate I p))
    (i : I) (K : DitOp) : Matrix W Unit ℂ :=
  ManyBody.placeAt (X := fun _ : I => ZMod p) i K * idealColumn p e gs

private theorem completedWait_eq (e : Fin d ↪ I) (gs : List (FeedbackGate I p)) (i : I)
    (K : DitOp) :
    completedWait p e gs i K =
      (Cut.fill (p := p) (e := e) (gs := gs) ⟨gs.length, Nat.lt_succ_self _⟩).waitColumn
        p i trivial K := by
  simp only [completedWait, Cut.waitColumn, Cut.after, Cut.before, Cut.onWire,
    List.drop_length, List.map_nil, eval, Matrix.one_mul, List.take_length, idealColumn]

/-- Joint two-block output from a wait on the earlier block in the
middle of the later block's actual preparation. The later block is
the first factor and has the cut's actual partial basis. -/
noncomputable def Cut.earlierColumns {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (c : Cut p e gs) (i : I) (K : DitOp) : Matrix (W × W) (Unit × Unit) ℂ :=
  (c.after p ⊗ₖ (1 : Matrix W W ℂ)) *
    ((1 : Matrix (c.Basis p) (c.Basis p) ℂ) ⊗ₖ
      ManyBody.placeAt (X := fun _ : I => ZMod p) i K) *
    (c.before p ⊗ₖ idealColumn p e gs)

/-- Carry the earlier block's same operator back to its completed
output. Every subsequent blank allocation and gate stays in its own
later-block factor. No hypothesis about either output value is used. -/
theorem Cut.earlierColumns_eq {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (c : Cut p e gs) (i : I) (K : DitOp) :
    c.earlierColumns p i K = idealColumn p e gs ⊗ₖ completedWait p e gs i K := by
  simp only [Cut.earlierColumns, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    c.compose, completedWait]

variable [Fintype R] [DecidableEq R]

private def resourceWord (t : Head R I p) (b : Fin 5) : W :=
  ![t.1.1.2, t.1.1.1.1.2, t.1.2, t.2, t.1.1.1.2] b

private noncomputable def attachOne (clean faulty : W → ℂ) (block : Fin 5) :
    Matrix (Head R I p) R ℂ :=
  Matrix.of fun t r => (if t.1.1.1.1.1 = r then 1 else 0) *
    ∏ b : Fin 5, (if b = block then faulty else clean) (resourceWord p t b)

private noncomputable def attachTwo (clean : W → ℂ) (block active : Fin 5)
    (joint : Matrix (W × W) (Unit × Unit) ℂ) : Matrix (Head R I p) R ℂ :=
  Matrix.of fun t r => (if t.1.1.1.1.1 = r then 1 else 0) *
    (joint (resourceWord p t active, resourceWord p t block) ((), ()) *
      ∏ b ∈ (Finset.univ.erase block).erase active, clean (resourceWord p t b))

omit [Fintype R] in
private theorem attachTwo_eq (e : Fin d ↪ I) (gs : List (FeedbackGate I p))
    (c : Cut p e gs) (block active : Fin 5) (h : block ≠ active) (i : I) (K : DitOp) :
    attachTwo (R := R) p (fun y => idealColumn p e gs y ()) block active
        (c.earlierColumns p i K) =
      attachOne p (fun y => idealColumn p e gs y ())
        (fun y => completedWait p e gs i K y ()) block := by
  rw [c.earlierColumns_eq]
  ext t r
  simp only [attachTwo, attachOne, Matrix.of_apply, Matrix.kronecker_apply]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ block)]
  simp only [ite_true]
  have hp : (∏ b ∈ Finset.univ.erase block, (if b = block then
      (fun y => completedWait p e gs i K y ()) else fun y => idealColumn p e gs y ())
        (resourceWord p t b)) =
      ∏ b ∈ Finset.univ.erase block, idealColumn p e gs (resourceWord p t b) () := by
    apply Finset.prod_congr rfl
    intro b hb
    rw [ite_eq_right (Finset.mem_erase.mp hb).1]
  rw [hp, ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩)]
  ring

/-- The native factory suffix following one preparation idle.
Earlier-block cases evaluate the joint two-block column before
placing both outputs in their original block positions. -/
noncomputable def Slot.branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (z : Slot p e (schedule e (encode α ha h₀ e))) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  let clean := fun y => idealColumn p e (schedule e (encode α ha h₀ e)) y ()
  let A := match z with
    | .onBlock block tick i present _ =>
      attachOne p clean (fun y => (tick.cut p).waitColumn p i present K y ()) block
    | .earlier block active _ tick i =>
      attachTwo p clean block active ((tick.cut p).earlierColumns p i K)
  afterTail p α h₀ d f (beforeTail p α ha h₀ d A)

/-- Place the resolved preparation cut on its original resource block. -/
def atBlock (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (block : Fin 5) (loc : NativePreparationLocation p α ha h₀ e)
    (F : Matrix (loc.Local p) (loc.Local p) ℂ) : LocatedFault p α ha h₀ e :=
  ![.sourcePreparation .first loc F, .sourcePreparation .second loc F,
    .probePreparation .third loc F, .probePreparation .fourth loc F,
    .sourcePreparation .spare loc F] block

/-- Place one supplied column in the tensor order used by all five head registers. -/
noncomputable def singleHead (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (k : W → ℂ) (n : Fin 5) : Matrix (Head R I p) R ℂ :=
  let clean : W → ℂ := fun y => FifthPreparation.preparationOp p α ha h₀ e y 0
  fun t r => headTensor p (fun s => if s = r then 1 else 0)
    (if (0 : Fin 5) = n then k else clean)
    (if (1 : Fin 5) = n then k else clean)
    (if (2 : Fin 5) = n then k else clean)
    (if (3 : Fin 5) = n then k else clean)
    (if (4 : Fin 5) = n then k else clean)
    t

omit [Fintype R] in
private theorem attachOne_head (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (k : W → ℂ) (n : Fin 5) :
    attachOne (R := R) p (fun y => idealColumn p e (schedule e (encode α ha h₀ e)) y ()) k n =
      singleHead p α ha h₀ e k n := by
  ext t r
  have h0 : resourceWord p t 0 = t.1.1.2 := rfl
  have h1 : resourceWord p t 1 = t.1.1.1.1.2 := rfl
  have h2 : resourceWord p t 2 = t.1.2 := rfl
  have h3 : resourceWord p t 3 = t.2 := rfl
  have h4 : resourceWord p t 4 = t.1.1.1.2 := rfl
  simp only [attachOne, Matrix.of_apply, Fin.prod_univ_five, h0, h1, h2, h3, h4, headTensor,
    idealColumn, singleHead, FifthPreparation.preparationOp]
  ring

/-- The disturbed block, live wire and cut are independent of the local
environment label. An earlier completed block uses its final fill cut. -/
theorem Slot.single_cut (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (z : Slot p e (schedule e (encode α ha h₀ e))) :
    ∃ (n : Fin 5) (c : Cut p e (schedule e (encode α ha h₀ e))) (i : I)
        (h : c.Live p i), ∀ (K : DitOp) (f : W),
      z.branch (R := R) p α ha h₀ e K f =
        afterTail p α h₀ d f (beforeTail p α ha h₀ d
          (singleHead p α ha h₀ e (fun y => c.waitColumn p i h K y ()) n)) := by
  cases z with
  | onBlock b tick i h _ =>
    refine ⟨b, tick.cut p, i, h, fun K f => ?_⟩
    dsimp only [Slot.branch]
    rw [attachOne_head]
  | earlier b a h tick i =>
    let gs := schedule e (encode α ha h₀ e)
    have hba : b ≠ a := fun eq => (Nat.lt_irrefl _ (eq ▸ h))
    refine ⟨b, .fill ⟨gs.length, Nat.lt_succ_self _⟩, i, trivial, fun K f => ?_⟩
    dsimp only [Slot.branch]
    rw [attachTwo_eq p e gs (tick.cut p) b a hba, attachOne_head, completedWait_eq]

private theorem attachOne_branch [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (block : Fin 5)
    (loc : NativePreparationLocation p α ha h₀ e) (F : Matrix (loc.Local p) (loc.Local p) ℂ)
    (f : W) :
    afterTail p α h₀ d f (beforeTail p α ha h₀ d
      (attachOne (R := R) p (fun y => idealColumn p e (schedule e (encode α ha h₀ e)) y ())
        (locatedPreparation p α ha h₀ e loc F) block)) =
      (atBlock p α ha h₀ e block loc F).branch p f := by
  rw [attachOne_head]
  fin_cases block <;> rfl

/-- Every such declaration resolves to a genuine one-location fault
in the originally affected resource, simultaneously for every
paired report and arbitrary reference. -/
theorem Slot.resolveWithResource [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 1 ≤ d)
    (z : Slot p e (schedule e (encode α ha h₀ e))) (K : DitOp) :
    ∃ (block : Fin 5) (loc : NativePreparationLocation p α ha h₀ e)
      (F : Matrix (loc.Local p) (loc.Local p) ℂ), ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f = (atBlock p α ha h₀ e block loc F).branch p f := by
  cases z with
  | onBlock block tick i present idle =>
    obtain ⟨loc, F, h⟩ := (tick.cut p).resolve p α ha h₀ e hd i present K
    exact ⟨block, loc, F, fun f => by
      simp only [Slot.branch, h]
      exact attachOne_branch p α ha h₀ e block loc F f⟩
  | earlier block active order tick i =>
    let gs := schedule e (encode α ha h₀ e)
    let c : Cut p e gs := .fill ⟨gs.length, Nat.lt_succ_self _⟩
    obtain ⟨loc, F, h⟩ := c.resolve p α ha h₀ e hd i trivial K
    refine ⟨block, loc, F, fun f => ?_⟩
    have h' : (fun y => completedWait p e gs i K y ()) =
        locatedPreparation p α ha h₀ e loc F := by
      funext y
      rw [completedWait_eq]
      exact h y
    have hba : block ≠ active := fun eq => (Nat.lt_irrefl _ (eq ▸ order))
    change afterTail p α h₀ d f (beforeTail p α ha h₀ d
      (attachTwo p (fun y => idealColumn p e gs y ()) block active
        ((tick.cut p).earlierColumns p i K))) = _
    rw [attachTwo_eq p e gs (tick.cut p) block active hba, h']
    exact attachOne_branch p α ha h₀ e block loc F f

theorem Slot.resolve [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hd : 1 ≤ d)
    (z : Slot p e (schedule e (encode α ha h₀ e))) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f = r.branch p f := by
  obtain ⟨block, loc, F, h⟩ := z.resolveWithResource (R := R) p α ha h₀ e hd K
  exact ⟨atBlock p α ha h₀ e block loc F, h⟩

end FTQCLean.AharonovBenOr.FactoryResourceClock
