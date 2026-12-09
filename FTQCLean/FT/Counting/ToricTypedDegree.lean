/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuitWeightedThreshold

/-!
# Typed incidence counts of the toric circuit detector graph

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §7, give the faults of the
syndrome-extraction circuit separate rates: preparation `p_p`, CNOT `p_CNOT`, measurement `p_m`
and storage `p_s`. `FTQCLean.FT.Counting.ToricCircuitWeightedThreshold` proves the weighted
threshold `sectorFailureMass_le_typed` for location kinds with rates and costs, under the
hypothesis that at most `d k` links of the circuit detector graph whose source has kind `k`
meet any one detector. This file proves these typed incidence counts for the four hardware kinds
of the circuit (`SlotKind`) by the stencil count of `Toric.Extraction.DetectorGraph.degree_le`,
refined by kind:

* `typed_degree_le`, `kindCount`: at every detector there are at most **`6` preparation links,
  `44` CNOT links, `2` measurement links and `8` storage (idle) links** (total `60`, the untyped
  degree). The CNOT links include every hook (two data errors from one ancilla fault) and every
  diagonal detector pair, which come only from CNOT faults.
* `sectorFailureMass_le_hardware`: the weighted threshold with these explicit numbers: for rates
  `p k` and costs `c k`, the failure probability is at most `(T + 1) L² ρ ^ L / (1 - ρ)` with
  `ρ = 6 u_p + 44 u_CNOT + 2 u_m + 8 u_s`, `u_k = (1 - p_k) / b ^ (c k) + p_k b ^ (c k)`.
* `sectorFailureMass_le_hardware_linear`: **an explicit threshold region.** For the
  minimum-location decoder (all costs `1`), if `6 p_p + 44 p_CNOT + 2 p_m + 8 p_s < 1/240`, the
  failure probability is at most `(T + 1) L² ρ ^ L / (1 - ρ)` for an explicit `ρ < 1`
  (`ρ = 2 √(60 t)`, `t` the midpoint of the rate sum and `1/240`). With one rate `p` this is
  `p < 1/14400 ≈ 6.9 × 10⁻⁵`; with storage faults only, `p_s < 1/1920 ≈ 5.2 × 10⁻⁴`; with CNOT
  faults only, `p_CNOT < 1/10560 ≈ 9.5 × 10⁻⁵`.
* `sectorFailureMass_le_hardware_sqrt`: for the decoder weighted by the log-odds
  (`b ^ (2 c k) p k = 1`), the region `6 √p_p + 44 √p_CNOT + 2 √p_m + 8 √p_s < 1/2`. The
  exact log-odds hypothesis needs every `p k > 0` and the ratios `log p k / log p k'` rational;
  with one rate it gives again `p < 1/14400`.

**Scope restriction (typed degrees):** the kinds are the hardware location kinds of the circuit,
not DKLP's fault mechanisms (`p_single`, `p_hook`): a CNOT location carries single links and hooks
alike, and its rate is the rate of the location. The counts are upper bounds from the stencil
(the readout idle and the final idle are counted separately even though only the final round has
both). DKLP's printed estimates `(p_s)_c > 1.7 × 10⁻⁴`, `3 p_CNOT + 2 p_s < 3.5 × 10⁻⁴` and the
region `p_hook < 5 p_single² (p_single^(-1/2) - 10)` use a different circuit model (storage
errors at every time step of the four-step schedule, both sectors and the binomial count of hook
positions along a polygon) and are **not** derived here. Documented in
`docs/paper-gaps/dklp_hook_mechanisms.tex`.
-/

open Finset

namespace Toric.Extraction.DetectorGraph

open DetectorCover Direction SurfaceComputation LabelledCycles

variable {L T : ℕ}

/-! ### Hardware kinds -/

/-- **The four hardware location kinds** of the syndrome-extraction circuit (DKLP §7: the rates
`p_p`, `p_CNOT`, `p_m`, `p_s` of preparation, CNOT, measurement and storage). -/
inductive SlotKind
  | prep
  | cnot
  | read
  | idle
  deriving DecidableEq, Repr

/-- The four kinds of circuit location form a finite type (DKLP §7). -/
instance : Fintype SlotKind :=
  ⟨{.prep, .cnot, .read, .idle}, fun x => by cases x <;> simp⟩

/-- The kind of a hardware slot (DKLP §7). -/
def slotKind : Slot L → SlotKind
  | .prep _ => .prep
  | .cnot .. => .cnot
  | .read _ => .read
  | .readIdle _ | .finalIdle _ => .idle

/-- The kind of a local pulse type (DKLP §7). -/
def shapeKind : Shape → SlotKind
  | .prep .. => .prep
  | .cnot .. => .cnot
  | .read .. => .read
  | .idle .. => .idle

/-- The kind of a fault's slot is the kind of its pulse type (DKLP §7). -/
theorem slotKind_slot (f : Fault L) : slotKind f.slot = shapeKind (form f).2 := by
  cases f with
  | prep w P => rcases w with (p | p) | (p | p) <;> rfl
  | cnot d a P | read a P => cases a <;> rfl
  | readIdle e P | finalIdle e P => cases e <;> rfl

/-- The circuit duality between the two sectors keeps the kind of every slot (DKLP §7: the
schedule is symmetric under exchange of stars and faces). -/
theorem slotKind_sectorLocation (s : Sector) (i : ChargedLocation L T) :
    slotKind (sectorLocation s i).val.2 = slotKind i.val.2 := by
  obtain ⟨⟨t, σ⟩, h⟩ := i
  cases s <;> cases σ <;> rfl

/-! ### The stencil count by kind -/

/-- The two values of a bit. -/
def bitList : List Bool := [false, true]

/-- All local pulse types (DKLP §7: the faults of the four-step schedule). -/
def shapeList : List Shape :=
  ([Kind.star, .face, .horizontal, .vertical].flatMap fun k => bitList.map (.prep k)) ++
  ([east, north, south, west].flatMap fun d => bitList.flatMap fun b =>
    bitList.flatMap fun c => bitList.map (.cnot d b c)) ++
  (bitList.flatMap fun b => bitList.map (.read b)) ++
  (bitList.flatMap fun b => bitList.map (.idle b))

/-- Every fault shape occurs in the shape list (DKLP §7, Fig. 15). -/
theorem mem_shapeList (g : Shape) : g ∈ shapeList := by
  cases g with
  | prep k z => cases k <;> cases z <;> decide
  | cnot d b c q => cases d <;> cases b <;> cases c <;> cases q <;> decide
  | read b z | idle b z => cases b <;> cases z <;> decide

/-- Whether a fault is at a final idle slot. -/
def finalFlag : Fault L → Bool
  | .finalIdle .. => true
  | _ => false

/-- The possible final flags of a pulse type. -/
def clockList : Shape → List Bool
  | .idle .. => bitList
  | _ => [false]

/-- The final-round flag of a fault lies in the clock list of its form (DKLP §7). -/
theorem finalFlag_mem (f : Fault L) : finalFlag f ∈ clockList (form f).2 := by
  cases f with
  | prep w P => rcases w with (p | p) | (p | p) <;> simp [finalFlag, form, clockList]
  | cnot d a P | read a P => cases a <;> simp [finalFlag, form, clockList]
  | readIdle e P | finalIdle e P => cases e <;> simp [finalFlag, form, clockList, bitList]

/-- The hardware slot of an anchored pulse type. -/
def slotAt (o : Site L) (g : Shape) (final : Bool) : Slot L :=
  match g with
  | .prep k _ => .prep (wire o (k, 0))
  | .cnot d b .. => .cnot d (anc b o)
  | .read b _ => .read (anc b o)
  | .idle b _ =>
    let e : Edge L := if b then .inr o else .inl o
    if final then .finalIdle e else .readIdle e

/-- The anchor, pulse type and final flag of a fault determine its slot (DKLP §7). -/
theorem slotAt_form (f : Fault L) : slotAt (form f).1 (form f).2 (finalFlag f) = f.slot := by
  have h (o : Site L) : site o 0 = o := site_origin o
  cases f with
  | prep w P =>
    rcases w with (p | p) | (p | p)
    all_goals apply congrArg Slot.prep
    all_goals first | apply congrArg Sum.inl | apply congrArg Sum.inr
    all_goals first | apply congrArg Sum.inl | apply congrArg Sum.inr
    all_goals exact h p
  | cnot d a P | read a P => cases a <;> rfl
  | readIdle e P | finalIdle e P => cases e <;> rfl

/-- A mark: pulse type, final flag and stencil point. -/
abbrev KindMark := Shape × Bool × (Bool × Point)

/-- All marks (DKLP §7: every way a single fault can meet a detector). -/
def markList : List KindMark := shapeList.flatMap fun g => (clockList g).flatMap fun z =>
  (stencil g).map fun q => (g, z, q)

/-- The number of marks of each kind. -/
def kindCount : SlotKind → ℕ
  | .prep => 6
  | .cnot => 44
  | .read => 2
  | .idle => 8

/-- Each kind occurs in the stencil marks exactly `kindCount` times (DKLP §7). -/
theorem markList_filter_length (k : SlotKind) :
    (markList.filter fun m => shapeKind m.1 = k).length = kindCount k := by
  cases k <;> decide

/-- Every location incident to a detector carries a stencil mark of its kind (DKLP §7). -/
theorem has_kindMark (hL : 2 ≤ L) (v : Detector L T) (e : Incident hL v) :
    ∃ (f : LocationLabel e.val.1) (q : Bool × Point),
      zSignature hL e.val.1.val.1 f.val = e.val.2.val ∧ q ∈ stencil (form f.val).2 ∧
      (time e.val.1.val.1 q.1, site (form f.val).1 q.2) = v := by
  obtain ⟨f, hf⟩ := e.val.2.property.2
  have hv := e.property
  rw [← hf, signature_eq_stencil] at hv
  obtain ⟨q, hq, hv⟩ := nonzero_mem _ _ _ hv
  exact ⟨f, q, hf, hq, hv⟩

/-- The detector time stamp is injective in the round (DKLP §7). -/
theorem time_inj (b : Bool) : Function.Injective (fun t : Fin T => time t b) := by
  cases b <;> intro t u h <;> apply Fin.ext
  all_goals have eq := congrArg Fin.val h; simp_all [time]

/-- **Typed incidence counts of the circuit detector graph** (DKLP §7). At every detector there
are at most `kindCount k` incident links (distinct hardware location and nonzero edge) whose
location has kind `k`: `6` preparation, `44` CNOT, `2` measurement and `8` storage links. -/
theorem typed_degree_le (hL : 2 ≤ L) (v : Detector L T) (k : SlotKind) :
    Nat.card {e : Incident hL v // slotKind e.val.1.val.2 = k} ≤ kindCount k := by
  classical
  choose f q sig mem pos using has_kindMark hL v
  let tag (e : Incident hL v) : KindMark := ((form (f e).val).2, finalFlag (f e).val, q e)
  have kind (e : Incident hL v) : shapeKind (tag e).1 = slotKind e.val.1.val.2 := by
    change shapeKind (form (f e).val).2 = _
    rw [← slotKind_slot, (f e).property]
  have valid (e : Incident hL v) : tag e ∈ markList :=
    List.mem_flatMap.mpr ⟨_, mem_shapeList _, List.mem_flatMap.mpr
      ⟨_, finalFlag_mem _, List.mem_map.mpr ⟨_, mem e, rfl⟩⟩⟩
  have inj : Function.Injective tag := by
    intro e g same
    have shape := congrArg Prod.fst same
    have final := congrArg (fun a : KindMark => a.2.1) same
    have offset := congrArg (fun a : KindMark => a.2.2) same
    change q e = q g at offset
    have place := (pos e).trans (pos g).symm
    rw [offset] at place
    have ht := time_inj _ (congrArg Prod.fst place)
    have ho := site_injective _ (congrArg Prod.snd place)
    change (form (f e).val).2 = (form (f g).val).2 at shape
    change finalFlag (f e).val = finalFlag (f g).val at final
    change (form (f e).val).1 = (form (f g).val).1 at ho
    have slot : slotAt (form (f e).val).1 (form (f e).val).2 (finalFlag (f e).val) =
        slotAt (form (f g).val).1 (form (f g).val).2 (finalFlag (f g).val) := by
      rw [ho, shape, final]
    rw [slotAt_form, slotAt_form, (f e).property, (f g).property] at slot
    have hi : e.val.1 = g.val.1 := Subtype.ext (Prod.ext ht slot)
    have hw : e.val.2.val = g.val.2.val := by
      rw [← sig e, ← sig g, signature_eq_stencil, signature_eq_stencil]
      rw [ht, ho, shape]
    apply Subtype.ext
    exact Sigma.ext hi (Subtype.heq_iff_coe_eq (fun x => by rw [hi]) |>.mpr hw)
  let enc (e : {e : Incident hL v // slotKind e.val.1.val.2 = k}) :
      {m // m ∈ (markList.filter fun m => shapeKind m.1 = k).toFinset} :=
    ⟨tag e.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨valid e.1, by
      rw [kind, e.2]; simp⟩)⟩
  calc Nat.card {e : Incident hL v // slotKind e.val.1.val.2 = k}
      ≤ Nat.card {m // m ∈ (markList.filter fun m => shapeKind m.1 = k).toFinset} :=
        Nat.card_le_card_of_injective enc fun a b eq =>
          Subtype.ext (inj (congrArg Subtype.val eq))
    _ = (markList.filter fun m => shapeKind m.1 = k).toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ (markList.filter fun m => shapeKind m.1 = k).length := List.toFinset_card_le _
    _ = kindCount k := markList_filter_length k

/-- **The typed degree hypothesis of `sectorFailureMass_le_typed`, proved** (DKLP §7): for the
hardware kinds read in the labelling of either sector, at most `kindCount k` links of kind `k`
meet each detector. -/
theorem typed_degree_filter_le (s : Sector) (hL : 2 ≤ L) (v : Detector L T) (k : SlotKind) :
    (univ.filter fun a : Lab hL T => LabelledCycles.Incident (labEnds hL) a v ∧
      slotKind (labSource s a).val.2 = k).card ≤ kindCount k := by
  classical
  have h : (univ.filter fun a : Lab hL T => LabelledCycles.Incident (labEnds hL) a v ∧
      slotKind (labSource s a).val.2 = k) =
      univ.filter fun a : Lab hL T => a.2.val v ≠ 0 ∧ slotKind a.1.val.2 = k := by
    ext a
    simp only [mem_filter, mem_univ, true_and]
    rw [LabelledCycles.incident_iff_edgeMark_ne_zero _ _ (labEnds_spec hL a).1,
      edgeMark_labEnds, labSource, ← slotKind_sectorLocation s, Equiv.apply_symm_apply]
  rw [h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine le_trans ?_ (typed_degree_le hL v k)
  refine Nat.card_le_card_of_injective
    (fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩) fun a b eq => ?_
  exact Subtype.ext (congrArg (fun x : {e : Incident hL v // slotKind e.val.1.val.2 = k} =>
    x.1.1) eq)

/-! ### The threshold with explicit typed counts -/

/-- The moment-factor sum of the four kinds (DKLP §7). -/
noncomputable def hardwareRho (p : SlotKind → ℝ) (b : ℝ) (c : SlotKind → ℕ) : ℝ :=
  ∑ k, (kindCount k : ℝ) * momentFactor (p k) b (c k)

/-- **Circuit-level threshold with typed rates and proved typed counts** (DKLP §5.2–5.3 and §7).
Let every charged hardware location of kind `k` have rate at most `p k` and cost `c k`, and let
`B` be a sector-wise minimum-cost fit. With `b ≥ 1` and
`ρ = 6 u_prep + 44 u_cnot + 2 u_read + 8 u_idle < 1`,
`u_k = (1 - p k) / b ^ (c k) + p k b ^ (c k)`, the logical failure mass is at most
`(T + 1) L² ρ ^ L / (1 - ρ)`. No degree hypothesis remains. -/
theorem sectorFailureMass_le_hardware (s : Sector) (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A B : Ω → FaultAssignment L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (fit : ∀ ω, sectorRecord s hL (A ω) = sectorRecord s hL (B ω)) (c : SlotKind → ℕ)
    (minimum : ∀ ω F, sectorRecord s hL F = sectorRecord s hL (B ω) →
      occupiedCost (fun i => c (slotKind i.val.2)) (B ω) univ ≤
        occupiedCost (fun i => c (slotKind i.val.2)) F univ)
    {r : ChargedLocation L T → ℝ} (noise : IsLocalStochastic (supportLaw A w) r)
    (p : SlotKind → ℝ) (hp : ∀ k, 0 ≤ p k) (hrate : ∀ i, r i ≤ p (slotKind i.val.2)) {b : ℝ}
    (hb : 1 ≤ b) (hρ : hardwareRho p b c < 1) :
    sectorFailureMass s hL A B w ≤
      (T + 1) * L ^ 2 * hardwareRho p b c ^ L / (1 - hardwareRho p b c) :=
  sectorFailureMass_le_typed s hL A B w hw fit (fun i => slotKind i.val.2) c minimum noise p hp
    hrate kindCount (typed_degree_filter_le s hL) hb hρ

/-- The moment factor is at most `1 / b ^ c + r b ^ c` (DKLP §5.2). -/
theorem momentFactor_le {r b : ℝ} (c : ℕ) (hr : 0 ≤ r) (hb : 1 ≤ b) :
    momentFactor r b c ≤ 1 / b ^ c + r * b ^ c := by
  have hB : 0 < b ^ c := pow_pos (by linarith) c
  unfold momentFactor
  have : (1 - r) / b ^ c ≤ 1 / b ^ c := div_le_div_of_nonneg_right (by linarith) hB.le
  linarith

/-- The weighted rate sum `6 p_p + 44 p_CNOT + 2 p_m + 8 p_s` (DKLP §7). -/
noncomputable def rateSum (p : SlotKind → ℝ) : ℝ := ∑ k, (kindCount k : ℝ) * p k

/-- The stencil has `6 + 44 + 2 + 8 = 60` marks in all (DKLP §7). -/
theorem sum_kindCount : ∑ k : SlotKind, (kindCount k : ℝ) = 60 := by
  rw [show (univ : Finset SlotKind) = {.prep, .cnot, .read, .idle} from rfl]
  simp [kindCount]
  norm_num

/-- With unit costs the moment-factor sum is at most `60 / b + b · rateSum p` (DKLP §5.2). -/
theorem hardwareRho_one_le (p : SlotKind → ℝ) (hp : ∀ k, 0 ≤ p k) {b : ℝ} (hb : 1 ≤ b) :
    hardwareRho p b (fun _ => 1) ≤ 60 / b + b * rateSum p := by
  unfold hardwareRho rateSum
  calc ∑ k, (kindCount k : ℝ) * momentFactor (p k) b 1
      ≤ ∑ k, (kindCount k : ℝ) * (1 / b + p k * b) := by
        refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simpa using momentFactor_le 1 (hp k) hb
    _ = (∑ k, (kindCount k : ℝ)) / b + b * ∑ k, (kindCount k : ℝ) * p k := by
        rw [sum_div, mul_sum]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => by ring
    _ = 60 / b + b * ∑ k, (kindCount k : ℝ) * p k := by rw [sum_kindCount]

/-- The moment-factor sum is nonnegative (DKLP §5.2). -/
theorem hardwareRho_nonneg (p : SlotKind → ℝ) (hp : ∀ k, 0 ≤ p k) {b : ℝ} (hb : 1 ≤ b)
    (c : SlotKind → ℕ) : 0 ≤ hardwareRho p b c :=
  sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (factor_nonneg (hp k) hb)

/-- The failure bound `A x ^ L / (1 - x)` increases with the rate `x < 1` (DKLP §5.3). -/
theorem failure_bound_mono {A x ρ : ℝ} (n : ℕ) (hA : 0 ≤ A) (hx : 0 ≤ x) (hxρ : x ≤ ρ)
    (hρ : ρ < 1) : A * x ^ n / (1 - x) ≤ A * ρ ^ n / (1 - ρ) := by
  have hd1 : 0 < 1 - ρ := by linarith
  have hd2 : 0 < 1 - x := by linarith
  rw [div_le_div_iff₀ hd2 hd1]
  have hpow : x ^ n ≤ ρ ^ n := pow_le_pow_left₀ hx hxρ n
  have hρL : 0 ≤ ρ ^ n := pow_nonneg (hx.trans hxρ) n
  calc A * x ^ n * (1 - ρ) ≤ A * ρ ^ n * (1 - ρ) := by gcongr
    _ ≤ A * ρ ^ n * (1 - x) := by gcongr

/-- **An explicit threshold region for the minimum-location decoder** (DKLP §5.3 and §7, with
the proved typed counts). If `6 p_p + 44 p_CNOT + 2 p_m + 8 p_s < 1/240`, every sector-wise
minimum-location fit fails with probability at most `(T + 1) L² ρ ^ L / (1 - ρ)` for
`ρ = 2 √(60 t) < 1`, `t = (rateSum p + 1/240) / 2`. -/
theorem sectorFailureMass_le_hardware_linear (s : Sector) (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A B : Ω → FaultAssignment L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (fit : ∀ ω, sectorRecord s hL (A ω) = sectorRecord s hL (B ω))
    (minimum : ∀ ω F, sectorRecord s hL F = sectorRecord s hL (B ω) →
      occupiedCost (fun _ => 1) (B ω) univ ≤ occupiedCost (fun _ => 1) F univ)
    {r : ChargedLocation L T → ℝ} (noise : IsLocalStochastic (supportLaw A w) r)
    (p : SlotKind → ℝ) (hp : ∀ k, 0 ≤ p k) (hrate : ∀ i, r i ≤ p (slotKind i.val.2))
    (hsum : rateSum p < 1 / 240) :
    sectorFailureMass s hL A B w ≤
      (T + 1) * L ^ 2 * (2 * Real.sqrt (60 * ((rateSum p + 1 / 240) / 2))) ^ L /
        (1 - 2 * Real.sqrt (60 * ((rateSum p + 1 / 240) / 2))) := by
  set S := rateSum p with hS
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hp k)
  set t := (S + 1 / 240) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have htS : S ≤ t := by rw [ht]; linarith
  have ht1 : t < 1 / 240 := by rw [ht]; linarith
  set b := Real.sqrt (60 / t) with hbdef
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hbb : b * b = 60 / t := Real.mul_self_sqrt (by positivity)
  have hb1 : 1 ≤ b := by
    rw [hbdef, Real.one_le_sqrt]
    rw [le_div_iff₀ ht0]
    linarith
  set ρ := 2 * Real.sqrt (60 * t) with hρdef
  have hsq : Real.sqrt (60 * t) * Real.sqrt (60 * t) = 60 * t :=
    Real.mul_self_sqrt (by positivity)
  have hρ1 : ρ < 1 := by
    rw [hρdef]
    have : Real.sqrt (60 * t) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    linarith
  -- `60 / b + b t = 2 √(60 t)`
  have hkey : 60 / b + b * t = ρ := by
    have e1 : b * Real.sqrt (60 * t) = 60 := by
      rw [hbdef, ← Real.sqrt_mul (by positivity), show 60 / t * (60 * t) = 60 * 60 by
        field_simp, Real.sqrt_mul_self (by norm_num)]
    rw [hρdef]
    field_simp
    nlinarith [hsq, e1, hbb]
  have hrho : hardwareRho p b (fun _ => 1) ≤ ρ := by
    refine (hardwareRho_one_le p hp hb1).trans ?_
    rw [← hkey]
    gcongr
  have h := sectorFailureMass_le_hardware s hL A B w hw fit (fun _ => 1) minimum noise p hp
    hrate hb1 (lt_of_le_of_lt hrho hρ1)
  exact h.trans (failure_bound_mono L (by positivity) (hardwareRho_nonneg p hp hb1 _) hrho hρ1)

/-- **The moment-factor sum of the log-odds-weighted decoder** (DKLP §4.2 and §7: each location
weighed by `log (1 / √p)`). If the costs realize these weights exactly, `b ^ (2 c k) p k = 1` for
every kind, then `ρ ≤ 2 (6 √p_p + 44 √p_CNOT + 2 √p_m + 8 √p_s)`. -/
theorem hardwareRho_le_sqrt (p : SlotKind → ℝ) (hp : ∀ k, 0 ≤ p k) {b : ℝ} (hb : 1 ≤ b)
    (c : SlotKind → ℕ) (hlog : ∀ k, (b ^ c k) ^ 2 * p k = 1) :
    hardwareRho p b c ≤ 2 * ∑ k, (kindCount k : ℝ) * Real.sqrt (p k) := by
  unfold hardwareRho
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hB : 0 < b ^ c k := pow_pos (by linarith) _
  have hs : Real.sqrt (p k) * b ^ c k = 1 := by
    have h1 : (Real.sqrt (p k) * b ^ c k) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt (hp k), mul_comm, hlog k]
    have h0 : 0 ≤ Real.sqrt (p k) * b ^ c k := by positivity
    nlinarith [sq_nonneg (Real.sqrt (p k) * b ^ c k - 1)]
  have hu : momentFactor (p k) b (c k) ≤ 2 * Real.sqrt (p k) := by
    refine (momentFactor_le (c k) (hp k) hb).trans ?_
    have e1 : 1 / b ^ c k = Real.sqrt (p k) := by
      field_simp
      linarith
    have e2 : p k * b ^ c k = Real.sqrt (p k) := by
      calc p k * b ^ c k = Real.sqrt (p k) * (Real.sqrt (p k) * b ^ c k) := by
            rw [← mul_assoc, Real.mul_self_sqrt (hp k)]
        _ = Real.sqrt (p k) := by rw [hs, mul_one]
    rw [e1, e2]
    linarith
  have := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (kindCount k) : (0 : ℝ) ≤ kindCount k)
  linarith

/-- **Threshold region of the log-odds-weighted decoder** (DKLP §4.2, §5.3 and §7). If the
costs realize the weights `log (1 / √p_k)` exactly (`b ^ (2 c k) p k = 1`) and
`6 √p_p + 44 √p_CNOT + 2 √p_m + 8 √p_s < 1/2`, a sector-wise minimum-cost fit fails with
probability at most `(T + 1) L² ρ ^ L / (1 - ρ)` for
`ρ = 2 (6 √p_p + 44 √p_CNOT + 2 √p_m + 8 √p_s)`. -/
theorem sectorFailureMass_le_hardware_sqrt (s : Sector) (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A B : Ω → FaultAssignment L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (fit : ∀ ω, sectorRecord s hL (A ω) = sectorRecord s hL (B ω)) (c : SlotKind → ℕ)
    (minimum : ∀ ω F, sectorRecord s hL F = sectorRecord s hL (B ω) →
      occupiedCost (fun i => c (slotKind i.val.2)) (B ω) univ ≤
        occupiedCost (fun i => c (slotKind i.val.2)) F univ)
    {r : ChargedLocation L T → ℝ} (noise : IsLocalStochastic (supportLaw A w) r)
    (p : SlotKind → ℝ) (hp : ∀ k, 0 ≤ p k) (hrate : ∀ i, r i ≤ p (slotKind i.val.2)) {b : ℝ}
    (hb : 1 ≤ b) (hlog : ∀ k, (b ^ c k) ^ 2 * p k = 1)
    (hρ : 2 * ∑ k, (kindCount k : ℝ) * Real.sqrt (p k) < 1) :
    sectorFailureMass s hL A B w ≤
      (T + 1) * L ^ 2 * (2 * ∑ k, (kindCount k : ℝ) * Real.sqrt (p k)) ^ L /
        (1 - 2 * ∑ k, (kindCount k : ℝ) * Real.sqrt (p k)) := by
  have hle := hardwareRho_le_sqrt p hp hb c hlog
  have h := sectorFailureMass_le_hardware s hL A B w hw fit c minimum noise p hp hrate hb
    (lt_of_le_of_lt hle hρ)
  exact h.trans (failure_bound_mono L (by positivity) (hardwareRho_nonneg p hp hb _) hle hρ)

end Toric.Extraction.DetectorGraph
