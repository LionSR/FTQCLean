/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.LogicalReadout
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.TransversalControl

/-!
# The loader of raw classical inputs

Preparation, transversal control and release in the loader, the addresses of its rows, and
stochastic, local and resource bounds for the timed circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open PhysicalClock SupportedChannel

/-!
## Actual occupied addresses in the reordered timed circuit
-/

section

variable [DecidableEq J] [DecidableEq (sites m r J)]

variable (z : Rows G (sites m r J) A B)

def rowLocation (j : J × Address m r) : Option z.net.Live :=
  if h : (address m r J).symm j ∈ z.net.events.toFinset then
    some ⟨(address m r J).symm j, h⟩ else none

omit [DecidableEq J] in
theorem rowLocation_iff (j : J × Address m r) (i : z.net.Live) :
    rowLocation z j = some i ↔ (address m r J).symm j = i.val := by
  constructor
  · unfold rowLocation
    split
    · exact fun h => congrArg Subtype.val (Option.some.inj h)
    simp
  intro he
  simp [rowLocation, he, i.property]

variable [Fintype J]

omit [DecidableEq J] in
theorem rowLocation_once : ReuseLE (rowLocation z) 1 :=
  reuseLE_one _ fun i j a hi hj =>
    (address m r J).symm.injective
      (((rowLocation_iff z i a).mp hi).trans ((rowLocation_iff z j a).mp hj).symm)

theorem row_marked (F : Finset z.net.Live) :
    z.flags F = flatten m r (marks (pull (rowLocation z) F)) := by
  funext i
  rw [Bool.eq_iff_iff, physical_hit]
  simp only [Rows.flags, decide_eq_true_eq, mem_map, rowLocation_iff, Equiv.symm_apply_apply,
    Rows.ledger, Function.Embedding.coeFn_mk]
  exact exists_congr fun j => and_congr_right fun _ => eq_comm

end

/-!
## Stochastic mixture bound for the timed ledger
-/

section

variable [DecidableEq (sites m r J)] [Fintype J] [Fintype O] [DecidableEq O]

theorem row_bound (z : Rows G (sites m r J) A B)
    (x : Wire A Q) (f : Wire B Q → O) {ideal : O → ℝ}
    (hi : IsProbDist ideal) {ε : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (he : r = depth k (Fintype.card J) ε)
    (hs : ∀ a : J → Labels m r, (∀ j, Labels.Sparse k (a j)) →
      ∀ d : z.Noise (flatten m r a),
      born f ((z.operate (flatten m r a) d).map (Entrance.density x)) = ideal) :
    z.Accurate x f ideal (cap m k) ε := by
  classical
  intro Ω _ law hq d
  let out := fun y : Finset z.net.Live × Ω =>
    born f ((z.operate (z.flags y.1) (d y.1 y.2)).map (Entrance.density x))
  have hd (y) : IsProbDist (out y) := by
    let M := z.operate (z.flags y.1) (d y.1 y.2)
    refine born_dist _ (M.map_posSemidef (Entrance.density_psd x)) ?_
    rw [KrausFamily.trace_map (z.operate_tp _ _), Entrance.density_trace, Complex.one_re]
  have hu (y : Finset z.net.Live × Ω) (hy : coarse (rowLocation z) k y.1 = ∅) :
      out y = ideal := by
    suffices ∀ T : z.Noise (z.flags y.1),
        born f ((z.operate (z.flags y.1) T).map (Entrance.density x)) = ideal from
      this (d y.1 y.2)
    rw [row_marked z y.1]
    exact hs _ ((classified _).mp hy)
  have hh : ∀ i, law.rates i ≤ cap m k ^ 1 := by simpa only [pow_one] using hq
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine (mix_le law _ k (rowLocation_once z) (cap_pos _ _).le (cap_le_one _ _)
    hh out hd hi hu).trans ?_
  rw [he]
  exact bound_at_depth _ _ hk hε

end

end

/-!
## The stochastic threshold directly on the rows including preparation and voting
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

theorem empty_density (x : Wire (region S r start) Q) :
    Entrance.density x = 1 := by
  have he := region_empty S start r ⟨fun i => Empty.elim i⟩
  let _ : Unique (Wire (region S r start) Q) :=
    ⟨⟨x⟩, fun _ => funext fun i => (he.false i).elim⟩
  have ht := Entrance.density_trace x
  rw [Matrix.trace, Fintype.sum_unique] at ht
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default, Matrix.one_apply_eq]
  exact ht

open PhysicalClock Release

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m} {D : Companion G}

variable [Nonempty S] [Nonempty Q] [Nonempty B]
    [Fintype J] [DecidableEq O] [Fintype O]
    [DecidableEq (sites m r (J ⊕ B))]

theorem Corrects.timed_law (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : ρ + 1 ≤ q) (hp : P.LocalRule (cut c ρ) k) (hv : Consistent R c k ρ)
    (ha : P.Aligned D) (hk : 0 < k) (u : Net G J start B)
    (hu : Completed D (front u)) (hn : u.Numbered)
    (ht : (executed P R r u).Timed)
    (x : Wire (region S r start) Q) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε)
    (he : r = depth k (volume u) ε) :
    (fullTimeline P R r u ht).Accurate x (f ∘ R.ballot r B) (u.expected f) (cap m k) ε := by
  classical
  refine row_bound _ _ _ (u.expected_dist f) hε hk (by rwa [← volume_eq u hn]) ?_
  intro a ha' d
  rw [empty_density, ← Release.expected u]
  exact hc.sparse_joint hr hb hp hv ha hu (leaf J B) f ha' ht d

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## The same timed circuit supports the local diamond-norm experiment
-/

section

theorem packed_hardware [DecidableEq I] (u : Net G J A B) (a : J ≃ I) (d : Hardware G J) :
    let j : (u.index a).Live → J := a.symm ∘ Subtype.val
    ((u.index a).packed.run (fun _ => true) (d.via j)) = u.run (fun _ => true) d := by
  intro j
  rw [Net.packed_run, Net.run_index _ _ _ (fun _ => true) _ (fun _ _ => rfl)]
  apply Net.run_congr
  intro i hi g
  have h : a i ∈ (u.index a).events := by
    rw [Net.events_index]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  change d.replace (a.symm ((u.index a).enumerate (a i)).val) g = d.replace i g
  rw [Net.enumerate_val h, Equiv.symm_apply_apply]

open Release

variable {P : Book G S m} {R : Reader G S m} [Nonempty B] [Nonempty S]
    [Fintype O] [DecidableEq O] [DecidableEq J]

theorem coherent_on_rows {u : Net G J start B} (ht : (executed P R r u).Timed)
    (x : Wire (region S r start) Q) {f : Wire B Q → O} {η ε : ℝ}
    (h : Coherent P R r u f η ε) :
    (fullTimeline P R r u ht).net.LocalOutput x (f ∘ R.ballot r B) (u.expected f) η ε := by
  intro μ hμ hm d hd
  let a := address m r (J ⊕ B)
  let j : Occurrence P R r u → sites m r (J ⊕ B) := a.symm ∘ Subtype.val
  have ha := h μ hμ hm (d.via j) (hd.via j)
  have he : measured P R r u f (d.via j) =
      (fullTimeline P R r u ht).net.noisy d (Entrance.density x) (f ∘ R.ballot r B) := by
    rw [measured, Net.noisy, Net.noisy, empty_density, (fullTimeline_spec P R r u ht).run d]
    exact congrArg (fun K => SupportedChannel.born (f ∘ R.ballot r B) (KrausFamily.map K 1))
      (packed_hardware (executed P R r u) a d)
  rwa [he] at ha

end

section

open PhysicalClock

variable {ε : ℝ} {p : ℕ} {W : Target.SetUp Q}

/-!
## Charging each terminal block to the finite fan-in of its source
-/

def maxPorts (W : Target.SetUp Q) : ℕ := Fintype.card W.arity + 1

theorem ports_bound (g : (Target.alphabet W).clocked.Symbol) :
    max (Fintype.card ((Target.alphabet W).clocked.input g))
        (Fintype.card ((Target.alphabet W).clocked.output g)) ≤ maxPorts W := by
  have h : 1 ≤ maxPorts W := Nat.succ_pos _
  have ha : Fintype.card W.arity ≤ maxPorts W := Nat.le_succ _
  rcases g with _ | (_ | _ | _ | _)
  · exact max_le (by exact h) (by exact h)
  · exact max_le ha ha
  · exact max_le (by exact h) (by exact h)
  · exact max_le (Nat.zero_le _) (by exact h)
  exact max_le (by exact h) (Nat.zero_le _)

theorem native_space (u : Net (Target.alphabet W).clocked J A B) :
    u.space ≤ maxPorts W * u.events.length := by
  induction u with
  | gate _ g => rw [Net.space, Net.events, List.length_singleton, mul_one]; exact ports_bound g
  | thenDo _ _ ha hb =>
    rw [Net.events, List.length_append, Net.space, Nat.mul_add]
    exact max_le (ha.trans (Nat.le_add_right _ _)) (hb.trans (Nat.le_add_left _ _))
  | both _ _ ha hb =>
    rw [Net.events, List.length_append, Net.space, Nat.mul_add]
    exact Nat.add_le_add ha hb
  | wires _ _ _ hu => exact hu

theorem native_volume (u : Net (Target.alphabet W).clocked J A B) (ε : ℝ) :
    Release.volume u ≤ u.events.length * Entrance.scale (maxPorts W) 0 u.events.length ε := by
  have hu := u.output_space.trans (native_space u)
  have hp : maxPorts W + 1 ≤ Entrance.price (maxPorts W) := by unfold Entrance.price; omega
  refine le_trans ?_ (Nat.mul_le_mul_left u.events.length
    (hp.trans (Entrance.price_scale _ _ _ _)))
  rw [Release.volume, Nat.mul_add, Nat.mul_one, Nat.mul_comm u.events.length]
  omega

/-!
## Polynomial bounds in the logarithm of the original circuit volume
-/

section

theorem allowance_one (hk : 0 < k) (hb : 1 ≤ b) (a n : ℕ) (ε : ℝ) :
    allowance k n ε a b ≤ allowance 1 n ε a b := by
  unfold allowance
  rw [Nat.cast_one, one_add_one_eq_two]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (logTarget_ge _ _)
  have hk' : (2 : ℝ) ≤ k + 1 := by exact_mod_cast (show 2 ≤ k + 1 by omega)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  exact div_le_div_of_nonneg_left (Real.log_nonneg hb') (Real.log_pos (by norm_num))
    (Real.log_le_log (by norm_num) hk')

open Entrance

theorem native_charge (u : Net (Target.alphabet W).clocked J A B)
    (hk : 0 < k) (hε : 0 < ε) (hb : 1 ≤ b)
    {a n : ℕ} (ha : a ≤ n * scale (maxPorts W) 0 u.events.length (min ε 1)) :
    allowance k (Release.volume u) (min ε 1 / 2 / 2) a b ≤
      n * (charge (maxPorts W) 0 b 1).cost u.events.length ε := by
  refine (allowance_one hk hb _ _ _).trans ?_
  have hs := overhead_bound (native_volume u (min ε 1)) ha (lt_min hε zero_lt_one) hb
  have ht := absorb u.events_pos hε (maxPorts W) 0 b 1 n
  rw [Nat.cast_one, mul_one] at ht
  exact hs.trans ht

end

/-!
## Joint bounds on duration, workspace and occupied locations
-/

section

open Entrance

variable [Nonempty S] [Nonempty B]
    {P : Book (Target.alphabet W).clocked S m} {R : Reader (Target.alphabet W).clocked S m}

def nativeBudget (W : Target.SetUp Q) (p w m : ℕ) : Budget :=
  charges (maxPorts W) 0 p w m 1 1 1

theorem timed_budget (hk : 0 < k) (hε : 0 < ε) (hp : 1 ≤ p) (hw : 1 ≤ w) (hm : 1 ≤ m)
    {u : Net (Target.alphabet W).clocked J A B}
    (ho : Release.Cost P R w p k (min ε 1 / 2 / 2) r u) :
    (nativeBudget W (max p R.body.space) (w + R.body.ticks) m).Holds
      u (Release.fullTimeline P R r u ho.timed).net u.space ε := by
  have he := Release.fullTimeline_spec P R r u ho.timed
  constructor
  · exact (Nat.cast_le.mpr he.space).trans (ho.space.trans
      (native_charge u hk hε (hp.trans (le_max_left _ _)) (flat_bound _ _ _ _ _)))
  · rw [← he.ticks]
    exact ho.time.trans (native_charge u hk hε (hw.trans (Nat.le_add_right _ _))
      (flat_bound _ _ _ _ _))
  rw [← he.events.length_eq]
  exact ho.size.trans (native_charge u hk hε hm (native_volume u _))

end

end

section

open Target

variable {W : SetUp Q} {c : Code Q S}

/-!
## Input and output matrix columns with the controls discarded
-/

namespace Control

variable {D : Control G} {a o : Q}

local instance emptyLoaderDomain : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

def entry (S : Ports) : S ≃ side S start where
  toFun := Sum.inl
  invFun := Sum.elim id Empty.elim
  left_inv _ := rfl
  right_inv x := by
    cases x with
    | inl _ => rfl
    | inr i => exact Empty.elim i

def exit (S : Ports) : S ≃ side start S where
  toFun := Sum.inr
  invFun := Sum.elim Empty.elim id
  left_inv _ := rfl
  right_inv x := by
    cases x with
    | inl i => exact Empty.elim i
    | inr _ => rfl

def sourcePair (B : Act Q S S) (P : Act Q S start) : Act Q (side S S) S :=
  rename (Equiv.refl _) (entry S) (beside B P)

def targetPair (E : Act Q start S) (F : Act Q S S) : Act Q S (side S S) :=
  rename (exit S) (Equiv.refl _) (beside E F)

theorem input_column (Y : Act Q (side S S) (side S S)) (B : Act Q S S)
    (P : Act Q S start) (x z i : Wire S Q) (w : Wire start Q) :
    (Y * sourcePair B P) ((split S S Q).symm (z, i)) x =
      (∑ y : Wire S Q, B y x • (part Y z y * P)) i w := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (split S S Q).symm, Fintype.sum_prod_type,
    Matrix.sum_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  let w' := (split S start Q (move Q (entry S) x)).2
  change part Y z y i j * (B y x * P j w') = _
  rw [Subsingleton.elim w' w]
  ring

theorem row_output (E : Act Q start S) (F : Act Q S S) (Y : Act Q (side S S) (side S S))
    (B : Act Q S S) (P : Act Q S start) (x : Wire S Q) (w : Wire start Q) :
    targetPair E F * (Y * sourcePair B P) * loadWord x =
      ∑ z : Wire S Q, E w z • (F * ∑ y : Wire S Q, B y x • (part Y z y * P)) := by
  ext i v
  rw [Entrance.mul_word, Matrix.mul_apply, ← Equiv.sum_comp (split S S Q).symm,
    Fintype.sum_prod_type, Matrix.sum_apply]
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : targetPair E F i ((split S S Q).symm (z, j)) = E w z * F i j := by
    let w' := (split start S Q (move Q (exit S) i)).1
    change E w' z * F i j = _
    rw [Subsingleton.elim w' w]
  rw [he, input_column Y B P x z j v, mul_assoc]

end Control

/-!
## Timed preparation, transversal control, and removal of the repeated input
-/

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)
    (D : Control (alphabet W).clocked) [Nonempty S]

def eraseControls (W : SetUp Q) (S : Ports) [Nonempty S] :
    Script (alphabet W).clocked S start :=
  (discardLine W S).wires (Panel.oneRow S).symm (emptyInput S).symm

def loader : Script (alphabet W).clocked S S :=
  let idle := delayBlock (alphabet W) S
  let first := ((passes idle (h.prepare.ticks - 1)).both h.prepare).wires
    (Control.entry S) (Equiv.refl _)
  let last := ((eraseControls W S).both idle).wires (Equiv.refl _) (Control.exit S)
  (first.thenDo (D.row S)).thenDo last

theorem loader_time : (h.loader D).Timed := by
  have ht := delayBlock_timed (alphabet W) S
  have hl := delayBlock_ticks (alphabet W) S
  have he : (eraseControls W S).ticks = 1 := by
    change (discardLine W S).ticks = _
    exact (Net.forget_ticks _).trans (line_tick (G := (alphabet W).clocked)
      (some Instruction.discard) (Fintype.equivFin S).toEmbedding).ticks
  refine ⟨⟨⟨passes_timed ht _, h.prepareSpread.choose, ?_⟩, D.row_timed S⟩,
    discard_timed W S, ht, he.trans hl.symm⟩
  rw [passes_time, hl, mul_one, Nat.sub_add_cancel h.prepare.ticks_pos]

end Definition20

/-!
## The loader pays for wrong symbols, waiting controls, preparation and final waits
-/

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)
    (D : Control (alphabet W).clocked) [Nonempty S]

local instance emptyLoaderDomain : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

theorem loader_mixed (hd : D.Acts h.code W.blank) (hq : k ≤ q)
    {s : Finset S} (hk : s.card + n * ℓ ≤ k)
    {M : Act Q S S} (hm : Branch (h.loader D) n M)
    {x : Wire S Q} {a : Q} (hx : ∀ i ∉ s, x i = a) :
    M * loadWord x ∈ blanks h.code a k := by
  obtain ⟨i, j, N, T, rfl, hN, hT, rfl⟩ := hm
  obtain ⟨_, r, _, Y, rfl, hZ, hY, rfl⟩ := hN
  obtain ⟨_, ⟨d, p, B, P, rfl, hB, hP, rfl⟩, rfl⟩ := hZ
  obtain ⟨_, ⟨e, f, E, F, rfl, _, hF, rfl⟩, rfl⟩ := hT
  simp only [Nat.add_mul] at hk
  have h₁ := Nat.le_mul_of_pos_right d h.positive
  have h₂ := Nat.le_mul_of_pos_right f h.positive
  have h₃ := Nat.le_mul_of_pos_right r h.positive
  have hp := h.prepare_branch le_rfl (show p * ℓ ≤ q by omega) hP
  have hb : LimitedSites B d := waits_limited (h.prepare.ticks - 1) hB
  have hf : LimitedSites F f := delayBlock_limited hF
  change Control.targetPair E F * (Y * Control.sourcePair B P) * loadWord x ∈ _
  rw [Control.row_output E F _ _ _ _ default]
  refine Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ ?_
  exact Control.preserve_blank hf (hd.transferred hp hb hx hY
    (show _ ≤ k - f by omega) z) (by omega)

theorem loader_scaled (hd : D.Acts h.code W.blank) (hq : k ≤ q)
    {s : Finset S} (hk : (s.card + n) * ℓ ≤ k)
    {M : Act Q S S} (hm : Branch (h.loader D) n M)
    {x : Wire S Q} {a : Q} (hx : ∀ i ∉ s, x i = a) :
    M * loadWord x ∈ blanks h.code a k := by
  have hn := Nat.le_mul_of_pos_right s.card h.positive
  rw [Nat.add_mul] at hk
  exact h.loader_mixed D hd hq (by omega) hm hx

end Definition20

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1)
    (D : Control (alphabet W).clocked) [Nonempty S]

theorem loader_branch (hd : D.Acts h.code W.blank) (hq : k ≤ q)
    {s : Finset S} (hk : s.card + n ≤ k)
    {M : Act Q S S} (hm : Branch (h.loader D) n M)
    {x : Wire S Q} {a : Q} (hx : ∀ i ∉ s, x i = a) :
    M * loadWord x ∈ blanks h.code a k := by
  exact h.loader_scaled D hd hq (by simpa using hk) hm hx

end Definition20

end

end

/-!
## A loader contract stated on the columns of the actual addressed panel
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder
open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

def Loads (L : Reader G S m) (c : Code Q S) (k : ℕ) (radius : ℕ := k) :=
  ∀ h, tally h ≤ k → ∀ T ∈ L.body.path h, ∀ (x : Wire S Q) (a : Q),
    Off (h ∘ L.last) x (fun _ => a) → T * loadWord x ∈ blanks c a radius

namespace Loads

theorem install_loads {u : Script G S S} {L : Reader G S m}
    (hu : L.body.forget = u)
    (h : ∀ {n : ℕ} {s : Finset S}, s.card + n ≤ k → ∀ {T}, Branch u n T →
      ∀ {x : Wire S Q} {a : Q}, (∀ i ∉ s, x i = a) → T * loadWord x ∈ blanks c a radius) :
    Loads L c k radius := by
  intro b hb T ht x a hx
  rw [Net.path_eq_span_histories _ _ L.once] at ht
  let V := blanks c a radius
  refine Submodule.span_induction (p := fun M _ => M * loadWord x ∈ V) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨d, i, rfl⟩
    have hn := (L.shared b).trans hb
    have ht := L.body.run_branch b d i
    rw [hu] at ht
    refine h (s := L.damaged b) (by omega) ht ?_
    intro j hj
    exact hx j (by simpa [Reader.damaged] using hj)
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact V.add_mem hm hn
  · intro z M _ hm
    rw [Matrix.smul_mul]
    exact V.smul_mem z hm

end Loads

open Target

theorem Definition20.physical_loader {W : SetUp Q}
    (h : Definition20 (alphabet W) W S q 1) (D : Control (alphabet W).clocked)
    [Nonempty S] (m : ℕ) (hq : k ≤ q) (hd : D.Acts h.code W.blank) :
    Loads (Reader.install (h.loader D) m (h.loader_time D) W.blank) h.code k := by
  refine Loads.install_loads (u := h.loader D) ?_ ?_
  · change ((Script.place (h.loader D) _).index (Reader.bodySlot (h.loader D) m)).forget = _
    rw [Net.forget_index, Script.place_forget]
  intro n s hn M hm x a hx
  exact h.loader_branch D hd hq hn hm hx

end

/-!
## A block column and its comparison channel
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

local instance emptyLoaderBundle : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

theorem blank_column {a : Q} {M : Act Q S S} {y : Wire S Q}
    (h : M * loadWord y ∈ blanks c a k) :
    ∃ E : Mat (words S Q) Q, (cut c k).write E ∧ ∀ z, M z y = E z a := by
  have he : ∃ T ∈ sector c k,
      M * loadWord y = T * loadWord (A := one) (fun _ => a) := by
    refine Submodule.span_induction
      (p := fun N _ => ∃ T ∈ sector c k, N = T * loadWord (A := one) (fun _ => a))
      ?_ ?_ ?_ ?_ h
    · exact fun _ ht => ht
    · exact ⟨0, Submodule.zero_mem _, (Matrix.zero_mul _).symm⟩
    · rintro _ _ _ _ ⟨L, hl, rfl⟩ ⟨K, hk, rfl⟩
      exact ⟨L + K, Submodule.add_mem _ hl hk, (Matrix.add_mul _ _ _).symm⟩
    · rintro z _ _ ⟨L, hl, rfl⟩
      exact ⟨z • L, Submodule.smul_mem _ z hl, (Matrix.smul_mul _ _ _).symm⟩
  obtain ⟨T, ht, he⟩ := he
  refine ⟨outputBlock T, ⟨T, ht, rfl⟩, fun z => ?_⟩
  have hz := congrArg (fun N => N z default) he
  rw [mul_word, mul_word] at hz
  exact hz

theorem compare_bundle (i : (compareBlocks c v B).Index)
    (N : Act Q (grid B S) start) :
    (compareBlocks c v B).op i * N =
      bank (fun j => (useBlock c v).op (i j)) * bundle N *
        bank (fun _ : start => outputBlock c.embed) := by
  ext y a
  conv_rhs =>
    rw [Matrix.mul_apply, Fintype.sum_unique, void_bank, mul_one, Matrix.mul_apply]
  rw [Matrix.mul_apply, Subsingleton.elim a default]
  refine Fintype.sum_equiv (collect B S Q) _ _ (fun x => ?_)
  rw [bundle, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

theorem bank_column (c : Code Q S) (k : ℕ) (x : Wire A Q) (β : A → Bool)
    {E : A → Mat (words S Q) Q} (he : Allows (cut c k).write β E)
    {H : A → Mat (words S Q) (words S Q)} {z : Wire A (words S Q)}
    (hh : ∀ i y, H i y (z i) = E i y (x i)) :
    bank H * loadWord z ∈ (cut c k).through (Clean start) β (basis x β) := by
  let F : start → Mat Q (words S Q) := fun _ => 0
  have hf : Allows (cut c k).read (Clean start) F := fun i => isEmptyElim i
  suffices bank H * loadWord z = bank E * loadWord x * bank F from
    this.symm ▸ (cut c k).factor hf he (own x β)
  ext y a
  rw [mul_word, Matrix.mul_apply, Fintype.sum_unique, void_bank, mul_one]
  have hm : (bank E * loadWord x) y default = bank E y x := by
    simp [Matrix.mul_apply, loadWord]
  rw [hm]
  rw [bank, bank, Matrix.piKron_apply, Matrix.piKron_apply]
  exact prod_congr rfl fun i _ => hh i _

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
