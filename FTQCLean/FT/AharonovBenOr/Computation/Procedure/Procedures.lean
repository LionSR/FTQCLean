/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Marginals

/-!
# Encoded blanks, controls and waits at larger spread

Preparation, discard, controlled shift, readout and waiting on encoded blocks, each with a bound on
the damage in terms of the input errors and the faults.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

section

open SupportedChannel

/-!
## Off-diagonal reference coordinates of the observed distribution
-/

def view (σ : Act Q (side A R) (side A R)) :=
  σ.submatrix (split A R Q).symm (split A R Q).symm

theorem view_reference (K : Device Q A B) (σ : Act Q (side A R) (side A R)) :
    view (withReference K σ) = (K.tensorRight (Wire R Q)).map (view σ) := by
  let i := split A R Q
  have he : (view σ).submatrix i i = σ := by
    ext x y
    simp only [view, i, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  conv_lhs => rw [← he]
  unfold withReference tensorDevice
  ext x y
  simp only [view, i, KrausFamily.map_apply, KrausFamily.reindex, Matrix.sum_apply,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply,
    Equiv.apply_symm_apply]
  rfl

theorem view_mul (M : Act Q A A) (σ : Act Q (side A R) (side A R)) (i j : Wire R Q) :
    block (view (extend R M * σ)) i j = M * block (view σ) i j := by
  ext x y
  simp only [block, view, extend, beside, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp (split A R Q).symm, Fintype.sum_prod_type]
  simp [Matrix.one_apply]

theorem instrument_agree [DecidableEq O] (K : Device Q A B) (D : Device Q A X)
    (g : Wire B Q → O) (f : Wire X Q → O) (σ : Act Q (side A R) (side A R))
    (h : ∀ z, extend R (K.adjoint.map (test g z)) * σ =
      extend R (D.adjoint.map (test f z)) * σ) :
    cq g (view (withReference K σ)) = cq f (view (withReference D σ)) := by
  funext z
  ext i j
  have hh := congrArg (fun M => block (view M) i j) (h z)
  rw [view_mul, view_mul] at hh
  simp only [cq, Matrix.of_apply, view_reference, tensor_block]
  rw [← trace_test, ← trace_test, Matrix.trace_mul_comm, K.trace_map_mul,
    Matrix.trace_mul_comm, hh, Matrix.trace_mul_comm (test f z),
    D.trace_map_mul, Matrix.trace_mul_comm]

/-!
## Exact readout for any incoming state with the paper's marginal guarantee
-/

section

theorem ref_identity (ρ : Act Q (side A R) (side A R)) :
    withReference (KrausFamily.single (1 : Act Q A A)) ρ = ρ := by
  rw [withReference, ← forward_product]
  have he : pullPair (KrausFamily.single (1 : Act Q A A)).map
      (KrausFamily.single (1 : Act Q R R)).map = LinearMap.id := by
    apply pull_ext
    intro M N
    simp only [pullPair_apply, KrausFamily.map_single, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, LinearMap.id_apply]
  rw [he, LinearMap.id_apply]

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem state_readout {ρ : Act Q (side one R) (side one R)}
    {σ : Act Q (side S R) (side S R)} (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (oneBlock S) (fun _ => k) σ
      (withReference (KrausFamily.single h.code.embed) ρ)) :
    let z := h.finishRows
    ∀ (F : Finset z.net.Live), k + F.card ≤ q →
    ∀ (d : z.Fault F) (report : Wire S Q → Wire S Q),
    (∀ x, ∃ t : Finset S, F.card + t.card ≤ q ∧ ∀ i ∉ t, x i = report x i) →
    cq (Reader.voteRow S W.blank ∘ report)
      (view (withReference (z.operate (z.flags F) d) σ)) = cq (oneBasis Q) (view ρ) := by
  let _ := h.universal.alphabet_size
  intro z F hk d report hr
  obtain ⟨s, hx, he⟩ := hin
  have hx' := Limited.card (n := k) hx
  have ha : k ≤ q := Nat.le_of_add_right_le hk
  let D := logical h.code h.recovery
  have hc : CorrectsOn (siteSplit Q s) h.code.embed (1 : Act Q one one) D :=
    fun a b i => h.corrects.logical_reads ha i _ (patch_mem h.code hx' a b)
  have hl := hc.recover h.range.logical_tp h.code.gram (by simp) hs hp he
  rw [ref_identity] at hl
  refine (instrument_agree _ D _ (oneBasis Q) σ ?_).trans (by rw [hl])
  intro o
  refine on_marginal ?_ hs hp he
  intro a b
  have ht := patch_mem h.code hx' a b
  rw [h.corrects.logical_outcome h.range ha ht]
  refine outcome_mul (z.operate_tp _ d) _ _ _ ?_ o
  intro i v x hy
  obtain ⟨t, ht', hu⟩ := hr x
  exact h.finish_vote k F hk d i _ ht x v hy t ht' (report x) hu

end Definition20

end

end

/-!
## Blank preparation on its own physical ledger
-/

section

def blanks (c : Code Q S) (a : Q) (k : ℕ) : Space Q S start :=
  Submodule.span ℂ {M | ∃ T ∈ sector c k, M = T * loadWord (A := one) (fun _ => a)}

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

theorem prepare_branch (hn : n * ℓ ≤ k) (hk : k ≤ q) {M : Act Q S start}
    (hm : Branch h.prepare n M) : M ∈ blanks h.code W.blank k := by
  let _ := h.universal.alphabet_size
  have he := h.prepareSpread.encoded (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
    h.zero.channel (hn.trans hk) hm
  rw [Matrix.mul_one] at he
  refine Submodule.span_induction (p := fun T _ => T ∈ blanks h.code W.blank k)
    ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
    (fun a _ _ => Submodule.smul_mem _ a) he
  rintro _ ⟨s, hs, d, b, _, rfl⟩
  rw [KrausFamily.single_op, patch_mul]
  exact Submodule.subset_span ⟨_, patch_mem _ ((Limited.card hs).trans hn) d b, rfl⟩

def prepareRows := schedule h.prepare h.prepareSpread.choose

theorem physical_prepare (hk : k ≤ q) :
    let z := h.prepareRows
    ∀ (F : Finset z.net.Live), F.card * ℓ ≤ k →
    ∀ (d : z.Fault F) (i : (z.operate (z.flags F) d).Index),
      (z.operate (z.flags F) d).op i ∈ blanks h.code W.blank k := by
  intro z F hn d i
  have hv : histories h.prepare F.card ≤ blanks h.code W.blank k :=
    Submodule.span_le.mpr (fun _ hm => h.prepare_branch hn hk hm)
  exact hv (operated_branch h.prepare h.prepareSpread.choose F d i)

end Definition20

end

/-!
## A clock tick on a live block with a charge for every wait
-/

section

def delaySymbol (G : Alphabet Q) : Script G.clocked one one :=
  Net.gate (G := G.clocked) () none

def delayBlock (G : Alphabet Q) (S : Ports) [Nonempty S] : Script G.clocked S S :=
  (parallelRecovery (delaySymbol G) S).wires (loneColumn S).symm (loneColumn S).symm

theorem delaySymbol_clean {M : Act Q one one} (hm : Branch (delaySymbol G) 0 M) :
    M = 1 := by
  obtain ⟨i, rfl⟩ := clean_branch hm
  rfl

variable [Nonempty S]

theorem delayBlock_timed (G : Alphabet Q) (S : Ports) [Nonempty S] :
    (delayBlock G S).Timed :=
  parallel_timed (u := delaySymbol G) trivial S

theorem delayBlock_ticks (G : Alphabet Q) (S : Ports) [Nonempty S] :
    (delayBlock G S).ticks = 1 :=
  parallel_time (delaySymbol G) S

theorem delayBlock_bank {M : Act Q S S} (hm : Branch (delayBlock G S) n M) :
    ∃ (v : S → ℕ) (L : S → Mat Q Q), ∑ i, v i = n ∧ (∀ i, v i = 0 → L i = 1) ∧
      M = bank L := by
  obtain ⟨N, hn, rfl⟩ := hm
  obtain ⟨v, H, hv, hh, he⟩ := (parallel_runs (delaySymbol G) S).split hn
  let e := (oneBasis Q).symm
  refine ⟨v, fun i => (H i).submatrix e e, hv, ?_, ?_⟩
  · intro i hi
    have hb := hh i
    rw [hi] at hb
    change (H i).submatrix e e = _
    rw [delaySymbol_clean hb, Matrix.submatrix_one_equiv]
  ext x y
  exact congrArg (fun T : Act (words one Q) S S => T (e ∘ x) (e ∘ y)) he

omit [Nonempty S] in
theorem charged_sites (v : S → ℕ) :
    (univ.filter (fun i => v i ≠ 0)).card ≤ ∑ i, v i := by
  rw [← expense_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : v i = 0
  · simp [expense, hi]
  simpa [expense, hi] using (show 1 ≤ v i by omega)

end

/-!
## Physical wait faults enlarge a block sector by the number charged
-/

def LimitedSites (M : Act Q S S) (k : ℕ) :=
  ∃ s : Finset S, s.card ≤ k ∧ ManyBody.IsSupportedOn (X := fun _ : S => Q) M s

theorem LimitedSites.mul {M N : Act Q S S} (hm : LimitedSites M n) (hn : LimitedSites N b) :
    LimitedSites (M * N) (n + b) := by
  obtain ⟨s, hs, hx⟩ := hm
  obtain ⟨u, hu, hy⟩ := hn
  refine ⟨s ∪ u, (card_union_le _ _).trans (Nat.add_le_add hs hu), ?_⟩
  exact (hx.mono subset_union_left).mul (hy.mono subset_union_right)

theorem LimitedSites.act {c : Code Q S} {M : Act Q S S} (hm : LimitedSites M n)
    {T : Act Q S one} (ht : T ∈ sector c b) (hk : n + b ≤ k) :
    M * T ∈ sector c k := by
  refine on_sector ?_ ht
  intro s hs d e
  have hp : LimitedSites ((overwrite s d).op (e, ())) b :=
    ⟨s, hs, overwrite_supported s d _⟩
  obtain ⟨w, hw, h⟩ := hm.mul hp
  rw [← overwrite_action, ← Matrix.mul_assoc]
  exact supported_sector c (hw.trans hk) h

theorem delayBlock_limited [Nonempty S] {M : Act Q S S} (hm : Branch (delayBlock G S) n M) :
    LimitedSites M n := by
  obtain ⟨v, L, rfl, hv, rfl⟩ := delayBlock_bank hm
  refine ⟨_, charged_sites v, product_support fun i hi => hv i ?_⟩
  simpa using hi

theorem waits_limited [Nonempty S] (t : ℕ) {M : Act Q S S}
    (hm : Branch (passes (delayBlock G S) t) n M) : LimitedSites M n := by
  induction t generalizing n M with
  | zero => exact delayBlock_limited hm
  | succ t ih =>
    obtain ⟨a, b, L, R, rfl, hl, hr, rfl⟩ := hm
    rw [Nat.add_comm]
    exact (delayBlock_limited hr).mul (ih hl)

/-!
## Remembering an exact output allowance until the end of padding
-/

section

def rectangleSpace (c : Code Q S) (k n : ℕ) (Y : Space Q B A) : Space (words S Q) B A :=
  Submodule.span ℂ {M | ∃ (L : A → Act Q one S) (T : B → Act Q S one) (D : Act Q B A),
    (∀ i, Reads c k (L i)) ∧ (∀ i, T i ∈ sector c n) ∧ D ∈ Y ∧
    M = bank (fun i => outputBlock (T i)) * D * bank (fun i => inputBlock (L i))}

variable {c : Code Q S} {Y : Space Q B A}

theorem rectangleSpace.of_sent
    {M : Matrix (Wire B (words S Q)) (Wire A Q) ℂ} (hm : M ∈ (cut c n).sent Y)
    {L : A → Act Q one S} (hl : ∀ i, Reads c k (L i)) :
    M * bank (fun i => inputBlock (L i)) ∈ rectangleSpace c k n Y := by
  let V := rectangleSpace c k n Y
  refine Submodule.span_induction
    (p := fun T _ => T * bank (fun i => inputBlock (L i)) ∈ V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨R, G, hr, hg, rfl⟩
    choose T ht he using hr
    exact Submodule.subset_span ⟨L, T, G, hl, ht, hg, by rw [funext he]⟩
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.smul_mul]
  exact V.smul_mem a hx

theorem rectangleSpace.remove (hn : n ≤ k) :
    rectangleSpace c k n Y ≤ (cut c k).through (Clean A) (Clean B) Y := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, T, D, hl, ht, hd, rfl⟩
  exact (cut c k).factor (Allows.clean fun i => ⟨_, hl i, rfl⟩)
    (Allows.clean fun i => ⟨_, sector_mono c hn (ht i), rfl⟩) hd

end

section

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

/-!
## Gate and memory procedures with an output bound counting only their own faults
-/

section

theorem active_step (g : W.letters) (hq : 2 * k ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) (hn : n ≤ k)
    {M : Act Q (grid W.arity S) (grid W.arity S)} (hm : Branch (h.guarded k g) n M) :
    blocks M ∈ rectangleSpace h.code k n Y := by
  let _ := h.universal.alphabet_size
  let _ := h.universal.fan_in
  obtain ⟨a, b, P, R, rfl, hp, hr, rfl⟩ := hm
  obtain ⟨w, L, T, he, hl, ht, hv⟩ :=
    h.parallel_reset k W.arity (k := k) (n := a) (by omega) (by omega) hp
  rw [blocks_mul, hv, ← Matrix.mul_assoc]
  refine rectangleSpace.of_sent ?_ hl
  have hy := (h.gateSpread rfl g).columns hg (h.realizes g) hr ht
    (show b + ∑ i, w i ≤ a + b by omega) (by omega)
  rwa [mul_one] at hy

local instance memoryNonempty : Nonempty one.Carrier := ⟨()⟩

def memory (k : ℕ) := parallelRecovery (passes h.recovery k) one

theorem memory_timed (k : ℕ) : (h.memory k).Timed :=
  parallel_timed (passes_timed h.repairTime k) one

theorem memory_step (hq : 2 * k ≤ q) {Y : Space Q one one} (hg : 1 ∈ Y) (hn : n ≤ k)
    {M : Act Q (grid one S) (grid one S)} (hm : Branch (h.memory k) n M) :
    blocks M ∈ rectangleSpace h.code k n Y := by
  obtain ⟨w, L, T, he, hl, ht, hv⟩ :=
    h.parallel_reset k one (k := k) hn (by omega) hm
  refine Submodule.subset_span ⟨L, T, 1, hl, ?_, hg, ?_⟩
  · intro i
    have hi : w i ≤ n := (single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans he.le
    exact sector_mono _ hi (ht i)
  rw [Matrix.mul_one, hv]

end

/-!
## Correcting and decoding from the same occurrence ledger
-/

theorem branch_reader {R : Reader G.clocked S m} (hk : 2 * k ≤ q)
    (hf : R.body.forget = h.finish) (hv : R.vote = Reader.voteRow S W.blank) :
    Consistent R h.code k := by
  rintro a ha M hm _ ⟨T, ht, rfl⟩ x i hx y hy
  rw [Net.path_eq_span_histories _ _ R.once] at hm
  change (M * T) x ((oneBasis Q).symm i) ≠ 0 at hx
  let f : Act Q S S →ₗ[ℂ] ℂ :=
    { toFun := fun N => (N * T) x ((oneBasis Q).symm i)
      map_add' := fun _ _ => by rw [Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun _ _ => by rw [Matrix.smul_mul]; rfl }
  obtain ⟨_, ⟨d, j, rfl⟩, hj⟩ := contributing hm f hx
  have hn := (R.shared a).trans ha
  have hb := R.body.run_branch a d j
  rw [hf] at hb
  have hp := h.finish_branch (by omega : k + R.body.fired a ≤ q) hb ht
  have he := copy_vote W.blank hp x ((oneBasis Q).symm i) hj y (R.damaged a)
    (fun s hs => hy s (by simpa [Reader.damaged] using hs)) (by have := h.margin; omega)
  rw [hv, he, Equiv.apply_symm_apply]

theorem physical_reader (m : ℕ) (hk : 2 * k ≤ q) :
    Consistent (Reader.install h.finish m h.finish_timed W.blank) h.code k := by
  apply h.branch_reader hk _ rfl
  change ((Script.place h.finish _).index (Reader.bodySlot h.finish m)).forget = _
  rw [Net.forget_index, Script.place_forget]

end Definition20

end

/-!
## Discard contracts all functionals, including branches on arbitrary inputs
-/

def discardLine (W : Target.SetUp Q) (S : Ports) [Nonempty S] :
    Script (Target.alphabet W).clocked (grid one S) (grid start S) :=
  (lineOf (G := (Target.alphabet W).clocked) (some Target.Instruction.discard)
    (Fintype.equivFin S).toEmbedding).forget

theorem discard_timed (W : Target.SetUp Q) (S : Ports) [Nonempty S] :
    (discardLine W S).Timed :=
  (Net.forget_timed _).mpr (line_tick (G := (Target.alphabet W).clocked)
    (some Target.Instruction.discard) (Fintype.equivFin S).toEmbedding).timed

theorem through_discard [Nonempty Q] {c : Code Q S} {u : Script G S S}
    (hc : Corrects c q u) (hr : RecoveryRange c u) (hk : k ≤ q)
    (M : Act (words S Q) start A) :
    M ∈ (cut c k).through (Clean A) (Clean start)
      (Submodule.span ℂ (Set.range (traceWord Q A).op)) := by
  let D := ManyBody.prodFamily (fun _ : A => useBlock c u)
  have he : D.effect = 1 := KrausFamily.isTP_iff_effect_eq_one.mp
    (KrausFamily.IsTP.prodFamily (fun _ : A => hr.use_tp))
  rw [← Matrix.mul_one M, ← he, KrausFamily.effect, Matrix.mul_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [← Matrix.mul_assoc]
  exact through_sent (traceWord_sent _ _)
    (fun j => hc.logical_reads hk (i j))

/-!
## Placing an encoded blank in one addressed row
-/

section

local instance noInput : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

def emptyInput (S : Ports) : grid start S ≃ start :=
  ⟨Prod.fst, fun i => Empty.elim i, fun i => Empty.elim i.1, fun i => Empty.elim i⟩

theorem one_blank (T : Act Q S one) (a : Q) :
    blocks (rename (Panel.oneRow S) (emptyInput S) (T * loadWord (fun _ => a))) =
      bank (A := one) (fun _ => outputBlock T) * loadWord (fun _ => a) *
        bank (fun _ : start => inputBlock (0 : Act Q one S)) := by
  ext x y
  rw [one_bank]
  conv_rhs =>
    rw [Matrix.mul_apply, Fintype.sum_unique, Entrance.void_bank, mul_one, Matrix.mul_apply]
  change (T * loadWord (A := one) (fun _ => a)) (x ())
    (move Q (emptyInput S) ((collect start S Q).symm y)) = _
  erw [Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rfl

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

def blankStep := h.prepare.wires (emptyInput S) (Panel.oneRow S)

theorem blank_timed : h.blankStep.Timed := h.prepareSpread.choose

theorem blank_step (hn : n ≤ k) (hk : k ≤ q)
    {Y : Space Q one start} (hg : loadWord (fun _ => W.blank) ∈ Y)
    {M : Act Q (grid one S) (grid start S)} (hm : Branch h.blankStep n M) :
    blocks M ∈ rectangleSpace h.code k n Y := by
  obtain ⟨N, hN, rfl⟩ := hm
  let V := rectangleSpace h.code k n Y
  have hh := h.prepare_branch (show n * 1 ≤ n by omega) (hn.trans hk) hN
  refine Submodule.span_induction
    (p := fun R _ => blocks (rename (Panel.oneRow S) (emptyInput S) R) ∈ V)
    ?_ V.zero_mem (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a) hh
  rintro _ ⟨T, ht, rfl⟩
  exact Submodule.subset_span ⟨fun _ => 0, fun _ => T, _, fun i => isEmptyElim i,
    fun _ => ht, hg, one_blank T W.blank⟩

end Definition20

end

/-!
## Filling out the duration on every output block
-/

section

variable [Nonempty S] [Nonempty B]

def padOutput (u : Script G.clocked A (grid B S)) :
    ℕ → Script G.clocked A (grid B S)
  | 0 => u
  | t + 1 => u.thenDo (parallelRecovery (passes (delayBlock G S) t) B)

variable {u : Script G.clocked A (grid B S)}

theorem pad_output_timed (hu : u.Timed) (t : ℕ) : (padOutput u t).Timed := by
  cases t with
  | zero => exact hu
  | succ t => exact ⟨hu, parallel_timed (passes_timed (delayBlock_timed G S) t) B⟩

theorem trailing_ticks (u : Script G.clocked A (grid B S)) (t : ℕ) :
    (padOutput u t).ticks = u.ticks + t := by
  cases t with
  | zero => rfl
  | succ t => rw [padOutput, Net.ticks, parallel_time, passes_time, delayBlock_ticks, mul_one]

omit [Nonempty S] [Nonempty B] in
theorem trailing_writes {w : B → ℕ} {H : B → Act Q S S} {c : Code Q S}
    (hh : ∀ i, LimitedSites (H i) (w i)) (hk : n + ∑ i, w i ≤ k)
    {Y : Space Q B A} {M : Act (words S Q) B A} (hm : M ∈ rectangleSpace c k n Y) :
    bank (Q := words S Q) (X := words S Q) H * M ∈
      (cut c k).through (Clean A) (Clean B) Y := by
  let V := (cut c k).through (Clean A) (Clean B) Y
  refine Submodule.span_induction (p := fun Z _ => bank (Q := words S Q)
    (X := words S Q) H * Z ∈ V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨L, T, G', hl, ht, hg, rfl⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, stacked_apply]
    refine (cut c k).factor (Allows.clean fun i => ⟨_, hl i, rfl⟩)
      (Allows.clean fun i => ⟨_, (hh i).act (ht i) ?_, rfl⟩) hg
    have hi := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem a hx

end

/-!
## Using the same ledger for an encoded procedure and all its added waits
-/

section

def Protects (c : Code Q S) (k : ℕ) (Y : Space Q B A)
    (u : Script G (grid A S) (grid B S)) (radius : ℕ := k) :=
  ∀ {n}, n ≤ k → ∀ {M}, Branch u n M →
    blocks M ∈ (cut c radius).through (Clean A) (Clean B) Y

theorem protects_trailing [Nonempty S] [Nonempty B] {c : Code Q S}
    {u : Script G.clocked (grid A S) (grid B S)} {Y : Space Q B A}
    (h : ∀ {n}, n ≤ k → ∀ {M}, Branch u n M → blocks M ∈ rectangleSpace c k n Y)
    (t : ℕ) : Protects c k Y (padOutput u t) := by
  intro n hn M hm
  cases t with
  | zero => exact rectangleSpace.remove hn (h hn hm)
  | succ t =>
    obtain ⟨a, b, P, L, rfl, hp, hl, rfl⟩ := hm
    obtain ⟨w, H, rfl, hh, he⟩ := (parallel_runs _ B).split hl
    rw [blocks_mul, he]
    exact trailing_writes (fun i => waits_limited t (hh i)) hn (h (by omega) hp)

def padInput (u : Script G.clocked (grid A S) B) [Nonempty S] [Nonempty A] :
    ℕ → Script G.clocked (grid A S) B
  | 0 => u
  | t + 1 => (parallelRecovery (passes (delayBlock G S) t) A).thenDo u

variable [Nonempty S] [Nonempty A] {u : Script G.clocked (grid A S) B}

theorem leading_timed (hu : u.Timed) (t : ℕ) : (padInput u t).Timed := by
  cases t with
  | zero => exact hu
  | succ t => exact ⟨parallel_timed (passes_timed (delayBlock_timed G S) t) A, hu⟩

theorem leading_ticks (u : Script G.clocked (grid A S) B) (t : ℕ) :
    (padInput u t).ticks = u.ticks + t := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [padInput, Net.ticks, parallel_time, passes_time, delayBlock_ticks, mul_one, Nat.add_comm]

end

section

open Target

variable {W : SetUp Q} {c : Code Q S}

/-!
## Exact physical two-site control and its basis slices
-/

def controlled (U : Q → Matrix.unitaryGroup Q ℂ) : Act Q two two :=
  Matrix.of fun x y =>
    if x none = y none then (U (y none)).val (x (some ())) (y (some ())) else 0

structure Control (G : Alphabet Q) where
  shift : Q → Matrix.unitaryGroup Q ℂ
  circuit : Script G two two
  timed : circuit.Timed
  channel : Performs circuit (1 : Act Q two two) (controlled shift)

namespace Control

def letter (g : W.letters) (e : two ≃ W.arity) (U : Q → Matrix.unitaryGroup Q ℂ)
    (he : rename e e g.val.val = controlled U) : Control (alphabet W).clocked where
  shift := U
  circuit := (Net.gate (G := (alphabet W).clocked) () (some (.apply g))).wires e e
  timed := trivial
  channel := by
    intro M
    change (KrausFamily.single (rename e e g.val.val)).map
      (1 * M * (1 : Act Q two two)ᴴ) = _
    rw [KrausFamily.map_single, he, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

variable (D : Control G)

def Acts (c : Code Q S) (o : Q) :=
  ∀ a : Q, ∃ z : ℂ, bank (fun _ : S => (D.shift a).val) *
    (c.embed * loadWord (A := one) (fun _ => o)) = z • (c.embed * loadWord (A := one) (fun _ => a))

def slice (T : Act Q two two) (z a : Q) : Mat Q Q :=
  Matrix.of fun i j => T (doublet z i) (doublet a j)

theorem clean_slice {T : Act Q two two} (ht : Branch D.circuit 0 T) (z a : Q) :
    ∃ u : ℂ, slice T z a = u • (D.shift a).val := by
  obtain ⟨j, rfl⟩ := clean_branch ht
  let V := Submodule.span ℂ ({controlled D.shift} : Set (Act Q two two))
  have h := channel_span D.channel.channel (U := V)
    (fun _ => Submodule.subset_span (Set.mem_singleton _)) (j, ())
  change D.circuit.ideal.op j * (1 : Act Q two two) ∈ V at h
  rw [Matrix.mul_one] at h
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp h
  refine ⟨if z = a then u else 0, ?_⟩
  rw [← hu]
  ext i l
  by_cases hz : z = a <;> simp [slice, controlled, doublet, hz]

end Control

namespace Control

variable {D : Control G} {a o : Q}

/-!
## Support in a product of control slices
-/

theorem scalar_support {s : Finset S} {K : S → Mat Q Q}
    (h : ∀ i ∉ s, ∃ z : ℂ, K i = z • (1 : Mat Q Q)) :
    ManyBody.IsSupportedOn (X := fun _ : S => Q) (bank K) s := by
  have he (i : S) : ∃ (z : ℂ) (R : Mat Q Q), (i ∉ s → R = 1) ∧ K i = z • R := by
    by_cases hi : i ∈ s
    · exact ⟨1, K i, fun hn => (hn hi).elim, (one_smul _ _).symm⟩
    obtain ⟨z, hz⟩ := h i hi
    exact ⟨z, 1, fun _ => rfl, hz⟩
  choose z R hr hz using he
  have e : bank K = (∏ i, z i) • bank R := by
    rw [funext hz]
    ext
    simp only [bank, Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]
  exact e.symm ▸ (product_support hr).smul (∏ i, z i)

theorem shift_damage {K : S → Mat Q Q} {M : Act Q S S} {s : Finset S} (U : Matrix.unitaryGroup Q ℂ)
    (hu : ∀ i ∉ s, ∃ z : ℂ, K i = z • U.val) (hm : LimitedSites M n) :
    ∃ T : Act Q S S, LimitedSites T (s.card + n) ∧
      bank K * M = T * bank (fun _ : S => U.val) := by
  let V := bank (fun _ : S => U.val)
  let W := bank (fun _ : S => U.valᴴ)
  have ul : U.valᴴ * U.val = 1 := U.property.1
  have ur : U.val * U.valᴴ = 1 := U.property.2
  have e : W * V = 1 := by
    unfold W V
    simp only [bank_mul, ul, bank_one]
  have h₁ : LimitedSites (bank K * W) s.card := by
    refine ⟨s, le_rfl, ?_⟩
    unfold W
    rw [bank_mul]
    refine scalar_support fun i hi => ?_
    obtain ⟨z, hz⟩ := hu i hi
    exact ⟨z, by rw [hz, Matrix.smul_mul, ur]⟩
  have h₂ : LimitedSites (V * M * W) n := by
    obtain ⟨t, ht, h⟩ := hm
    exact ⟨t, ht, h.piKronecker_mul_mul_piKronecker (fun _ => ur)⟩
  refine ⟨_, h₁.mul h₂, ?_⟩
  rw [Matrix.mul_assoc (bank K * W), Matrix.mul_assoc (V * M), e, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (bank K), e, Matrix.mul_one]

/-!
## Changing the encoded symbol without enlarging old damage
-/

theorem preserve_blank {M : Act Q S S} (hm : LimitedSites M n) {T : Act Q S start}
    (ht : T ∈ blanks c a b) (hk : n + b ≤ k) :
    M * T ∈ blanks c a k := by
  let V := blanks c a k
  refine Submodule.span_induction (p := fun (N : Act Q S start) _ => M * N ∈ V) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨L, hl, rfl⟩
    rw [← Matrix.mul_assoc]
    exact Submodule.subset_span ⟨_, hm.act hl hk, rfl⟩
  · simp
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro z X _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem z hx

theorem Acts.shift_blank (hd : D.Acts c o) {K : S → Mat Q Q} {s : Finset S}
    (hu : ∀ i ∉ s, ∃ z : ℂ, K i = z • (D.shift a).val)
    {T : Act Q S start} (ht : T ∈ blanks c o b) (hk : s.card + b ≤ k) :
    bank K * T ∈ blanks c a k := by
  let V := blanks c a k
  refine Submodule.span_induction (p := fun N _ => bank K * N ∈ V) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨L, hl, rfl⟩
    refine Submodule.span_induction
      (p := fun N _ => bank K * (N * loadWord (A := one) (fun _ => o)) ∈ V)
      ?_ ?_ ?_ ?_ hl
    · rintro _ ⟨t, ht, d, e, _, rfl⟩
      have hh : LimitedSites ((overwrite t d).op (e, ())) b :=
        ⟨t, Limited.card ht, overwrite_supported t d _⟩
      obtain ⟨R, hr, he⟩ := shift_damage (D.shift a) hu hh
      obtain ⟨z, hz⟩ := hd a
      rw [KrausFamily.single_op, ← overwrite_action, Matrix.mul_assoc,
        ← Matrix.mul_assoc, he, Matrix.mul_assoc, hz, Matrix.mul_smul]
      refine V.smul_mem z ?_
      exact preserve_blank (b := 0) hr (Submodule.subset_span ⟨_, sector_own c 0, rfl⟩) (by omega)
    · simp
    · intro X Y _ _ hx hy
      rw [Matrix.add_mul, Matrix.mul_add]
      exact V.add_mem hx hy
    intro z X _ hx
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact V.smul_mem z hx
  · simp
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro z X _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem z hx

end Control

end

section

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open ReversibleArithmetic GateDensity Target

namespace PrimeInput

/-!
## One printed SUM instruction is an exact logical-input control
-/

def shift (p : ℕ) [Fact p.Prime] (a : fieldPorts p) : Matrix.unitaryGroup (fieldPorts p) ℂ :=
  show Matrix.unitaryGroup (ZMod p) ℂ from permutation (Equiv.addRight (FieldGate.letter a))

theorem sum_matrix (p : ℕ) [Fact p.Prime] :
    forwardMatrix (FieldGate.adder p) = controlled (shift p) := by
  ext x y
  rw [PolynomialMachine.fwd, controlled, Matrix.of_apply]
  by_cases h : x none = y none
  · rw [ite_eq_left h]
    let t := Equiv.addRight (FieldGate.letter (y none))
    change _ = forwardMatrix t (FieldGate.letter (x (some ()))) (FieldGate.letter (y (some ())))
    rw [PolynomialMachine.fwd]
    apply if_congr _ rfl rfl
    rw [← (twoBasis (fieldPorts p)).injective.eq_iff]
    change (x none, x (some ())) = (y none, t (FieldGate.letter (y (some ())))) ↔ _
    exact ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext h e⟩
  have he : x ≠ FieldGate.adder p y := fun e => h (congrArg (fun u => u none) e)
  rw [ite_eq_right h, ite_eq_right he]

def printedSum (p : ℕ) [Fact p.Prime] : Control (PrimeGates.printed p).clocked where
  shift := shift p
  circuit := Net.gate (G := (PrimeGates.printed p).clocked) ()
    (some ⟨Sum.inl ⟨true, .plus⟩, trivial⟩)
  timed := trivial
  channel := by
    intro M
    change (KrausFamily.single (forwardMatrix (FieldGate.adder p))).map
      (1 * M * (1 : Act (fieldPorts p) two two)ᴴ) = _
    rw [KrausFamily.map_single, sum_matrix, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]

/-!
## The controlled shift in a finite universal two-site presentation
-/

section

variable {p : ℕ} [Fact p.Prime]

def plane (p : ℕ) [Fact p.Prime] : SetUp (fieldPorts p) where
  blank := (0 : ZMod p)
  arity := two
  letters := relabel (twoBasis (fieldPorts p)) '' PrimeGates.plane p

theorem valid (hp : 3 < p) : (plane p).Valid :=
  ⟨inferInstanceAs (Nontrivial (ZMod p)), inferInstanceAs (Nontrivial (Option Unit)),
    (PrimeGates.plane_universal hp).relabeling (twoBasis (fieldPorts p))⟩

theorem finite (p : ℕ) [Fact p.Prime] : (plane p).letters.Finite :=
  PrimeGates.plane_finite.image _

def sumPerm (p : ℕ) [Fact p.Prime] : Equiv.Perm (ZMod p × ZMod p) :=
  controlledAdd (id : ZMod p → ZMod p)

def addition (p : ℕ) [Fact p.Prime] : (plane p).letters :=
  ⟨relabel (twoBasis (fieldPorts p)) (permutation (sumPerm p)),
    ⟨_, .inl (.inl ⟨_, rfl⟩), rfl⟩⟩

theorem permutation_matrix {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : X ≃ Y) (u : Equiv.Perm Y) :
    (relabel e (permutation u)).val = forwardMatrix (e.trans (u.trans e.symm)) := by
  rw [relabel_apply]
  ext x y
  change forwardMatrix u (e x) (e y) = _
  rw [forward_entry, forward_entry]
  apply if_congr _ rfl rfl
  exact e.symm_apply_eq.symm

theorem addition_eq (p : ℕ) [Fact p.Prime] :
    (addition p).val.val = controlled (shift p) := by
  rw [← sum_matrix]
  exact permutation_matrix (twoBasis (fieldPorts p)) (sumPerm p)

def gate (p : ℕ) [Fact p.Prime] : Control (alphabet (plane p)).clocked :=
  Control.letter (W := plane p) (addition p) (Equiv.refl two) (shift p) (addition_eq p)

end

end PrimeInput

end

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
