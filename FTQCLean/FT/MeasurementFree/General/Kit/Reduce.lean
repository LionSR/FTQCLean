/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.Decode
/-!
# The gadget properties from the runs of a gadget (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291), with Definitions 10.10 and 10.11. The gadget of a
location is a list of locations on the wires of its blocks. If every run of the list with `s`
faults maps encoded states to encoded states of the ideal location, with syndromes and bits
within the number of errors and faults (`KitCode.RunsOK`), the channel of the noisy gadget
satisfies the GPP and the GCP up to the labels (`KitCode.isGaCoh_of_runs`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun BlockCode EnvSlice CompiledEC

namespace KitCode

section Place

/-- A configuration on `S` extended by `0`. -/
def ext0 {W : Type} [DecidableEq W] {S : Finset W} {Y : Type} [Zero Y] (σ : {w // w ∈ S} → Y)
    (w : W) : Y :=
  if h : w ∈ S then σ ⟨w, h⟩ else 0

/-- An operator supported on `S` is the operator of its entries at the configurations on `S`,
placed on `S`. -/
theorem eq_placeOn_ext0 {W Y : Type} [Fintype W] [DecidableEq W] [DecidableEq Y] [Zero Y]
    {S : Finset W} {M : Matrix (W → Y) (W → Y) ℂ}
    (h : Matrix.IsSupportedOn (X := fun _ : W => Y) M S) :
    M = placeOn (X := fun _ : W => Y) S (Matrix.of fun σ τ => M (ext0 σ) (ext0 τ)) := by
  ext σ τ
  rw [placeOn_apply]
  split_ifs with hoff
  · refine h.2 _ _ _ _ (fun v hv => ?_) (fun v hv => ?_) hoff fun v hv => ?_
    · rw [ext0, dite_eq_left hv]
    · rw [ext0, dite_eq_left hv]
    · rw [ext0, ext0, dite_eq_right hv, dite_eq_right hv]
  · push Not at hoff
    exact h.1 _ _ hoff

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The Kraus operators of a location on its wires.** -/
noncomputable def resFam (k : WLoc W) : KFam ({w // w ∈ k.supp} → F2) where
  Index := k.fam.Index
  op g := Matrix.of fun x' x => k.fam.op g (ext0 x') (ext0 x)

/-- An operator on the wires of the blocks `S`, grouped by block, is placed on `S`. -/
theorem submatrix_uncurry_eq_placeOn {X : Type} [Fintype X] {S : Finset W}
    {N : Matrix (W × X → F2) (W × X → F2) ℂ}
    (h : Matrix.IsSupportedOn (X := fun _ : W × X => F2) N (S ×ˢ univ)) :
    (Matrix.of fun σ τ : W → X → F2 => N (fun v => σ v.1 v.2) fun v => τ v.1 v.2) =
      placeOn (X := fun _ : W => X → F2) S (Matrix.of fun σ τ : {w // w ∈ S} → X → F2 =>
        N (fun v => if h : v.1 ∈ S then σ ⟨v.1, h⟩ v.2 else 0)
          fun v => if h : v.1 ∈ S then τ ⟨v.1, h⟩ v.2 else 0) := by
  have hs : Matrix.IsSupportedOn (X := fun _ : W => X → F2)
      (Matrix.of fun σ τ : W → X → F2 => N (fun v => σ v.1 v.2) fun v => τ v.1 v.2) S := by
    refine ⟨fun σ τ ⟨w, hw, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
      exact h.1 _ _ ⟨(w, x), fun h' => hw (mem_product.1 h').1, hx⟩
    · exact h.2 _ _ _ _ (fun v hv => congrFun (h1 v.1 (mem_product.1 hv).1) v.2)
        (fun v hv => congrFun (h2 v.1 (mem_product.1 hv).1) v.2)
        (fun v hv => congrFun (h3 v.1 fun h' => hv (mem_product.2 ⟨h', mem_univ _⟩)) v.2)
        fun v hv => congrFun (h4 v.1 fun h' => hv (mem_product.2 ⟨h', mem_univ _⟩)) v.2
  refine (eq_placeOn_ext0 hs).trans ?_
  have he : ∀ (σ : {w // w ∈ S} → X → F2), (fun v : W × X => ext0 σ v.1 v.2) =
      fun v => if h : v.1 ∈ S then σ ⟨v.1, h⟩ v.2 else 0 := fun σ => by
    funext v
    rw [ext0]
    split_ifs <;> rfl
  congr 1
  ext σ τ
  simp only [of_apply, he]

end Place

/-! ### Chains of locations -/

section Chain

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The environment slices of a chain of noisy locations** are combinations of products of
operators allowed at the locations (Gottesman, Section 15.3.1). -/
theorem esl_chain_mem_lset {Eb : Type} [Fintype Eb] [DecidableEq Eb] (g : ℕ → WLoc V)
    (f : ℕ → KFam ((V → F2) × (V → Eb))) (a0 N : ℕ) (F : Finset ℕ)
    (hloc : ∀ l < N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (g l).supp)
    (hid : ∀ l < N, l ∉ F → KFam.CohIdealOn (g l).fam (f (a0 + l)))
    (p : (KFam.chain f a0 N).idx) (e e' : V → Eb) :
    esl e e' ((KFam.chain f a0 N).op p) ∈ Submodule.span ℂ (prodSet (lset g F) N) := by
  refine esl_chain_mem f a0 (lset g F) N (fun l hl x e1 e2 => ?_) _ le_rfl p e e'
  by_cases hF : l ∈ F
  · rw [lset, ite_eq_left hF]
    exact Submodule.subset_span (DepthOne.isSupportedOn_esl (hloc l hl x) e1 e2)
  · obtain ⟨A, hA⟩ := hid l hl hF x
    rw [lset, ite_eq_right hF, hA, MFGad.esl_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [esl_kron]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

variable {A : Type} [Fintype A] [DecidableEq A] {qw : A ↪ V}

/-- A run of locations on no wire is a scalar. -/
theorem _root_.HilbertMB.WRun.of_idle_empty {n s : ℕ} {z z' : V → F2}
    {B : Matrix (A → F2) (A → F2) ℂ} (hz : IsCl qw z)
    (h : WRun qw (List.replicate n (WLoc.idle ∅)) s z z' B) : z' = z ∧ ∃ c : ℂ, B = c • 1 := by
  generalize hL : List.replicate n (WLoc.idle (∅ : Finset V)) = L at h
  have hsc : ∀ {M : Matrix (A → F2) (A → F2) ℂ},
      Matrix.IsSupportedOn (X := fun _ : A => F2) M (univ.filter fun a => qw a ∈
        (WLoc.idle (∅ : Finset V)).supp) → ∃ c : ℂ, M = c • 1 := fun hM => by
    obtain ⟨K, rfl⟩ := isSupportedOn_iff_exists_placeOn.1
      (Matrix.IsSupportedOn.mono hM (T := ∅) fun a ha =>
        absurd (mem_filter.1 ha).2 (notMem_empty _))
    refine ⟨K (fun v => absurd v.property (notMem_empty _))
      (fun v => absurd v.property (notMem_empty _)), ?_⟩
    ext σ τ
    rw [placeOn_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    refine ite_congr (propext ⟨fun h => funext fun v => h v (notMem_empty _),
      fun h v _ => congrFun h v⟩) (fun _ => ?_) fun _ => rfl
    exact congrArg₂ K (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  induction h generalizing n with
  | nil => exact ⟨rfl, 1, (one_smul _ _).symm⟩
  | @ok k L s z z₁ z' B g h₁ hne hr ih =>
    cases n with
    | zero => exact absurd hL (List.cons_ne_nil _ _).symm
    | succ n =>
      rw [List.replicate_succ, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      obtain ⟨rfl, c, rfl⟩ := ih h₁ hL
      obtain h0 | ⟨hoff, hB⟩ := bsl_supp (WLoc.fam_local _ g) h₁ hz
      · exact absurd h0 hne
      obtain ⟨c', hc'⟩ := hsc hB
      refine ⟨funext fun v => hoff v (notMem_empty v), c * c', ?_⟩
      rw [hc', Matrix.smul_mul, Matrix.one_mul, smul_smul]
  | @fault k L s z z₁ z' B B₁ h₁ hoff hB hr ih =>
    cases n with
    | zero => exact absurd hL (List.cons_ne_nil _ _).symm
    | succ n =>
      rw [List.replicate_succ, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      obtain ⟨rfl, c, rfl⟩ := ih h₁ hL
      obtain ⟨c', rfl⟩ := hsc hB
      refine ⟨funext fun v => hoff v (notMem_empty v), c * c', ?_⟩
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]

/-- **The blocks of a noisy gadget of a list of locations, followed by locations on no wire, are
combinations of the operators of the runs of the list** (Gottesman, Section 15.3.1). -/
theorem bsl_esl_chain_mem {Eb : Type} [Fintype Eb] [DecidableEq Eb] (L : List (WLoc V))
    (f : ℕ → KFam ((V → F2) × (V → Eb))) (a0 N : ℕ) (hN : L.length ≤ N) (F : Finset ℕ)
    (hloc : ∀ l < N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (L.getD l (WLoc.idle ∅)).supp)
    (hid : ∀ l < N, l ∉ F → KFam.CohIdealOn (L.getD l (WLoc.idle ∅)).fam (f (a0 + l)))
    (p : (KFam.chain f a0 N).idx) (e e' : V → Eb) {z z' : V → F2} (hz : IsCl qw z)
    (hz' : IsCl qw z') :
    bsl qw z' z (esl e e' ((KFam.chain f a0 N).op p)) ∈
      Submodule.span ℂ {B | ∃ s ≤ F.card, WRun qw L s z z' B} := by
  set L' := L ++ List.replicate (N - L.length) (WLoc.idle ∅)
  have hL' : L'.length = N := by simp [L', Nat.add_sub_cancel' hN]
  have hget : ∀ l, L'.getD l (WLoc.idle ∅) = L.getD l (WLoc.idle ∅) := fun l => by
    rcases lt_or_ge l L.length with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_append_right _ _ _ _ h, List.getD_eq_default _ _ h]
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
  have h1 := esl_chain_mem_lset (fun l => L.getD l (WLoc.idle ∅)) f a0 N F hloc hid p e e'
  refine Submodule.span_induction (p := fun M _ => bsl qw z' z M ∈
    Submodule.span ℂ {B | ∃ s ≤ F.card, WRun qw L s z z' B}) ?_ ?_ ?_ ?_ h1
  · rintro _ ⟨Y, hY, rfl⟩
    refine Submodule.span_le.2 ?_ (bsl_prodUpTo_mem L' (WLoc.idle ∅) F Y N hL'.ge
      (fun l hl => by simpa only [hget] using hY l hl) hz hz')
    rintro B ⟨s, hs, hr⟩
    rw [List.take_of_length_le hL'.le] at hr
    obtain ⟨s₁, s₂, z₁, B₁, B₂, rfl, hr₁, hr₂, rfl⟩ := hr.of_append
    obtain ⟨rfl, c, rfl⟩ := hr₂.of_idle_empty (hr₁.isCl hz)
    rw [Matrix.smul_mul, Matrix.one_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨s₁, (Nat.le_add_right _ _).trans (hs.trans (card_filter_le _ _)), hr₁⟩)
  · convert Submodule.zero_mem _
    ext q q'
    rfl
  · intro M M' _ _ h h'
    convert Submodule.add_mem _ h h'
    ext q q'
    rfl
  · intro c M _ h
    convert Submodule.smul_mem _ c h
    ext q q'
    rfl

end Chain

/-! ### The gadget of a location -/

/-- More general filters allow more operators. -/
theorem outs_mono {A Lb Rq B : Type} [Fintype A] [DecidableEq A] [Fintype Lb] [DecidableEq Lb]
    [Fintype Rq] [DecidableEq Rq] [Fintype B] [DecidableEq B] (Cq : BlockCode (A → F2) Lb Rq)
    {pass : ℕ → Rq → Prop} {r r' : B → ℕ} (h : ∀ b x, pass (r b) x → pass (r' b) x)
    {𝓛 𝓛' : Set (Matrix (B → Lb) (B → Lb) ℂ)} (h' : 𝓛 ⊆ 𝓛') :
    outs Cq pass r 𝓛 ≤ outs Cq pass r' 𝓛' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨ρ, hρ, K, hK, rfl⟩
  exact ⟨ρ, fun b => h b _ (hρ b), K, h' hK, rfl⟩

section Gadget

variable {A Bt P Rq W : Type} [Fintype A] [DecidableEq A] [Fintype Bt] [DecidableEq Bt]
  [Fintype P] [Fintype Rq] [DecidableEq Rq] [Fintype W] [DecidableEq W]
variable (cp : P ↪ Bt) (hP : Odd (Fintype.card P)) (Cq : BlockCode (A → F2) F2 Rq)

/-- **The runs of the gadget `L` of the location `k` with at most `m` faults are correct**
(Gottesman, Definitions 10.10, 10.11, with Section 15.3.1): for input errors `r` and `s ≤ m`
faults, `∑ r + s ≤ t`, a run of `L` from values of the bits with at most `r w` wrong copies of the
logical value `l w`, on encoded states with syndromes that pass the filters `r`, gives
combinations of the Kraus operators of `k` between `l` and logical values `l'` of the bits,
followed by encodings that pass the filter `∑ r + s`; at most that number of copies of `l'` are
wrong at the end of the run. -/
def RunsOK (bit : W → Bool) (pass : ℕ → Rq → Prop) (t m : ℕ) (k : WLoc W) {qs : Finset W}
    (hqs : qs ⊆ k.supp) (L : List (WLoc (W × (A ⊕ Bt)))) : Prop :=
  ∀ (r : {w // w ∈ k.supp} → ℕ) (s : ℕ), s ≤ m → ∑ w, r w + s ≤ t →
    ∀ (l : {w // w ∈ k.supp} → F2) (z z' : W × (A ⊕ Bt) → F2), IsCl (qwB Bt qs) z →
      (∀ w : {w // w ∈ k.supp}, bit w = true → wrongW cp z w (l w) ≤ r w) →
      ∀ ρ : {w // w ∈ qs} → Rq, (∀ b, pass (r ⟨b.val, hqs b.property⟩) (ρ b)) →
      ∀ B, WRun (qwB Bt qs) L s z z' B →
        B * encCol Cq ρ ∈ outs Cq pass (fun _ => ∑ w, r w + s) {K | ∃ l' : {w // w ∈ k.supp} → F2,
          (∀ w : {w // w ∈ k.supp}, bit w = true → wrongW cp z' w (l' w) ≤ ∑ w, r w + s) ∧
            IsReal bit hqs (resFam k) l' l K}

/-- The gadget properties on no block. -/
theorem isGaCoh_of_isEmpty {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] [IsEmpty B]
    (Q : B → BlockCode Y Lb Rb) (t : ℕ) (S : Finset B) {G : KFam (B → Lb)} (hG : G.IsTP)
    (op : Matrix (B → Y) (B → Y) ℂ) (s : ℕ) : IsGaCoh Q t S G op s := by
  have hfilt : ∀ r, (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r = 1 := fun r => by
    ext i j
    rw [Subsingleton.elim i j]
    simp [fFilt, piKron_apply]
  refine ⟨⟨fun σ τ ⟨v, _⟩ => isEmptyElim v, fun σ τ σ' τ' _ _ _ _ => ?_⟩, fun r _ => ?_,
    fun r _ => ?_⟩
  · rw [Subsingleton.elim σ' σ, Subsingleton.elim τ' τ]
  · rw [hfilt, hfilt, Matrix.one_mul]
  · rw [hfilt, Matrix.mul_one]
    set M := fDec Q * op * (fDec Q)ᴴ
    refine ⟨fun g => Matrix.of fun ρ ρ' => star (G.op g default default) *
      M (default, ρ) (default, ρ'), ?_⟩
    ext ⟨i, ρ⟩ ⟨j, ρ'⟩
    have h1 := congrFun (congrFun hG default) default
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at h1
    rw [Matrix.sum_apply, Subsingleton.elim i default, Subsingleton.elim j default]
    simp only [kroneckerMap_apply, of_apply]
    refine ((one_mul _).symm.trans (congrArg (· * M (default, ρ) (default, ρ')) h1.symm)).trans ?_
    rw [sum_mul]
    refine sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply]
    ring

/-- **A noisy gadget with correct runs satisfies the GPP and the GCP up to the labels**
(Gottesman, Section 15.3.1 with Definitions 10.10, 10.11). -/
theorem isGaCoh_of_runs {bit : W → Bool} {pass : ℕ → Rq → Prop}
    [∀ r x, Decidable (pass r x)]
    (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0)
    (hmono : ∀ r r' x, r ≤ r' → pass r x → pass r' x) {t m : ℕ} (ht : 2 * t < Fintype.card P)
    {k : WLoc W} (hk : k.fam.IsTP) {qs : Finset W} (hqs : qs ⊆ k.supp)
    (hq : ∀ w ∈ k.supp, bit w = false ↔ w ∈ qs) {L : List (WLoc (W × (A ⊕ Bt)))}
    (hr : RunsOK cp Cq bit pass t m k hqs L)
    (hsupp : ∀ l, (L.getD l (WLoc.idle ∅)).supp ⊆ k.supp ×ˢ univ)
    {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e : W × (A ⊕ Bt) → Eb)
    (f : ℕ → KFam ((W × (A ⊕ Bt) → F2) × (W × (A ⊕ Bt) → Eb))) (a0 N : ℕ) (hN : L.length ≤ N)
    (F : Finset ℕ) (hF : F.card ≤ m)
    (hloc : ∀ l < N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (L.getD l (WLoc.idle ∅)).supp)
    (hid : ∀ l < N, l ∉ F → KFam.CohIdealOn (L.getD l (WLoc.idle ∅)).fam (f (a0 + l)))
    (p : (KFam.chain f a0 N).idx) :
    BlockCode.IsGaCoh (envCodes (kitCode cp hP Cq).code bit e) t k.supp k.fam
      (gOp ((KFam.chain f a0 N).op p)) F.card := by
  have hC := DepthOne.isBlockLocal_chain f a0 N
    (fun l hl x => Matrix.IsSupportedOn.mono (hloc l (by omega) x) (hsupp l)) _ le_rfl p
  have hmem := fun (u u' : W × (A ⊕ Bt) → Eb) (z z' : W × (A ⊕ Bt) → F2)
    (hz : IsCl (qwB (A := A) Bt qs) z) (hz' : IsCl (qwB Bt qs) z') =>
      bsl_esl_chain_mem L f a0 N hN F hloc hid p u u' hz hz'
  generalize (KFam.chain f a0 N).op p = C at hC hmem ⊢
  suffices h : ∀ e₀ : A ⊕ Bt → Eb, BlockCode.IsGaCoh
      (fun w => ((kitCode cp hP Cq).code (bit w)).envExt (A ⊕ Bt → Eb) e₀) t k.supp k.fam
      (gOp C) F.card by
    rcases isEmpty_or_nonempty W with hW | ⟨⟨w₀⟩⟩
    · exact isGaCoh_of_isEmpty _ t _ hk _ _
    · exact ⟨(h fun x => e (w₀, x)).supp, (h fun x => e (w₀, x)).gpp, (h fun x => e (w₀, x)).gcp⟩
  intro e₀
  refine MFGad.isGaCoh_envExt_of_slices e₀ (isSupportedOn_gOp hC fun x hx => (mem_product.1 hx).1)
    fun u u' => ?_
  have hN' := DepthOne.isSupportedOn_esl hC (fun v => u v.1 v.2) fun v => u' v.1 v.2
  have h1 := submatrix_uncurry_eq_placeOn hN'
  set N' := esl (fun v => u v.1 v.2) (fun v => u' v.1 v.2) C
  change IsGaCoh _ t k.supp k.fam
    (Matrix.of fun σ τ : W → A ⊕ Bt → F2 => N' (fun v => σ v.1 v.2) fun v => τ v.1 v.2) F.card
  rw [h1]
  have h2 := isGaCoh_onBlocks (G := resFam k) (N := N') (s := F.card) cp hP Cq hqs hq hf ht
    (R := fun z z' => {B | ∃ s ≤ F.card, WRun (qwB Bt qs) L s z z' B})
    (fun z z' hz hz' => hmem _ _ z z' hz hz') ?_
  · refine (IsGaCoh.place (Q := fun w => (kitCode cp hP Cq).code (bit w)) h2).of_spanLE
      fun g => ?_
    refine Submodule.subset_span ⟨g, ?_⟩
    exact eq_placeOn_ext0 (WLoc.fam_local k g)
  · rintro r hr' l z z' hz hzl ρ hρ B ⟨s, hs, hB⟩
    refine outs_mono Cq (fun b x => hmono _ _ x (Nat.add_le_add_left hs _)) ?_
      (hr r s (hs.trans hF) (by omega) l z z' hz hzl ρ hρ B hB)
    rintro K ⟨l', hl', hK⟩
    exact ⟨l', fun w hw => (hl' w hw).trans (Nat.add_le_add_left hs _), hK⟩

end Gadget

end KitCode

end HilbertMB
