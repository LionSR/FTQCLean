/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.Sim
import FTQCLean.FT.MeasurementFree.General.Kit.Real
/-!
# The gadgets without measurement satisfy the GPP and the GCP on runs (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291). Three kinds of gadgets of a kit with measurements are
correct on runs (`KitCode.RunsOK`): the translations of the programs of the kit
(`MeasKit.runsOK_runs`), the measurement followed by the additions of its outcome to the copies of
a bit (`MeasKit.runsOK_copy`), and the transversal gates on bits (`MeasKit.runsOK_bits`) and
waiting qubits (`MeasKit.runsOK_idle`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun KitCode

namespace MeasKit

/-- Sums over two disjoint sets of blocks are at most the sum over a set that contains them. -/
theorem sum_add_sum_le {W : Type} {S qs ps : Finset W} (hqs : qs ⊆ S) (hps : ps ⊆ S)
    (hd : Disjoint qs ps) (r : {w // w ∈ S} → ℕ) :
    ∑ b : {w // w ∈ qs}, r ⟨b.val, hqs b.property⟩ +
        ∑ b : {w // w ∈ ps}, r ⟨b.val, hps b.property⟩ ≤
      ∑ w, r w := by
  classical
  have h : ∀ {T : Finset W} (hT : T ⊆ S), ∑ b : {w // w ∈ T}, r ⟨b.val, hT b.property⟩ =
      ∑ w ∈ T, if h : w ∈ S then r ⟨w, h⟩ else 0 := fun {T} hT => by
    rw [← sum_coe_sort T fun w => if h : w ∈ S then r ⟨w, h⟩ else 0]
    refine sum_congr rfl fun b _ => ?_
    rw [dite_eq_left (hT b.property)]
  rw [h hqs, h hps, ← sum_union hd]
  have h1 : ∑ w, r w = ∑ w ∈ S, if h : w ∈ S then r ⟨w, h⟩ else 0 := by
    rw [← h subset_rfl]
  rw [h1]
  exact sum_le_sum_of_subset (union_subset hqs hps)

/-- The wrong copies of a bit after a change of the copies `M`. -/
theorem wrongW_le {A W : Type} {L : ℕ} {z z' : W × (A ⊕ Bt L) → F2} {w : W} {b b' : F2} {n : ℕ}
    (M : Finset (Fin L)) (hM : M.card ≤ n)
    (h : ∀ i, i ∉ M → z (w, .inr (.inl i)) = b → z' (w, .inr (.inl i)) = b') :
    wrongW (cpB L) z' w b' ≤ wrongW (cpB L) z w b + n := by
  classical
  change (univ.filter fun i => copies (cpB L) (fun x => z' (w, x)) i ≠ b').card ≤
    (univ.filter fun i => copies (cpB L) (fun x => z (w, x)) i ≠ b).card + n
  refine (card_le_card (t := (univ.filter fun i => copies (cpB L) (fun x => z (w, x)) i ≠ b) ∪ M)
    fun i hi => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left hM _))
  by_contra hn
  rw [mem_union, not_or] at hn
  refine (mem_filter.1 hi).2 (h i hn.2 ?_)
  by_contra h'
  exact hn.1 (mem_filter.2 ⟨mem_univ _, h'⟩)

variable {t : ℕ} (K : MeasKit t) {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool}

/-- **The translation of a program is a gadget** of the location `k₀` if the ideal logical
operators of the program are Kraus operators of `k₀` for the values of its bits. -/
theorem runsOK_runs {k₀ : WLoc W} {qs ps : Finset W} (hqs : qs ⊆ k₀.supp) (hps : ps ⊆ k₀.supp)
    (hd : Disjoint qs ps) (hb : ∀ w ∈ k₀.supp, bit w = true → w ∈ ps)
    (hb' : ∀ w ∈ ps, bit w = true) {w₀ : W} {k : MLoc {w // w ∈ qs} {w // w ∈ ps}} (hk : k.Ok)
    (hk' : ∀ b, k ≠ .idle b) (hw : k.wires = univ) {m : ℕ}
    (hT : (∃ b, k = .prepT b) → m = 0 ∧ ps = ∅)
    (hreal : ∀ (l : {w // w ∈ k₀.supp} → F2) o, ∀ M ∈ k.logSet
      (fun b => l ⟨b.val, hps b.property⟩) o, IsReal bit hqs (resFam k₀) l l M) :
    RunsOK (cpB K.L) K.code bit K.pass t m k₀ hqs (K.runs qs ps w₀ k) := by
  intro r s hs hsum l z z' hz hwr ρ hρ B hB
  by_cases hB0 : B = 0
  · subst hB0
    rw [Matrix.zero_mul]
    exact Submodule.zero_mem _
  have hle := sum_add_sum_le hqs hps hd r
  obtain ⟨r', h1, -, ⟨M, hM, hMc⟩, -⟩ := K.runs_sim hk hk' hw
    (fun b => l ⟨b.val, hps b.property⟩) (fun b => r ⟨b.val, hqs b.property⟩)
    (d := ∑ b : {w // w ∈ ps}, r ⟨b.val, hps b.property⟩)
    (sum_le_sum fun b _ => hwr ⟨b.val, hps b.property⟩ (hb' _ b.property))
    (fun hp => by
      obtain ⟨hm, hpe⟩ := hT hp
      subst hpe
      rw [sum_eq_zero fun b _ => absurd b.property (notMem_empty _)]
      omega) (by omega) hρ hz hB0 hB
  refine outs_mono K.code (fun b x => K.pass_mono _ _ x (by omega)) ?_ h1
  refine fun M' hM' => ⟨l, fun w hw => ?_, hreal l _ M' hM'⟩
  have hwp := hb _ w.property hw
  refine (wrongW_le (w := w.val) M hM fun i hi h =>
    (hMc ⟨w.val, hwp⟩ i hi).trans h).trans ?_
  have h2 := hwr w hw
  have h3 : r w ≤ ∑ w, r w := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
  omega

/-- The encodings of the logical states up to a scalar. -/
theorem smul_encCol_mem_outs {B : Type} [Fintype B] [DecidableEq B] {r r' : B → ℕ}
    (hr : ∀ b, r b ≤ r' b) {ρ : B → K.Rq} (hρ : ∀ b, K.pass (r b) (ρ b))
    {𝓛 : Set (Matrix (B → F2) (B → F2) ℂ)} (h : (1 : Matrix (B → F2) (B → F2) ℂ) ∈ 𝓛) (c : ℂ) :
    (c • (1 : Matrix (B × K.A → F2) (B × K.A → F2) ℂ)) * encCol K.code ρ ∈
      outs K.code K.pass r' 𝓛 := by
  rw [Matrix.smul_mul, Matrix.one_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨ρ, fun b => K.pass_mono _ _ _ (hr b) (hρ b), 1, h, (Matrix.mul_one _).symm⟩)

/-- **Transversal gates on bits** (Gottesman, Section 15.3.1): a location `k₀` on bits that maps
their values by `f₀`, applied to every copy. -/
theorem runsOK_bits {k₀ : WLoc W} {f₀ : (W → F2) → W → F2} {m : ℕ}
    (hb : ∀ w ∈ k₀.supp, bit w = true)
    (hon : ∀ {z y : W → F2}, (∀ w ∈ k₀.supp, z w = y w) → ∀ w ∈ k₀.supp, f₀ z w = f₀ y w)
    (hreal : ∀ l : {w // w ∈ k₀.supp} → F2, IsReal bit (empty_subset _) (resFam k₀)
      (fun w => f₀ (ext0 l) w.val) l 1)
    {g : Fin K.L → WLoc (W × K.X)} (hg : ∀ i, (g i).supp = k₀.supp.map (wx (.inr (.inl i))))
    {f : Fin K.L → (W × K.X → F2) → W × K.X → F2}
    (hgf : ∀ i, IsBitGate (qwB (A := K.A) (Bt K.L) (∅ : Finset W)) (g i) (f i))
    (hf : ∀ i z, ∀ w ∈ k₀.supp, f i z (w, .inr (.inl i)) =
      f₀ (fun w => z (w, .inr (.inl i))) w) :
    RunsOK (cpB K.L) K.code bit K.pass t m k₀ (empty_subset _)
      ((univ : Finset (Fin K.L)).toList.map g) := by
  classical
  intro r s _ _ l z z' hz hwr ρ hρ B hB
  obtain ⟨⟨c, rfl⟩, -, G, hG, hGi⟩ := IsBitGate.layer hgf (fun i j hij => by
    rw [hg, hg, disjoint_left]
    intro v hv hv'
    obtain ⟨w, -, rfl⟩ := mem_map.1 hv
    obtain ⟨w', -, h'⟩ := mem_map.1 hv'
    exact hij (Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd h'))).symm) (nodup_toList _) hz hB
  refine K.smul_encCol_mem_outs (r := fun b => r ⟨b.val, _⟩)
    (fun b => absurd b.property (notMem_empty _)) hρ
    (Set.mem_ofPred_eq ▸ ⟨fun w => f₀ (ext0 l) w.val, fun w _ => ?_, hreal l⟩) c
  have hsub : (univ.filter fun i => copies (cpB K.L) (fun x => z' (w.val, x)) i ≠
      f₀ (ext0 l) w.val) ⊆ G ∪ (univ : Finset {w // w ∈ k₀.supp}).biUnion fun w' =>
        univ.filter fun i => copies (cpB K.L) (fun x => z (w'.val, x)) i ≠ l w' := by
    intro i hi
    by_contra hn
    rw [mem_union, not_or, mem_biUnion] at hn
    refine (mem_filter.1 hi).2 ?_
    refine (hGi i (mem_toList.2 (mem_univ i)) hn.1 (w.val, .inr (.inl i))
      (by rw [hg]; exact mem_map_of_mem _ w.property)).trans ((hf i z w.val w.property).trans
        (hon (fun w' hw' => ?_) w.val w.property))
    rw [ext0_apply l hw']
    by_contra hc
    exact hn.2 ⟨⟨w', hw'⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, hc⟩⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [Nat.add_comm]
  exact Nat.add_le_add (card_biUnion_le.trans (sum_le_sum fun w' _ =>
    hwr w' (hb _ w'.property))) hG

/-- **A layer of waiting qubits**: in a run with `s` faults the operator on the qubits is
supported on at most `s` of the locations. -/
theorem of_idles {V A ι : Type} [DecidableEq V] [Fintype V] [Fintype A] [DecidableEq A]
    {qw : A ↪ V} (S' : ι → Finset V) {l : List ι} {s : ℕ} {z z' : V → F2}
    {B : Matrix (A → F2) (A → F2) ℂ} (hz : IsCl qw z)
    (h : WRun qw (l.map fun i => WLoc.idle (S' i)) s z z' B) :
    ∃ F : Finset ι, F.card ≤ s ∧ ∀ T : Finset A, (∀ i ∈ F, ∀ a, qw a ∈ S' i → a ∈ T) →
      Matrix.IsSupportedOn (X := fun _ : A => F2) B T := by
  classical
  induction l generalizing s z B with
  | nil =>
    cases h
    exact ⟨∅, Nat.zero_le _, fun T _ => isSupportedOn_one T⟩
  | cons i l ih =>
    cases h with
    | ok g h₁ hne hr =>
      obtain ⟨F, hF, hB⟩ := ih h₁ hr
      have h2 := (bsl_hold (D := ∅) (fun _ => notMem_empty _) hz h₁ hne).2
      refine ⟨F, hF, fun T hT => ?_⟩
      change Matrix.IsSupportedOn (_ * bsl qw _ z ((labFam 1 ∅).op g)) T
      rw [h2, Matrix.mul_one]
      exact hB T hT
    | fault h₁ _ hB₁ hr =>
      obtain ⟨F, hF, hB⟩ := ih h₁ hr
      refine ⟨insert i F, (card_insert_le _ _).trans (Nat.add_le_add_right hF 1), fun T hT => ?_⟩
      exact Matrix.IsSupportedOn.mul (hB T fun j hj => hT j (mem_insert_of_mem hj))
        (Matrix.IsSupportedOn.mono hB₁ fun a ha =>
          hT i (mem_insert_self _ _) a (mem_filter.1 ha).2)

/-- **Waiting qubits** (Gottesman, Section 15.3.1): the qubits of the blocks wait, those with the
same number in different blocks together. -/
theorem runsOK_idle {S : Finset W} (hb : ∀ w ∈ S, bit w = false) {m : ℕ} :
    RunsOK (cpB K.L) K.code bit K.pass t m (WLoc.idle S) (qs := S) subset_rfl
      ((univ : Finset K.A).toList.map fun a => (WLoc.idle S).map (wx (.inl a))) := by
  intro r s _ hsum l z z' hz _ ρ hρ B hB
  obtain ⟨F, hF, hBF⟩ := of_idles (fun a : K.A => S.map (wx (Y := K.X) (.inl a))) hz hB
  have h1 := K.waits (fun b : {w // w ∈ S} => r b) F (fun b => by
    have : r b ≤ ∑ w, r w := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
    omega) ρ hρ B (hBF _ fun a ha p hp => by
      obtain ⟨w, -, hw⟩ := mem_map.1 hp
      refine mem_product.2 ⟨mem_univ _, ?_⟩
      rwa [← Sum.inl.inj (congrArg Prod.snd hw)])
  refine outs_mono K.code (fun b x => K.pass_mono _ _ x ?_) ?_ h1
  · have : r b ≤ ∑ w, r w := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
    omega
  · rintro M rfl
    refine ⟨l, fun w hw => ?_, isReal_idle hb l⟩
    exact absurd ((hb _ w.property).symm.trans hw) Bool.false_ne_true

/-- The only qubit of a block. -/
theorem singleton_eq_univ {W : Type} (q : W) :
    ({⟨q, mem_singleton_self q⟩} : Finset {w // w ∈ ({q} : Finset W)}) = univ :=
  (eq_univ_iff_forall.2 fun w => mem_singleton.2 (Subtype.ext (mem_singleton.1 w.property)))

/-- **The measurement of a qubit and the additions of its outcome to the copies of a bit**
(Gottesman, Section 15.3.1). -/
theorem runsOK_copy {q c : W} (hk : (WLoc.copy q c).Ok bit) {m : ℕ} :
    RunsOK (cpB K.L) K.code bit K.pass t m (WLoc.copy q c)
      (singleton_subset_iff.2 (mem_insert_self _ _)) (K.gadBody (WLoc.copy q c)) := by
  classical
  intro r s hs hsum l z z' hz hwr ρ hρ B hB
  obtain ⟨s₁, s₂, z₁, B₁, B₂, rfl, h₁, h₂, rfl⟩ := WRun.of_append hB
  by_cases hB0 : B₁ = 0
  · subst hB0
    rw [Matrix.mul_zero, Matrix.zero_mul]
    exact Submodule.zero_mem _
  have hqc : q ≠ c := fun h => by
    have := hk.1
    rw [h, hk.2] at this
    exact Bool.false_ne_true this.symm
  have hqS : q ∈ (WLoc.copy q c).supp := mem_insert_self _ _
  have hcS : c ∈ (WLoc.copy q c).supp := mem_insert_of_mem (mem_singleton_self _)
  have hle := sum_add_sum_le (singleton_subset_iff.2 hqS) (singleton_subset_iff.2 hcS)
    (disjoint_singleton.2 hqc) r
  have hrc : r ⟨c, hcS⟩ ≤ ∑ b : {w // w ∈ ({c} : Finset W)},
      r ⟨b.val, singleton_subset_iff.2 hcS b.property⟩ :=
    single_le_sum (f := fun b : {w // w ∈ ({c} : Finset W)} =>
      r ⟨b.val, singleton_subset_iff.2 hcS b.property⟩) (fun _ _ => Nat.zero_le _)
        (mem_univ ⟨c, mem_singleton_self c⟩)
  obtain ⟨r', h3, hfr, -, N, hN, hNv⟩ := K.runs_sim (k := .meas ⟨q, mem_singleton_self _⟩)
    trivial (fun _ => nofun) (singleton_eq_univ q)
    (fun b : {w // w ∈ (∅ : Finset W)} => absurd b.property (notMem_empty _))
    (fun b => r ⟨b.val, singleton_subset_iff.2 hqS b.property⟩) (d := 0)
    (le_of_eq (sum_eq_zero fun b _ => absurd b.property (notMem_empty _)))
    (fun ⟨_, h⟩ => nomatch h) (by omega) hρ hz hB0 h₁
  have hz₁ := h₁.isCl hz
  set M₀ : MLoc {w // w ∈ ({q} : Finset W)} {w // w ∈ (∅ : Finset W)} :=
    .meas ⟨q, mem_singleton_self _⟩
  obtain ⟨⟨a, rfl⟩, -, G, hG, hGi⟩ := IsBitGate.layer (k := K.write q c M₀)
    (fun i => isBitGate_add (K.disjoint_outBits q c i) _ fun p hp => by
      rcases mem_union.1 hp with hp | hp
      · obtain ⟨j, -, hj⟩ := mem_image.1 hp
        exact Sum.inr_ne_inl (congrArg Prod.snd hj)
      · exact Sum.inl_ne_inr (congrArg Prod.snd (mem_singleton.1 hp)))
    (fun i j hij => by
      rw [disjoint_left]
      have hO : ∀ {i j : Fin K.L} {v : W × K.X}, i ≠ j → v ∈ K.outBits q i →
          v ∉ K.outBits q j ∪ {(c, .inr (.inl j))} := fun {i j v} hij h h' => by
        obtain ⟨a, -, rfl⟩ := mem_image.1 h
        rcases mem_union.1 h' with h' | h'
        · obtain ⟨b, -, hb⟩ := mem_image.1 h'
          exact hij (Sum.inr.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj
            (congrArg Prod.snd hb)))))).symm
        · exact Sum.inr_ne_inl (Sum.inr.inj (congrArg Prod.snd (mem_singleton.1 h')))
      intro v hv hv'
      rcases mem_union.1 hv with hv | hv
      · exact hO hij hv hv'
      · rcases mem_union.1 hv' with hv' | hv'
        · exact hO hij.symm hv' (mem_union_right _ hv)
        · exact hij (Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd
            ((mem_singleton.1 hv).symm.trans (mem_singleton.1 hv')))))) (nodup_toList _) hz₁ h₂
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  refine Submodule.smul_mem _ _ (outs_mono K.code (fun b x => K.pass_mono _ _ x (by omega)) ?_ h3)
  intro M hM
  refine ⟨fun w => if w.val = c then l w + K.out r' else l w, fun w hw => ?_,
    isReal_copy hk _ l hM⟩
  have hwc : w = ⟨c, hcS⟩ := by
    rcases mem_insert.1 w.property with h' | h'
    · rw [h', hk.1] at hw
      exact absurd hw Bool.false_ne_true
    · exact Subtype.ext (mem_singleton.1 h')
  subst hwc
  have h5 : wrongW (cpB K.L) z' c (if c = c then l ⟨c, hcS⟩ + K.out r' else l ⟨c, hcS⟩) ≤
      wrongW (cpB K.L) z c (l ⟨c, hcS⟩) + (s₁ + 0 + s₂) := by
    refine wrongW_le (N ∪ G) ((card_union_le _ _).trans (Nat.add_le_add hN hG)) fun i hi h => ?_
    rw [mem_union, not_or] at hi
    rw [ite_eq_left rfl]
    have h6 := hGi i (mem_toList.2 (mem_univ i)) hi.2 (c, .inr (.inl i))
      (mem_union_right _ (mem_singleton_self _))
    rw [addAct, ite_eq_left (mem_singleton_self _)] at h6
    rw [h6, hfr _ fun y hy => ?_, h]
    · refine congrArg (fun b => l ⟨c, hcS⟩ + K.out b) (Eq.trans ?_ (hNv i hi.1))
      funext j
      rw [Prog.view, Prog.view]
      split_ifs with hj hj'
      · exact ite_eq_left (mem_image_of_mem _ (mem_univ (⟨j, hj⟩ : Fin K.L)))
      · rfl
      · rfl
    · have hy1 := congrArg Prod.fst hy
      rcases y with ⟨b, a⟩ | ⟨l, p⟩ | x | ⟨b, m⟩
      · exact hqc ((mem_singleton.1 b.property).symm.trans hy1)
      · exact hqc hy1
      · exact hqc hy1
      · exact absurd b.property (notMem_empty _)
  have h7 := hwr ⟨c, hcS⟩ hk.2
  refine h5.trans ?_
  have h8 : wrongW (cpB K.L) z c (l ⟨c, hcS⟩) ≤ r ⟨c, hcS⟩ := h7
  omega

end MeasKit

end HilbertMB
