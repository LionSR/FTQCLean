/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.FreshAncillas.NonUnitalPreparation
import FTQCLean.FT.Transversal.Limits.BravyiKoenigCircuit
import FTQCLean.FT.ExRec.Hilbert.Steane.FTECProj

/-!
# Circuits of unitary layers with independent noise in every time step

A circuit is a list of layers of gates with disjoint supports (`BravyiKoenig.Gate`,
`BravyiKoenig.IsLayer`), and in every time step the noise `K` acts on every qubit
(`NonUnitalQubit.noisyRun`). The noise of a time step is attributed to the gates of the layer: a
gate followed by the noise on its qubits is a channel on these qubits, `NonUnitalQubit.gateNoise`.
If the gates are given as a list in which two gates on a common qubit appear in the order of their
time steps, and every qubit is in a gate in every time step, then the circuit is the product of
these channels in the order of the list, `NonUnitalQubit.map_noisyRun_schedule`. The order of the
time steps and an order in which the operations of a gadget are next to each other therefore give
the same channel.

## Main definitions

* `NonUnitalQubit.noiseOn`, `NonUnitalQubit.gateNoise`: the noise on a set of qubits, and a gate
  followed by the noise on its qubits.
* `NonUnitalQubit.layerAt`: the gates of a time step.
* `NonUnitalQubit.placeFam`: a channel placed on some of the qubits.

## Main statements

* `NonUnitalQubit.map_noisyRun_schedule`: **the noisy circuit is the product of the noisy gates** in
  every order that agrees with the time steps on every qubit.
* `NonUnitalQubit.diamondNorm_placeFam_sub_le`: placing channels does not increase their distance.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 10.1.1, 15.4.3.
-/

open Matrix Finset FreshAncilla IndependentNoise NonUnital WaitingAncillas HilbertMB
open HilbertMB.SteaneCh (liftI liftI_mul liftI_one liftI_sum liftI_conjTranspose
  isSupportedOn_liftI)
open BravyiKoenig (IsLayer layerMat)
open scoped ComplexOrder Kronecker

namespace NonUnitalQubit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Channels with operators on disjoint sets of qubits -/

/-- **Channels on disjoint sets of qubits commute.** -/
theorem map_commute_of_disjoint {F G : KrausFamily (ι → ZMod 2) (ι → ZMod 2)} {S T : Finset ι}
    (hF : ∀ i, (F.op i).IsSupportedOn S) (hG : ∀ i, (G.op i).IsSupportedOn T)
    (hST : Disjoint S T) :
    Commute (F.map : Module.End ℂ (QubitOp ι)) (G.map : Module.End ℂ (QubitOp ι)) := by
  refine LinearMap.ext fun X => ?_
  change F.map (G.map X) = G.map (F.map X)
  rw [← KrausFamily.map_comp, ← KrausFamily.map_comp, KrausFamily.map_apply, KrausFamily.map_apply]
  refine Fintype.sum_equiv (Equiv.prodComm F.Index G.Index) _ _ fun p => ?_
  have h : F.op p.1 * G.op p.2 = G.op p.2 * F.op p.1 :=
    (hF p.1).commute_of_disjoint (hG p.2) hST
  change (F.op p.1 * G.op p.2) * X * (F.op p.1 * G.op p.2)ᴴ = _
  rw [h]
  rfl

section NoiseOn

variable (K : ι → KrausFamily (ZMod 2) (ZMod 2))

/-- **The noise on the qubits of `S`**, the channel `K q` on the qubit `q`. -/
noncomputable def noiseOn (S : Finset ι) : KrausFamily (ι → ZMod 2) (ι → ZMod 2) :=
  KrausFamily.pi fun q => if q ∈ S then K q else KrausFamily.single 1

theorem map_noiseOn (S : Finset ι) :
    (noiseOn K S).map = piMap fun q => if q ∈ S then (K q).map else LinearMap.id := by
  rw [noiseOn, map_pi_eq_piMap]
  refine congrArg piMap (funext fun q => ?_)
  split_ifs
  · rfl
  · exact map_single_one

theorem noiseOn_univ : (noiseOn K univ).map = (KrausFamily.pi K).map := by
  rw [map_noiseOn, map_pi_eq_piMap]
  simp only [mem_univ, ite_true]

theorem noiseOn_empty : (noiseOn K (∅ : Finset ι)).map = LinearMap.id := by
  rw [map_noiseOn]
  simp only [notMem_empty, ite_false]
  exact piMap_id

/-- The noises on disjoint sets of qubits together. -/
theorem noiseOn_union {S T : Finset ι} (h : Disjoint S T) :
    (noiseOn K (S ∪ T)).map = (noiseOn K S).map ∘ₗ (noiseOn K T).map := by
  rw [map_noiseOn, map_noiseOn, map_noiseOn, piMap_comp]
  refine congrArg piMap (funext fun q => ?_)
  by_cases hS : q ∈ S
  · rw [ite_eq_left (mem_union_left _ hS), ite_eq_left hS,
      ite_eq_right (disjoint_left.1 h hS), LinearMap.comp_id]
  · by_cases hT : q ∈ T
    · rw [ite_eq_left (mem_union_right _ hT), ite_eq_right hS, ite_eq_left hT, LinearMap.id_comp]
    · rw [ite_eq_right fun hq => (mem_union.1 hq).elim hS hT, ite_eq_right hS, ite_eq_right hT,
        LinearMap.id_comp]

theorem noiseOn_supported (S : Finset ι) (i : (noiseOn K S).Index) :
    ((noiseOn K S).op i).IsSupportedOn S := by
  have h1 : ∀ (F : KrausFamily (ZMod 2) (ZMod 2)) (j : F.Index), F = KrausFamily.single 1 →
      F.op j = 1 := by
    rintro _ j rfl
    rfl
  have h : (noiseOn K S).op i = piKron fun q => if q ∈ S then
      (if q ∈ S then K q else KrausFamily.single 1).op (i q) else 1 := by
    refine congrArg piKron (funext fun q => ?_)
    by_cases hq : q ∈ S
    · rw [ite_eq_left hq]
    · exact (h1 _ (i q) (ite_eq_right hq)).trans (ite_eq_right hq).symm
  rw [h]
  exact isSupportedOn_piKron_ite S _

variable {K}

theorem noiseOn_isTP (hK : ∀ q, (K q).IsTP) (S : Finset ι) : (noiseOn K S).IsTP :=
  KrausFamily.isTP_pi fun q => by
    split_ifs
    · exact hK q
    · exact isTP_single (by rw [conjTranspose_one, Matrix.one_mul])

/-- The noise on the qubits of `S` adds at most `δ` for every qubit. -/
theorem diamondNorm_noiseOn_sub_id_le (hK : ∀ q, (K q).IsTP) {S : Finset ι} {δ : ℝ}
    (hδ : ∀ q ∈ S, diamondNorm ((K q).map - LinearMap.id) ≤ δ) :
    diamondNorm ((noiseOn K S).map - LinearMap.id) ≤ S.card * δ := by
  have h := diamondNorm_pi_sub_id_le
    (K := fun q : ι => if q ∈ S then K q else KrausFamily.single (1 : QubitMat)) fun q => by
      split_ifs
      · exact hK q
      · exact isTP_single (by rw [conjTranspose_one, Matrix.one_mul])
  refine h.trans ?_
  have h1 : ∀ q : ι, diamondNorm ((if q ∈ S then K q else KrausFamily.single (1 : QubitMat)).map -
      LinearMap.id) = if q ∈ S then diamondNorm ((K q).map - LinearMap.id) else 0 := by
    intro q
    split_ifs
    · rfl
    · rw [map_single_one, sub_self, diamondNorm_zero]
  rw [sum_congr rfl fun q _ => h1 q, sum_ite_mem, univ_inter, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ hδ

end NoiseOn

variable {K : ι → KrausFamily (ZMod 2) (ZMod 2)}

/-! ### Gates with noise -/

variable (K) in
/-- **A gate followed by the noise on its qubits**, the channel `K q` on the qubit `q`. -/
noncomputable def gateNoise (g : BravyiKoenig.Gate ι) : KrausFamily (ι → ZMod 2) (ι → ZMod 2) :=
  (noiseOn K g.supp).comp (KrausFamily.single g.mat)

theorem gate_isometry (g : BravyiKoenig.Gate ι) : g.matᴴ * g.mat = 1 :=
  Unitary.star_mul_self_of_mem g.unitary

theorem gateNoise_isTP (hK : ∀ q, (K q).IsTP) (g : BravyiKoenig.Gate ι) : (gateNoise K g).IsTP :=
  (noiseOn_isTP hK _).comp (isTP_single (gate_isometry g))

theorem gateNoise_supported (g : BravyiKoenig.Gate ι) (i : (gateNoise K g).Index) :
    ((gateNoise K g).op i).IsSupportedOn g.supp :=
  (noiseOn_supported _ g.supp i.1).mul g.isSupportedOn

theorem map_gateNoise (g : BravyiKoenig.Gate ι) : (gateNoise K g).map =
    (noiseOn K g.supp).map ∘ₗ (KrausFamily.single g.mat).map :=
  LinearMap.ext fun _ => KrausFamily.map_comp _ _ _

/-- The noise after a gate changes it by at most `δ` for every qubit of the gate. -/
theorem diamondNorm_gateNoise_sub_le (hK : ∀ q, (K q).IsTP) {δ : ℝ}
    (hδ : ∀ q, diamondNorm ((K q).map - LinearMap.id) ≤ δ) (g : BravyiKoenig.Gate ι) :
    diamondNorm ((gateNoise K g).map - (KrausFamily.single g.mat).map) ≤ g.supp.card * δ := by
  have h : (gateNoise K g).map - (KrausFamily.single g.mat).map =
      ((noiseOn K g.supp).map - LinearMap.id) ∘ₗ (KrausFamily.single g.mat).map := by
    rw [map_gateNoise, LinearMap.sub_comp, LinearMap.id_comp]
  rw [h]
  exact (diamondNorm_comp_le _ _).trans ((mul_le_of_le_one_right (diamondNorm_nonneg _)
    (diamondNorm_map_le_one (isTP_single (gate_isometry g)))).trans
      (diamondNorm_noiseOn_sub_id_le hK fun q _ => hδ q))

/-- The qubits of a layer. -/
def layerSupp (gs : List (BravyiKoenig.Gate ι)) : Finset ι := gs.foldr (fun g S => g.supp ∪ S) ∅

theorem mem_layerSupp {gs : List (BravyiKoenig.Gate ι)} {q : ι} :
    q ∈ layerSupp gs ↔ ∃ g ∈ gs, q ∈ g.supp := by
  induction gs with
  | nil => simp [layerSupp]
  | cons g gs ih =>
    rw [layerSupp, List.foldr_cons, mem_union, ← layerSupp, ih]
    simp

theorem layerMat_isometry : ∀ gs : List (BravyiKoenig.Gate ι), (layerMat gs)ᴴ * layerMat gs = 1
  | [] => by rw [layerMat, conjTranspose_one, Matrix.one_mul]
  | g :: gs => by
    rw [layerMat, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ g.mat, gate_isometry,
      Matrix.one_mul, layerMat_isometry gs]

/-- **A layer followed by the noise on its qubits is the product of its gates with their noise.** -/
theorem map_noise_layer : ∀ {gs : List (BravyiKoenig.Gate ι)}, IsLayer gs →
    (noiseOn K (layerSupp gs)).map ∘ₗ (KrausFamily.single (layerMat gs)).map =
      (gs.map fun g => ((gateNoise K g).map : Module.End ℂ (QubitOp ι))).prod
  | [], _ => by
    rw [layerSupp, List.foldr_nil, noiseOn_empty, layerMat, map_single_one]
    rfl
  | g :: gs, h => by
    rw [IsLayer, List.pairwise_cons] at h
    have hd : Disjoint g.supp (layerSupp gs) := by
      rw [disjoint_left]
      intro q hq hq'
      obtain ⟨g', hg', hq''⟩ := mem_layerSupp.1 hq'
      exact disjoint_left.1 (h.1 g' hg') hq hq''
    have hcomm : (KrausFamily.single g.mat).map ∘ₗ (noiseOn K (layerSupp gs)).map =
        (noiseOn K (layerSupp gs)).map ∘ₗ (KrausFamily.single g.mat).map :=
      (map_commute_of_disjoint (F := KrausFamily.single g.mat) (fun _ => g.isSupportedOn)
        (noiseOn_supported _ _) hd).eq
    have h2 : (KrausFamily.single (layerMat (g :: gs))).map =
        (KrausFamily.single g.mat).map ∘ₗ (KrausFamily.single (layerMat gs)).map := by
      refine LinearMap.ext fun X => ?_
      simp only [LinearMap.comp_apply, KrausFamily.map_single, layerMat, conjTranspose_mul,
        Matrix.mul_assoc]
    rw [List.map_cons, List.prod_cons, ← map_noise_layer h.2, h2, Module.End.mul_eq_comp,
      map_gateNoise, layerSupp, List.foldr_cons, ← layerSupp, noiseOn_union _ hd,
      LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc _ _ (noiseOn K (layerSupp gs)).map,
      ← hcomm, LinearMap.comp_assoc]

/-! ### Schedules -/

/-- A circuit after another circuit. -/
theorem map_noisyRun_append (Vs : List (QubitOp ι)) : ∀ Us : List (QubitOp ι),
    (noisyRun K (Us ++ Vs)).map = (noisyRun K Vs).map ∘ₗ (noisyRun K Us).map
  | [] => by rw [List.nil_append, noisyRun, map_single_one, LinearMap.comp_id]
  | U :: Us => by
    refine LinearMap.ext fun X => ?_
    simp only [List.cons_append, noisyRun, LinearMap.comp_apply, KrausFamily.map_comp,
      map_noisyRun_append Vs Us]

theorem map_noisyRun_singleton (U : QubitOp ι) : (noisyRun K [U]).map =
    (noiseOn K univ).map ∘ₗ (KrausFamily.single U).map := by
  refine LinearMap.ext fun X => ?_
  rw [noisyRun, noisyRun, KrausFamily.map_comp, map_single_one, LinearMap.id_apply,
    KrausFamily.map_comp, noiseOn_univ, LinearMap.comp_apply]

/-- Moving the elements with a property to the front of a product, past elements with which they
commute. -/
theorem _root_.List.prod_map_eq_filter_mul {E M : Type*} [Monoid M] (f : E → M) (p : E → Bool) :
    ∀ l : List E, (l.Pairwise fun a b => p a = false → p b = true → Commute (f a) (f b)) →
      (l.map f).prod = ((l.filter p).map f).prod * ((l.filter fun e => !p e).map f).prod
  | [], _ => by simp
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.prod_cons, List.prod_map_eq_filter_mul f p l h.2]
    cases ha : p a with
    | true =>
      rw [List.filter_cons_of_pos ha, List.filter_cons_of_neg (by simp [ha]), List.map_cons,
        List.prod_cons, mul_assoc]
    | false =>
      have hc : Commute (f a) ((l.filter p).map f).prod := by
        refine Commute.list_prod_right _ _ fun m hm => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
        exact h.1 b (List.mem_filter.1 hb).1 ha (List.mem_filter.1 hb).2
      rw [List.filter_cons_of_neg (by simp [ha]), List.filter_cons_of_pos (by simp [ha]),
        List.map_cons, List.prod_cons, ← mul_assoc, hc.eq, mul_assoc]

variable {E : Type*} (g : E → BravyiKoenig.Gate ι) (τ : E → ℕ)

/-- **The gates of the time step `t`** in a list of gates with time steps. -/
def layerAt (l : List E) (t : ℕ) : List (BravyiKoenig.Gate ι) :=
  (l.filter fun e => decide (τ e = t)).map g

variable {g τ}

/-- The gates of a time step have disjoint supports, if gates on a common qubit are in different
time steps. -/
theorem isLayer_layerAt {l : List E}
    (h : l.Pairwise fun a b => Disjoint (g a).supp (g b).supp ∨ τ b < τ a) (t : ℕ) :
    IsLayer (layerAt g τ l t) := by
  rw [IsLayer, layerAt, List.pairwise_map]
  refine (h.filter _).imp_of_mem fun {a b} ha hb hab => hab.resolve_right ?_
  have h1 := of_decide_eq_true (List.mem_filter.1 ha).2
  have h2 := of_decide_eq_true (List.mem_filter.1 hb).2
  omega

/-- **The noisy circuit is the product of its noisy gates** in every order that agrees with the time
steps on every qubit: let the list `l` name gates with time steps before `T`, the last operation
first, such that of two gates with a common qubit the later one comes first, and let every qubit be
in a gate in every time step. Then the circuit of the layers `layerAt g τ l t`, `t < T`, with the
noise `K` on every qubit after every layer is the product of the channels `gateNoise K (g e)`. -/
theorem map_noisyRun_schedule : ∀ (T : ℕ) (l : List E), (∀ e ∈ l, τ e < T) →
    (l.Pairwise fun a b => Disjoint (g a).supp (g b).supp ∨ τ b < τ a) →
    (∀ t < T, ∀ q, ∃ e ∈ l, τ e = t ∧ q ∈ (g e).supp) →
    (noisyRun K ((List.range T).map fun t => layerMat (layerAt g τ l t))).map =
      (l.map fun e => ((gateNoise K (g e)).map : Module.End ℂ (QubitOp ι))).prod
  | 0, l, hT, _, _ => by
    have hl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => Nat.not_lt_zero _ (hT e he)
    rw [hl, List.range_zero, List.map_nil, List.map_nil, List.prod_nil, noisyRun, map_single_one]
    rfl
  | T + 1, l, hT, hl, hc => by
    have hsplit := List.prod_map_eq_filter_mul
      (fun e => ((gateNoise K (g e)).map : Module.End ℂ (QubitOp ι))) (fun e => decide (τ e = T)) l
      (hl.imp_of_mem fun {a b} ha hb hab hpa hpb => by
        have h1 := of_decide_eq_false hpa
        have h2 := of_decide_eq_true hpb
        have h3 := hT a ha
        exact map_commute_of_disjoint (gateNoise_supported _) (gateNoise_supported _)
          (hab.resolve_right (by omega)))
    have hlay : ∀ t < T, layerAt g τ (l.filter fun e => !decide (τ e = T)) t = layerAt g τ l t := by
      intro t ht
      rw [layerAt, layerAt, List.filter_filter]
      refine congrArg (List.map g) (List.filter_congr fun e _ => ?_)
      by_cases h : τ e = t
      · simp [h, ht.ne]
      · simp [h]
    have ih := map_noisyRun_schedule T (l.filter fun e => !decide (τ e = T))
      (fun e he => by
        have h1 := hT e (List.mem_filter.1 he).1
        have h2 := (List.mem_filter.1 he).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2
        omega)
      (hl.filter _) fun t ht q => by
        obtain ⟨e, he, h1, h2⟩ := hc t (by omega) q
        exact ⟨e, List.mem_filter.2 ⟨he, by simp [h1, ht.ne]⟩, h1, h2⟩
    have hu : layerSupp (layerAt g τ l T) = univ := by
      refine eq_univ_of_forall fun q => mem_layerSupp.2 ?_
      obtain ⟨e, he, h1, h2⟩ := hc T (Nat.lt_succ_self T) q
      exact ⟨g e, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, decide_eq_true h1⟩, rfl⟩, h2⟩
    have hlast := map_noise_layer (K := K) (isLayer_layerAt hl T)
    rw [hu, layerAt, List.map_map] at hlast
    rw [hsplit, ← ih, List.range_succ, List.map_append, List.map_singleton, map_noisyRun_append,
      map_noisyRun_singleton, Module.End.mul_eq_comp, layerAt]
    congr 1
    refine congrArg (fun Us => (noisyRun K Us).map) (List.map_congr_left fun t ht => ?_)
    rw [hlay t (List.mem_range.1 ht)]

/-! ### Channels placed on some of the qubits -/

section Place

variable {C : Type} [Fintype C] [DecidableEq C] (κ : C ↪ ι)

/-- **A channel on the qubits `C` placed on the qubits `κ c`**, the identity elsewhere. -/
noncomputable def placeFam (F : KrausFamily (C → ZMod 2) (C → ZMod 2)) :
    KrausFamily (ι → ZMod 2) (ι → ZMod 2) :=
  ⟨F.Index, fun i => liftI κ (F.op i)⟩

omit [DecidableEq C] in
theorem placeFam_supported (F : KrausFamily (C → ZMod 2) (C → ZMod 2)) (i : F.Index) :
    ((placeFam κ F).op i).IsSupportedOn (univ.map κ) :=
  isSupportedOn_liftI κ.injective (isSupportedOn_univ (F.op i))

theorem placeFam_isTP {F : KrausFamily (C → ZMod 2) (C → ZMod 2)} (hF : F.IsTP) :
    (placeFam κ F).IsTP := by
  change ∑ i : F.Index, (liftI κ (F.op i))ᴴ * liftI κ (F.op i) = 1
  simp only [liftI_conjTranspose, ← liftI_mul κ.injective]
  rw [← liftI_sum]
  exact (congrArg (liftI κ) hF).trans (liftI_one _)

theorem map_placeFam_comp (F G : KrausFamily (C → ZMod 2) (C → ZMod 2)) :
    (placeFam κ (F.comp G)).map = (placeFam κ F).map ∘ₗ (placeFam κ G).map := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, ← KrausFamily.map_comp, KrausFamily.map_apply, KrausFamily.map_apply]
  refine sum_congr rfl fun (p : F.Index × G.Index) _ => ?_
  have h : (placeFam κ (F.comp G)).op p = ((placeFam κ F).comp (placeFam κ G)).op p :=
    liftI_mul κ.injective _ _
  rw [h]

/-- The noise on every qubit of `C`, placed. -/
theorem map_placeFam_pi (K : ι → KrausFamily (ZMod 2) (ZMod 2)) :
    (placeFam κ (KrausFamily.pi fun c => K (κ c))).map = (noiseOn K (univ.map κ)).map := by
  refine linearMap_ext_single fun x y => ?_
  rw [map_noiseOn, piMap_single, KrausFamily.map_apply]
  ext σ τ
  rw [Matrix.sum_apply, piKron_apply, ← prod_mul_prod_compl (univ.map κ), prod_map]
  have h1 : ∀ c, (if κ c ∈ univ.map κ then (K (κ c)).map else LinearMap.id) = (K (κ c)).map :=
    fun c => ite_eq_left (mem_map_of_mem κ (mem_univ c))
  have h2 : ∏ q ∈ (univ.map κ)ᶜ, (if q ∈ univ.map κ then (K q).map else LinearMap.id)
      (single (x q) (y q) 1) (σ q) (τ q) =
        if F2.EqOffRange κ σ x ∧ F2.EqOffRange κ τ y then 1 else 0 := by
    rw [prod_congr rfl fun q hq => by
      rw [ite_eq_right (mem_compl.1 hq), LinearMap.id_apply, single_apply], prod_boole]
    have hiff : (∀ q ∈ (univ.map κ)ᶜ, x q = σ q ∧ y q = τ q) ↔ F2.EqOffRange κ σ x ∧ F2.EqOffRange κ
        τ y := by
      refine ⟨fun h => ⟨fun q hq => ?_, fun q hq => ?_⟩, fun h q hq => ?_⟩
      · exact (h q (mem_compl.2 fun hm => by
          obtain ⟨c, -, hc⟩ := mem_map.1 hm
          exact hq c hc)).1.symm
      · exact (h q (mem_compl.2 fun hm => by
          obtain ⟨c, -, hc⟩ := mem_map.1 hm
          exact hq c hc)).2.symm
      · have hq' : ∀ c, κ c ≠ q := fun c hc =>
          mem_compl.1 hq (hc ▸ mem_map_of_mem κ (mem_univ c))
        exact ⟨(h.1 q hq').symm, (h.2 q hq').symm⟩
    by_cases h : F2.EqOffRange κ σ x ∧ F2.EqOffRange κ τ y
    · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.1 h)]
  have h3 : ∀ i : (KrausFamily.pi fun c => K (κ c)).Index,
      ((placeFam κ (KrausFamily.pi fun c => K (κ c))).op i * single x y 1 *
        ((placeFam κ (KrausFamily.pi fun c => K (κ c))).op i)ᴴ : QubitOp ι) σ τ =
      if F2.EqOffRange κ σ x ∧ F2.EqOffRange κ τ y then
        ((KrausFamily.pi fun c => K (κ c)).op i * single (x ∘ κ) (y ∘ κ) 1 *
          ((KrausFamily.pi fun c => K (κ c)).op i)ᴴ : QubitOp C) (σ ∘ κ) (τ ∘ κ) else 0 := by
    intro i
    have h4 : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (a b p q : n),
        (A * single a b (1 : ℂ) * Aᴴ) p q = A p a * star (A q b) := by
      intro n _ _ A a b p q
      rw [Matrix.mul_apply, sum_eq_single b (fun x _ hx => by
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]) fun h => absurd (mem_univ _) h,
        Matrix.mul_single_apply_same, mul_one, conjTranspose_apply]
    rw [h4, h4]
    change (if F2.EqOffRange κ σ x then _ else 0) * star (if F2.EqOffRange κ τ y then _ else 0) = _
    by_cases ha : F2.EqOffRange κ σ x <;> by_cases hb : F2.EqOffRange κ τ y <;> simp [ha, hb]
  rw [h2]
  refine (sum_congr rfl fun i _ => h3 i).trans ?_
  split_ifs
  · have h5 := congrFun (congrFun (KrausFamily.map_apply (KrausFamily.pi fun c => K (κ c))
      (single (x ∘ κ) (y ∘ κ) 1)) (σ ∘ κ)) (τ ∘ κ)
    rw [Matrix.sum_apply] at h5
    refine h5.symm.trans ?_
    rw [map_pi_eq_piMap, piMap_single, piKron_apply, mul_one]
    exact prod_congr rfl fun c _ => by rw [h1 c]; rfl
  · rw [mul_zero]
    exact sum_const_zero

/-- The register split into the qubits `κ c` and the others. -/
noncomputable def splitEquiv :
    (ι → ZMod 2) ≃ (C → ZMod 2) × ({q // ¬∃ c, κ c = q} → ZMod 2) where
  toFun σ := (σ ∘ κ, fun q => σ q)
  invFun p q := if h : ∃ c, κ c = q then p.1 h.choose else p.2 ⟨q, h⟩
  left_inv σ := by
    funext q
    dsimp only
    split_ifs with h
    · exact congrArg σ h.choose_spec
    · rfl
  right_inv p := by
    refine Prod.ext (funext fun c => ?_) (funext fun q => dite_eq_right q.property)
    have h : ∃ c', κ c' = κ c := ⟨c, rfl⟩
    exact (dite_eq_left h).trans (congrArg p.1 (κ.injective h.choose_spec))

omit [DecidableEq C] in
theorem liftI_eq_submatrix (M : Matrix (C → ZMod 2) (C → ZMod 2) ℂ) :
    liftI κ M = (M ⊗ₖ (1 : Matrix ({q // ¬∃ c, κ c = q} → ZMod 2) _ ℂ)).submatrix
      (splitEquiv κ) (splitEquiv κ) := by
  ext σ τ
  rw [submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  change (if F2.EqOffRange κ σ τ then M (σ ∘ κ) (τ ∘ κ) else 0) = M (σ ∘ κ) (τ ∘ κ) *
    if (fun q : {q // ¬∃ c, κ c = q} => σ q) = (fun q : {q // ¬∃ c, κ c = q} => τ q)
      then 1 else 0
  have h : F2.EqOffRange κ σ τ ↔ (fun q : {q // ¬∃ c, κ c = q} => σ q) =
      (fun q : {q // ¬∃ c, κ c = q} => τ q) :=
    ⟨fun h => funext fun q => h q fun c hc => q.property ⟨c, hc⟩,
      fun h q hq => congrFun h ⟨q, fun ⟨c, hc⟩ => hq c hc⟩⟩
  by_cases hO : F2.EqOffRange κ σ τ
  · rw [ite_eq_left hO, ite_eq_left (h.1 hO), mul_one]
  · rw [ite_eq_right hO, ite_eq_right fun h' => hO (h.2 h'), mul_zero]

theorem map_placeFam (F : KrausFamily (C → ZMod 2) (C → ZMod 2)) :
    (placeFam κ F).map = reindexConj (splitEquiv κ) (splitEquiv κ)
      (blockExtLin F.map ({q // ¬∃ c, κ c = q} → ZMod 2)) := by
  refine LinearMap.ext fun X => ?_
  rw [reindexConj_apply, blockExtLin_apply, ← KrausFamily.map_ampl, KrausFamily.map_apply,
    KrausFamily.map_apply]
  ext σ τ
  rw [Matrix.sum_apply, reindex_apply, submatrix_apply, Matrix.sum_apply]
  refine sum_congr rfl fun (i : F.Index) _ => ?_
  have h : (placeFam κ F).op i = ((F.ampl ({q // ¬∃ c, κ c = q} → ZMod 2)).op i).submatrix
      (splitEquiv κ) (splitEquiv κ) := liftI_eq_submatrix κ (F.op i)
  have hX : X = (reindex (splitEquiv κ) (splitEquiv κ) X).submatrix (splitEquiv κ)
      (splitEquiv κ) := by
    ext p q
    simp
  conv_lhs => rw [h, hX, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  rfl

/-- **Placing channels does not increase their distance.** -/
theorem diamondNorm_placeFam_sub_le (F G : KrausFamily (C → ZMod 2) (C → ZMod 2)) :
    diamondNorm ((placeFam κ F).map - (placeFam κ G).map) ≤ diamondNorm (F.map - G.map) := by
  have h : (placeFam κ F).map - (placeFam κ G).map = reindexConj (splitEquiv κ) (splitEquiv κ)
      (blockExtLin (F.map - G.map) ({q // ¬∃ c, κ c = q} → ZMod 2)) := by
    rw [map_placeFam, map_placeFam]
    refine LinearMap.ext fun X => ?_
    rw [LinearMap.sub_apply, reindexConj_apply, reindexConj_apply, reindexConj_apply,
      blockExtLin_apply, blockExtLin_apply, blockExtLin_apply, blockExt_sub_map]
    rfl
  rw [h]
  exact (diamondNorm_reindexConj_le _ _ _).trans (diamondNorm_blockExtLin_le _ _)

end Place

end NonUnitalQubit
