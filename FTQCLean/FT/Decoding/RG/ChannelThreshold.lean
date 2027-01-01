/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.LinkedSets
import FTQCLean.FT.Decoding.RG.Threshold
import FTQCLean.Stabilizer.CSS

/-!
# The renormalization group decoder corrects general noise channels

The decoder of S. Bravyi and J. Haah, arXiv:1112.3252, for topological codes, with an arbitrary
channel on every qubit, for example coherent rotations about any axes. In the source, and in
`FTQCLean/FT/Decoding/RG/Threshold.lean`, the noise is stochastic.

* `RGCode.exists_decoder`: the decoder as a function of the syndrome.
* `RGCode.exists_linked_of_fail`: a failure needs a linked set of `((Lt - 2) / 6) ^ log_6 3` errors.
* `css_channel_le`: **for CSS codes with topological order at scale `Lt` for both types of errors,
  the corrected state has trace distance at most
  `2 (exp (n (p / p₀) ^ (((Lt - 2) / 6) ^ log_6 3)) - 1)` to the encoded state**, which may be
  entangled with a reference system. This is the exponent for stochastic noise. The number of
  encoded qubits is arbitrary.
* `card_siteDist_le`: the count of qubits for codes on the periodic lattice. The cubic code of Haah
  is in `CubicChannel.lean`.

## Comparison

Z. Han et al., arXiv:2609.20537, Theorem 19, have general local channels for all codes with sparse
checks with a better exponent, for the minimum-weight decoder. The renormalization group decoder of
the source runs in polynomial time; this is not proved here. The syndromes have no errors in both
results.
-/

open Finset Matrix ClusterChannels LinkedSets

namespace RGDecoder

namespace RGCode

variable {ι κ X : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (C : RGCode ι κ X)

/-- **The decoder as a function of the syndrome.** -/
theorem exists_decoder : ∃ R : (κ → F2) → ι → F2, ∀ e, C.Decodes e (e + R (C.H e)) := by
  have key : ∀ p, ∃ R : (κ → F2) → ι → F2, ∀ e, C.Steps e p (e + R (C.H e)) := by
    intro p
    induction p with
    | zero => exact ⟨0, fun e => by rw [Pi.zero_apply, add_zero]; exact .zero⟩
    | succ p ih =>
      obtain ⟨R, hR⟩ := ih
      choose c hc using fun s : κ → F2 =>
        exists_isEC (C := C) (2 ^ p) (univ.filter ((s + C.H (R s)) · ≠ 0))
      refine ⟨fun s => R s + c s, fun e => ?_⟩
      have h1 := hc (C.H e)
      rw [← map_add] at h1
      have h2 := Steps.succ (hR e) h1
      rwa [add_assoc] at h2
  exact key _

/-- The distance of two sites: the smallest distance of checks near them. -/
def siteDist (x x' : X) : ℕ :=
  (C.nbr x ×ˢ C.nbr x').inf' ((C.nbr_nonempty x).product (C.nbr_nonempty x'))
    fun q => C.dist q.1 q.2

variable {C}

omit [DecidableEq ι] in
theorem siteDist_le_iff [DecidableEq ι] {C : RGCode ι κ X} {r : ℕ} {x x' : X} :
    C.siteDist x x' ≤ r ↔ C.near r x x' := by
  rw [siteDist, inf'_le_iff]
  constructor
  · rintro ⟨⟨c, c'⟩, h, h'⟩
    exact ⟨c, (mem_product.1 h).1, c', (mem_product.1 h).2, h'⟩
  · rintro ⟨c, hc, c', hc', h⟩
    exact ⟨(c, c'), mem_product.2 ⟨hc, hc'⟩, h⟩

theorem siteDist_comm (x x' : X) : C.siteDist x x' = C.siteDist x' x :=
  le_antisymm (siteDist_le_iff.2 (near_symm _ _ _ (siteDist_le_iff.1 le_rfl)))
    (siteDist_le_iff.2 (near_symm _ _ _ (siteDist_le_iff.1 le_rfl)))

/-- The distance at which sets of size `m` are linked. -/
def linkDist (m : ℕ) : ℕ := 4 * m ^ 2

theorem linkDist_mono : Monotone linkDist := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)

theorem linkDist_add_one_le (s : ℕ) : (linkDist s : ℝ) + 1 ≤ Real.exp ((4 : ℕ) * √s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [linkDist]
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : √(s : ℝ) ≤ Real.exp (√(s : ℝ) - 1) := by
    linarith [Real.add_one_le_exp (√(s : ℝ) - 1)]
  have h2 : (s : ℝ) ^ 2 = √(s : ℝ) ^ 4 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  have h3 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc (linkDist s : ℝ) + 1 ≤ 5 * (s : ℝ) ^ 2 := by
        have := one_le_pow₀ hs1 (n := 2)
        unfold linkDist; push_cast; linarith
    _ ≤ Real.exp 4 * Real.exp (√(s : ℝ) - 1) ^ 4 := by rw [h2]; gcongr
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring

theorem linked_of_hier [DecidableEq X] {T : Finset X} (h : Hier C.near T) :
    Linked C.siteDist linkDist T := by
  induction h with
  | single x => exact .single x
  | join _ _ hd hx hy h hr ihA ihB => exact .join ihA ihB hd hx hy ((siteDist_le_iff.2 h).trans hr)

/-- **A failure needs a large linked set of errors.** -/
theorem exists_linked_of_fail {e y : ι → F2} (h : C.Decodes e y) (hfail : y ∉ C.S) {Lt : ℕ}
    (h2 : 2 ≤ Lt) (hLt : Lt ≤ C.Lt) : ∃ T ⊆ univ.filter (e · ≠ 0),
      Linked (fun i i' => C.siteDist (C.loc i) (C.loc i')) linkDist T ∧
        ⌈(((Lt : ℝ) - 2) / 6) ^ Real.logb 6 3⌉₊ ≤ #T := by
  classical
  obtain ⟨T, hT, hH, hlt⟩ := exists_hier_of_fail h hfail
  obtain ⟨T', hT', -, hc, hl⟩ := (linked_of_hier hH).lift C.loc hT
  refine ⟨T', hT', hl, hc ▸ Nat.ceil_le.2 ?_⟩
  have h3 : (2 : ℝ) ≤ Lt := by exact_mod_cast h2
  have h4 : (Lt : ℝ) ≤ C.Lt := by exact_mod_cast hLt
  exact (lt_of_rgExp (div_nonneg (by linarith) (by norm_num)) (by linarith)).le

end RGCode

/-! ### CSS codes -/

variable {V ρX ρZ X J A : Type} [Fintype V] [DecidableEq V] [Fintype ρX] [DecidableEq ρX]
  [Fintype ρZ] [DecidableEq ρZ] [Fintype J] [Nonempty J] [Fintype A] [DecidableEq A]

/-- The decoder for both types of errors: `RX` finds `X` errors from the outcomes of the `Z` checks,
and `RZ` finds `Z` errors from the outcomes of the `X` checks. -/
def cssDecoder (RX : (ρZ → F2) → V → F2) (RZ : (ρX → F2) → V → F2) (s : ρX ⊕ ρZ → F2) :
    Symp V F2 := Symp.mk (RX fun k => s (.inr k)) (RZ fun k => s (.inl k))

/-- **The renormalization group decoder of a CSS code corrects general noise channels.** `RX`, `RZ`
are renormalization group decoders for the two types of errors, with topological order at scale
`Lt`. For both, at most `c (r + 1) ^ D` qubits are at distance at most `r` from a qubit. -/
theorem css_channel_le {HX : Matrix ρX V F2} {HZ : Matrix ρZ V F2} (h0 : HX * HZᵀ = 0)
    {CX : RGCode V ρZ X} {CZ : RGCode V ρX X} (hHX : ∀ x, CX.H x = HZ *ᵥ x)
    (hHZ : ∀ z, CZ.H z = HX *ᵥ z) (hSX : ∀ x ∈ CX.S, x ∈ (CSSCode.ofCheck HX HZ h0).C_X)
    (hSZ : ∀ z ∈ CZ.S, z ∈ (CSSCode.ofCheck HX HZ h0).C_Z)
    {RX : (ρZ → F2) → V → F2} (hRX : ∀ e, CX.Decodes e (e + RX (CX.H e)))
    {RZ : (ρX → F2) → V → F2} (hRZ : ∀ e, CZ.Decodes e (e + RZ (CZ.H e)))
    {Lt : ℕ} (h2 : 2 ≤ Lt) (hX : Lt ≤ CX.Lt) (hZ : Lt ≤ CZ.Lt) {c D : ℕ} (hc : 0 < c)
    (hbX : ∀ v r, #{v' | CX.siteDist (CX.loc v) (CX.loc v') ≤ r} ≤ c * (r + 1) ^ D)
    (hbZ : ∀ v r, #{v' | CZ.siteDist (CZ.loc v) (CZ.loc v') ≤ r} ≤ c * (r + 1) ^ D)
    {p : ℝ} (hp : 0 ≤ p) (hpp : p ≤ linkThreshold (2 * c) D 4) {K : V → J → Matrix F2 F2 ℂ}
    (hK : ∀ v, IsKrausFamily (K v)) (hKp : ∀ v, distToId (K v) ≤ p) {ψ : (V → F2) × A → ℂ}
    (hψ1 : star ψ ⬝ᵥ ψ = 1)
    (hψ : ∀ a, (fun x => ψ (x, a)) ∈ (CSSCode.ofCheck HX HZ h0).toStabCode.codeSpace) :
    traceDistance (vecMulVec ψ (star ψ))
      (corrected (CSSCode.checkGenerators HX HZ) (cssDecoder RX RZ) K ψ) ≤
        2 * (Real.exp (Fintype.card V * (p / linkThreshold (2 * c) D 4) ^
          ⌈(((Lt : ℝ) - 2) / 6) ^ Real.logb 6 3⌉₊) - 1) := by
  classical
  refine traceDistance_corrected_le_of_linked (CSSCode.ofCheck_isGeneratedBy HX HZ h0)
    (δ := fun v v' =>
      min (CX.siteDist (CX.loc v) (CX.loc v')) (CZ.siteDist (CZ.loc v) (CZ.loc v')))
    (g := RGCode.linkDist)
    (fun v v' => by rw [RGCode.siteDist_comm, RGCode.siteDist_comm (C := CZ)])
    RGCode.linkDist_mono (by positivity) (fun v r => ?_) RGCode.linkDist_add_one_le (fun e he => ?_)
    hp hpp hK hKp hψ1 hψ
  · have h1 : (univ.filter fun v' => min (CX.siteDist (CX.loc v) (CX.loc v'))
        (CZ.siteDist (CZ.loc v) (CZ.loc v')) ≤ r) ⊆
        (univ.filter fun v' => CX.siteDist (CX.loc v) (CX.loc v') ≤ r) ∪
          univ.filter fun v' => CZ.siteDist (CZ.loc v) (CZ.loc v') ≤ r := by
      intro v' hv'
      simpa [min_le_iff] using hv'
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    have h4 := hbX v r
    have h5 := hbZ v r
    calc _ ≤ c * (r + 1) ^ D + c * (r + 1) ^ D := by omega
      _ = _ := by ring
  · have hsyn : syn (CSSCode.checkGenerators HX HZ) e =
        Sum.elim (HX *ᵥ Symp.z e) (HZ *ᵥ Symp.x e) :=
      CSSCode.syndrome_checkGenerators HX HZ (GenPauli.ofSymp e)
    have hdec : cssDecoder RX RZ (syn (CSSCode.checkGenerators HX HZ) e) =
        Symp.mk (RX (CX.H (Symp.x e))) (RZ (CZ.H (Symp.z e))) := by
      rw [hsyn, hHX, hHZ]; rfl
    rw [hdec, CSSCode.mem_hat_toStabCode] at he
    by_cases hxf : Symp.x e + RX (CX.H (Symp.x e)) ∈ CX.S
    · have hzf : Symp.z e + RZ (CZ.H (Symp.z e)) ∉ CZ.S := fun h => he ⟨hSX _ hxf, hSZ _ h⟩
      obtain ⟨T, hT, hl, hn⟩ := RGCode.exists_linked_of_fail (hRZ _) hzf h2 hZ
      refine ⟨T, fun v hv => ?_, hl.mono fun _ _ => min_le_right _ _, hn⟩
      exact Symp.mem_support.2 (.inr (mem_filter.1 (hT hv)).2)
    · obtain ⟨T, hT, hl, hn⟩ := RGCode.exists_linked_of_fail (hRX _) hxf h2 hX
      refine ⟨T, fun v hv => ?_, hl.mono fun _ _ => min_le_left _ _, hn⟩
      exact Symp.mem_support.2 (.inl (mem_filter.1 (hT hv)).2)

/-- The number of qubits near a qubit, for codes on the periodic lattice with at most `b` qubits at
every site. -/
theorem card_siteDist_le {L D : ℕ} [NeZero L] {κ : Type} [Fintype κ] (T : TorusData L D V κ) {b : ℕ}
    (hb : ∀ x, #{i | T.loc i = x} ≤ b) (v : V) (r : ℕ) :
    #{v' | (torusCode T).siteDist ((torusCode T).loc v) ((torusCode T).loc v') ≤ r} ≤
      b * 5 ^ D * (r + 1) ^ D := by
  classical
  have h1 : #(univ.filter ((torusCode T).near (r + 1) (T.loc v))) ≤ 5 ^ D * (r + 1) ^ D := by
    have := card_near_le T (r := r + 1) (x := T.loc v) (Nat.succ_le_succ (Nat.zero_le r))
    exact_mod_cast this
  have h2 : (univ.filter fun v' => (torusCode T).siteDist ((torusCode T).loc v)
      ((torusCode T).loc v') ≤ r) ⊆ (univ.filter ((torusCode T).near (r + 1) (T.loc v))).biUnion
        fun x => univ.filter fun i => T.loc i = x := by
    intro v' hv'
    refine mem_biUnion.2 ⟨T.loc v', mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    exact RGCode.siteDist_le_iff.1 ((mem_filter.1 hv').2.trans (Nat.le_succ r))
  calc _ ≤ _ := card_le_card h2
    _ ≤ #(univ.filter ((torusCode T).near (r + 1) (T.loc v))) * b :=
        card_biUnion_le_card_mul _ _ _ fun x _ => hb x
    _ ≤ 5 ^ D * (r + 1) ^ D * b := Nat.mul_le_mul_right _ h1
    _ = _ := by ring

end RGDecoder
