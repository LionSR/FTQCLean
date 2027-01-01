/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Schedules.LocationCircuit
import FTQCLean.Codes.Quantum.Transversal.CodeSwitching

/-!
# Fault-tolerant code switching with flagged gauge measurements

The switch from a CSS code `A` to a CSS code `B` by gauge fixing
(`FTQCLean.Codes.Quantum.Transversal.CodeSwitching`) measures the `X`-gauges `g_j = X^{a_j}` one
after another and applies the partner `h_j = Z^{b_j}` when the outcome is `-1`. In the Pauli-frame
model the outcome of `g_j` is random, the reported bit is relative to it, and a wrong bit leaves
the error `h_j`. Measuring the gauges with flagged circuits (`PauliFrame.LocationFlagGadget`) makes
the switch fault tolerant for distance-three codes: with `r` input errors and `s` faults,
`r + s ≤ 1`, the output differs from the input error by a measured gauge, a combination of the
`h_j`, and an error `g` of weight at most one, or, if gauge `j` raised its flag, an error of its
flagged set (`PauliFrame.switchTraj_analysis`). If the flagged errors are distinguished by the
stabilizers of `B`, a decoder of `B` that knows the flags corrects the output
(`PauliFrame.flagSwitch_decodes`).

The instance switches from the `[[15, 1, 3]]` Reed-Muller code to the self-dual code
`QRM15Switch.faceCode` with the Chao-Reichardt flagged circuits of the three weight-four gauges
(`QRM15Switch.flagSwitch_decodes`).

Source: F. Butt, S. Heußen, M. Rispler and M. Müller, *Fault-tolerant code switching protocols
for near-term quantum processors*, PRX Quantum 5, 020345 (2024); R. Chao and B. W. Reichardt,
*Quantum error correction with only two extra qubits*, Phys. Rev. Lett. 121, 050502 (2018).

## Main definitions

* `PauliFrame.switchTraj`: the data frames of the switch.
* `PauliFrame.switchFaults`: the number of faults of the switch.
* `PauliFrame.gaugeSpan`: the span of the measured gauges and of their partners.

## Main statements

* `PauliFrame.switchTraj_analysis`: the output of the switch with at most one fault.
* `PauliFrame.flagSwitch_decodes`: two branches with the same flags and the same syndromes in
  `B` differ by a stabilizer of `B`.
* `QRM15Switch.flagSwitch_decodes`: the flagged switch from `QRM15` to `faceCode` is fault
  tolerant.
-/

open Finset

namespace PauliFrame

section Switch

variable {ι : Type*} [Fintype ι] {Ψ : ℕ → Type*}

/-- The data frames of the switch: step `j` measures gauge `j` with the gadget `G j` in branch
`ψ j` and applies the partner `h j` when the reported bit is `1`. -/
def switchTraj (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (h : ℕ → Symp ι F2) (e : Symp ι F2)
    (ψ : (j : ℕ) → Ψ j) : ℕ → Symp ι F2
  | 0 => e
  | j + 1 => (G j).out (switchTraj G h e ψ j) (ψ j) +
      (G j).bit (switchTraj G h e ψ j) (ψ j) • h j

/-- The number of faults of the first `m` gauge measurements. -/
def switchFaults (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (ψ : (j : ℕ) → Ψ j) (m : ℕ) : ℕ :=
  ∑ j ∈ range m, (G j).faults (ψ j)

/-- The span of the first `m` measured gauges `M j` and of their partners `h j`. -/
def gaugeSpan (M h : ℕ → Symp ι F2) (m : ℕ) : Submodule F2 (Symp ι F2) :=
  Submodule.span F2 {u | ∃ j < m, u = M j ∨ u = h j}

variable {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)} {M h : ℕ → Symp ι F2} {H : ℕ → Set (Symp ι F2)}
  {e : Symp ι F2} {ψ : (j : ℕ) → Ψ j}

omit [Fintype ι] in
theorem gaugeSpan_mono {m m' : ℕ} (hm : m ≤ m') : gaugeSpan M h m ≤ gaugeSpan M h m' :=
  Submodule.span_mono fun _ ⟨j, hj, hu⟩ => ⟨j, lt_of_lt_of_le hj hm, hu⟩

omit [Fintype ι] in
theorem step_mem_gaugeSpan {m : ℕ} {u : Symp ι F2} (hu : u ∈ gaugeSpan M h m) (a b : F2) :
    u + a • M m + b • h m ∈ gaugeSpan M h (m + 1) := by
  refine add_mem (add_mem (gaugeSpan_mono (Nat.le_succ m) hu) ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, Nat.lt_succ_self m, Or.inl rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, Nat.lt_succ_self m, Or.inr rfl⟩)

/-- Without faults the switch changes the data only by measured gauges and partners. -/
theorem switchTraj_clean (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) :
    ∀ m, (∀ j < m, (G j).faults (ψ j) = 0) → switchTraj G h e ψ m + e ∈ gaugeSpan M h m
  | 0, _ => by
    rw [switchTraj, F2.vec_add_self]
    exact Submodule.zero_mem _
  | m + 1, hc => by
    have ih := switchTraj_clean hG m fun j hj => hc j (Nat.lt_succ_of_lt hj)
    obtain ⟨⟨a, hout⟩, -, -⟩ := (hG m).clean (switchTraj G h e ψ m) (ψ m)
      (hc m (Nat.lt_succ_self m))
    rw [switchTraj, hout, show switchTraj G h e ψ m + a • M m + _ • h m + e =
      (switchTraj G h e ψ m + e) + a • M m + _ • h m by abel]
    exact step_mem_gaugeSpan ih _ _

/-- **The switch with at most one fault.** The output differs from the input error by an
element of `gaugeSpan` and an error `g`: of weight at most the number of faults if no gauge
measurement raised its flag, in the flagged set `H j` if measurement `j` did. -/
theorem switchTraj_analysis (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) :
    ∀ m, switchFaults G ψ m ≤ 1 → ∃ g, switchTraj G h e ψ m + e + g ∈ gaugeSpan M h m ∧
      ((∀ j < m, (G j).flag (ψ j) = 0) → Symp.weight g ≤ switchFaults G ψ m) ∧
      (∀ j < m, (G j).flag (ψ j) ≠ 0 → g ∈ H j)
  | 0, _ => ⟨0, by
      rw [switchTraj, add_zero, F2.vec_add_self]
      exact Submodule.zero_mem _, fun _ => by simp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | m + 1, hF => by
    rw [switchFaults, sum_range_succ] at hF
    by_cases h0 : (G m).faults (ψ m) = 0
    · obtain ⟨g, hg, hw, hH⟩ := switchTraj_analysis hG m (by rw [switchFaults]; omega)
      obtain ⟨⟨a, hout⟩, -, hflag⟩ := (hG m).clean (switchTraj G h e ψ m) (ψ m) h0
      refine ⟨g, ?_, fun hall => ?_, fun j hj hfj => ?_⟩
      · rw [switchTraj, hout, show switchTraj G h e ψ m + a • M m + _ • h m + e + g =
          (switchTraj G h e ψ m + e + g) + a • M m + _ • h m by abel]
        exact step_mem_gaugeSpan hg _ _
      · rw [switchFaults, sum_range_succ, h0, add_zero]
        exact hw fun j hj => hall j (Nat.lt_succ_of_lt hj)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hH j hj hfj
        · exact absurd hflag hfj
    · have hpre : ∀ j < m, (G j).faults (ψ j) = 0 := fun j hj =>
        (Finset.sum_eq_zero_iff.1 (by omega : ∑ j ∈ range m, (G j).faults (ψ j) = 0)) j
          (Finset.mem_range.2 hj)
      have hcl := switchTraj_clean (e := e) (h := h) hG m hpre
      obtain ⟨a, g, hout, hw, hH⟩ := (hG m).single (switchTraj G h e ψ m) (ψ m) (by omega)
      have hsum : ∑ j ∈ range m, (G j).faults (ψ j) = 0 :=
        Finset.sum_eq_zero fun j hj => hpre j (Finset.mem_range.1 hj)
      refine ⟨g, ?_, fun hall => ?_, fun j hj hfj => ?_⟩
      · rw [switchTraj, hout, show switchTraj G h e ψ m + a • M m + g + _ • h m + e + g =
          (switchTraj G h e ψ m + e) + a • M m + _ • h m + (g + g) by abel, F2.vec_add_self,
          add_zero]
        exact step_mem_gaugeSpan hcl _ _
      · rw [switchFaults, sum_range_succ, hsum, zero_add]
        exact hw (hall m (Nat.lt_succ_self m))
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact absurd ((hG j).clean 0 _ (hpre j hj)).2.2 hfj
        · exact hH hfj

/-- A raised flag needs a fault. -/
theorem faults_ne_zero_of_flag (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) {j : ℕ}
    (hf : (G j).flag (ψ j) ≠ 0) : (G j).faults (ψ j) ≠ 0 := fun h0 =>
  hf ((hG j).clean 0 (ψ j) h0).2.2

end Switch

/-! ### Switching between CSS codes -/

section CSS

variable {ι : Type*} [Fintype ι] {Ψ : ℕ → Type*}

omit [Fintype ι] in
/-- The `x` part of an element of `gaugeSpan` is a combination of the `a j`, its `z` part a
combination of the `b j`. -/
theorem mem_gaugeSpan_x_z {a b : ℕ → ι → F2} {m : ℕ} {u : Symp ι F2}
    (hu : u ∈ gaugeSpan (fun j => Symp.mk (a j) 0) (fun j => Symp.mk 0 (b j)) m) :
    Symp.x u ∈ Submodule.span F2 {x | ∃ j < m, a j = x} ∧
      Symp.z u ∈ Submodule.span F2 {z | ∃ j < m, b j = z} := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j, hj, rfl | rfl⟩ := hu
    · simp only [Symp.x_mk, Symp.z_mk]
      exact ⟨Submodule.subset_span ⟨j, hj, rfl⟩, Submodule.zero_mem _⟩
    · simp only [Symp.x_mk, Symp.z_mk]
      exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨j, hj, rfl⟩⟩
  | zero => simp
  | add u w _ _ hu hw => simpa only [map_add] using ⟨add_mem hu.1 hw.1, add_mem hu.2 hw.2⟩
  | smul c u _ hu =>
    simpa only [map_smul] using ⟨Submodule.smul_mem _ c hu.1, Submodule.smul_mem _ c hu.2⟩

variable {A B : CSSCode ι} {a b : ℕ → ι → F2} {m : ℕ}
  {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)} {H : ℕ → Set (Symp ι F2)}

omit [Fintype ι] in
theorem setOf_range_map_snd :
    {z | ∃ p ∈ (List.range m).map (fun j => (a j, b j)), p.2 = z} = {z | ∃ j < m, b j = z} := by
  ext z
  simp only [List.mem_map, List.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩

/-- The output of the switch from one branch: the error `e + g` and an element of
`gaugeSpan`. -/
private theorem switch_out (hG : ∀ j, (G j).IsFlagStep (Symp.mk (a j) 0) (H j))
    {e : Symp ι F2} {ψ : (j : ℕ) → Ψ j} (hF : switchFaults G ψ m ≤ 1) :
    ∃ g w, switchTraj G (fun j => Symp.mk 0 (b j)) e ψ m = e + g + w ∧
      w ∈ gaugeSpan (fun j => Symp.mk (a j) 0) (fun j => Symp.mk 0 (b j)) m ∧
      ((∀ j < m, (G j).flag (ψ j) = 0) → Symp.weight g ≤ switchFaults G ψ m) ∧
      (∀ j < m, (G j).flag (ψ j) ≠ 0 → g ∈ H j) := by
  obtain ⟨g, hg, hw, hH⟩ := switchTraj_analysis (h := fun j => Symp.mk 0 (b j)) (e := e) hG m hF
  refine ⟨g, _, ?_, hg, hw, hH⟩
  rw [show e + g + (switchTraj G (fun j => Symp.mk 0 (b j)) e ψ m + e + g) =
    switchTraj G (fun j => Symp.mk 0 (b j)) e ψ m + (e + e) + (g + g) by abel, F2.vec_add_self,
    F2.vec_add_self, add_zero, add_zero]

/-- **The flagged switch is fault tolerant.** Let `A` and `B` be related by gauge fixing with
the gauges `(a j, b j)`, `j < m`, measured by flagged gadgets, let the `Z`-distance of `A` and
the `X`-distance of `B` be at least three, and let the flagged errors of gauge `j` have
`Z`-parts of weight at most one and `X`-parts distinguished by the `Z`-stabilizers of `B`. Two
branches with at most one input error or fault in total, the same flags and the same syndromes
in `B` end in outputs that differ by a stabilizer of `B`: a decoder of `B` that knows the flags
corrects the output. -/
theorem flagSwitch_decodes
    (hfix : A.GaugeFixable B ((List.range m).map fun j => (a j, b j)))
    (hG : ∀ j, (G j).IsFlagStep (Symp.mk (a j) 0) (H j))
    (hA : A.ZDistGE 3) (hB : B.XDistGE 3)
    (hHz : ∀ j < m, ∀ g ∈ H j, hammingNorm (Symp.z g) ≤ 1)
    (hHx : ∀ j < m, ∀ g ∈ H j, ∀ g' ∈ H j,
      (∀ y ∈ B.C_Z, y ⬝ᵥ Symp.x g = y ⬝ᵥ Symp.x g') → Symp.x g + Symp.x g' ∈ B.C_X)
    {e e' : Symp ι F2} {ψ ψ' : (j : ℕ) → Ψ j}
    (hr : Symp.weight e + switchFaults G ψ m ≤ 1) (hr' : Symp.weight e' + switchFaults G ψ' m ≤ 1)
    (hflag : ∀ j < m, (G j).flag (ψ j) = (G j).flag (ψ' j))
    (hsynZ : ∀ y ∈ B.C_X, y ⬝ᵥ Symp.z (switchTraj G (fun j => Symp.mk 0 (b j)) e ψ m) =
      y ⬝ᵥ Symp.z (switchTraj G (fun j => Symp.mk 0 (b j)) e' ψ' m))
    (hsynX : ∀ y ∈ B.C_Z, y ⬝ᵥ Symp.x (switchTraj G (fun j => Symp.mk 0 (b j)) e ψ m) =
      y ⬝ᵥ Symp.x (switchTraj G (fun j => Symp.mk 0 (b j)) e' ψ' m)) :
    Symp.x (switchTraj G (fun j => Symp.mk 0 (b j)) e ψ m) +
        Symp.x (switchTraj G (fun j => Symp.mk 0 (b j)) e' ψ' m) ∈ B.C_X ∧
      Symp.z (switchTraj G (fun j => Symp.mk 0 (b j)) e ψ m) +
        Symp.z (switchTraj G (fun j => Symp.mk 0 (b j)) e' ψ' m) ∈ B.C_Z := by
  obtain ⟨g, w, hu, hw, hgw, hgH⟩ := switch_out (m := m) hG (e := e) (ψ := ψ) (by omega)
  obtain ⟨g', w', hu', hw', hgw', hgH'⟩ := switch_out (m := m) hG (e := e') (ψ := ψ')
    (by omega)
  rw [hu, hu'] at hsynZ hsynX ⊢
  obtain ⟨hwx, hwz⟩ := mem_gaugeSpan_x_z hw
  obtain ⟨hwx', hwz'⟩ := mem_gaugeSpan_x_z hw'
  rw [← setOf_range_map_snd (a := a)] at hwz hwz'
  have hspanX : Submodule.span F2 {x | ∃ j < m, a j = x} ≤ B.C_X :=
    Submodule.span_le.2 (by
      rintro _ ⟨j, hj, rfl⟩
      exact hfix.fst_mem (a j, b j) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
  have hBx := hspanX hwx
  have hBx' := hspanX hwx'
  -- the error parts `e + g`, `e' + g'`: either both unflagged of weight at most one, or both
  -- flagged by the same gauge with `e = e' = 0`
  have key : (hammingNorm (Symp.z (e + g)) ≤ 1 ∧ hammingNorm (Symp.z (e' + g')) ≤ 1) ∧
      Symp.x (e + g) + Symp.x (e' + g') ∈ B.C_X := by
    have hsx : ∀ y ∈ B.C_Z, y ⬝ᵥ Symp.x (e + g) = y ⬝ᵥ Symp.x (e' + g') := fun y hy => by
      have h1 := hsynX y hy
      simp only [map_add, dotProduct_add, B.dotProduct_eq_zero' hBx hy,
        B.dotProduct_eq_zero' hBx' hy, add_zero] at h1
      simpa only [map_add, dotProduct_add] using h1
    by_cases hall : ∀ j < m, (G j).flag (ψ j) = 0
    · have hall' : ∀ j < m, (G j).flag (ψ' j) = 0 := fun j hj => (hflag j hj) ▸ hall j hj
      have hw1 : Symp.weight (e + g) ≤ 1 :=
        (Symp.weight_add_le e g).trans (by have := hgw hall; omega)
      have hw1' : Symp.weight (e' + g') ≤ 1 :=
        (Symp.weight_add_le e' g').trans (by have := hgw' hall'; omega)
      refine ⟨⟨(Symp.hammingNorm_z_le_weight _).trans hw1,
        (Symp.hammingNorm_z_le_weight _).trans hw1'⟩,
        hB _ ?_ ?_⟩
      · refine LinearCode.mem_dual.2 fun y hy => ?_
        rw [dotProduct_add, hsx y hy, CharTwo.add_self_eq_zero]
      · have := hammingNorm_add_le (Symp.x (e + g)) (Symp.x (e' + g'))
        have := (Symp.hammingNorm_x_le_weight (e + g)).trans hw1
        have := (Symp.hammingNorm_x_le_weight (e' + g')).trans hw1'
        omega
    · push Not at hall
      obtain ⟨j, hj, hfj⟩ := hall
      have hfj' : (G j).flag (ψ' j) ≠ 0 := hflag j hj ▸ hfj
      have he0 : ∀ (e₀ : Symp ι F2) (ψ₀ : (j : ℕ) → Ψ j), (G j).flag (ψ₀ j) ≠ 0 →
          Symp.weight e₀ + switchFaults G ψ₀ m ≤ 1 → e₀ = 0 := fun e₀ ψ₀ hf h1 => by
        have hne := faults_ne_zero_of_flag hG hf
        have hle : (G j).faults (ψ₀ j) ≤ switchFaults G ψ₀ m :=
          Finset.single_le_sum (f := fun j => (G j).faults (ψ₀ j)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 hj)
        exact Symp.weight_eq_zero.1 (by omega)
      rw [he0 e ψ hfj hr, he0 e' ψ' hfj' hr', zero_add, zero_add] at hsx ⊢
      exact ⟨⟨hHz j hj g (hgH j hj hfj), hHz j hj g' (hgH' j hj hfj')⟩,
        hHx j hj g (hgH j hj hfj) g' (hgH' j hj hfj') hsx⟩
  refine ⟨?_, ?_⟩
  · rw [map_add Symp.x (e + g) w, map_add Symp.x (e' + g') w',
      show Symp.x (e + g) + Symp.x w + (Symp.x (e' + g') + Symp.x w') =
        (Symp.x (e + g) + Symp.x (e' + g')) + (Symp.x w + Symp.x w') by abel]
    exact add_mem key.2 (add_mem hBx hBx')
  · rw [map_add Symp.z (e + g) w, map_add Symp.z (e' + g') w']
    refine hfix.add_mem_C_Z_of_syn_of_weight (t := 1) hA key.1.1 key.1.2 hwz hwz'
      fun y hy => ?_
    have h1 := hsynZ y hy
    rwa [map_add Symp.z (e + g) w, map_add Symp.z (e' + g') w'] at h1

end CSS

/-! ### Flagged circuits of `X`-type gauges -/

section XCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

omit [Fintype ι] in
theorem z_push_mask_ctrlX (pos : Fin w → ι) (s : Fin w → F2) :
    Symp.z (push pos (mask s (Symp.mk 1 0))) = 0 := by
  funext i
  rw [z_push]
  exact Finset.sum_eq_zero fun k _ => by simp [mask]

omit [Fintype ι] in
theorem x_push_single1 (pos : Fin w → ι) (k : Fin w) (u v : F2) :
    Symp.x (push pos (single1 k u v)) = Symp.x (push pos (single1 k u 0)) := by
  funext i
  rw [x_push, x_push]
  rfl

namespace LocationFlagCircuit

variable (C : LocationFlagCircuit ι w)

/-- The `X`-parts of the flagged errors: none, the suffix after gate `0`, and for
`0 < k ≤ w - 2` the suffix after gate `k` with or without an `X` on the data qubit of gate
`k`. -/
def hookX : List (ι → F2) :=
  0 :: Symp.x (push C.pos (mask (tailPat _ 0) C.ctrl)) ::
    ((List.finRange w).filter fun k => 0 < k.val ∧ k.val ≤ w - 2).flatMap fun k =>
      [Symp.x (push C.pos (mask (tailPat _ k.val) C.ctrl) + push C.pos (single1 k 0 0)),
        Symp.x (push C.pos (mask (tailPat _ k.val) C.ctrl) + push C.pos (single1 k 1 0))]

omit [Fintype ι] in
theorem x_mem_hookX {g : Symp ι F2} (hg : g ∈ C.hookSet) : Symp.x g ∈ C.hookX := by
  rcases hg with rfl | rfl | ⟨k, u, v, hk0, hk, rfl⟩
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨k, List.mem_filter.2 ⟨List.mem_finRange k, by simp [hk0, hk]⟩, ?_⟩))
    rw [map_add, x_push_single1, ← map_add]
    rcases (by decide : ∀ c : F2, c = 0 ∨ c = 1) u with rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-- For an `X`-type operator the `Z`-parts of the flagged errors have weight at most one. -/
theorem hammingNorm_z_le_one_of_mem_hookSet (hC : C.ctrl = Symp.mk 1 0) {g : Symp ι F2}
    (hg : g ∈ C.hookSet) : hammingNorm (Symp.z g) ≤ 1 := by
  rcases hg with rfl | rfl | ⟨k, u, v, -, -, rfl⟩
  · simp
  · rw [hC, z_push_mask_ctrlX]
    simp
  · rw [map_add, hC, z_push_mask_ctrlX, zero_add]
    exact (Symp.hammingNorm_z_le_weight _).trans (C.weight_push_le_one k (single1_supp k u v))

omit [Fintype ι] in
theorem pauli_eq_mk_of_ctrlX (hC : C.ctrl = Symp.mk 1 0) :
    C.pauli = Symp.mk (Symp.x C.pauli) 0 := by
  apply Symp.ext_xz
  · rfl
  · funext i
    rw [Symp.z_mk, pauli, hC, z_push]
    exact Finset.sum_eq_zero fun k _ => by simp

end LocationFlagCircuit

end XCircuit

end PauliFrame

/-! ### The flagged switch from `QRM15` to `faceCode` -/

namespace QRM15Switch

open PauliFrame

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- The data qubits of the `X`-gauge `x₀ x₃`. -/
def pos₀ : Fin 4 → Q15 := ![⟨![1, 0, 0, 1], by decide⟩, ⟨![1, 1, 0, 1], by decide⟩,
  ⟨![1, 0, 1, 1], by decide⟩, ⟨![1, 1, 1, 1], by decide⟩]

/-- The data qubits of the `X`-gauge `x₁ x₃`. -/
def pos₁ : Fin 4 → Q15 := ![⟨![0, 1, 0, 1], by decide⟩, ⟨![1, 1, 0, 1], by decide⟩,
  ⟨![0, 1, 1, 1], by decide⟩, ⟨![1, 1, 1, 1], by decide⟩]

/-- The data qubits of the `X`-gauge `x₂ x₃`. -/
def pos₂ : Fin 4 → Q15 := ![⟨![0, 0, 1, 1], by decide⟩, ⟨![1, 0, 1, 1], by decide⟩,
  ⟨![0, 1, 1, 1], by decide⟩, ⟨![1, 1, 1, 1], by decide⟩]

/-- The flagged circuits of the three `X`-gauges. -/
def circ (j : ℕ) : LocationFlagCircuit Q15 4 :=
  if j = 0 then ⟨pos₀, by decide, Symp.mk 1 0⟩
  else if j = 1 then ⟨pos₁, by decide, Symp.mk 1 0⟩ else ⟨pos₂, by decide, Symp.mk 1 0⟩

theorem circ_ctrl (j : ℕ) : (circ j).ctrl = Symp.mk 1 0 := by
  unfold circ
  split_ifs <;> rfl

/-- The `X`-gauge vectors. -/
def gaugeA (j : ℕ) : Q15 → F2 := Symp.x (circ j).pauli

/-- The `Z`-gauge vectors. -/
def gaugeB (j : ℕ) : Q15 → F2 :=
  if j = 0 then puncturedMonomial {1, 2} else if j = 1 then puncturedMonomial {0, 2}
  else puncturedMonomial {0, 1}

theorem range_map_gauge : (List.range 3).map (fun j => (gaugeA j, gaugeB j)) = gaugeVecs := by
  decide +kernel

theorem isFlagStep_circ (j : ℕ) :
    (circ j).gadget.IsFlagStep (Symp.mk (gaugeA j) 0) (circ j).hookSet := by
  have h := (circ j).isFlagStep (by norm_num)
  rwa [(circ j).pauli_eq_mk_of_ctrlX (circ_ctrl j)] at h

theorem hookX_distinct₀ : ∀ u ∈ (circ 0).hookX, ∀ u' ∈ (circ 0).hookX,
    (∀ S ∈ faceSets, puncturedMonomial S ⬝ᵥ u = puncturedMonomial S ⬝ᵥ u') → u = u' := by
  decide +kernel

theorem hookX_distinct₁ : ∀ u ∈ (circ 1).hookX, ∀ u' ∈ (circ 1).hookX,
    (∀ S ∈ faceSets, puncturedMonomial S ⬝ᵥ u = puncturedMonomial S ⬝ᵥ u') → u = u' := by
  decide +kernel

theorem hookX_distinct₂ : ∀ u ∈ (circ 2).hookX, ∀ u' ∈ (circ 2).hookX,
    (∀ S ∈ faceSets, puncturedMonomial S ⬝ᵥ u = puncturedMonomial S ⬝ᵥ u') → u = u' := by
  decide +kernel

/-- **The flagged switch from `QRM15` to `faceCode` is fault tolerant.** The three weight-four
`X`-gauges are measured one after another with the Chao-Reichardt flagged circuits and the
partners `Z(x_j x_k)` correct the outcomes `-1`. Two branches with at most one input error or
fault in total, the same flags and the same syndromes in `faceCode` end in outputs that differ
by a stabilizer of `faceCode`. -/
theorem flagSwitch_decodes {e e' : Symp Q15 F2} {ψ ψ' : ℕ → FLoc 4 → LocFault}
    (hr : Symp.weight e + switchFaults (fun j => (circ j).gadget) ψ 3 ≤ 1)
    (hr' : Symp.weight e' + switchFaults (fun j => (circ j).gadget) ψ' 3 ≤ 1)
    (hflag : ∀ j < 3, (circ j).gadget.flag (ψ j) = (circ j).gadget.flag (ψ' j))
    (hsynZ : ∀ y ∈ faceCode.C_X,
      y ⬝ᵥ Symp.z (switchTraj (fun j => (circ j).gadget) (fun j => Symp.mk 0 (gaugeB j)) e ψ 3) =
        y ⬝ᵥ Symp.z (switchTraj (fun j => (circ j).gadget) (fun j => Symp.mk 0 (gaugeB j))
          e' ψ' 3))
    (hsynX : ∀ y ∈ faceCode.C_Z,
      y ⬝ᵥ Symp.x (switchTraj (fun j => (circ j).gadget) (fun j => Symp.mk 0 (gaugeB j)) e ψ 3) =
        y ⬝ᵥ Symp.x (switchTraj (fun j => (circ j).gadget) (fun j => Symp.mk 0 (gaugeB j))
          e' ψ' 3)) :
    Symp.x (switchTraj (fun j => (circ j).gadget) (fun j => Symp.mk 0 (gaugeB j)) e ψ 3) +
        Symp.x (switchTraj (fun j => (circ j).gadget) (fun j => Symp.mk 0 (gaugeB j))
          e' ψ' 3) ∈ faceCode.C_X ∧
      Symp.z (switchTraj (fun j => (circ j).gadget) (fun j => Symp.mk 0 (gaugeB j)) e ψ 3) +
        Symp.z (switchTraj (fun j => (circ j).gadget) (fun j => Symp.mk 0 (gaugeB j))
          e' ψ' 3) ∈ faceCode.C_Z := by
  refine PauliFrame.flagSwitch_decodes (A := QRM15) (Ψ := fun _ => FLoc 4 → LocFault)
    (range_map_gauge ▸ gaugeFixable) isFlagStep_circ QRM15.zDistGE_three xDistGE_faceCode
    (fun j _ g hg => (circ j).hammingNorm_z_le_one_of_mem_hookSet (circ_ctrl j) hg)
    (fun j hj g hg g' hg' hsyn => ?_) hr hr' hflag hsynZ hsynX
  have hgen : ∀ S ∈ faceSets,
      puncturedMonomial S ⬝ᵥ Symp.x g = puncturedMonomial S ⬝ᵥ Symp.x g' := fun S hS =>
    hsyn _ (Submodule.subset_span ⟨S, Finset.mem_coe.2 hS, rfl⟩)
  have hx := (circ j).x_mem_hookX hg
  have hx' := (circ j).x_mem_hookX hg'
  have heq : Symp.x g = Symp.x g' := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact hookX_distinct₀ _ hx _ hx' hgen
    · exact hookX_distinct₁ _ hx _ hx' hgen
    · exact hookX_distinct₂ _ hx _ hx' hgen
  rw [heq, F2.vec_add_self]
  exact Submodule.zero_mem _

end QRM15Switch
