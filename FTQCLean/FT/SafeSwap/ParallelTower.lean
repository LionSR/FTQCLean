/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalCP.ParallelTower
import FTQCLean.FT.SafeSwap.GatePlacement
import FTQCLean.FT.SafeSwap.Word

/-!
# Words local on a line, run in parallel with safe SWAPs at every level

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 15.2.2 and 15.2.3 with
Theorem 10.4. A Clifford + `T` word of `D` time steps on a line of `q` qubits, its `CNOT`s on qubits
at most `h` places apart and not crossing in one step (`FProg.LineWord`), whose register is read at
the end. Its program with the factories is a circuit in cells of wires
(`FProg.inWindows_wordProg`), so all gates of one step run at the same time, their qubits moved by
safe SWAPs on disjoint groups of columns. The level `0` has

`B (15 ^ r) ^ 7 (h + 1) ^ 2 q (D + 1)`

locations, linear in the number `q D` of the locations of the word, every qubit counted at every
step; the program run one location at a time (`FProg.safeW`) gives its fourth power.

## Main definitions

* `HilbertMB.MemTower.FProg.LineWord`: a word in time steps local on a line.
* `HilbertMB.MemTower.FProg.LineWord.prog`: its program on the wires.
* `HilbertMB.MemTower.FProg.LineWord.ft`: **its fault-tolerant circuit**.

## Main statements

* `HilbertMB.MemTower.FProg.LineWord.isLines_ft`: it is a circuit on two lines with
  nearest-neighbour `CNOT`s.
* `HilbertMB.MemTower.FProg.exists_sharpClose_lineWord`: **the choice of the rounds and the level**.
-/

open Finset

namespace HilbertMB

namespace MemTower

universe w

namespace QSpec

instance neZero_wires {Q : Type} [Fintype Q] [Nonempty Q] (ω : Q → ℕ) :
    NeZero #(univ.image ω) :=
  ⟨(card_pos.2 (univ_nonempty.image ω)).ne'⟩

instance nonempty_wires {Q : Type} [Fintype Q] [Nonempty Q] (ω : Q → ℕ) : Nonempty (Wires ω) :=
  ⟨toWire ω (Classical.arbitrary Q)⟩

end QSpec

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC QHam CRec Geometry

/-! ### The last step of the program -/

section Steps

variable {Out : Type} {A : FCircuit Out}

/-- The first step of a qubit is at most a bound of all steps. -/
theorem firstT_le {θ : A.C.L → ℕ} {M : ℕ} (hθ : ∀ l, θ l ≤ M) (q : A.C.Q) :
    firstT θ A.C.prog q ≤ M := by
  by_cases h : ∃ x ∈ A.C.prog, q ∈ x.2.supp
  · obtain ⟨x, hx, hq⟩ := h
    obtain ⟨⟨x₀, -, -, e⟩, -⟩ := firstT_spec θ hx hq
    exact e ▸ hθ _
  · push Not at h
    have he : (A.C.prog.filter fun x => decide (q ∈ x.2.supp)) = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by simpa using h x hx
    unfold firstT
    rw [he]
    exact Nat.zero_le _

/-- **The steps of the program** for a schedule of the circuit with steps up to `M`. -/
theorem progSt_le {J : Finset A.C.Q} {θ : A.C.L → ℕ} {M : ℕ} (hθ : ∀ l, θ l ≤ M)
    {p : QK (UQ A) × ℕ} (hp : p ∈ progSt A J θ) : p.2 ≤ 2 * M + 3 := by
  rw [progSt_eq] at hp
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
    or_false] at hp
  rcases hp with (⟨u, -, rfl⟩ | ⟨x, -, h⟩) | rfl | rfl
  · rcases u with q | _ | l
    · have := firstT_le hθ q
      change 2 * _ + 1 ≤ _
      omega
    · exact Nat.zero_le _
    · have := hθ l
      change 2 * θ l + 1 ≤ _
      omega
  · have h1 := (mem_zip_trOp A θ h).2.1
    have := hθ x.1
    omega
  · change 1 ≤ _
    omega
  · change 2 ≤ _
    omega

end Steps

/-! ### Words local on a line -/

variable {ι : Type}

/-- **A word of `D` time steps local on a line** (Section 15.2.2), the qubit `j` at the place `c j`:
the gates of one step act on disjoint qubits, the qubits of a `CNOT` are at most `h` places apart,
and the places between the qubits of two `CNOT`s of one step do not meet. -/
structure LineWord (c : ι → ℕ) (h D : ℕ) (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) : Prop where
  /-- The word is a word in time steps. -/
  sched : WSched gl.get σ
  /-- The word has `D` time steps. -/
  lt : ∀ i, σ i < D
  /-- The qubits are at distinct places. -/
  inj : Function.Injective c
  /-- The `CNOT`s are local. -/
  loc : WordLocal c h gl.get σ

variable [Fintype ι] {c : ι → ℕ} {h D : ℕ} {gl : List (RGate ι)} {σ : Fin gl.length → ℕ}

/-- **A word of `D` time steps on `q` qubits** has at most `q D` gates. -/
theorem LineWord.length_le (hg : LineWord c h D gl σ) : gl.length ≤ Fintype.card ι * D := by
  have key : Function.Injective fun i : Fin gl.length => (CRec.gbase (gl.get i), (⟨σ i, hg.lt i⟩ :
      Fin D)) := by
    intro i i' e
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    have h2 : σ i = σ i' := Fin.mk.inj_iff.1 h2
    have hm := gbase_mem (gl.get i)
    have hm' := gbase_mem (gl.get i')
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hg.sched i i' hlt h2.ge hm (h1 ▸ hm')
    · exact hg.sched i' i hlt h2.le hm' (h1 ▸ hm)
  simpa using Fintype.card_le_of_injective _ key

variable [DecidableEq ι]

/-- The steps of the circuit of a word of `D` time steps. -/
theorem gLab_le (hσ : ∀ i, σ i < D) (r : ℕ) (l : (gword gl r).C.L) :
    gLab gl σ r l ≤ 3 * D + 245 * r := by
  rcases l with ⟨i, l⟩ | i | (j | i) | ⟨i, jj⟩
  · have := hσ i.val
    have := facTime_lt r l
    change 3 * σ i.val + facTime r l ≤ _
    omega
  · have := hσ i.val
    change 245 * r + 3 * σ i.val ≤ _
    omega
  · have : wfirst gl.get σ j ≤ D := by
      by_cases h : (gatesOn gl.get j).Nonempty
      · obtain ⟨i, hi⟩ := h
        exact (wfirst_le σ hi).trans (hσ i).le
      · simp only [wfirst, h, ↓reduceDIte]
        exact Nat.zero_le _
    change 245 * r + 3 * wfirst gl.get σ j ≤ _
    omega
  · have := hσ i.val
    change 245 * r + 3 * σ i.val ≤ _
    omega
  · have := hσ i
    have := jj.isLt
    change 245 * r + 1 + 3 * σ i + jj.val ≤ _
    omega

/-- **The number of time steps of the program** of a word of `D` time steps in cells. -/
theorem gTime_lt (hσ : ∀ i, σ i < D) (r : ℕ) (j : Fin (lenG gl r + 2)) :
    gTime gl σ r j < 6 * D + 490 * r + 4 := by
  rcases QSpec.retime_eq_or (prog (gword gl r) (gLeaf gl r))
    (progTime (gword gl r) (gLeaf gl r) (gLab gl σ r))
      (unusedAt (gword gl r) (gateReset (plainW gl) noRead σ r)) j with ht | ⟨u, t, hu, -, -, -, ht⟩
  · have h1 := progSt_le (gLab_le hσ r) (mem_progSt (gword gl r) (gLeaf gl r) (gLab gl σ r) j)
    change gTime gl σ r j = _ at ht
    change progTime (gword gl r) (gLeaf gl r) (gLab gl σ r) j ≤ _ at h1
    omega
  · change gTime gl σ r j = _ at ht
    rcases u with q | o
    · simp only [unusedAt, Sum.elim_inl] at hu
      split_ifs at hu
      change Sum.elim _ _ (qplace (plainW gl) r q) = _ at hu
      rcases hz : qplace (plainW gl) r q with z | ⟨i, z⟩ <;> rw [hz] at hu
      · exact absurd hu.symm (Option.some_ne_none t)
      · have := hσ i
        have h2 : 6 * σ i + 1 = t := Option.some_injective _ hu
        omega
    · exact absurd hu.symm (Option.some_ne_none t)

/-! ### The program on the wires -/

variable (gl σ c)

/-- The wire of a qubit of the program of a word on a line. -/
noncomputable abbrev lineWire (r : ℕ) : GQ gl r → ℕ := fun u =>
  cellW 1 r * gCell gl r c u + (gOff gl σ r (fun _ => (0 : Fin 1)) u).val

/-- The steps of the program of a word on a line, stretched to one slot per wire of a cell. -/
noncomputable abbrev lineSteps (r : ℕ) : Fin (lenG gl r + 2) → ℕ :=
  (wordProg gl r).wireTime (gTime gl σ r) (gCell gl r c) (gOff gl σ r fun _ => (0 : Fin 1))

variable {gl σ c}

/-- The program of a word local on a line is a circuit in cells of wires. -/
theorem LineWord.inWindows (hg : LineWord c h D gl σ) (r : ℕ) :
    (wordProg gl r).InWindows (gTime gl σ r) (gCell gl r c) (gOff gl σ r fun _ => (0 : Fin 1)) h
      (winLo gl σ r) (winHi gl σ r) :=
  inWindows_wordProg hg.sched (fun _ _ e => hg.inj (Prod.mk.inj e).1) hg.loc r

/-- **The program of a word local on a line, on its wires**: the wires of the ancillas, the
factories and the records serve the gates of one step after another. -/
noncomputable def LineWord.prog (hg : LineWord c h D gl σ) (r : ℕ) :
    QSpec (QSpec.Wires (lineWire c gl σ r)) (lenG gl r) (ι → F2) :=
  (wordProg gl r).wired (lineSteps c gl σ r) (lineWire c gl σ r)
    ((hg.inWindows r).windows.valid (resetFirst_wordProg gl r) (hg.inWindows r).isSched)

theorem LineWord.resetFirst_prog (hg : LineWord c h D gl σ) (r : ℕ) : (hg.prog r).ResetFirst :=
  QSpec.resetFirst_wired (resetFirst_wordProg gl r) (hg.inWindows r).isSched

/-- **The program on the wires under coherent faults**: the bounds of `FProg.sharpClose_wordProg`.
-/
theorem LineWord.sharpClose_prog (hg : LineWord c h D gl σ) (r : ℕ) {a ω : ℝ} (ha : 0 ≤ a)
    (hω : 0 ≤ ω) : QSpec.SharpClose.{w} (hg.prog r)
      (fun j => if (hg.prog r).injKind j = true then ω else a) (wordLaw gl)
        ((1 + a) ^ (lenG gl r + 2) * (1 + malCost r ω) ^ gl.length - 1) := by
  have hreg : ∀ i u, lineWire c gl σ r u = lineWire c gl σ r (gReg gl r i) → u = gReg gl r i := by
    intro i u he
    by_contra hne
    have hsup : ∀ j, gTime gl σ r j ≤ univ.sup (gTime gl σ r) := fun j => le_sup (mem_univ j)
    have hlo : winLo gl σ r (gReg gl r i) = 0 := rfl
    have hhi : winHi gl σ r (gReg gl r i) = univ.sup (gTime gl σ r) := rfl
    obtain ⟨j, hj, -⟩ := resetFirst_wordProg gl r u
    have hu : u ∈ (wordProg gl r).blk j := by
      rcases hj with hj | hj <;> simp [QSpec.blk, hj, QK.supp, QK.op, QOp.supp]
    have h1 := ((hg.inWindows r).win.use j u hu).1
    have h2 := hsup j
    rcases (hg.inWindows r).win.sep u (gReg gl r i) hne he with h3 | h3 <;> omega
  have h := (hg.inWindows r).windows.sharpClose (resetFirst_wordProg gl r)
    (hg.inWindows r).isSched rfl (reg := gReg gl r) (fun _ _ => rfl) (φ := wordVec gl)
    (sum_norm_wordVec_sq gl) hreg (gReg_injective gl r)
    (fun Φ hΦ => (confined_wordProg gl r hΦ).runsIn) (ρ := fun b => if b = true then ω else a)
    (by rintro (_ | _) <;> simpa) (ampLE_wordProg.{w} gl r ha hω)
  rw [show wordLaw gl = fun x => ‖wordVec gl x‖ ^ 2 from
    funext fun x => (norm_wordVec_sq gl x).symm]
  exact h

/-! ### The fault-tolerant circuit -/

variable {Adj : ℕ × Bool → ℕ × Bool → Prop} {s : SwapRule} {K : ℕ}

/-- The number of time steps of the program of a word of `D` steps. -/
noncomputable def lineDepth (D r : ℕ) : ℕ :=
  (cellW 1 r + 2) * (6 * D + 490 * r + 4)

omit [Fintype ι] [DecidableEq ι] in
theorem _root_.HilbertMB.MemTower.QSpec.stretch_lt {n s N : ℕ} {τ o : Fin (n + 2) → ℕ}
    (ho : ∀ j, o j < s) (hτ : ∀ j, τ j < N) (j : Fin (n + 2)) : QSpec.stretch s τ o j < s * N := by
  have h1 : s * (τ j + 1) ≤ s * N := Nat.mul_le_mul_left _ (hτ j)
  have := ho j
  rw [mul_add, mul_one] at h1
  unfold QSpec.stretch
  omega

/-- **The fault-tolerant circuit of a word local on a line, with safe SWAPs at every level**
(Section 15.2.2): the level `l` of the tower over the program of the word with `r` rounds of
distillation, all gates of a step at the same time. -/
noncomputable def LineWord.ft (hg : LineWord c h D gl σ) (hs : IsSwapRule Adj s K) (r l : ℕ) :
    SiteSpec (ℕ × Bool)
      (Fin (safeWidth #(univ.image (lineWire c gl σ r)) l) × Bool) (ι → F2) :=
  (hg.prog r).safeRouted (σ := lineSteps c gl σ r ∘ Tuple.sort (lineSteps c gl σ r))
    (Tuple.monotone_sort _) hs (QSpec.wireCol _) (cellW 1 r * (h + 1)) (lineDepth D r) l

/-- **The program on the wires can be run with safe SWAPs in parallel.** -/
theorem LineWord.isRoutable_prog (hg : LineWord c h D gl σ) (r : ℕ) :
    (hg.prog r).IsRoutable (lineSteps c gl σ r ∘ Tuple.sort (lineSteps c gl σ r))
      (QSpec.wireCol _) (cellW 1 r * (h + 1)) :=
  (hg.inWindows r).isRoutable _

/-- **The fault-tolerant circuit of a word local on a line is a circuit on two lines** with
nearest-neighbour `CNOT`s. -/
theorem LineWord.isLines_ft (hg : LineWord c h D gl σ) (hs : IsSwapRule Adj s K) (r l : ℕ) :
    IsLines Adj (hg.ft hs r l)
      (safeSteps K (1 + safeLen K (cellW 1 r * (h + 1)) * lineDepth D r) l) :=
  (hg.isRoutable_prog r).isLines_safeRouted _ hs _ l

/-- The number of the wires. -/
theorem card_lineWire_le (r : ℕ) :
    #(univ.image (lineWire c gl σ r)) ≤ cellW 1 r * (Fintype.card ι + 1) := by
  have hsub : univ.image (lineWire c gl σ r) ⊆
      (univ : Finset (Option ι × Fin (cellW 1 r))).image
        fun x => cellW 1 r * x.1.elim 0 c + x.2.val := by
    intro w hw
    obtain ⟨u, -, rfl⟩ := mem_image.1 hw
    refine mem_image.2 ⟨((gPlace gl r u).map (placeBase (plainW gl) r),
      gOff gl σ r (fun _ => (0 : Fin 1)) u),
      mem_univ _, ?_⟩
    have h1 : ((gPlace gl r u).map (placeBase (plainW gl) r)).elim 0 c = gCell gl r c u := by
      change _ = (gPlace gl r u).elim 0 fun z => c (placeBase (plainW gl) r z)
      cases gPlace gl r u <;> rfl
    dsimp only
    rw [h1]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, mul_comm]

/-- The constant of the size of the level `0`. -/
def lineC (K : ℕ) : ℕ := 48000 * 2400 ^ 3 * (K + 1)

/-- **The locations charged to the locations of the program, and the size of the level `0`**: with
`X = B (15 ^ r) ^ 7 (h + 1) ^ 2 q (D + 1)`, at most `X ^ 2` and `X`. -/
theorem LineWord.base_le [Nonempty ι] (hg : LineWord c h D gl σ) (K r : ℕ) :
    safeM K (cellW 1 r * (h + 1)) (lineDepth D r) * (lenG gl r + 2) ≤
        (lineC K * (15 ^ r) ^ 7 * ((h + 1) ^ 2 * (Fintype.card ι * (D + 1)))) ^ 2 ∧
      (1 + safeLen K (cellW 1 r * (h + 1)) * lineDepth D r) *
          (2 * #(univ.image (lineWire c gl σ r))) ≤
        lineC K * (15 ^ r) ^ 7 * ((h + 1) ^ 2 * (Fintype.card ι * (D + 1))) := by
  have h1 := cellW_add_one_le one_pos r
  have h2 := card_lineWire_le (gl := gl) (σ := σ) (c := c) r
  have h3 : lenG gl r + 2 ≤ 56 * 15 ^ r * (Fintype.card ι * (D + 1)) := by
    refine (lenG_add_two_le gl r).trans ?_
    have h4 := hg.length_le
    have h5 := Fintype.card_pos (α := ι)
    have h6 : 1 ≤ 15 ^ r := Nat.one_le_pow _ _ (by norm_num)
    calc 56 * 15 ^ r * gl.length + 7 * Fintype.card ι + 3
        ≤ 56 * 15 ^ r * (Fintype.card ι * D) + 56 * 1 * Fintype.card ι := by
          have := Nat.mul_le_mul_left (56 * 15 ^ r) h4
          omega
      _ ≤ 56 * 15 ^ r * (Fintype.card ι * D) + 56 * 15 ^ r * Fintype.card ι := by gcongr
      _ = _ := by ring
  have hq := Fintype.card_pos (α := ι)
  have hr : r < 15 ^ r := Nat.lt_pow_self (by norm_num)
  rw [mul_one] at h1
  generalize Fintype.card ι = q at *
  generalize #(univ.image (lineWire c gl σ r)) = m at *
  generalize lenG gl r + 2 = N at *
  unfold safeM safeLen lineDepth lineC
  generalize cellW 1 r = v at *
  generalize 15 ^ r = x at *
  set W := 2400 * x ^ 2 with hW
  have hW1 : 1 ≤ W := by omega
  have hH : v * (h + 1) ≤ W * (h + 1) := Nat.mul_le_mul_right _ (by omega)
  have hL : 6 * K * (v * (h + 1)) + 1 ≤ 6 * (K + 1) * (W * (h + 1)) := by
    have := Nat.mul_le_mul_left (6 * K) hH
    have : 1 ≤ W * (h + 1) := Nat.mul_pos hW1 (Nat.succ_pos _)
    calc _ ≤ 6 * K * (W * (h + 1)) + 6 * (W * (h + 1)) := by omega
      _ = _ := by ring
  have hN : (v + 2) * (6 * D + 490 * r + 4) ≤ 1000 * (W * (x * (D + 1))) := by
    have h4 : 6 * D + 490 * r + 4 ≤ 500 * (x * (D + 1)) := by
      have : D ≤ x * D := Nat.le_mul_of_pos_left _ (by omega)
      rw [mul_add, mul_one]
      omega
    calc _ ≤ (2 * W) * (500 * (x * (D + 1))) := Nat.mul_le_mul (by omega) h4
      _ = _ := by ring
  have hY : 1 ≤ W * (x * (D + 1)) := Nat.mul_pos hW1 (Nat.mul_pos (by omega) (Nat.succ_pos _))
  constructor
  · have hM : (6 * K * (v * (h + 1)) + 1) * ((v + 2) * (6 * D + 490 * r + 4) + 1) *
        (4 * (v * (h + 1)) * 2) ≤ 96000 * 2400 ^ 3 * (K + 1) * x ^ 7 * ((h + 1) ^ 2 * (D + 1)) := by
      calc _ ≤ 6 * (K + 1) * (W * (h + 1)) * (2000 * (W * (x * (D + 1)))) *
            (4 * (W * (h + 1)) * 2) := by
            gcongr
            omega
        _ = _ := by rw [hW]; ring
    have hx : 1 ≤ x := by omega
    calc _ ≤ 96000 * 2400 ^ 3 * (K + 1) * x ^ 7 * ((h + 1) ^ 2 * (D + 1)) *
          (56 * x * (q * (D + 1))) := Nat.mul_le_mul hM h3
      _ = (48000 * 2400 ^ 3 * (K + 1) * x ^ 7 * ((h + 1) ^ 2 * (1 * (D + 1)))) *
          (112 * 1 * x ^ 1 * (1 * (q * (D + 1)))) := by ring
      _ ≤ (48000 * 2400 ^ 3 * (K + 1) * x ^ 7 * ((h + 1) ^ 2 * (q * (D + 1)))) *
          (48000 * 2400 ^ 3 * (K + 1) * x ^ 7 * ((h + 1) ^ 2 * (q * (D + 1)))) := by
          gcongr
          · exact hq
          · norm_num
          · omega
          · norm_num
          · exact Nat.one_le_pow _ _ (Nat.succ_pos _)
      _ = _ := by ring
  · calc _ ≤ (2 * (6 * (K + 1) * (W * (h + 1)) * (1000 * (W * (x * (D + 1)))))) *
          (2 * (W * (2 * q))) := by
          have h5 := Nat.mul_le_mul hL hN
          have h6 : 1 ≤ 6 * (K + 1) * (W * (h + 1)) * (1000 * (W * (x * (D + 1)))) :=
            Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos hW1 (Nat.succ_pos _))) (by omega)
          refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (h2.trans ?_))
          exact Nat.mul_le_mul (by omega) (by omega)
      _ = 48000 * 2400 ^ 3 * (K + 1) * x ^ 7 * ((h + 1) ^ 1 * (q * (D + 1))) := by
          rw [hW]
          ring
      _ ≤ _ := by
          gcongr
          · exact Nat.succ_pos _

/-- The size bound at a fixed fraction of the error. -/
theorem exists_polyBound_div {C a : ℝ} (hC : 0 ≤ C) (ha : 1 ≤ a) (A : ℕ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (T : ℕ) {ε : ℝ}, 0 < ε → polyBound C A T (ε / a) ≤ polyBound C' A T ε := by
  obtain ⟨C', h0, h⟩ := exists_routedBound_div hC ha 1 A
  exact ⟨C', h0, fun T {ε} hε => by simpa only [routedBound, polyBound, pow_one] using h T hε⟩

/-- **The choice of the rounds and the level** (Theorem 10.4 with Sections 13.4 and 15.2.3) for
words local on a line: there is a constant `C` such that for every word of `D` time steps on
`q ≥ 1` qubits of a line, its `CNOT`s on qubits at most `h` places apart and not crossing in one
step, and every `ε > 0` there are `r` and `l` for which the circuit `LineWord.ft` has at most
`C V log (2 + V / ε) ^ 57` locations, `V = (h + 1) ^ 2 q (D + 1)`, and, when `ε < 1`, its good fault
paths have the outcome law of the word and its bad ones the total amplitude `ε` at the rate
`safeThreshold K` of every location. -/
theorem exists_sharpClose_lineWord (hs : IsSwapRule Adj s K) (ha : safeF K ≤ 2 ^ 29) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {c : ι → ℕ} {h D : ℕ}
      {gl : List (RGate ι)} {σ : Fin gl.length → ℕ} (hg : LineWord c h D gl σ) {ε : ℝ}, 0 < ε →
        ∃ r l : ℕ, (ε < 1 → QSpec.SharpClose.{w} (hg.ft hs r l).spec (fun _ => safeThreshold K)
          (wordLaw gl) ε) ∧ (((hg.ft hs r l).n + 2 : ℕ) : ℝ) ≤
            polyBound C 57 ((h + 1) ^ 2 * (Fintype.card ι * (D + 1))) ε := by
  have hC := safeC_pos K
  obtain ⟨hb1, hb2⟩ := safeC_bounds K
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have hJ1 := one_le_safeJ K
  have hC1 : 1 ≤ 20 * safeC K := by linarith
  have hF1 : (1 : ℝ) ≤ safeF K := Nat.one_le_cast.2 (Nat.mul_pos (Nat.succ_pos _) (by norm_num))
  have hB : (1 : ℝ) ≤ lineC K := Nat.one_le_cast.2 (Nat.mul_pos (by norm_num) (Nat.succ_pos _))
  obtain ⟨C₁, hC₁, h₁⟩ := exists_rl_powBound (C := safeC K) (J := 2 * (2 * safeJ K))
    (B := lineC K) (F := safeF K) (a := 29) (e := 7) (by linarith) (by linarith) hB hF1
    (by linarith) (by exact_mod_cast ha)
  obtain ⟨C, hC0, h₂⟩ := exists_polyBound_div hC₁ hC1 57
  refine ⟨C, hC0, fun {ι} _ _ _ {c h D gl σ} hg {ε} hε => ?_⟩
  have hp0 := safeThreshold_pos K
  have hCp := safeC_mul_safeThreshold K
  have hJp := safeJ_mul_safeThreshold_le K
  have hε₁ : 0 < ε / (20 * safeC K) := by positivity
  have hV : gl.length + 1 ≤ (h + 1) ^ 2 * (Fintype.card ι * (D + 1)) := by
    have h3 := hg.length_le
    have h4 := Fintype.card_pos (α := ι)
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    rw [mul_add, mul_one]
    omega
  obtain ⟨r, l, herr, hsize⟩ := h₁ hp0.le hCp.le gl.length _ hV hε₁
  obtain ⟨hB1, hB2⟩ := hg.base_le K r
  refine ⟨r, l, fun h1 => ?_, ?_⟩
  · set p := safeThreshold K with hp
    have hy0 : 0 ≤ 1 / safeC K * (safeC K * p) ^ 2 ^ l := by positivity
    have hω0 : 0 ≤ 2 * safeJ K * p := by positivity
    have hmal : gl.length * malCost r (2 * safeJ K * p) ≤ _ :=
      mul_malCost_le r gl.length hω0 (by linarith)
    have herr' := herr ((div_le_self hε.le hC1).trans_lt h1)
    have hsqrt := Real.sqrt_nonneg (gl.length *
      (105 ^ (2 ^ r - 1) * (2 * (2 * safeJ K) * p) ^ 2 ^ r))
    have hDy := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hB1) hy0
    push_cast at hDy herr'
    have hsum : ((safeM K (cellW 1 r * (h + 1)) (lineDepth D r) * (lenG gl r + 2) : ℕ) : ℝ) *
        (1 / safeC K * (safeC K * p) ^ 2 ^ l) + gl.length * malCost r (2 * safeJ K * p) ≤
          ε / (20 * safeC K) := by
      push_cast
      linarith
    exact QSpec.SharpClose.safeRouted (hg.isRoutable_prog r) _ (fun j => QSpec.stretch_lt
      (QSpec.wireSlot_lt _ _ _) (gTime_lt hg.lt r) _) (hg.resetFirst_prog r) hs hp0.le hCp.le
      (by linarith) l (sharpClose_safeStep (hg.sharpClose_prog.{w} r) hε h1 hy0 hsum)
  · refine le_trans ?_ (hsize.trans (h₂ _ hε))
    have h3 := ((hg.isRoutable_prog r).size_safeRouted_le (Tuple.monotone_sort _) hs
      (lineDepth D r) l).trans (Nat.mul_le_mul_left _ hB2)
    exact_mod_cast h3

end FProg

end MemTower

end HilbertMB
