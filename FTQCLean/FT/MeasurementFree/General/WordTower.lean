/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.CloseTower
import FTQCLean.FT.MeasurementFree.General.Measured.ToMeasurementFree
import FTQCLean.FT.Universal.Schedule.LinWord

/-!
# The tower over a circuit of a finite gate set, with its size (Theorem 10.4, Section 15.4.3)

Gottesman, Theorem 10.4 with Sections 15.1.1, 15.3.1, 15.8.3: a circuit of gates of a finite family
on `|0…0⟩` is approximated by a word of elementary gates, and the word is run by the tower in time
steps of a kit of gadgets without measurement. The circuit runs in time steps, the gates of a time
step on disjoint qubits (Definition 10.1). Gates that are in parallel in the circuit are in parallel
in the tower: the number of time steps of the tower is the number of time steps of the circuit times
a power of the logarithm of the size of the circuit divided by the accuracy, and so is the number of
wires for the number of qubits.

## Main statements

* `MeasKit.exists_wordTower`: **the tower over a circuit of a finite gate set**, close to the
  circuit for noise close to the ideal circuit, with an arbitrary initial state, and with the
  numbers of wires and time steps.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorems 10.4, 15.1, Sections 15.1.1, 15.3.1, 15.4.3, 15.8.3.
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad MagicRealize CRec MemTower.FProg

/-! ### The size of the circuit of a word -/

section Word

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The circuit of a word has at most two locations for every gate and every measurement.** -/
theorem length_awLocs_plainWord_le (gl : List (RGate Q)) :
    (awLocs (plainWord gl).get).length ≤ 2 * (gl.length + Fintype.card Q) := by
  have h1 : ∀ a ∈ plainWord gl, (alLocs a).length ≤ 2 := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hb
      cases g <;> simp [liftLet, alLocs, rgLocs, rmap]
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
      exact le_rfl
  have h2 : (plainWord gl).length = gl.length + Fintype.card Q := by
    rw [plainWord, measWord, List.length_append, List.length_map, List.length_map, List.length_map,
      length_toList, card_univ]
  rw [awLocs, List.length_flatMap, ← h2, mul_comm]
  refine (List.sum_le_length_nsmul _ 2 fun x hx => ?_).trans_eq ?_
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h1 _ (List.get_mem _ _)
  · rw [List.length_map, List.length_finRange, smul_eq_mul]

/-- The number of locations of the circuit of a word with its magic state injections. -/
theorem comp_wordMF_n_le (gl : List (RGate Q)) :
    (wordMF gl).comp.n + 2 ≤ 10 * (gl.length + Fintype.card Q + 1) := by
  have h1 : (wordMF gl).comp.n + 2 = ((awLocs (plainWord gl).get).length + 2) * 5 :=
    slotN_add_two _ 5
  have h2 := length_awLocs_plainWord_le gl
  omega

/-- The number of wires of the circuit of a word with its magic state injections. -/
theorem card_comp_wordMF_W (gl : List (RGate Q)) :
    Fintype.card (wordMF gl).comp.W = 6 * Fintype.card Q + 3 := by
  change Fintype.card ((Q ⊕ ((Empty ⊕ Q) ⊕ Unit)) × Fin 3) = _
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_empty, Fintype.card_unit,
    Fintype.card_fin]
  ring

/-- **The circuit of the word of a circuit in time steps, with its magic state injections**: ten
time steps for every time step of the word, `L` of which run a time step of the circuit, and ten for
the final measurements. -/
theorem exists_isSchedule_layerWord {G : Type} {κ : G → Type} [∀ g, Fintype (κ g)]
    {w : ∀ g, List (RGate (κ g))} {L : ℕ} {c : List (List (Σ g, κ g ↪ Q))}
    (hc : LayersDisj gFoot c) (hw : ∀ g, (w g).length ≤ L) :
    ∃ σ, IsSchedule (wordMF (layerWord w c)).comp.Ws.supp σ (2 * (c.length * L + 1) * 5) := by
  have h : ∀ i, layerSched w L c i < c.length * L := fun i => by
    obtain ⟨t, ht, x, -, j, hj, -, h, -⟩ := exists_of_layerWord w L c i
    have h1 := Nat.mul_le_mul_right L (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at h1
    have h2 := hj.trans_le (hw x.1)
    omega
  obtain ⟨σ, hσ⟩ := exists_isSchedule_wordMF h (wSched_layerSched hc hw)
  exact hσ.comp

end Word

/-! ### The logarithm of the size -/

/-- The logarithm of `2 + V / ε` is at least `1`. -/
theorem one_le_log_size {V ε : ℝ} (hV : 1 ≤ V) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ Real.log (2 + V / ε) := by
  have hVε : V ≤ V / ε := le_div_self (by linarith) hε hε1
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- A size of at most `2 V` and half the accuracy at most double the logarithm. -/
theorem log_half_le {n V ε : ℝ} (hn : 0 ≤ n) (hnV : n ≤ 2 * V) (hε : 0 < ε) :
    Real.log (2 + n / (ε / 2)) ≤ 2 * Real.log (2 + V / ε) := by
  have h1 : 0 ≤ V / ε := div_nonneg (by linarith) hε.le
  have h2 : n / (ε / 2) ≤ 4 * (V / ε) := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  calc _ ≤ Real.log ((2 + V / ε) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
    _ = _ := by rw [Real.log_pow, Nat.cast_ofNat]

/-- `N` further time steps, within a bound with a larger constant. -/
theorem add_le_size {K g c T V θ : ℝ} {N a : ℕ} (hK : 0 ≤ K) (hg : 1 ≤ g) (hc : 1 ≤ c)
    (hV : 1 ≤ V) (hθ : 1 ≤ θ) (hT : T ≤ c * (K * V * θ ^ a)) :
    T + N ≤ c * ((K * g + N) * V * θ ^ a) := by
  set y := V * θ ^ a with hy
  have h1 : 1 ≤ y := one_le_mul_of_one_le_of_one_le hV (one_le_pow₀ hθ)
  have h2 : (N : ℝ) * 1 ≤ N * (c * y) := mul_le_mul_of_nonneg_left
    (one_le_mul_of_one_le_of_one_le hc h1) (Nat.cast_nonneg N)
  have h3 : c * (K * y) * 1 ≤ c * (K * y) * g :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  calc T + N ≤ c * (K * y) * g + N * (c * y) := by
        rw [mul_assoc K, ← hy] at hT
        linarith
    _ = _ := by rw [hy]; ring

/-- **The logarithm of the size of a compiled circuit**: for a word of `m ≤ K V log (2 + V / ε) ^ 4`
gates there is a number `Λ` of the order of `log (2 + V / ε)` such that the size `10 (m + V)` is at
most `2 ^ Λ` and `ε ≥ 2 ^ -Λ`. -/
theorem exists_two_pow_ge {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {V m : ℕ} {ε : ℝ}, 1 ≤ V →
    0 < ε → ε ≤ 1 → (m : ℝ) ≤ K * V * Real.log (2 + V / ε) ^ 4 →
      ∃ Λ : ℕ, 10 * (m + V) ≤ 2 ^ Λ ∧ 1 ≤ min ε (1 / 2) * 2 ^ Λ ∧
        (Λ + 1 : ℝ) ≤ C * Real.log (2 + V / ε) := by
  set A : ℝ := 10 * K + 10 with hA
  have hA1 : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  refine ⟨2 * Real.log A + 14, by linarith, fun {V m ε} hV hε hε1 hm => ?_⟩
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have hVε : (V : ℝ) ≤ V / ε := le_div_self (by linarith) hε hε1
  have hθ1 := one_le_log_size hV1 hε hε1
  set q : ℝ := 2 + V / ε with hq
  have hq3 : 3 ≤ q := by linarith
  set θ := Real.log q with hθ
  have hθq : θ ≤ q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  refine ⟨Nat.clog 2 ⌈A * q ^ 5⌉₊, ?_, ?_, ?_⟩
  all_goals
    have hq5 : q ≤ A * q ^ 5 := by
      calc q = 1 * q ^ 1 := by ring
        _ ≤ A * q ^ 5 := mul_le_mul (by linarith) (pow_le_pow_right₀ (by linarith) (by norm_num))
          (by positivity) (by linarith)
    have hΛ : A * q ^ 5 ≤ (2 : ℝ) ^ Nat.clog 2 ⌈A * q ^ 5⌉₊ :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)
  · have h5 : (10 * (m + V) : ℝ) ≤ A * q ^ 5 := by
      have h6 : θ ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by linarith) hθq 4
      have h7 : 1 ≤ q ^ 4 := one_le_pow₀ (by linarith)
      calc (10 * (m + V) : ℝ) ≤ 10 * (K * V * q ^ 4 + V * q ^ 4) := by
            have h8 : K * V * θ ^ 4 ≤ K * V * q ^ 4 :=
              mul_le_mul_of_nonneg_left h6 (by positivity)
            have h9 : (V : ℝ) * 1 ≤ V * q ^ 4 := mul_le_mul_of_nonneg_left h7 (by linarith)
            linarith
        _ = A * (V * q ^ 4) := by ring
        _ ≤ A * (q * q ^ 4) := by
            have h8 : (V : ℝ) ≤ q := by linarith
            gcongr
        _ = _ := by ring
    exact_mod_cast h5.trans hΛ
  · have h5 : 1 / min ε (1 / 2) ≤ q := by
      rw [div_le_iff₀ (by positivity)]
      rcases min_choice ε (1 / 2) with h | h <;> rw [h]
      · have h6 : (V : ℝ) / ε * ε = V := div_mul_cancel₀ _ hε.ne'
        nlinarith
      · linarith
    rw [div_le_iff₀ (by positivity)] at h5
    refine h5.trans ((mul_comm _ _).trans_le ?_)
    exact mul_le_mul_of_nonneg_left (hq5.trans hΛ) (by positivity)
  · have h5 : 1 ≤ ⌈A * q ^ 5⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
    have h6 : (2 : ℝ) ^ Nat.clog 2 ⌈A * q ^ 5⌉₊ ≤ 4 * (A * q ^ 5) := by
      have h7 : ((2 ^ Nat.clog 2 ⌈A * q ^ 5⌉₊ : ℕ) : ℝ) ≤ (2 * ⌈A * q ^ 5⌉₊ : ℕ) := by
        exact_mod_cast two_pow_clog_le h5
      push_cast at h7
      have h8 := Nat.ceil_lt_add_one (show 0 ≤ A * q ^ 5 by linarith)
      linarith
    have h7 := Real.log_le_log (by positivity) h6
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h7
    push_cast at h7
    have hl := Real.log_two_gt_d9
    set Λ' : ℝ := (Nat.clog 2 ⌈A * q ^ 5⌉₊ : ℝ)
    have h9 : 0 ≤ Λ' := Nat.cast_nonneg _
    have h10 : Λ' * (1 / 2) ≤ Λ' * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) h9
    have h11 := Real.log_two_lt_d9
    have h12 : Real.log A * 1 ≤ Real.log A * θ := mul_le_mul_of_nonneg_left hθ1 hA1
    rw [← hθ] at h7
    linarith

/-! ### The tower -/

namespace MeasKit

variable {t : ℕ} (K : MeasKit t)

/-- **The tower over a circuit of a finite gate set, with its size** (Gottesman, Theorem 10.4 with
Sections 15.1.1, 15.3.1, 15.8.3). Let `K` be a kit of gadgets that tolerates `t ≥ 1` faults, and
`e` a rate below a bound that depends on the kit only. For a finite family of unitary gates, let `c`
be a circuit of gates of the family applied to `|0…0⟩` on `n` qubits, in `T` time steps with gates
on disjoint qubits in every time step, and let `0 < ε ≤ 1`. With `θ = log (2 + (n + 1) (T + 1) / ε)`
there are a word `gl` of at most `Ks θ ^ 4` elementary gates for every gate of `c`, within `ε / 2`
of the circuit, a number `k` of rounds of distillation and a level `l₀` such that for every level
`l ≥ l₀` there is a tower in time steps over the circuit of the word, whose outcome distribution
under noise of rate `e` is within `ε / 2` of that of the word, for any faults at an initial set of
locations. It has at most `C ^ (l - l₀) Ks (n + 1) θ ^ a` wires and at most
`C ^ (l - l₀) Ks (T + 1) θ ^ a` time steps, with constants `C`, `a` that depend on the kit only. -/
theorem exists_wordTower (ht : 1 ≤ t) : ∃ C a : ℕ, 1 ≤ C ∧
    ∀ {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)]
      [∀ g, Nonempty (κ g)] (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ),
      ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {e : ℝ}, 0 < e → K.toMFKit.timeE 2 * e ≤ 1 →
        16 * (e + 2 * K.toMFKit.timeD 2 * e) ≤ 1 → e + 2 * K.toMFKit.timeD 2 * e ≤ 1 / 500 →
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {c : List (List (Σ g, κ g ↪ ι))},
          LayersDisj gFoot c → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
            (gl.length : ℝ) ≤ Ks * c.flatten.length *
              Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ 4 ∧
            statDist (wordLaw gl) (gateSetLaw U c.flatten) ≤ ε / 2 ∧
            ∀ l, l₀ ≤ l → ∃ (Z : LvlT (ι → F2)) (τ : Fin (Z.n + 2) → ℕ) (T : ℕ),
              K.toMFKit.WaitTower (distN (wordMF gl).comp k).prepared l Z ∧
              (∀ j, (Z.Ws.supp j).card ≤ K.toMFKit.wires 2) ∧
              (Fintype.card Z.W : ℝ) ≤ C ^ (l - l₀) * (Ks * (Fintype.card ι + 1) *
                Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ a) ∧
              (T : ℝ) ≤ C ^ (l - l₀) * (Ks * (c.length + 1) *
                Real.log (2 + (Fintype.card ι + 1) * (c.length + 1) / ε) ^ a) ∧
              Z.InTimeSteps τ T 0 ∧ ∃ I, Z.Ws.IsInitial I ∧
                CohClose Z.Ws.noisy I (wordLaw gl) (fun _ => e) (min ε (1 / 2)) := by
  have hM : t ≤ K.toMFKit.M := by
    have h5 := K.two_mul_lt
    change t ≤ K.bodyM + 2 * Fintype.card K.X
    rw [bodyM]
    omega
  obtain ⟨C, a, hC⟩ := K.toMFKit.exists_closeTower ht hM K.endsInWaits 2
  refine ⟨max C 1, a + 4, le_max_right _ _, fun {G} _ {κ} _ _ _ U => ?_⟩
  obtain ⟨K₀, hK0, hK₀⟩ := exists_layerWord_approx U
  obtain ⟨C₂, hC₂, hΛ⟩ := exists_two_pow_ge (show 0 ≤ 32 * K₀ by positivity)
  set B : ℕ := max C 1 with hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast le_max_right C 1
  have hCB : (C : ℝ) ≤ B := by exact_mod_cast le_max_left C 1
  set Ks : ℝ := 16 * K₀ + B * C₂ ^ a * (16 + 160 * K₀) with hKs
  refine ⟨Ks, by positivity, fun {e} he h1 h2 h3 {ι} _ _ c hcd {ε} hε hε1 => ?_⟩
  obtain ⟨w, L, hw, hL, hgl⟩ := hK₀ c (half_pos hε)
  -- the size
  obtain ⟨V, hV⟩ : ∃ V, V = (Fintype.card ι + 1) * (c.length + 1) := ⟨_, rfl⟩
  have hV' : ((Fintype.card ι + 1) * (c.length + 1) : ℝ) = V := by rw [hV]; push_cast; rfl
  have hVι : Fintype.card ι + 1 ≤ V := hV ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hVc : c.length + 1 ≤ V := hV ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hVs : sizeT gFoot c ≤ 2 * V := (sizeT_le hcd fun x => by
    rw [gFoot, map_nonempty]
    exact univ_nonempty).trans (by
      rw [hV]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  have hVf : c.flatten.length ≤ 2 * V := le_trans (by rw [sizeT]; omega) hVs
  rw [hV']
  have hθ := one_le_log_size (V := (V : ℝ)) (by exact_mod_cast (by omega : 1 ≤ V)) hε hε1
  have hL' : (L : ℝ) + 1 ≤ 16 * K₀ * Real.log (2 + V / ε) ^ 4 := by
    refine hL.trans ?_
    have h5 := log_half_le (n := (sizeT gFoot c : ℝ)) (V := (V : ℝ)) (Nat.cast_nonneg _)
      (by exact_mod_cast hVs) hε
    have h6 : 0 ≤ Real.log (2 + sizeT gFoot c / (ε / 2)) := Real.log_nonneg (by
      linarith [show (0 : ℝ) ≤ sizeT gFoot c / (ε / 2) by positivity])
    calc K₀ * Real.log (2 + sizeT gFoot c / (ε / 2)) ^ 4 ≤
          K₀ * (2 * Real.log (2 + V / ε)) ^ 4 := by gcongr
      _ = _ := by ring
  obtain ⟨Λ, hΛ1, hΛ2, hΛ3⟩ := hΛ (V := V) (m := 2 * L * V) (by omega) hε hε1 (by
    push_cast
    calc (2 * L * V : ℝ) ≤ 2 * (16 * K₀ * Real.log (2 + V / ε) ^ 4) * V := by
          gcongr
          linarith
      _ = _ := by ring)
  set θ := Real.log (2 + (V : ℝ) / ε)
  have hlen := length_layerWord_le c hw
  have hlen' : (layerWord w c).length ≤ 2 * L * V := hlen.trans
    ((Nat.mul_le_mul_left L hVf).trans_eq (by ring))
  have hn := comp_wordMF_n_le (layerWord w c)
  have hW := card_comp_wordMF_W (layerWord w c)
  obtain ⟨σ, hσ⟩ := exists_isSchedule_layerWord hcd hw
  have hD : 2 * (c.length * L + 1) * 5 ≤ 2 ^ Λ := by
    have h5 : c.length * L ≤ V * L := Nat.mul_le_mul_right L ((Nat.le_succ _).trans hVc)
    have h6 : 2 * L * V = 2 * (V * L) := by ring
    omega
  obtain ⟨k, l₀, hkl⟩ := hC (wordMF (layerWord w c)).comp
    (ancInput_zero 0) (CTSpec.comp_readsOn fun _ _ h => awMF_readsBits _ _ _ _ fun w hw =>
      h w (K.toMFKit.code.reads _ hw)) (fun j => ((wordMF (layerWord w c)).card_supp_comp_le
      (card_supp_wordMF_le _) j).trans (le_max_left _ _)) he h1 h2
    h3 hΛ2 (by omega) (by omega) hσ hD
  refine ⟨layerWord w c, k, l₀, ?_, hgl, fun l hl => ?_⟩
  · calc ((layerWord w c).length : ℝ) ≤ L * c.flatten.length := by exact_mod_cast hlen
      _ ≤ 16 * K₀ * θ ^ 4 * c.flatten.length := by
          gcongr
          linarith
      _ = 16 * K₀ * c.flatten.length * θ ^ 4 := by ring
      _ ≤ _ := by
          have h6 : 16 * K₀ ≤ Ks := le_add_of_nonneg_right (by positivity)
          gcongr
  obtain ⟨Z, τ, T, hZ, hmZ, hWZ, hTZ, hτ, I, hI, hc⟩ := hkl l hl
  rw [CTSpec.ideal_comp, ideal_wordMF] at hc
  refine ⟨Z, τ, T, hZ, hmZ, ?_, ?_, hτ, I, hI, hc⟩
  all_goals
    have hg : ((C ^ (l - l₀ + 1) * (Λ + 1) ^ a : ℕ) : ℝ) ≤
        B ^ (l - l₀) * (B * C₂ ^ a * θ ^ a) := by
      push_cast
      calc (C : ℝ) ^ (l - l₀ + 1) * (Λ + 1) ^ a ≤ B ^ (l - l₀ + 1) * (C₂ * θ) ^ a := by gcongr
        _ = _ := by rw [mul_pow, pow_succ]; ring
    have hθa : θ ^ a ≤ θ ^ (a + 4) := pow_le_pow_right₀ hθ (by omega)
  · have h5 : (Fintype.card Z.W : ℝ) ≤ ((C ^ (l - l₀ + 1) * (Λ + 1) ^ a : ℕ) : ℝ) *
        (6 * Fintype.card ι + 3) := by
      rw [hW] at hWZ
      exact_mod_cast hWZ
    calc (Fintype.card Z.W : ℝ) ≤ B ^ (l - l₀) * (B * C₂ ^ a * θ ^ (a + 4)) *
          (16 * (Fintype.card ι + 1)) := by
          refine h5.trans (mul_le_mul (hg.trans ?_) (by linarith) (by positivity) (by positivity))
          gcongr
      _ = B ^ (l - l₀) * (B * C₂ ^ a * 16 * (Fintype.card ι + 1) * θ ^ (a + 4)) := by ring
      _ ≤ _ := by
          have h6 : B * C₂ ^ a * 16 ≤ Ks := by
            rw [hKs, mul_add]
            linarith [show 0 ≤ B * C₂ ^ a * (160 * K₀) by positivity]
          gcongr
  · have h5 : (T : ℝ) ≤ ((C ^ (l - l₀ + 1) * (Λ + 1) ^ a : ℕ) : ℝ) *
        (2 * (c.length * L + 1) * 5) := by exact_mod_cast hTZ
    have h7 : (2 * (c.length * L + 1) * 5 : ℝ) ≤ (16 + 160 * K₀) * (c.length + 1) * θ ^ 4 := by
      have h8 : (2 * (c.length * L + 1) * 5 : ℝ) ≤ 10 * ((c.length + 1) * (L + 1)) := by
        linarith [Nat.cast_nonneg (α := ℝ) c.length, Nat.cast_nonneg (α := ℝ) L]
      calc _ ≤ 10 * ((c.length + 1) * (L + 1) : ℝ) := h8
        _ ≤ 10 * ((c.length + 1) * (16 * K₀ * θ ^ 4)) := by gcongr
        _ = 160 * K₀ * (c.length + 1) * θ ^ 4 := by ring
        _ ≤ _ := by
            have h9 : 160 * K₀ ≤ 16 + 160 * K₀ := by linarith
            gcongr
    calc (T : ℝ) ≤ B ^ (l - l₀) * (B * C₂ ^ a * θ ^ a) *
          ((16 + 160 * K₀) * (c.length + 1) * θ ^ 4) :=
          h5.trans (mul_le_mul hg h7 (by positivity) (by positivity))
      _ = B ^ (l - l₀) * (B * C₂ ^ a * (16 + 160 * K₀) * (c.length + 1) * θ ^ (a + 4)) := by
          rw [pow_add]
          ring
      _ ≤ _ := by
          have h6 : B * C₂ ^ a * (16 + 160 * K₀) ≤ Ks := le_add_of_nonneg_left (by positivity)
          gcongr

end MeasKit

end HilbertMB
