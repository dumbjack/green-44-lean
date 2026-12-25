module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ben Green's Open Problem 44 (`less_than_sqrt` Variant) — Solution

Elementary proof of `Green44.green_44.variants.less_than_sqrt` via Gallagher's Sobolev
form of the large sieve on individual primes `p 0 < ... < p 999 < √N`.
-/

@[expose] public section

namespace Green44

section LargeSieve

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  have h2 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
    simpa [mul_one] using h1.const_mul c
  simpa [mul_comm] using h2.cexp

private lemma exp_int_ortho (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    let F : ℝ → ℂ := fun t => Complex.exp (c * (t : ℂ)) / c
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) t := by
      intro t _
      have h2 := hasDerivAt_cexp_const_mul c t
      have h3 : HasDerivAt F (c * Complex.exp (c * (t : ℂ)) / c) t := h2.div_const c
      simpa [c, mul_div_cancel_left₀ _ hc] using h3
    have hint : IntervalIntegrable
        (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))
        MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F, c]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ)) = 1 := by
      have : 2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have h0 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (0 : ℂ)) = 1 := by simp
    rw [h1, h0, sub_self]

private lemma intervalIntegral_finset_sum_complex {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ℝ → ℂ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun t => ∑ i ∈ s, g i t) ∧
    ∫ t in (0 : ℝ)..1, ∑ i ∈ s, g i t = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, g i t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using continuous_const, by simp⟩
  | @insert a s ha ih =>
    have hga : Continuous (g a) := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, Continuous (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rcases ih hgs with ⟨hsum_cont, hsum_int⟩
    refine ⟨?_, ?_⟩
    · have : (fun t => ∑ i ∈ insert a s, g i t) = fun t => g a t + ∑ i ∈ s, g i t := by
        ext t; exact Finset.sum_insert ha
      rw [this]
      exact hga.add hsum_cont
    · simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add (f := g a) (g := fun t => ∑ i ∈ s, g i t)
            (hga.intervalIntegrable 0 1) (hsum_cont.intervalIntegrable 0 1), hsum_int]

private lemma parseval_trig (S : Finset ℕ) (c : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..1,
      Complex.normSq (∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
      ∑ n ∈ S, Complex.normSq (c n) := by
  have hnormSq : ∀ t : ℝ,
      (Complex.normSq (∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S,
        c m * starRingEnd ℂ (c n) * Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul]
    have hconj_exp :
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj_exp]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (starRingEnd ℂ (c n) * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)))) *
            (c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))
        = c m * starRingEnd ℂ (c n) *
            (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) *
             Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)))) := by
          ring
      _ = _ := by rw [hexp]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hnormSq]
  rw [(intervalIntegral_finset_sum_complex S _ (fun n _ => by fun_prop)).2]
  trans ∑ n ∈ S, ∑ m ∈ S, c m * starRingEnd ℂ (c n) * (if (m : ℤ) - (n : ℤ) = 0 then (1 : ℂ) else 0)
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [(intervalIntegral_finset_sum_complex S _ (fun m _ => by fun_prop)).2]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_const_mul, exp_int_ortho]
  · push_cast
    refine Finset.sum_congr rfl fun n hn => ?_
    have hsum_m : ∑ m ∈ S, c m * starRingEnd ℂ (c n) * (if (m : ℤ) - (n : ℤ) = 0 then (1 : ℂ) else 0) =
        c n * starRingEnd ℂ (c n) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
        simp [hne]
      · intro hn'; exact absurd hn hn'
    rw [hsum_m, mul_comm, ← Complex.normSq_eq_conj_mul_self]

private lemma sobolev_point (f f' : ℝ → ℂ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf'_cont : Continuous f')
    (x₀ δ : ℝ) (hδ : 0 < δ) :
    Complex.normSq (f x₀) ≤
      (1 / δ) * (∫ t in (x₀ - δ / 2)..(x₀ + δ / 2), Complex.normSq (f t)) +
      ∫ t in (x₀ - δ / 2)..(x₀ + δ / 2), 2 * ‖f t‖ * ‖f' t‖ := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  let g : ℝ → ℝ := fun t => Complex.normSq (f t)
  let g' : ℝ → ℝ := fun t => 2 * ((f t).re * (f' t).re + (f t).im * (f' t).im)
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have hre : HasDerivAt (fun s => (f s).re) (f' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf t)
    have him : HasDerivAt (fun s => (f s).im) (f' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hf t)
    have h1 : HasDerivAt (fun s => (f s).re * (f s).re) ((f' t).re * (f t).re + (f t).re * (f' t).re) t :=
      hre.mul hre
    have h2 : HasDerivAt (fun s => (f s).im * (f s).im) ((f' t).im * (f t).im + (f t).im * (f' t).im) t :=
      him.mul him
    have hsum : HasDerivAt (fun s => (f s).re * (f s).re + (f s).im * (f s).im)
        (((f' t).re * (f t).re + (f t).re * (f' t).re) +
          ((f' t).im * (f t).im + (f t).im * (f' t).im)) t :=
      h1.add h2
    have hge : (fun s => (f s).re * (f s).re + (f s).im * (f s).im) = g := by
      ext s; simp [g, Complex.normSq_apply]
    rw [hge] at hsum
    convert hsum using 1
    dsimp [g']; ring
  have hg'_abs : ∀ t, |g' t| ≤ 2 * ‖f t‖ * ‖f' t‖ := by
    intro t
    have hcs : ((f t).re * (f' t).re + (f t).im * (f' t).im) ^ 2 ≤
        ((f t).re ^ 2 + (f t).im ^ 2) * ((f' t).re ^ 2 + (f' t).im ^ 2) := by
      nlinarith [sq_nonneg ((f t).re * (f' t).im - (f t).im * (f' t).re)]
    have hsq : |g' t| ^ 2 ≤ (2 * ‖f t‖ * ‖f' t‖) ^ 2 := by
      rw [sq_abs]
      dsimp [g']
      have hnf : ‖f t‖ ^ 2 = (f t).re ^ 2 + (f t).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hnf' : ‖f' t‖ ^ 2 = (f' t).re ^ 2 + (f' t).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hg'_cont : Continuous g' := by dsimp [g']; fun_prop
  have hbound_cont : Continuous (fun t => 2 * ‖f t‖ * ‖f' t‖) := by fun_prop
  have ha_le_b : x₀ - δ / 2 ≤ x₀ + δ / 2 := by linarith
  have hpoint : ∀ x ∈ Set.Icc (x₀ - δ / 2) (x₀ + δ / 2),
      g x₀ ≤ g x + ∫ t in (x₀ - δ / 2)..(x₀ + δ / 2), 2 * ‖f t‖ * ‖f' t‖ := by
    intro x hx
    have hftc : g x₀ - g x = ∫ t in x..x₀, g' t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_deriv t)
        (hg'_cont.intervalIntegrable x x₀)).symm
    have hle1 : g x₀ - g x ≤ ∫ t in (min x x₀)..(max x x₀), |g' t| := by
      rw [hftc]
      by_cases hxx₀ : x ≤ x₀
      · rw [min_eq_left hxx₀, max_eq_right hxx₀]
        exact intervalIntegral.integral_mono_on hxx₀
          (hg'_cont.intervalIntegrable x x₀)
          (hg'_cont.abs.intervalIntegrable x x₀)
          (fun t _ => le_abs_self _)
      · push Not at hxx₀
        rw [min_eq_right hxx₀.le, max_eq_left hxx₀.le, intervalIntegral.integral_symm]
        have hneg : -(∫ t in x₀..x, g' t) = ∫ t in x₀..x, -(g' t) :=
          (intervalIntegral.integral_neg).symm
        rw [hneg]
        exact intervalIntegral.integral_mono_on hxx₀.le
          (hg'_cont.neg.intervalIntegrable x₀ x)
          (hg'_cont.abs.intervalIntegrable x₀ x)
          (fun t _ => neg_le_abs _)
    have hle2 : ∫ t in (min x x₀)..(max x x₀), |g' t| ≤
        ∫ t in (min x x₀)..(max x x₀), 2 * ‖f t‖ * ‖f' t‖ :=
      intervalIntegral.integral_mono_on (min_le_max)
        (hg'_cont.abs.intervalIntegrable _ _)
        (hbound_cont.intervalIntegrable _ _)
        (fun t _ => hg'_abs t)
    have hlo : x₀ - δ / 2 ≤ min x x₀ := le_min hx.1 (by linarith)
    have hhi : max x x₀ ≤ x₀ + δ / 2 := max_le hx.2 (by linarith)
    have hle3 : ∫ t in (min x x₀)..(max x x₀), 2 * ‖f t‖ * ‖f' t‖ ≤
        ∫ t in (x₀ - δ / 2)..(x₀ + δ / 2), 2 * ‖f t‖ * ‖f' t‖ := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hbound_cont.intervalIntegrable (μ := MeasureTheory.volume) (x₀ - δ / 2) (min x x₀))
        (hbound_cont.intervalIntegrable (μ := MeasureTheory.volume) (min x x₀) (max x x₀))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hbound_cont.intervalIntegrable (μ := MeasureTheory.volume) (x₀ - δ / 2) (max x x₀))
        (hbound_cont.intervalIntegrable (μ := MeasureTheory.volume) (max x x₀) (x₀ + δ / 2))
      have hnn1 : 0 ≤ ∫ t in (x₀ - δ / 2)..(min x x₀), 2 * ‖f t‖ * ‖f' t‖ :=
        intervalIntegral.integral_nonneg hlo (fun t _ => by positivity)
      have hnn2 : 0 ≤ ∫ t in (max x x₀)..(x₀ + δ / 2), 2 * ‖f t‖ * ‖f' t‖ :=
        intervalIntegral.integral_nonneg hhi (fun t _ => by positivity)
      linarith
    linarith
  have hg_cont : Continuous g := by
    have : g = fun s => (f s).re ^ 2 + (f s).im ^ 2 := by
      ext s; simp [g, Complex.normSq_apply, sq]
    rw [this]; fun_prop
  set I := ∫ t in (x₀ - δ / 2)..(x₀ + δ / 2), 2 * ‖f t‖ * ‖f' t‖
  have hint_le : ∫ _ in (x₀ - δ / 2)..(x₀ + δ / 2), g x₀ ≤
      ∫ x in (x₀ - δ / 2)..(x₀ + δ / 2), (g x + I) :=
    intervalIntegral.integral_mono_on ha_le_b
      intervalIntegrable_const
      ((hg_cont.add continuous_const).intervalIntegrable _ _)
      hpoint
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
        (hg_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hint_le
  have hlen : (x₀ + δ / 2) - (x₀ - δ / 2) = δ := by ring
  rw [hlen] at hint_le
  have hmul : δ * g x₀ ≤ (∫ x in (x₀ - δ / 2)..(x₀ + δ / 2), g x) + δ * I := hint_le
  have hdiv := (div_le_div_iff_of_pos_right hδ).mpr hmul
  field_simp [hδ.ne'] at hdiv ⊢
  linarith

private lemma sum_disjoint_intervals_le_aux (h : ℝ → ℝ) (hh_cont : Continuous h)
    (hh_nonneg : ∀ t, 0 ≤ h t) (δ : ℝ) :
    ∀ (xs : List ℝ) (a : ℝ),
      xs.Pairwise (fun x y => x + δ ≤ y) →
      (∀ x ∈ xs, a ≤ x - δ / 2) →
      (∀ x ∈ xs, x + δ / 2 ≤ 1) →
      a ≤ 1 →
      (xs.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), h t)).sum ≤ ∫ t in a..1, h t := by
  intro xs
  induction xs with
  | nil =>
    intro a _ _ _ ha1
    simp only [List.map_nil, List.sum_nil]
    exact intervalIntegral.integral_nonneg ha1 (fun t _ => hh_nonneg t)
  | cons x rest ih =>
    intro a hpair hlo hhi ha1
    simp only [List.map_cons, List.sum_cons]
    have hx_lo : a ≤ x - δ / 2 := hlo x List.mem_cons_self
    have hx_hi : x + δ / 2 ≤ 1 := hhi x List.mem_cons_self
    have hrest_pair : rest.Pairwise (fun u v => u + δ ≤ v) := (List.pairwise_cons.mp hpair).2
    have hrest_lo : ∀ y ∈ rest, x + δ / 2 ≤ y - δ / 2 := by
      intro y hy
      have hxy := (List.pairwise_cons.mp hpair).1 y hy
      linarith
    have hrest_hi : ∀ y ∈ rest, y + δ / 2 ≤ 1 := fun y hy => hhi y (List.mem_cons_of_mem x hy)
    have hih := ih (x + δ / 2) hrest_pair hrest_lo hrest_hi hx_hi
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) a (x - δ / 2))
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ / 2) (x + δ / 2))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) a (x + δ / 2))
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (x + δ / 2) 1)
    have hnn : 0 ≤ ∫ t in a..(x - δ / 2), h t :=
      intervalIntegral.integral_nonneg hx_lo (fun t _ => hh_nonneg t)
    linarith

private lemma sum_exp_zmod (q : ℕ) (hq : 0 < q) (k : ℤ) :
    ∑ a ∈ Finset.range q, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (q : ℂ)) =
      if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ))
  have hterm : ∀ a : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (q : ℂ)) = ζ ^ a := by
    intro a
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  by_cases hdvd : (q : ℤ) ∣ k
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨m, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hmul : 2 * Real.pi * Complex.I * (((q : ℤ) * m : ℤ) : ℂ) / (q : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hq0]
      rw [hmul, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have h2 : (k : ℂ) / (q : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * Real.pi * Complex.I) * ((k : ℂ) / (q : ℂ))
            = 2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have h3 : (k : ℂ) = (q : ℂ) * (m : ℂ) := by
        rw [mul_comm]; exact (div_eq_iff hq0).mp h2
      have h4 : k = (q : ℤ) * m := by exact_mod_cast h3
      exact hdvd ⟨m, h4⟩
    have hζq : ζ ^ q = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hmul : (q : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hq0]
      rw [hmul, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hgeom : (ζ - 1) * ∑ a ∈ Finset.range q, ζ ^ a = ζ ^ q - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [hζq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [h2]; ring
  linarith

private lemma local_prime_lower (S : Finset ℕ) (q : ℕ) (hq : q.Prime)
    (A : Finset (ZMod q)) (hA_card : A.card = q / 2)
    (havoid : ∀ n ∈ S, (n : ZMod q) ∉ A) :
    (1 / 2 : ℝ) * (S.card : ℝ) ^ 2 ≤
      ∑ a ∈ Finset.Ico 1 q,
        Complex.normSq (∑ n ∈ S, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq_pos : 0 < q := hq.pos
  have hparseval :
      ∑ a ∈ Finset.range q,
        Complex.normSq (∑ n ∈ S, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ))) =
      (q : ℝ) * ∑ r : ZMod q, ((S.filter (fun n : ℕ => (n : ZMod q) = r)).card : ℝ) ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    have hexpand : ∀ a ∈ Finset.range q,
        (Complex.normSq (∑ n ∈ S, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a : ℂ) / (q : ℂ)))) : ℂ) =
        ∑ n ∈ S, ∑ m ∈ S, Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (a : ℂ) / (q : ℂ)) := by
      intro a _
      rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hconj :
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a : ℂ) / (q : ℂ)))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * ((a : ℂ) / (q : ℂ)))) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        ring
      rw [hconj, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    trans ∑ n ∈ S, ∑ m ∈ S, (if (q : ℤ) ∣ ((m : ℤ) - (n : ℤ)) then (q : ℂ) else 0)
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      exact sum_exp_zmod q hq_pos ((m : ℤ) - (n : ℤ))
    · have hmod : ∀ m n : ℕ, ((q : ℤ) ∣ ((m : ℤ) - (n : ℤ))) ↔ ((m : ZMod q) = (n : ZMod q)) := by
        intro m n
        rw [← sub_eq_zero]
        have : ((m : ZMod q) - (n : ZMod q)) = (((m : ℤ) - (n : ℤ) : ℤ) : ZMod q) := by push_cast; rfl
        rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp_rw [hmod]
      have hfib : ∀ n ∈ S,
          ∑ m ∈ S, (if (m : ZMod q) = (n : ZMod q) then (q : ℂ) else 0) =
          (q : ℂ) * ((S.filter (fun m : ℕ => (m : ZMod q) = (n : ZMod q))).card : ℂ) := by
        intro n _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
      congr 1
      have hgroup := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (ZMod q)))
        (g := fun n : ℕ => (n : ZMod q))
        (f := fun n : ℕ => ((S.filter (fun m : ℕ => (m : ZMod q) = (n : ZMod q))).card : ℂ))
        (fun _ _ => Finset.mem_univ _)
      rw [← hgroup]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hconst : ∀ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r),
          ((S.filter (fun m : ℕ => (m : ZMod q) = (n : ZMod q))).card : ℂ) =
          ((S.filter (fun m : ℕ => (m : ZMod q) = r)).card : ℂ) := by
        intro n hn
        rw [(Finset.mem_filter.mp hn).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, sq]
  let B : Finset (ZMod q) := Finset.univ \ A
  have hB_card : B.card = q - q / 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A),
        Finset.card_univ, ZMod.card, hA_card]
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by
    have : 2 ≤ q := hq.two_le
    rw [hB_card]; exact_mod_cast (by omega : 0 < q - q / 2)
  have hsum_B : ∑ r ∈ B, ((S.filter (fun n : ℕ => (n : ZMod q) = r)).card : ℝ) = (S.card : ℝ) := by
    have hnat : ∑ r ∈ B, (S.filter (fun n : ℕ => (n : ZMod q) = r)).card = S.card := by
      have hmaps : ∀ n ∈ S, (n : ZMod q) ∈ B := by
        intro n hn
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, havoid n hn⟩
      simpa using (Finset.card_eq_sum_card_fiberwise hmaps).symm
    exact_mod_cast hnat
  have hcs : (S.card : ℝ) ^ 2 ≤
      (B.card : ℝ) * ∑ r ∈ B, ((S.filter (fun n : ℕ => (n : ZMod q) = r)).card : ℝ) ^ 2 := by
    rw [← hsum_B]
    exact sq_sum_le_card_mul_sum_sq_real B (fun r => ((S.filter (fun n : ℕ => (n : ZMod q) = r)).card : ℝ))
  have hsum_le_univ :
      ∑ r ∈ B, ((S.filter (fun n : ℕ => (n : ZMod q) = r)).card : ℝ) ^ 2 ≤
      ∑ r : ZMod q, ((S.filter (fun n : ℕ => (n : ZMod q) = r)).card : ℝ) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun r => sq_nonneg _)
  have hrange_split :
      ∑ a ∈ Finset.range q,
        Complex.normSq (∑ n ∈ S, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ))) =
      (S.card : ℝ) ^ 2 +
      ∑ a ∈ Finset.Ico 1 q,
        Complex.normSq (∑ n ∈ S, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
    have h0 : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp)]
    congr 1
    simp [Complex.normSq_natCast, sq]
  rw [hrange_split] at hparseval
  have hratio : (1 / 2 : ℝ) * (B.card : ℝ) ≤ (q : ℝ) - (B.card : ℝ) := by
    rw [hB_card]
    have h2 : 2 ≤ q := hq.two_le
    have hnat : 3 * (q - q / 2) ≤ 2 * q := by omega
    have hreal : (3 : ℝ) * ((q - q / 2 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hnat
    linarith
  have hmul : (B.card : ℝ) * ((S.card : ℝ) ^ 2 +
      ∑ a ∈ Finset.Ico 1 q,
        Complex.normSq (∑ n ∈ S, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ)))) ≥
      (q : ℝ) * (S.card : ℝ) ^ 2 := by
    rw [hparseval]
    have : (q : ℝ) * (S.card : ℝ) ^ 2 ≤
        (q : ℝ) * ((B.card : ℝ) * ∑ r ∈ B, ((S.filter (fun n : ℕ => (n : ZMod q) = r)).card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have h2 : (q : ℝ) * ((B.card : ℝ) * ∑ r ∈ B, ((S.filter (fun n : ℕ => (n : ZMod q) = r)).card : ℝ) ^ 2) ≤
        (q : ℝ) * ((B.card : ℝ) * ∑ r : ZMod q, ((S.filter (fun n : ℕ => (n : ZMod q) = r)).card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le_univ hB_pos.le) (by positivity)
    linarith
  nlinarith

private lemma large_sieve_general (K : ℕ) (N Q : ℕ)
    (p : Fin K → ℕ) (A : (i : Fin K) → Finset (ZMod (p i)))
    (hp_prime : ∀ i, (p i).Prime)
    (hp_mono : StrictMono p)
    (hp_le_Q : ∀ i, p i ≤ Q)
    (hQ_ge2 : 2 ≤ Q)
    (hQ_lt : Q ^ 2 < N)
    (hA_card : ∀ i, (A i).card = (p i) / 2) :
    let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
    ((K : ℝ) / 2) * (remaining.card : ℝ) ^ 2 ≤ (14 : ℝ) * (N : ℝ) * (remaining.card : ℝ) := by
  classical
  intro remaining
  by_cases hS0 : remaining.card = 0
  · simp [hS0]
  have hS_pos : (0 : ℝ) < (remaining.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hQ_pos : 0 < Q := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by nlinarith
    exact_mod_cast this
  let f : ℝ → ℂ := fun t =>
    ∑ n ∈ remaining, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))
  let f' : ℝ → ℂ := fun t =>
    ∑ n ∈ remaining, (2 * Real.pi * Complex.I * (n : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have hterm : ∀ n ∈ remaining,
        HasDerivAt (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)))
          ((2 * Real.pi * Complex.I * (n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) t := fun n _ =>
      hasDerivAt_cexp_const_mul (2 * Real.pi * Complex.I * (n : ℂ)) t
    simpa [f, f'] using HasDerivAt.fun_sum hterm
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf'_cont : Continuous f' := by dsimp [f']; fun_prop
  have hnf_cont : Continuous (fun t => Complex.normSq (f t)) := by
    have : (fun t => Complex.normSq (f t)) = fun t => (f t).re ^ 2 + (f t).im ^ 2 := by
      ext t; simp [Complex.normSq_apply, sq]
    rw [this]; fun_prop
  have hnf'_cont : Continuous (fun t => Complex.normSq (f' t)) := by
    have : (fun t => Complex.normSq (f' t)) = fun t => (f' t).re ^ 2 + (f' t).im ^ 2 := by
      ext t; simp [Complex.normSq_apply, sq]
    rw [this]; fun_prop
  have hlower : ((K : ℝ) / 2) * (remaining.card : ℝ) ^ 2 ≤
      ∑ i : Fin K, ∑ a ∈ Finset.Ico 1 (p i), Complex.normSq (f ((a : ℝ) / (p i : ℝ))) := by
    have h1 : ∀ i : Fin K,
        (1 / 2 : ℝ) * (remaining.card : ℝ) ^ 2 ≤
          ∑ a ∈ Finset.Ico 1 (p i), Complex.normSq (f ((a : ℝ) / (p i : ℝ))) := fun i =>
      local_prime_lower remaining (p i) (hp_prime i) (A i) (hA_card i)
        (fun n hn => (Finset.mem_filter.mp hn).2 i)
    calc ((K : ℝ) / 2) * (remaining.card : ℝ) ^ 2
        = ∑ _i : Fin K, (1 / 2 : ℝ) * (remaining.card : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ i : Fin K, ∑ a ∈ Finset.Ico 1 (p i), Complex.normSq (f ((a : ℝ) / (p i : ℝ))) :=
          Finset.sum_le_sum (fun i _ => h1 i)
  let pts : Finset ℝ :=
    (Finset.univ : Finset (Fin K)).biUnion (fun i =>
      (Finset.Ico 1 (p i)).image (fun a : ℕ => (a : ℝ) / (p i : ℝ)))
  have hpts_eq :
      ∑ i : Fin K, ∑ a ∈ Finset.Ico 1 (p i), Complex.normSq (f ((a : ℝ) / (p i : ℝ))) =
      ∑ x ∈ pts, Complex.normSq (f x) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image]
      intro a _ b _ hab
      have hpi : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_prime i).ne_zero
      have : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hpi).mp hab
      exact_mod_cast this
    · intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rcases Finset.mem_image.mp hxi with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hxj with ⟨b, hb, hba⟩
      rw [Finset.mem_Ico] at ha hb
      have hpi : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_prime i).ne_zero
      have hpj : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_prime j).ne_zero
      have hcross_real : (b : ℝ) * (p i : ℝ) = (a : ℝ) * (p j : ℝ) := by
        field_simp [hpi, hpj] at hba; linarith
      have hcross : b * p i = a * p j := by exact_mod_cast hcross_real
      have hdvd : p i ∣ a * p j := ⟨b, by linarith⟩
      have hne_p : p i ≠ p j := fun h => hij (hp_mono.injective h)
      have hcop : Nat.Coprime (p i) (p j) :=
        (Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr hne_p
      have hdvd_a : p i ∣ a := hcop.dvd_of_dvd_mul_right hdvd
      have hle_a : p i ≤ a := Nat.le_of_dvd (by omega) hdvd_a
      omega
  let δ : ℝ := 1 / ((Q : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hpts_sep : ∀ x ∈ pts, ∀ y ∈ pts, x < y → x + δ ≤ y := by
    intro x hx y hy hxy
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    rcases Finset.mem_image.mp hxi with ⟨a, _, rfl⟩
    rcases Finset.mem_biUnion.mp hy with ⟨j, _, hyj⟩
    rcases Finset.mem_image.mp hyj with ⟨b, _, rfl⟩
    have hpi : (0 : ℝ) < p i := Nat.cast_pos.mpr (hp_prime i).pos
    have hpj : (0 : ℝ) < p j := Nat.cast_pos.mpr (hp_prime j).pos
    have hnum_pos : (0 : ℝ) < (b : ℝ) * (p i : ℝ) - (a : ℝ) * (p j : ℝ) := by
      have : (a : ℝ) * (p j : ℝ) < (b : ℝ) * (p i : ℝ) := by
        rw [div_lt_div_iff₀ hpi hpj] at hxy; exact hxy
      linarith
    have hnum_nat : a * p j < b * p i := by
      have : ((a * p j : ℕ) : ℝ) < ((b * p i : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hnum_ge1 : (1 : ℝ) ≤ (b : ℝ) * (p i : ℝ) - (a : ℝ) * (p j : ℝ) := by
      have : a * p j + 1 ≤ b * p i := by omega
      have hreal : ((a * p j + 1 : ℕ) : ℝ) ≤ ((b * p i : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hreal; linarith
    have hden_le : (p i : ℝ) * (p j : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h1 : (p i : ℝ) ≤ Q := by exact_mod_cast hp_le_Q i
      have h2 : (p j : ℝ) ≤ Q := by exact_mod_cast hp_le_Q j
      nlinarith
    have hdiff : (b : ℝ) / (p j : ℝ) - (a : ℝ) / (p i : ℝ) =
        ((b : ℝ) * (p i : ℝ) - (a : ℝ) * (p j : ℝ)) / ((p i : ℝ) * (p j : ℝ)) := by
      field_simp [hpi.ne', hpj.ne']
    have hge : δ ≤ ((b : ℝ) * (p i : ℝ) - (a : ℝ) * (p j : ℝ)) / ((p i : ℝ) * (p j : ℝ)) := by
      dsimp [δ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hpts_lo : ∀ x ∈ pts, (0 : ℝ) ≤ x - δ / 2 := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    rcases Finset.mem_image.mp hxi with ⟨a, ha, rfl⟩
    rw [Finset.mem_Ico] at ha
    have hpi : (0 : ℝ) < p i := Nat.cast_pos.mpr (hp_prime i).pos
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
    have h2 : (p i : ℝ) ≤ Q := by exact_mod_cast hp_le_Q i
    have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ_ge2
    dsimp [δ]
    have : 1 / ((Q : ℝ) ^ 2) / 2 ≤ (a : ℝ) / (p i : ℝ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) hpi]
      nlinarith
    linarith
  have hpts_hi : ∀ x ∈ pts, x + δ / 2 ≤ 1 := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    rcases Finset.mem_image.mp hxi with ⟨a, ha, rfl⟩
    rw [Finset.mem_Ico] at ha
    have hpi : (0 : ℝ) < p i := Nat.cast_pos.mpr (hp_prime i).pos
    have h1 : (a : ℝ) + 1 ≤ p i := by exact_mod_cast ha.2
    have h2 : (p i : ℝ) ≤ Q := by exact_mod_cast hp_le_Q i
    have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ_ge2
    dsimp [δ]
    rw [div_div, div_add_div _ _ hpi.ne' (by positivity), div_le_one (by positivity)]
    nlinarith
  let xs : List ℝ := pts.sort (· ≤ ·)
  have hxs_mem : ∀ x, x ∈ xs ↔ x ∈ pts := fun x => Finset.mem_sort _
  have hxs_nodup : xs.Nodup := Finset.sort_nodup _ _
  have hxs_sorted : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hxs_sep : xs.Pairwise (fun x y => x + δ ≤ y) := by
    have hlt : xs.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem] at hxs_sorted ⊢
      intro i j hi hj hij
      have hle := hxs_sorted i j hi hj hij
      have hne : xs[i] ≠ xs[j] := fun h => by
        have hfin : (⟨i, hi⟩ : Fin xs.length) = ⟨j, hj⟩ :=
          (List.nodup_iff_injective_getElem.mp hxs_nodup) h
        exact absurd (congrArg Fin.val hfin) (ne_of_lt hij)
      exact lt_of_le_of_ne hle hne
    rw [List.pairwise_iff_getElem] at hlt ⊢
    intro i j hi hj hij
    exact hpts_sep xs[i] ((hxs_mem _).mp (List.getElem_mem hi))
      xs[j] ((hxs_mem _).mp (List.getElem_mem hj)) (hlt i j hi hj hij)
  have hsum_pts_eq_list : ∀ F : ℝ → ℝ, ∑ x ∈ pts, F x = (xs.map F).sum := by
    intro F
    have hperm : (xs : Multiset ℝ) = pts.val := Finset.sort_eq _ _
    change (pts.val.map F).sum = ((xs : Multiset ℝ).map F).sum
    rw [hperm]
  let M : ℝ := 2 * Real.pi * (N : ℝ)
  have hM_pos : 0 < M := by positivity
  let H : ℝ → ℝ := fun t =>
    (1 / δ + M) * Complex.normSq (f t) + (1 / M) * Complex.normSq (f' t)
  have hH_cont : Continuous H := by dsimp [H]; fun_prop
  have hH_nonneg : ∀ t, 0 ≤ H t := fun t => by
    dsimp [H]
    have h1 : 0 ≤ Complex.normSq (f t) := Complex.normSq_nonneg _
    have h2 : 0 ≤ Complex.normSq (f' t) := Complex.normSq_nonneg _
    positivity
  have hsobolev_H : ∀ x ∈ pts,
      Complex.normSq (f x) ≤ ∫ t in (x - δ / 2)..(x + δ / 2), H t := by
    intro x _
    have h1 := sobolev_point f f' hf_deriv hf'_cont x δ hδ_pos
    have h2 : (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), Complex.normSq (f t)) +
        ∫ t in (x - δ / 2)..(x + δ / 2), 2 * ‖f t‖ * ‖f' t‖ =
        ∫ t in (x - δ / 2)..(x + δ / 2), ((1 / δ) * Complex.normSq (f t) + 2 * ‖f t‖ * ‖f' t‖) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · exact (continuous_const.mul hnf_cont).intervalIntegrable _ _
      · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [h2] at h1
    refine le_trans h1 (intervalIntegral.integral_mono_on (by linarith) ?_ (hH_cont.intervalIntegrable _ _) ?_)
    · exact ((continuous_const.mul hnf_cont).add (by fun_prop)).intervalIntegrable _ _
    · intro t _
      dsimp [H]
      have hamgm : 2 * ‖f t‖ * ‖f' t‖ ≤ M * ‖f t‖ ^ 2 + (1 / M) * ‖f' t‖ ^ 2 := by
        have hsq : 0 ≤ (M * ‖f t‖ - ‖f' t‖) ^ 2 := sq_nonneg _
        have : 2 * M * ‖f t‖ * ‖f' t‖ ≤ M ^ 2 * ‖f t‖ ^ 2 + ‖f' t‖ ^ 2 := by nlinarith
        have hdiv := (div_le_div_iff_of_pos_right hM_pos).mpr this
        field_simp [hM_pos.ne'] at hdiv ⊢
        linarith
      rw [Complex.sq_norm, Complex.sq_norm] at hamgm
      linarith
  have hupper1 : ∑ x ∈ pts, Complex.normSq (f x) ≤ ∫ t in (0 : ℝ)..1, H t := by
    calc ∑ x ∈ pts, Complex.normSq (f x)
        ≤ ∑ x ∈ pts, ∫ t in (x - δ / 2)..(x + δ / 2), H t := Finset.sum_le_sum hsobolev_H
      _ = (xs.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), H t)).sum := hsum_pts_eq_list _
      _ ≤ ∫ t in (0 : ℝ)..1, H t :=
          sum_disjoint_intervals_le_aux H hH_cont hH_nonneg δ xs 0 hxs_sep
            (fun x hx => hpts_lo x ((hxs_mem x).mp hx))
            (fun x hx => hpts_hi x ((hxs_mem x).mp hx))
            (by norm_num)
  have hparseval_f : ∫ t in (0 : ℝ)..1, Complex.normSq (f t) = (remaining.card : ℝ) := by
    have hf_eq : f = fun t : ℝ => ∑ n ∈ remaining,
        (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
      ext t; simp [f]
    rw [hf_eq, parseval_trig]
    simp
  have hparseval_f' : ∫ t in (0 : ℝ)..1, Complex.normSq (f' t) ≤ M ^ 2 * (remaining.card : ℝ) := by
    rw [parseval_trig remaining (fun n => 2 * Real.pi * Complex.I * (n : ℂ))]
    calc ∑ n ∈ remaining, Complex.normSq (2 * Real.pi * Complex.I * (n : ℂ))
        ≤ ∑ _n ∈ remaining, M ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_le : (n : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
          have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hns : Complex.normSq (2 * Real.pi * Complex.I * (n : ℂ)) = (2 * Real.pi * (n : ℝ)) ^ 2 := by
            simp [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I]; ring
          rw [hns]
          dsimp [M]
          have h1 : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
          have h2 : 2 * Real.pi * (n : ℝ) ≤ 2 * Real.pi * (N : ℝ) := by nlinarith [Real.pi_pos]
          nlinarith
      _ = M ^ 2 * (remaining.card : ℝ) := by simp [mul_comm]
  have hupper2 : ∫ t in (0 : ℝ)..1, H t ≤ (1 / δ + 2 * M) * (remaining.card : ℝ) := by
    dsimp [H]
    rw [intervalIntegral.integral_add
          (f := fun t => (1 / δ + M) * Complex.normSq (f t))
          (g := fun t => (1 / M) * Complex.normSq (f' t))
          ((continuous_const.mul hnf_cont).intervalIntegrable 0 1)
          ((continuous_const.mul hnf'_cont).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hparseval_f]
    have h2 : (1 / M) * (∫ t in (0 : ℝ)..1, Complex.normSq (f' t)) ≤ M * (remaining.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hparseval_f' (by positivity : (0 : ℝ) ≤ 1 / M)
      have hsimp : (1 / M) * (M ^ 2 * (remaining.card : ℝ)) = M * (remaining.card : ℝ) := by
        field_simp [hM_pos.ne']
      linarith
    linarith
  have h1_div_δ : 1 / δ < (N : ℝ) := by
    dsimp [δ]
    rw [one_div_one_div]
    exact_mod_cast hQ_lt
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h1 : ((K : ℝ) / 2) * (remaining.card : ℝ) ^ 2 ≤ (1 / δ + 2 * M) * (remaining.card : ℝ) := by
    linarith [hlower, hpts_eq, hupper1, hupper2]
  have h2 : 1 / δ + 2 * M < 14 * (N : ℝ) := by
    dsimp [M]; nlinarith
  nlinarith

end LargeSieve

/-- The answer is affirmative if the primes are all less than `N^{1/2}`, by the large sieve. -/
theorem green_44.variants.less_than_sqrt :
    ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 2 < N →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N := by
  intro N p A remaining hp_prime hp_mono hp_lt hA_card
  by_cases hS0 : remaining.card = 0
  · omega
  have hS_pos : (0 : ℝ) < (remaining.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hbound := large_sieve_general 1000 N (p 999) p A hp_prime hp_mono
    (fun i => hp_mono.monotone (Fin.le_last i)) (hp_prime 999).two_le hp_lt hA_card
  have hbound' : (500 : ℝ) * (remaining.card : ℝ) ^ 2 ≤ (14 : ℝ) * (N : ℝ) * (remaining.card : ℝ) := by
    norm_num at hbound
    simpa [remaining] using hbound
  have h10_real : (10 : ℝ) * (remaining.card : ℝ) ≤ (N : ℝ) := by nlinarith
  exact_mod_cast h10_real

end Green44
