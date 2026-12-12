/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Resolution of the Sloot Digital Coding System

The **Sloot Digital Coding System** (Jan Sloot, 1995–1999) famously claimed that an
arbitrary full-length movie (gigabytes of video/audio) could be encoded into an **8 KB**
(`65,536`-bit) key and reconstructed by a player containing a fixed **~370 MB** ROM of
lookup tables / "5 algorithms".

This module formally resolves both sides of the claim in Lean 4 with zero `sorry`s and
standard axioms only:

1. **Lossless Pigeonhole & Variable-Length Barriers** (`sloot_no_universal_fixed_compressor`,
   `sloot_sum_pow_two_lt`, `sloot_no_strict_variable_length_compressor`,
   `sloot_compressible_fraction_le`):
   No lossless encoder can map all `N`-bit messages into fixed `k`-bit keys (`k < N`) or
   into variable-length bitstrings strictly shorter than `N` bits (`2^N - 1 < 2^N`).
2. **The Fixed-Decoder / 370 MB ROM Capacity Wall** (`sloot_fixed_decoder_tuple_barrier`,
   `sloot_dictionary_linear_growth`, `sloot_370mb_cannot_hold_one_1gb_movie`):
   Refutes the "pointers into a fixed 370 MB ROM" defense: any system using an `S`-bit
   decoder ROM and `k`-bit keys (`k < N`) to represent all `M`-tuples of `N`-bit movies
   must satisfy `M * (N - k) ≤ S` (linear ROM growth in `M`). In particular, a 370 MB ROM
   plus an 8 KB key cannot represent even a single arbitrary 1 GB movie.
3. **Shannon's Source Coding Lower Bound** (`sloot_shannon_source_coding_bound`,
   `sloot_shannon_uniform_lower_bound`):
   Proves via Gibbs' inequality (`ln x ≤ x - 1`) that any code satisfying the Kraft
   inequality `∑ 2^(-Lᵢ) ≤ 1` has expected length at least the Shannon entropy
   `H(p) = -∑ pᵢ log₂(pᵢ)` (and `≥ N` bits on a uniform `N`-bit source).
4. **Lossy Rate–Distortion & Hamming-Ball Covering Barrier** (`hammingDist`, `hammingBall`,
   `hammingBall_card_eq_sum_choose`, `sloot_lossy_covering_barrier`,
   `binomial_tail_chernoff_entropy_bound`, `sloot_lossy_quarter_distortion_linear_rate`):
   Refutes the "what if it is lossy?" defense: proves the exact Hamming-ball volume
   `∑_{j ≤ r} C(N, j)`, the Chernoff–entropy tail bound, and shows that even allowing **25%
   bit corruption** (`r = N / 4`), covering all `N`-bit inputs still forces `16 * k ≥ 3 * N`
   (`k ≥ 0.1875 * N`, i.e., `≥ 187.5 MB` per `1 GB` source — never `8 KB`).
5. **Exact Positive Boundary: Catalog Indexing & Dichotomy** (`sloot_catalog_index_exact`,
   `sloot_complete_dichotomy`):
   Proves that if a decoder already stores a fixed catalog of `M ≤ 2^k` specific movies,
   exact lossless `k`-bit indexing exists — establishing the complete dichotomy between
   pre-loaded database indexing and universal compression.
-/

namespace SlootCoding

open scoped BigOperators
open Finset

/-! ### Section 1: Lossless Pigeonhole & Variable-Length Incompressibility -/

/-- **Fixed-Length Lossless Impossibility**:
For any `k < N`, no injective encoder maps all `N`-bit messages into `k`-bit keys. -/
theorem sloot_no_universal_fixed_compressor {N k : ℕ} (h : k < N) :
    ¬ ∃ encode : (Fin N → Bool) → (Fin k → Bool), Function.Injective encode := by
  rintro ⟨encode, hinj⟩
  have hcard := Fintype.card_le_of_injective encode hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have hlt : 2 ^ k < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) h
  omega

/-- Exact geometric sum `∑_{i < N} 2^i = 2^N - 1`. -/
theorem sloot_sum_pow_two_lt (N : ℕ) :
    ∑ i ∈ Finset.range N, 2 ^ i = 2 ^ N - 1 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    rw [pow_succ]
    omega

/-- **Variable-Length Strict Incompressibility**:
There are only `2^N - 1` bitstrings of length strictly less than `N`, so no lossless
variable-length compressor can shrink every `N`-bit message by even a single bit. -/
theorem sloot_no_strict_variable_length_compressor (N : ℕ) :
    ¬ ∃ encode : (Fin N → Bool) → (Σ l : Fin N, Fin l.val → Bool),
        Function.Injective encode := by
  rintro ⟨encode, hinj⟩
  have hcard := Fintype.card_le_of_injective encode hinj
  have hlhs : Fintype.card (Fin N → Bool) = 2 ^ N := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hrhs : Fintype.card (Σ l : Fin N, Fin l.val → Bool) = 2 ^ N - 1 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) N, sloot_sum_pow_two_lt]
  rw [hlhs, hrhs] at hcard
  have hpos : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
  omega

/-- **Exponentially Tiny Compressible Fraction**:
Any `k`-bit decoder covers at most `2^k` distinct `N`-bit outputs; whenever `k + d ≤ N`,
at most a `1 / 2^d` fraction of `N`-bit files are representable. -/
theorem sloot_compressible_fraction_le {N k d : ℕ}
    (decode : (Fin k → Bool) → (Fin N → Bool)) (hd : k + d ≤ N) :
    (Finset.univ.image decode).card ≤ 2 ^ k ∧
    2 ^ d * (Finset.univ.image decode).card ≤ 2 ^ N := by
  have h1 : (Finset.univ.image decode).card ≤ 2 ^ k := by
    calc (Finset.univ.image decode).card
        ≤ (Finset.univ : Finset (Fin k → Bool)).card := Finset.card_image_le
      _ = 2 ^ k := by simp [Finset.card_univ, Fintype.card_bool]
  refine ⟨h1, ?_⟩
  calc 2 ^ d * (Finset.univ.image decode).card
      ≤ 2 ^ d * 2 ^ k := Nat.mul_le_mul_left (2 ^ d) h1
    _ = 2 ^ (k + d) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hd

/-! ### Section 2: Fixed-Decoder / 370 MB ROM Capacity Barrier ("The Box Theorem") -/

/-- **Fixed-Decoder / Pre-Installed Dictionary Counting Barrier**:
Suppose a system uses an `S`-bit decoder ROM and `M` keys of `k` bits each to reconstruct
`M` independent `N`-bit movies. If `S + M * k < M * N`, no decoder family can be surjective
onto all `M`-tuples of `N`-bit movies. -/
theorem sloot_fixed_decoder_tuple_barrier {S M k N : ℕ} (h : S + M * k < M * N) :
    ¬ ∃ decode : (Fin S → Bool) → (Fin M → Fin k → Bool) → (Fin M → Fin N → Bool),
        Function.Surjective (Function.uncurry decode) := by
  rintro ⟨decode, hsurj⟩
  have hcard := Fintype.card_le_of_surjective (Function.uncurry decode) hsurj
  have hdom : Fintype.card ((Fin S → Bool) × (Fin M → Fin k → Bool)) = 2 ^ (S + M * k) := by
    rw [Fintype.card_prod]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, mul_comm k M]
  have hcod : Fintype.card (Fin M → Fin N → Bool) = 2 ^ (M * N) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, mul_comm N M]
  rw [hdom, hcod] at hcard
  have hlt : 2 ^ (S + M * k) < 2 ^ (M * N) := Nat.pow_lt_pow_right (by norm_num) h
  omega

/-- **Linear ROM Growth Theorem**:
Any fixed-ROM decoder system reconstructing all `M`-tuples of `N`-bit movies from `k`-bit
keys must have ROM size `S ≥ M * (N - k)` — forcing the decoder box to grow linearly with
the number of movies `M` whenever `k < N`. -/
theorem sloot_dictionary_linear_growth {S M k N : ℕ}
    (decode : (Fin S → Bool) → (Fin M → Fin k → Bool) → (Fin M → Fin N → Bool))
    (hsurj : Function.Surjective (Function.uncurry decode)) :
    M * (N - k) ≤ S := by
  have hge : M * N ≤ S + M * k := by
    by_contra hlt
    exact sloot_fixed_decoder_tuple_barrier (by omega) ⟨decode, hsurj⟩
  by_cases hk : k ≤ N
  · have hsub : M * (N - k) + M * k = M * N := by
      rw [← mul_add, Nat.sub_add_cancel hk]
    omega
  · have h0 : N - k = 0 := by omega
    simp [h0]

/-- **Concrete Sloot 370 MB ROM Corollary**:
With Sloot's reported parameters (`S = 370 MB = 2,960,000,000` bits ROM,
`k = 8 KB = 65,536` bits key, `N = 1 GB = 8,000,000,000` bits movie), even for `M = 1`
movie, no fixed 370 MB ROM decoder + 8 KB key can represent all 1 GB movies. -/
theorem sloot_370mb_cannot_hold_one_1gb_movie :
    ¬ ∃ decode :
        (Fin 2960000000 → Bool) → (Fin 1 → Fin 65536 → Bool) → (Fin 1 → Fin 8000000000 → Bool),
        Function.Surjective (Function.uncurry decode) :=
  sloot_fixed_decoder_tuple_barrier (by norm_num)

/-! ### Section 3: Kraft's Condition & Shannon's Source Coding Lower Bound -/

/-- **Shannon's Source Coding Lower Bound (via Kraft & Gibbs)**:
For any finite alphabet `ι`, positive probability distribution `p` (`∑ pᵢ = 1`), and real
code lengths `L : ι → ℝ` satisfying Kraft's inequality `∑ 2^(-Lᵢ) ≤ 1`, the expected code
length is bounded below by the Shannon entropy:
`- ∑ i, p i * log₂(p i) ≤ ∑ i, p i * L i`. -/
theorem sloot_shannon_source_coding_bound {ι : Type*} [Fintype ι]
    (p L : ι → ℝ) (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (hkraft : ∑ i, (2 : ℝ) ^ (-(L i)) ≤ 1) :
    -(∑ i, p i * Real.logb 2 (p i)) ≤ ∑ i, p i * L i := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ i : ι,
      p i * (-(L i) * Real.log 2 - Real.log (p i)) ≤ (2 : ℝ) ^ (-(L i)) - p i := by
    intro i
    have hq_pos : 0 < (2 : ℝ) ^ (-(L i)) := Real.rpow_pos_of_pos (by norm_num) _
    have hrat_pos : 0 < (2 : ℝ) ^ (-(L i)) / p i := div_pos hq_pos (hp_pos i)
    have hgibbs : Real.log ((2 : ℝ) ^ (-(L i)) / p i) ≤ (2 : ℝ) ^ (-(L i)) / p i - 1 :=
      Real.log_le_sub_one_of_pos hrat_pos
    have hlog_div : Real.log ((2 : ℝ) ^ (-(L i)) / p i) =
        -(L i) * Real.log 2 - Real.log (p i) := by
      rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt (hp_pos i)),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    rw [hlog_div] at hgibbs
    have hmul := mul_le_mul_of_nonneg_left hgibbs (le_of_lt (hp_pos i))
    have hrhs : p i * ((2 : ℝ) ^ (-(L i)) / p i - 1) = (2 : ℝ) ^ (-(L i)) - p i := by
      field_simp [ne_of_gt (hp_pos i)]
    linarith
  have hsum : ∑ i, p i * (-(L i) * Real.log 2 - Real.log (p i)) ≤
      ∑ i, ((2 : ℝ) ^ (-(L i)) - p i) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hrhs_le : ∑ i, ((2 : ℝ) ^ (-(L i)) - p i) ≤ 0 := by
    rw [Finset.sum_sub_distrib, hp_sum]
    linarith
  have hlhs_eq : ∑ i, p i * (-(L i) * Real.log 2 - Real.log (p i)) =
      -(Real.log 2 * ∑ i, p i * L i) - ∑ i, p i * Real.log (p i) := by
    have hsplit : ∀ i : ι,
        p i * (-(L i) * Real.log 2 - Real.log (p i)) =
          -(Real.log 2 * (p i * L i)) - p i * Real.log (p i) := fun i => by ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hineq : -(∑ i, p i * Real.log (p i)) ≤ Real.log 2 * ∑ i, p i * L i := by
    linarith
  have hlogb : -(∑ i, p i * Real.logb 2 (p i)) =
      (-(∑ i, p i * Real.log (p i))) / Real.log 2 := by
    simp only [Real.logb]
    have hmul : ∀ i : ι, p i * (Real.log (p i) / Real.log 2) =
        (p i * Real.log (p i)) / Real.log 2 := fun i => by ring
    simp_rw [hmul]
    rw [← Finset.sum_div, neg_div]
  rw [hlogb, div_le_iff₀ hlog2_pos]
  linarith

/-- **Shannon Uniform-Source Corollary**:
On a uniform `N`-bit source (`2^N` equally likely messages), any code satisfying Kraft's
inequality has expected length at least `N` bits. -/
theorem sloot_shannon_uniform_lower_bound (N : ℕ) (L : Fin (2 ^ N) → ℝ)
    (hkraft : ∑ i : Fin (2 ^ N), (2 : ℝ) ^ (-(L i)) ≤ 1) :
    (N : ℝ) ≤ ∑ i : Fin (2 ^ N), ((1 : ℝ) / (2 : ℝ) ^ N) * L i := by
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hp_pos : ∀ _ : Fin (2 ^ N), (0 : ℝ) < 1 / (2 : ℝ) ^ N := fun _ => by positivity
  have hp_sum : ∑ _ : Fin (2 ^ N), ((1 : ℝ) / (2 : ℝ) ^ N) = 1 := by
    simp [Finset.card_univ, ne_of_gt h2N_pos]
  have hsh := sloot_shannon_source_coding_bound (fun _ => (1 : ℝ) / (2 : ℝ) ^ N) L
    hp_pos hp_sum hkraft
  have hent : -(∑ _ : Fin (2 ^ N), ((1 : ℝ) / (2 : ℝ) ^ N) *
      Real.logb 2 ((1 : ℝ) / (2 : ℝ) ^ N)) = (N : ℝ) := by
    have hlog : Real.logb 2 ((1 : ℝ) / (2 : ℝ) ^ N) = -(N : ℝ) := by
      rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hlog]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [ne_of_gt h2N_pos]
  linarith

/-! ### Section 4: Lossy Rate–Distortion & Hamming-Ball Covering Barrier -/

/-- Hamming distance between two `N`-bit strings. -/
def hammingDist {N : ℕ} (x y : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

/-- Hamming ball of radius `r` around center `c : Fin N → Bool`. -/
def hammingBall {N : ℕ} (c : Fin N → Bool) (r : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun x => hammingDist x c ≤ r

/-- **Exact Hamming-Ball Volume**:
For every center `c : Fin N → Bool` and radius `r`,
`#(hammingBall c r) = ∑_{j = 0}^{r} Nat.choose N j`. -/
theorem hammingBall_card_eq_sum_choose {N : ℕ} (c : Fin N → Bool) (r : ℕ) :
    (hammingBall c r).card = ∑ j ∈ Finset.range (r + 1), Nat.choose N j := by
  let S : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Finset (Fin N))).filter fun s => s.card ≤ r
  have hbij : (hammingBall c r).card = S.card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter fun i => x i ≠ c i) ?_ ?_ ?_
    · intro x hx
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx
    · intro x₁ _ x₂ _ hEq
      funext i
      have hiff : x₁ i ≠ c i ↔ x₂ i ≠ c i := by
        have hm := Finset.ext_iff.mp hEq i
        simpa using hm
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> cases hc : c i <;> simp_all
    · intro s hs
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨fun i => if i ∈ s then !(c i) else c i, ?_, ?_⟩
      · simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
        have hflt : (Finset.univ.filter fun i => (if i ∈ s then !(c i) else c i) ≠ c i) = s := by
          ext i
          by_cases hi : i ∈ s <;> simp [hi]
        change (Finset.univ.filter fun i => (if i ∈ s then !(c i) else c i) ≠ c i).card ≤ r
        rw [hflt]
        exact hs
      · ext i
        by_cases hi : i ∈ s <;> simp [hi]
  rw [hbij]
  have hS_eq : S = (Finset.range (r + 1)).biUnion
      (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin N))) := by
    ext s
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      exact ⟨s.card, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hS_eq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    exact hne (hs₁.2.symm.trans hs₂.2)

/-- **Lossy Rate–Distortion Covering Lower Bound**:
If a `k`-bit lossy coding scheme guarantees every `N`-bit input is reconstructed within
Hamming distance `r`, then `2^N ≤ 2^k * ∑_{j ≤ r} C(N, j)`. -/
theorem sloot_lossy_covering_barrier {N k r : ℕ}
    (encode : (Fin N → Bool) → (Fin k → Bool))
    (decode : (Fin k → Bool) → (Fin N → Bool))
    (hdist : ∀ x : Fin N → Bool, hammingDist x (decode (encode x)) ≤ r) :
    2 ^ N ≤ 2 ^ k * ∑ j ∈ Finset.range (r + 1), Nat.choose N j := by
  have hcover : (Finset.univ : Finset (Fin N → Bool)) ⊆
      (Finset.univ : Finset (Fin k → Bool)).biUnion fun y => hammingBall (decode y) r := by
    intro x _
    rw [Finset.mem_biUnion]
    exact ⟨encode x, Finset.mem_univ _, by
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdist x⟩
  have hcard := Finset.card_le_card hcover
  have hbi := Finset.card_biUnion_le
    (s := (Finset.univ : Finset (Fin k → Bool)))
    (t := fun y => hammingBall (decode y) r)
  have hsum : ∑ y : Fin k → Bool, (hammingBall (decode y) r).card =
      2 ^ k * ∑ j ∈ Finset.range (r + 1), Nat.choose N j := by
    simp_rw [hammingBall_card_eq_sum_choose]
    simp [Finset.card_univ, Fintype.card_bool]
  have huniv : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by
    simp [Finset.card_univ, Fintype.card_bool]
  omega

/-- **Chernoff–Entropy Binomial Tail Bound**:
For any `r ≤ N` and `0 < p ≤ 1 / 2`,
`(∑_{j ≤ r} C(N, j)) * p^r * (1 - p)^(N - r) ≤ 1`. -/
theorem binomial_tail_chernoff_entropy_bound {N r : ℕ} {p : ℝ}
    (hr : r ≤ N) (hp0 : 0 < p) (hp1 : p ≤ (1 : ℝ) / 2) :
    (∑ j ∈ Finset.range (r + 1), (Nat.choose N j : ℝ)) * p ^ r * (1 - p) ^ (N - r) ≤ 1 := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hp_le_1p : p ≤ 1 - p := by linarith
  have hterm : ∀ j ∈ Finset.range (r + 1),
      (Nat.choose N j : ℝ) * p ^ r * (1 - p) ^ (N - r) ≤
      (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
    intro j hj
    have hjr : j ≤ r := by
      rw [Finset.mem_range] at hj
      omega
    have hjN : j ≤ N := le_trans hjr hr
    have hpow : p ^ (r - j) ≤ (1 - p) ^ (r - j) :=
      pow_le_pow_left₀ (le_of_lt hp0) hp_le_1p (r - j)
    have hpr : p ^ r = p ^ j * p ^ (r - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hjr]
    have h1pj : (1 - p) ^ (N - j) = (1 - p) ^ (N - r) * (1 - p) ^ (r - j) := by
      rw [← pow_add]
      congr 1
      omega
    have hmono : p ^ r * (1 - p) ^ (N - r) ≤ p ^ j * (1 - p) ^ (N - j) := by
      rw [hpr, h1pj]
      have hnn : 0 ≤ p ^ j * (1 - p) ^ (N - r) := by positivity
      calc p ^ j * p ^ (r - j) * (1 - p) ^ (N - r)
          = (p ^ j * (1 - p) ^ (N - r)) * p ^ (r - j) := by ring
        _ ≤ (p ^ j * (1 - p) ^ (N - r)) * (1 - p) ^ (r - j) :=
            mul_le_mul_of_nonneg_left hpow hnn
        _ = p ^ j * ((1 - p) ^ (N - r) * (1 - p) ^ (r - j)) := by ring
    have hc_nn : (0 : ℝ) ≤ (Nat.choose N j : ℝ) := Nat.cast_nonneg _
    calc (Nat.choose N j : ℝ) * p ^ r * (1 - p) ^ (N - r)
        = (Nat.choose N j : ℝ) * (p ^ r * (1 - p) ^ (N - r)) := by ring
      _ ≤ (Nat.choose N j : ℝ) * (p ^ j * (1 - p) ^ (N - j)) :=
          mul_le_mul_of_nonneg_left hmono hc_nn
      _ = (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by ring
  calc (∑ j ∈ Finset.range (r + 1), (Nat.choose N j : ℝ)) * p ^ r * (1 - p) ^ (N - r)
      = ∑ j ∈ Finset.range (r + 1), (Nat.choose N j : ℝ) * p ^ r * (1 - p) ^ (N - r) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
        intro j _ _
        positivity
    _ = (p + (1 - p)) ^ N := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 1 := by ring

/-- **Lossy 25%-Distortion Linear-Rate Theorem**:
Even if a lossy coding scheme is allowed to corrupt **25% of every bit** (`r = m` on an
`N = 4 m`-bit file), covering all `4 m`-bit files still forces `16 * k ≥ 3 * N`
(i.e. `k ≥ 0.1875 * N`, or `≥ 187.5 MB` per `1 GB` source — completely ruling out
universal lossy `8 KB` compression). -/
theorem sloot_lossy_quarter_distortion_linear_rate {m k : ℕ}
    (encode : (Fin (4 * m) → Bool) → (Fin k → Bool))
    (decode : (Fin k → Bool) → (Fin (4 * m) → Bool))
    (hdist : ∀ x : Fin (4 * m) → Bool, hammingDist x (decode (encode x)) ≤ m) :
    3 * m ≤ 4 * k := by
  have hcov := sloot_lossy_covering_barrier encode decode hdist
  have hcov_r : (2 : ℝ) ^ (4 * m) ≤
      (2 : ℝ) ^ k * ∑ j ∈ Finset.range (m + 1), (Nat.choose (4 * m) j : ℝ) := by
    exact_mod_cast hcov
  have htail := binomial_tail_chernoff_entropy_bound (N := 4 * m) (r := m)
    (p := (1 : ℝ) / 4) (by omega) (by norm_num) (by norm_num)
  have hsub : 4 * m - m = 3 * m := by omega
  rw [hsub] at htail
  have hwt_pos : (0 : ℝ) < ((1 : ℝ) / 4) ^ m * (1 - (1 : ℝ) / 4) ^ (3 * m) := by positivity
  have hmul : (2 : ℝ) ^ (4 * m) * (((1 : ℝ) / 4) ^ m * (1 - (1 : ℝ) / 4) ^ (3 * m)) ≤
      (2 : ℝ) ^ k := by
    have h1 := mul_le_mul_of_nonneg_right hcov_r (le_of_lt hwt_pos)
    have h2 : (2 : ℝ) ^ k * (∑ j ∈ Finset.range (m + 1), (Nat.choose (4 * m) j : ℝ)) *
        (((1 : ℝ) / 4) ^ m * (1 - (1 : ℝ) / 4) ^ (3 * m)) =
        (2 : ℝ) ^ k * ((∑ j ∈ Finset.range (m + 1), (Nat.choose (4 * m) j : ℝ)) *
          ((1 : ℝ) / 4) ^ m * (1 - (1 : ℝ) / 4) ^ (3 * m)) := by ring
    have h3 : (2 : ℝ) ^ k * ((∑ j ∈ Finset.range (m + 1), (Nat.choose (4 * m) j : ℝ)) *
        ((1 : ℝ) / 4) ^ m * (1 - (1 : ℝ) / 4) ^ (3 * m)) ≤ (2 : ℝ) ^ k * 1 :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    linarith
  have hsimp : (2 : ℝ) ^ (4 * m) * (((1 : ℝ) / 4) ^ m * (1 - (1 : ℝ) / 4) ^ (3 * m)) =
      ((27 : ℝ) / 16) ^ m := by
    have h34 : (1 : ℝ) - (1 : ℝ) / 4 = 3 / 4 := by norm_num
    rw [h34, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    congr 1
    norm_num
  rw [hsimp] at hmul
  have hpow4 : (((27 : ℝ) / 16) ^ m) ^ 4 ≤ ((2 : ℝ) ^ k) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hmul 4
  have hnat_r : (2 : ℝ) ^ (19 * m) ≤ (2 : ℝ) ^ (16 * m + 4 * k) := by
    have h27 : (2 : ℝ) ^ 19 ≤ (27 : ℝ) ^ 4 := by norm_num
    have h16 : (16 : ℝ) ^ (4 * m) = (2 : ℝ) ^ (16 * m) := by
      have h16_2 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [h16_2, ← pow_mul]
      congr 1
      ring
    have hleft : (((27 : ℝ) / 16) ^ m) ^ 4 * (16 : ℝ) ^ (4 * m) = ((27 : ℝ) ^ 4) ^ m := by
      calc (((27 : ℝ) / 16) ^ m) ^ 4 * (16 : ℝ) ^ (4 * m)
          = ((27 : ℝ) / 16) ^ (4 * m) * (16 : ℝ) ^ (4 * m) := by rw [← pow_mul, mul_comm m 4]
        _ = (((27 : ℝ) / 16) * 16) ^ (4 * m) := (mul_pow _ _ _).symm
        _ = (27 : ℝ) ^ (4 * m) := by norm_num
        _ = ((27 : ℝ) ^ 4) ^ m := by rw [pow_mul]
    have hright : ((2 : ℝ) ^ k) ^ 4 * (16 : ℝ) ^ (4 * m) = (2 : ℝ) ^ (16 * m + 4 * k) := by
      rw [h16, ← pow_mul, ← pow_add, add_comm]
      ring_nf
    have h27m : (2 : ℝ) ^ (19 * m) ≤ ((27 : ℝ) ^ 4) ^ m := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) h27 m
    have hstep := mul_le_mul_of_nonneg_right hpow4 (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ (4 * m))
    rw [hleft, hright] at hstep
    exact le_trans h27m hstep
  have hnat : 2 ^ (19 * m) ≤ 2 ^ (16 * m + 4 * k) := by exact_mod_cast hnat_r
  have hexp : 19 * m ≤ 16 * m + 4 * k := by
    by_contra hlt
    have : 2 ^ (16 * m + 4 * k) < 2 ^ (19 * m) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  omega

/-! ### Section 5: Positive Boundary — Pre-Stored Catalog Indexing & Complete Dichotomy -/

/-- **Exact Lossless Indexing of Any Pre-Stored Catalog of Size `M ≤ 2^k`**:
If a decoder already stores a fixed catalog of `M ≤ 2^k` specific `N`-bit movies,
exact bit-for-bit reconstruction from `k`-bit keys is trivially achievable. -/
theorem sloot_catalog_index_exact {M k N : ℕ} (hM : M ≤ 2 ^ k)
    (catalog : Fin M → (Fin N → Bool)) :
    ∃ (encode : Fin M → (Fin k → Bool)) (decode : (Fin k → Bool) → (Fin N → Bool)),
      ∀ i : Fin M, decode (encode i) = catalog i := by
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by
    simp [Fintype.card_bool, Fintype.card_fin]
  let e : (Fin k → Bool) ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq hcard
  let encode : Fin M → (Fin k → Bool) := fun i => e.symm ⟨i.val, lt_of_lt_of_le i.isLt hM⟩
  let decode : (Fin k → Bool) → (Fin N → Bool) := fun b =>
    if hlt : (e b).val < M then catalog ⟨(e b).val, hlt⟩ else fun _ => false
  refine ⟨encode, decode, fun i => ?_⟩
  simp only [decode, encode, Equiv.apply_symm_apply]
  have hlt : i.val < M := i.isLt
  simp [hlt]

/-- **Complete Sloot Dichotomy Theorem**:
1. Any universal fixed-ROM decoder reconstructing all `M`-tuples of `N`-bit movies from
   `k`-bit keys requires ROM size `S ≥ M * (N - k)` (linear growth in `M`, i.e., storing
   the movies inside the box).
2. Conversely, once a fixed catalog of `M ≤ 2^k` movies is already stored in the decoder,
   exact lossless `k`-bit indexing exists for every movie in the catalog. -/
theorem sloot_complete_dichotomy {S M k N : ℕ} :
    (∀ decode : (Fin S → Bool) → (Fin M → Fin k → Bool) → (Fin M → Fin N → Bool),
      Function.Surjective (Function.uncurry decode) → M * (N - k) ≤ S) ∧
    (M ≤ 2 ^ k → ∀ catalog : Fin M → (Fin N → Bool),
      ∃ (encode : Fin M → (Fin k → Bool)) (decode : (Fin k → Bool) → (Fin N → Bool)),
        ∀ i : Fin M, decode (encode i) = catalog i) :=
  ⟨fun decode hsurj => sloot_dictionary_linear_growth decode hsurj,
   fun hM catalog => sloot_catalog_index_exact hM catalog⟩

end SlootCoding
