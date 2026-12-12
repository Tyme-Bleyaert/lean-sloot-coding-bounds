# lean-sloot-coding-bounds

This repository contains a Lean 4 and Mathlib formalization and empirical audit resolving the **Sloot Digital Coding System (SDCS)** — Jan Sloot's 1995–1999 claim that arbitrary full-length movies (gigabytes of video/audio) could be encoded into **8 KB** (`65,536`-bit) keys and reconstructed from a fixed **~370 MB** decoder ROM.

It proves mathematically why universal 8 KB compression is impossible across **all three** standard escape hatches (lossless coding, fixed pre-installed ROM/dictionary lookup, and lossy rate-distortion compression), while formalizing the exact positive boundary of what *is* possible (pre-stored catalog indexing).

Author: Tyme Bleyaert. Licensed under the [Apache License 2.0](LICENSE).

Proof drafting and Lean 4 implementation were developed with AI assistance. All 17 public declarations are machine-checked by Lean 4 with zero sorrys and standard axioms only.

## Formalized Results

### `SlootCoding/InformationTheory.lean` (17 declarations)

- **Lossless Pigeonhole & Variable-Length Barriers** (`sloot_no_universal_fixed_compressor`, `sloot_sum_pow_two_lt`, `sloot_no_strict_variable_length_compressor`, `sloot_compressible_fraction_le`): Proves that no injective lossless encoder maps all `N`-bit files into fixed `k`-bit keys (`k < N`) or into variable-length bitstrings strictly shorter than `N` bits (`∑_{i < N} 2^i = 2^N - 1 < 2^N`), and bounds the representable fraction of `N`-bit files by `2^k / 2^N`.
- **Fixed-Decoder / 370 MB ROM Capacity Wall** (`sloot_fixed_decoder_tuple_barrier`, `sloot_dictionary_linear_growth`, `sloot_370mb_cannot_hold_one_1gb_movie`): Refutes the "pointers into a fixed 370 MB lookup ROM" defense. Any decoder family using an `S`-bit ROM and `k`-bit keys (`k < N`) to reconstruct all `M`-tuples of `N`-bit movies must satisfy `M * (N - k) ≤ S` (linear ROM growth in `M`). As an explicit corollary, a 370 MB ROM (`2,960,000,000` bits) plus an 8 KB key (`65,536` bits) cannot represent all 1 GB movies (`8,000,000,000` bits) even for `M = 1`.
- **Shannon's Source Coding Lower Bound** (`sloot_shannon_source_coding_bound`, `sloot_shannon_uniform_lower_bound`): Proves via Gibbs' inequality (`ln x ≤ x - 1`) that every code satisfying Kraft's condition `∑ 2^(-Lᵢ) ≤ 1` has expected length at least the Shannon entropy `-∑ pᵢ log₂(pᵢ)` (and at least `N` bits on a uniform `N`-bit source).
- **Lossy Rate–Distortion & Hamming-Ball Covering Barrier** (`hammingDist`, `hammingBall`, `hammingBall_card_eq_sum_choose`, `sloot_lossy_covering_barrier`, `binomial_tail_chernoff_entropy_bound`, `sloot_lossy_quarter_distortion_linear_rate`): Refutes the "lossy compression" defense. Proves the exact Hamming-ball cardinality `∑_{j ≤ r} C(N, j)`, the Chernoff–entropy binomial tail bound `(∑_{j ≤ r} C(N, j)) · p^r (1 - p)^(N - r) ≤ 1`, and proves in exact integer arithmetic that even allowing **25% bit corruption** (`r = N / 4`), covering all `N`-bit inputs still forces `16 * k ≥ 3 * N` (`k ≥ 0.1875 * N`, or `≥ 187.5 MB` per `1 GB` source).
- **Positive Boundary: Pre-Stored Catalog Indexing & Complete Dichotomy** (`sloot_catalog_index_exact`, `sloot_complete_dichotomy`): Proves that any fixed catalog of `M ≤ 2^k` pre-stored `N`-bit movies *can* be indexed losslessly with `k`-bit keys — establishing the complete dichotomy between database indexing and universal compression.

## Scope & Limitations

- The impossibility theorems apply to worst-case / high-entropy (incompressible) `N`-bit bitstreams and `M`-tuples. They do **not** forbid compressing tiny structured subsets of low Kolmogorov complexity (such as procedural demos, repetitive synthetic video, or lossy semantic prompts to a generative model that synthesizes a plausible *different* video rather than faithfully reconstructing an arbitrary unseen source).
- Lossy distortion is formalized via bit-level Hamming distance (`hammingDist`); perceptual video distortion still obeys Shannon's rate–distortion lower bound `R(D)` and the identical dictionary-capacity law `S + M · k ≥ M · R(D)`.

## Verification

The library targets `leanprover/lean4:v4.37.0-rc2` with Mathlib `v4.37.0-rc2`. Every public declaration depends only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`, custom axioms, or `native_decide`.

## Building

```bash
lake exe cache get
lake build SlootCoding
```

## Benchmarks

Standalone Python audit (stdlib only) in `bench/bench_sloot_bounds.py`:

- **1 MB lossless check:** High-entropy stream compresses to `1,000,108 B` (`lzma`) / `1,000,311 B` (`zlib`); low-Kolmogorov procedural stream compresses to `1,660 B` (`lzma`).
- **370 MB ROM capacity wall (`M * (N - k) ≤ S`):** Holds at most `0.370` arbitrary `1 GB` movies (`0.023` sets of `16 × 1 GB` parallel demo streams).
- **Lossy rate-distortion (`1 GB` source):** Even at `25%` bit corruption (`p = 0.25`), the Shannon bound requires `188.72 MB` (`23,037×` larger than `8 KB`; Lean exact integer bound `≥ 187.5 MB`).
- **Exact small-`N` Hamming-ball check (`N = 4..64`, `r = N/4`)** and **4-bit pre-stored catalog indexing** (`16` pre-stored 4 KB blobs reconstructed bit-for-bit).

## License

Copyright (c) 2026 Tyme Bleyaert. Released under the [Apache License 2.0](LICENSE).
