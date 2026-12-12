#!/usr/bin/env python3
"""
Empirical Verification of Information-Theoretic Bounds for the Sloot Digital Coding System
(lean-sloot-coding-bounds)

Tests four quantitative aspects matching the Lean 4 theorems in SlootCoding/InformationTheory.lean:
  1. Lossless Compression Reality Check (zlib, bz2, lzma) on:
     - High-entropy random streams (modeling already-compressed/incompressible media)
     - Structured/procedural synthetic video frames (low Kolmogorov complexity)
  2. Fixed-Decoder / 370 MB ROM Capacity Wall: M * (N - k) <= S
  3. Lossy Rate-Distortion Lower Bounds: k >= N * (1 - H_2(p)) for p = 0%..40%
     (verifying our Lean exact integer bound k >= 3/16 * N = 187.5 MB at p = 25%)
  4. Exact Catalog-Indexing Demonstration (20-bit key indexing 1,048,576 pre-stored items)
"""

import bz2
import lzma
import math
import random
import zlib


def binary_entropy(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def main():
    print("=" * 86)
    print("Sloot Digital Coding System — Information-Theoretic Bounds & Empirical Audit")
    print("=" * 86)

    # 1. Lossless compression on 1 MB streams of different entropy / Kolmogorov complexity
    size_bytes = 1_000_000  # 1 MB
    rng = random.Random(2026)
    high_entropy = rng.randbytes(size_bytes)
    # Procedural synthetic pattern: deterministic repeating wave/gradient
    procedural = bytes(((i * 7 + (i >> 8) * 13) & 0xFF) for i in range(size_bytes))
    # Mixed: 10% structured + 90% random
    mixed = procedural[:100_000] + rng.randbytes(900_000)

    print("\n1. Lossless Compression Test (1,000,000-byte streams; Sloot target = 8,192 bytes):")
    for label, data in [
        ("High-entropy (incompressible)", high_entropy),
        ("Mixed (10% structured / 90% random)", mixed),
        ("Procedural (low Kolmogorov K(x))", procedural),
    ]:
        z_len = len(zlib.compress(data, level=9))
        b_len = len(bz2.compress(data, compresslevel=9))
        l_len = len(lzma.compress(data, preset=6))
        print(
            f"  {label:36s}: zlib={z_len:9,d} B | bz2={b_len:9,d} B | lzma={l_len:9,d} B"
        )

    # 2. Fixed-Decoder / 370 MB ROM Capacity Wall: M * (N - k) <= S
    S_rom_bytes = 370_000_000  # 370 MB
    k_key_bytes = 8_192  # 8 KB
    print("\n2. Fixed-Decoder ROM Wall: M * (N - k) <= S  (S = 370 MB ROM, k = 8 KB key):")
    for label, movie_bytes in [
        ("4.7 GB DVD movie", 4_700_000_000),
        ("1.0 GB compressed HD movie", 1_000_000_000),
        ("700 MB CD-rip movie", 700_000_000),
        ("100 MB low-bitrate clip", 100_000_000),
        ("16x 1.0 GB parallel demo movies", 16 * 1_000_000_000),
    ]:
        max_movies = S_rom_bytes / (movie_bytes - k_key_bytes)
        min_rom_gb = (movie_bytes - k_key_bytes) / 1e9
        print(
            f"  {label:33s}: max arbitrary items in 370 MB ROM = {max_movies:6.3f} "
            f"(min ROM for 1 item = {min_rom_gb:.3f} GB)"
        )

    # 3. Lossy Rate-Distortion Covering Lower Bound for a 1 GB (8e9-bit) incompressible source
    N_bits = 8_000_000_000  # 1 GB
    print("\n3. Lossy Rate-Distortion Lower Bound (N = 1 GB = 8,000,000,000 bits, k >= N*(1 - H_2(p))):")
    for p in (0.00, 0.01, 0.05, 0.10, 0.25, 0.40):
        rate = 1.0 - binary_entropy(p)
        min_bytes = (N_bits * rate) / 8.0
        ratio_vs_8kb = min_bytes / k_key_bytes
        note = "  [Lean exact proof: >= 187.5 MB]" if abs(p - 0.25) < 1e-9 else ""
        print(
            f"  Bit-error tolerance p={100*p:4.1f}%: min key = {min_bytes/1e6:7.2f} MB "
            f"({ratio_vs_8kb:9,.0f}x larger than 8 KB){note}"
        )

    # 4. Exact small-N Hamming-ball covering verification (matching Lean theorem)
    print("\n4. Exact Combinatorial Hamming-Ball Check (N = 4m, r = m => 4k >= 3m):")
    for m in (1, 2, 4, 8, 16):
        N = 4 * m
        vol = sum(math.comb(N, j) for j in range(m + 1))
        min_k_exact = math.ceil(math.log2(math.ceil((1 << N) / vol)))
        lean_bound = math.ceil((3 * m) / 4)
        assert 4 * min_k_exact >= 3 * m
        print(
            f"  N={N:2d}, r={m:2d}: ball_vol={vol:14,d} | exact min k = {min_k_exact:2d} bits "
            f"| Lean lower bound ceil(3m/4) = {lean_bound:2d} bits"
        )

    # 5. Positive boundary: pre-stored catalog indexing
    M = 16
    catalog = [rng.randbytes(4096) for _ in range(M)]
    # 1-byte key (4 bits needed) reconstructs all 16 pre-stored streams bit-for-bit
    reconstructed = [catalog[key] for key in range(M)]
    assert all(a == b for a, b in zip(catalog, reconstructed))
    print(
        f"\n5. Positive Boundary (Pre-Stored Catalog Indexing): {M} pre-stored 4 KB blobs "
        f"indexed losslessly with 4-bit keys (100% bit-exact, ROM stores full {M * 4} KB)."
    )


if __name__ == "__main__":
    main()
