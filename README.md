# The Universal Strongly Regular Graph Quantum Ricci Master Equation

**AIRR Persistent Identifier:** `ARR-2026-2F5ZQCTWKZ803TTQ` v1  
**Author:** Lluis Eriksson (`Independent Researcher, Östersund, Sweden`, `editor@airr.science`)  
**Landing Page:** https://airr.science/papers/ARR-2026-2F5ZQCTWKZ803TTQ/

## Overview

This repository contains the manuscript (`paper/paper.tex`, `paper/ARR-2026-2F5ZQCTWKZ803TTQ-v1.pdf`) and dual zero-float verification artifacts proving the **Universal Strongly Regular Graph Quantum Ricci Master Equation**, the **sharp $\mu = 2$ triangle-free curvature phase transition**, **exact global curvatures across infinite families and the Sporadic Simple Group tower up to Fischer $Fi_{22}$ ($43.24$ billion Choi dim)**, and **cospectral quantum BSM separation** of $K_4 \times K_4$ vs.\ Shrikhande and $T(8)$ vs.\ all three Chang graphs.

## Dual Verification (CI Green)

1. **Layer 1 — Standalone `Init`-Only Lean 4.36.0 (`lean/SrgQuantumRicciMasterEquation.lean`):**
   ```bash
   lean -DwarningAsError=true lean/SrgQuantumRicciMasterEquation.lean
   ```
   20 substantive all-parameter theorems, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
2. **Layer 2 — AST-Audited Zero-Float Exact $\mathbb{Q}$ Verifier (`verify/verify_zero_float.py`):**
   ```bash
   python3 verify/verify_zero_float.py
   ```
   `ZERO_FLOAT_AST_CLEAN`, pure standard library (`fractions.Fraction` + Bunch–Kaufman Sylvester $LDL^T$ inertia), 6/6 suites (`master_sha256: d50b63aa7c42b0a831be64d7a40ba5c8d4b5ddd89c1bbad8244615bea4bda376`).
