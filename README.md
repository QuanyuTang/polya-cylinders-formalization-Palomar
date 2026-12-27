# Strict Semiclassical Bounds for Riesz Means of Order 1/2

**Authors:** Xiang He, Quanyu Tang, Zuoqin Wang

This project proves the strict two-sided half-order Riesz mean inequality in Lean 4 and establishes the sharpness of the semiclassical constant on each side. It also proves the strict Dirichlet and Neumann inequalities in Pólya's conjecture for cylinders $(0,a) \times \Omega$.

| Manuscript result | Real-valued Lean declaration |
| --- | --- |
| Theorem 1.1, equation (1.3) · Half-order Riesz means | [`PolyaCylinders.theorem_half_real`](PolyaCylinders/Real.lean#L76-L85) |
| Corollary 1.2, equation (1.6) · Cylinders | [`PolyaCylinders.theorem_cylinder_real`](PolyaCylinders/Real.lean#L60-L73) |

Gemini assisted with the original formalization. Codex contributed additional Lean proofs, including the finiteness arguments needed for the two real-valued statements.

[Main proof](PolyaCylinders/Main.lean) · [Palomar Challenge](Challenge.lean) · [Palomar Solution](Solution.lean) · [Verification audit](verification/Audit.lean) · [Metadata](formalization.yaml)

## What is proved and formalized

Let $n \ge 1$ and let $\Omega \subset \mathbb{R}^n$ be a nonempty, bounded, connected open set such that the embedding $H^1(\Omega) \hookrightarrow L^2(\Omega)$ is compact (no Lipschitz boundary assumption is required).

- **Dirichlet Laplacian:** eigenvalues $0 \lt \lambda_1(\Omega) \le \lambda_2(\Omega) \le \cdots$ are defined variationally by the Courant–Fischer min–max formula for the energy form $`\sum_{i=1}^n \|D_i u\|_{L^2(\mathbb{R}^n)}^2`$ on $H^1_0(\Omega; \mathbb{R})$ (the closure of $C_c^\infty(\Omega; \mathbb{R})$ in $L^2(\mathbb{R}^n) \oplus L^2(\mathbb{R}^n)^n$), indexed from $1$ and repeated with multiplicity.
- **Neumann Laplacian:** eigenvalues $0 = \mu_0(\Omega) \le \mu_1(\Omega) \le \cdots$ are defined variationally by the Courant–Fischer min–max formula for the energy form $`\sum_{i=1}^n \|D_i u\|_{L^2(\Omega)}^2`$ on $H^1(\Omega; \mathbb{C})$ (weak gradients in $L^2(\Omega; \mathbb{C})^n$), indexed from $0$ and repeated with multiplicity.
- **Constants:** let $\omega_s = |B_1^s|$ be the volume of the open unit ball in $\mathbb{R}^s$, and define

```math
L^{\mathrm{cl}}_{\gamma, s} = \frac{\Gamma(1 + \gamma)}{(4\pi)^{s/2}\,\Gamma(1 + \gamma + s/2)},
\qquad
L_{1/2, n} = L^{\mathrm{cl}}_{1/2, n} = \frac{\omega_{n+1}}{2^{n+1}\pi^n}.
```

The following six results appear in Palomar verification order. `Challenge.lean` states them in the `PalomarPolyaCylinders` namespace, `PolyaCylinders/Main.lean` proves them, and `Solution.lean` exports them.

### 1. Strict Pólya inequalities on cylinders (`theorem_cylinder`)

For every $n \ge 1$, every bounded domain $\Omega \subset \mathbb{R}^n$ with compact embedding $H^1(\Omega) \hookrightarrow L^2(\Omega)$, every $a \gt 0$, and every integer $k \ge 1$, with $\Omega_a = (0, a) \times \Omega \subset \mathbb{R}^{n+1}$,

```math
\mu_k(\Omega_a) < 4\pi^2 \left(\frac{k}{\omega_{n+1}\,a\,|\Omega|}\right)^{2/(n+1)} < \lambda_k(\Omega_a).
```

### 2. Strict two-sided half-order Riesz inequality (`theorem_half`)

For $\Omega$ as above and every $\lambda \gt 0$,

```math
\mathcal{R}^D_\Omega(\lambda) < L_{1/2, n}\,|\Omega|\,\lambda^{(n+1)/2} < \mathcal{R}^N_\Omega(\lambda),
```

where $`\mathcal{R}^D_\Omega(\lambda) = \sum_{j=1}^{\infty} (\lambda - \lambda_j(\Omega))_+^{1/2}`$ and $`\mathcal{R}^N_\Omega(\lambda) = \sum_{j=0}^{\infty} (\lambda - \mu_j(\Omega))_+^{1/2}`$.

### 3. Dirichlet cylinder inequality for general finite-measure open sets (`strict_polya_cylinder_dirichlet`)

For every $n \ge 1$, every nonempty open set $\Omega \subset \mathbb{R}^n$ of finite measure, every $a \gt 0$, and every integer $k \ge 1$,

```math
4\pi^2 \left(\frac{k}{\omega_{n+1}\,a\,|\Omega|}\right)^{2/(n+1)} < \lambda_k((0, a) \times \Omega).
```

### 4. Dirichlet half-order Riesz inequality for general finite-measure open sets (`strict_dirichlet_half_order_riesz`)

For every $n \ge 1$, every nonempty open set $\Omega \subset \mathbb{R}^n$ of finite measure, and every $\lambda \gt 0$,

```math
\mathcal{R}^D_\Omega(\lambda) < L_{1/2, n}\,|\Omega|\,\lambda^{(n+1)/2}.
```

### 5. Optimality of $L_{1/2, n}$ for the Dirichlet bound (`strict_dirichlet_half_order_riesz_optimal`)

For every $n \ge 1$ and every $C \lt L_{1/2, n}$, there exist a nonempty open set $\Omega \subset \mathbb{R}^n$ of finite measure and $\lambda \gt 0$ such that $`C\,|\Omega|\,\lambda^{(n+1)/2} \lt \mathcal{R}^D_\Omega(\lambda)`$.

### 6. Optimality of $L_{1/2, n}$ for the Neumann bound (`strict_neumann_half_order_riesz_optimal`)

For every $n \ge 1$ and every $C \gt L_{1/2, n}$, there exist a bounded domain $\Omega \subset \mathbb{R}^n$ with compact embedding $H^1(\Omega) \hookrightarrow L^2(\Omega)$ and $\lambda \gt 0$ such that $`\mathcal{R}^N_\Omega(\lambda) \lt C\,|\Omega|\,\lambda^{(n+1)/2}`$.

## Correspondence with the manuscript

The formal proofs of Theorem 1.1 and Corollary 1.2 differ from the manuscript in some intermediate steps.

- **Dirichlet.** The manuscript uses Brouwer's fixed point theorem to choose a symmetric positive definite matrix $B$. In [the Lean construction](DirichletHalfOrder/Path.lean), $B$ is lower triangular and the matrix path remains symmetric. The [equivariant zero theorem](DirichletHalfOrder/EquivParityFinal.lean) uses a mod-2 parity argument for matrix size at least two. The [scalar estimates](DirichletHalfOrder/ScalarLine.lean) use different auxiliary weights and coefficients, including $\beta=495/1000$ and $\kappa=873/1000$ in place of $2/5$ and $3/4$. The sharp constant $L_{1/2,n}$ is unchanged.
- **Neumann.** The [trace argument](NeumannHalfOrder/LineTrace.lean) constructs a finite orthonormal family of trial functions and transfers the resulting bound by a termwise min–max comparison. This gives the variational form of the trace inequality needed for the Riesz mean estimate.

Labels such as `lem:zero` in source comments are internal references. Use the Lean declaration names to locate the proofs.

The Lean proof of Corollary 1.2 counts Dirichlet eigenvalues **at or below** the threshold and Neumann eigenvalues **strictly below** it. At the proposed bound for index $k$, these counts are respectively at most $k-1$ and at least $k+1$. This excludes equality on both sides, including at repeated eigenvalues. See [the Dirichlet count](DirichletHalfOrder/ProductCubes.lean) and [the Neumann product basis](NeumannHalfOrder/Cylinder.lean).

The six Palomar statements use extended nonnegative reals for the variational infima and infinite sums. [Real.lean](PolyaCylinders/Real.lean) proves that the Dirichlet cylinder eigenvalue and the Neumann Riesz mean are finite under the stated hypotheses. The opposite endpoints are finite by the upper bounds. Import `PolyaCylinders` for the resulting real-valued theorems `PolyaCylinders.theorem_cylinder_real` and `PolyaCylinders.theorem_half_real`.

For the sharpness result in Section 2, [the Dirichlet proof](PolyaCylinders/Main.lean#L269) and [the Neumann proof](PolyaCylinders/Main.lean#L344) both use open cubes at energy one. In particular, `PolyaCylinders.strict_dirichlet_half_order_riesz_optimal_compact_H1` proves Dirichlet sharpness within the class of domains in Theorem 1.1. The [axiom audit](verification/Audit.lean) checks the two real-valued results and the Dirichlet sharpness result for this class alongside the six original Palomar exports.

## Proof architecture

| Component | Contents |
| --- | --- |
| `Challenge.lean` | Standalone Palomar statement of record (imports only `Mathlib`; contains the 6 deliberate `sorry` placeholders) |
| `Solution.lean` | Standalone Palomar solution exporting all 6 theorems without `sorry`, `native_decide`, or custom axioms |
| `DirichletHalfOrder/` | Unconditional formalization of the strict Dirichlet half-order Riesz inequality on arbitrary nonempty finite-measure open sets, strict Dirichlet Pólya inequalities on cylinders, equivalence of counting and eigenvalue forms, and optimality via open cubes |
| `NeumannHalfOrder/` | Variational trace inequality for one-dimensional matrix Schrödinger operators, strict Neumann half-order bound, spectral characterization and product eigenbasis using cosines |
| `PolyaCylinders/Defs.lean` | Combined `leftCylinder`, `H1Submodule`, `h1ToL2`, and `IsBoundedDomainCompactH1` definitions |
| `PolyaCylinders/CoordSwap.lean` | Linear isometry equivalence bridging $(0, a) \times \Omega$ and $\Omega \times (0, a)$ for both Dirichlet and Neumann spectra |
| `PolyaCylinders/OpenCubeLip.lean` | Proof that open cubes $(0, s)^n$ are bounded Lipschitz open sets (via inward diagonal epigraph charts) |
| `PolyaCylinders/NeumannCompactH1.lean` | Isometric identification of the two Sobolev space definitions, compactness for bounded Lipschitz domains and existence of a Neumann eigenbasis under the compact embedding hypothesis |
| `PolyaCylinders/Main.lean` | Assembly of the six Palomar results, including sharpness via cubes, and Dirichlet sharpness on the compact embedding class |
| `PolyaCylinders/Real.lean` | Finiteness of the endpoints and both strict inequalities over the reals |
| `verification/Audit.lean` | Guarded `#print axioms` checks and `rfl` definitional-equality checks across `PalomarPolyaCylinders`, `PolyaCylinders`, `DirichletHalfOrder`, and `NeumannHalfOrder` |

## Dependencies and axioms

- **Lean toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`)
- **Lean-FunctionSpaces:** [`mario-ullrich/Lean-FunctionSpaces`](https://github.com/mario-ullrich/Lean-FunctionSpaces) pinned at `5eadda557e3db231987b9def755695b4a83a89d2` (used for `CompactDenseEmbedding` spectral theory and for Rellich compactness on the cubes witnessing both sharp constants)
- **Axioms used:** `[propext, Classical.choice, Quot.sound]` only (verified by `verification/Audit.lean`).

## Verification and reproduction

The manuscript links to [commit `7ecc63a`](https://github.com/QuanyuTang/polya-cylinders-formalization-Palomar/tree/7ecc63aa6f46a3b566ea9f6d22623c694e0fb190). Its [verification run](https://github.com/QuanyuTang/polya-cylinders-formalization-Palomar/actions/runs/51922409461) passed the build, axiom audit and Palomar Comparator checks.

```bash
# Check Lean source headers and line limits
python3 scripts/check-lean-sources.py

# Build all libraries, Challenge, and Solution
lake build DirichletHalfOrder NeumannHalfOrder PolyaCylinders Challenge Solution

# Run guarded axiom and definitional-equality audit
lake env lean verification/Audit.lean

# Run Palomar Comparator verification (Linux / CI environment with bubblewrap)
lake comparator --config=comparator.json
```
