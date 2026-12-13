# Transitive reduction, subdirect permanental dominance, and the local-degree boundary for Lieb's conjecture

**Version 2.1.0** · 13 December 2026

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Lean 4 formalization](lean/) · [Exact verification](verify.py) · [Zenodo concept DOI 10.5281/zenodo.25145881](https://doi.org/10.5281/zenodo.25145881) · [Citation](CITATION.cff)

> **Quadruple-Kernel Lean 4 + Rust `nanoda_bin` Verified (`4/4` PASS):** Complete end-to-end formalization of **Theorem 1.1** (unconditional transitive reduction for all finite permutation groups $H \le S_n$) and the **explicit rank-two $A_9$ and all-$A_n$ ($n \ge 9$) vector-state permanent-on-top counterexamples** in Lean 4.35.0 + Mathlib under [`lean/`](lean/) (`24` files, `3,598` lines, `0 sorry`, `0` custom axioms, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `7/7` audit targets including `3` native Mathlib `rfl` Spec-Gates, independently verified across `lake --wfail build LiebTransitive`, `leanchecker --from-export`, `leanchecker-paranoid --from-export`, and Rust `nanoda_bin` checking `40,484` declarations with `0` errors). The remaining analytic quantitative Chollet, reciprocal packet, Goursat/solvable-coupling, multi-orbit tree, rotating-polygon, and local-degree theorems remain prose-proved with the standalone exact-arithmetic Python suite (`verify.py`, `499` negative controls).

For a finite permutation group $H \le S_n$, Lieb's conjecture asks whether every irreducible character $\chi$ and every complex Hermitian positive semidefinite matrix $A$ satisfy

$$
\frac{1}{\chi(1)}\sum_{g\in H}\chi(g)\prod_i A_{i,g(i)}
\le \operatorname{per} A.
$$

The right side sums over all permutations. **It suffices to prove the conjecture for transitive actions in all degrees.** The reduction can increase the degree. The general conjecture remains open.

## Results

### Quantitative bounds

Write $P=\operatorname{per}A$, $D=\prod_i A_{ii}$ and $Z=\operatorname{per}(A\circ\overline A)$. The quantitative Chollet bound is

$$
Z^{50}\le P^{97}D^3.
$$

The diagonal gain $3/50$ is fifteen times $1/250$. A rank-two Gram of order 22 from three rings and two poles gives $3/50\le\alpha^*<879/1000$. For real $s\ge2$ we prove $\operatorname{per}(|A|^{\circ s})\le P^{97/50}D^{s-97/50}$. The third-power exponent satisfies $\alpha_3^*<199/100$.

For $b$ packets of $a$ roots, set $W_{ij}=\inf_{M\succ0}\sqrt{P(X_i^*MX_i)P(X_j^*M^{-1}X_j)}$. For every $a\ge2$ and $b\ge1$ we prove $\operatorname{per}(W^{\circ2})\le P^2$ without a companion hypothesis. This includes binary packets. With $C$ the product of the internal permanents and $R=P/C$, the upper bound improves to $C^2R^\eta$ with $\eta=9/5$ for $5\le a\le11$ and $19/10$ for $a=4$ or $a\ge12$.

### Products and couplings

- Self-fiber products and transitive amplification turn a trace violation into a transitive one.
- For a twisted diagonal on $k\ge2$ faithful coordinates the absolute sum is at most $\prod_i P_i\delta_i^{1-97/(50k)}$ with $\delta_i=D_i/P_i$. If any pair determines the element and $k\ge4$, the exponent is $1-97/(25k)$. For three pairwise-determining coordinates the squared counting constant is exactly $|L|$, where $L$ is the kernel of multiplication of the three coordinate kernels.
- For arbitrary positive-type functions, intermediate tests suffice over an abelian quotient exactly when the odd part is cyclic and the 2-part has at most five cyclic factors, at most one of order above two. Endpoint tests suffice universally exactly for trivial or prime-order quotients. The paper gives transfer over $S_3$ and $S_3\times C_m$ for $\gcd(m,6)=1$, with obstructions including $C_p^2$ for odd primes, $C_4^2,C_2^6,D_{22}$ and $A_4$.
- For Gram monomials the paper treats nonabelian pairs of natural giants, primitive exceptions and imprimitive actions. Faithful cell actions give transfer from kernel bounds. Separate doubles allow different hidden subgroups. For any fixed nonabelian quotient, testing fibers with transitive kernels and imprimitive projections failing vector dominance is equivalent to universal trace dominance.
- Under the comparisons listed with the solvable coupling theorem in Section 4, solvable couplings of any number of parts reduce to subgroup actions on invariant subsets of the individual parts. Degrees may differ and projections may be intransitive. No least-degree counterexample can have such a decomposition into two or more nonempty parts. The proof includes the visible action lemma for mixed cell sizes and an all-count four-letter affine sum-of-squares bound. Six families with transitive perfect kernels over $C_3^2,C_4^2,C_2^6,D_{22},A_4,S_4$ satisfy absolute dominance using the scalar capacity inequality, without local trace assumptions.
- A balanced binary tree controls the regular operator and gives sharp nilpotency-class bounds on enlarged axes. The solvable-axis vector result uses solvable, primitive, top and packet comparisons. Trace dominance for mixed-degree subdirect products of natural symmetric and alternating groups uses the natural giant trace bounds.

### The local-degree boundary

Theorem 1.2 states the classification and companion assumptions. Linked classes of every size follow from the squared reciprocal estimate. With [the small-block comparisons, Theorems 1, 2 and 4](https://doi.org/10.5281/zenodo.25145920), Corollary 1.7 leaves Marcus's permanent-packet tests in local degrees 2, 3 and 4, single-copy character tests in degrees 3 and 4, and unlinked powers in degree 4. Under the solvable coupling hypotheses the last test also follows from the single-copy argument. The small-block exterior and character results also cover the full symmetric bases after induction and the full alternating base on triples. Packet counts remain unbounded.

### Vector dominance

The positive cases include regular, abelian and dihedral actions and orders through four. An explicit rank-two Gram gives a regular-operator ratio at least $9540608/8663835>1$ on $A_9$, hence failure for every $A_n$ with $n\ge9$. This is a vector-state violation. For $A_5,A_6$ the bound holds when the one-letter projectors are linearly dependent, in particular in rank at most two. The $S_6$ scaling factor is $9/(\sqrt5\,6^{2/5})<2$. The full alternating operator bound holds at all radii and angles for two equilateral triangles and zero in degree seven and two squares in degree eight. The square-family matching diagnostic peaks near 0.9819686062. Unrestricted vector dominance on $A_5$ through $A_8$ remains open here.

## Manuscript and proof files

[Introduction](sec_01_intro.tex) · [Transitive reduction](sec_02_transitive_reduction.tex) · [Quantitative square](sec_03_quant_chollet_square.tex) · [Fiber products and solvable couplings](sec_04_goursat_abelian_s3.tex) · [Regular operators](sec_05_pot_boundary_A9.tex) · [Multi-orbit products](sec_korbit.tex) · [Local degrees and verification scope](sec_06_grand_unification_wall.tex) · [Reciprocal inequality](app_reciprocal.tex) · [Packet gain](app_packet_gain.tex) · [References](references.bib)

## Reproduce the finite calculations

Use Python 3.10 or later (tested with Python 3.12.16). The verifier uses only the standard library and reads its own source. From the repository root, run the four modes below. The output files go into a temporary directory.

```sh
set -eu
out=$(mktemp -d)
python3 verify.py         > "$out/plain.json"
python3 -O verify.py      > "$out/optimized.json"
python3 -I -B verify.py   > "$out/isolated.json"
python3 -I -B -O verify.py > "$out/both.json"
cmp "$out/plain.json" "$out/optimized.json"
cmp "$out/plain.json" "$out/isolated.json"
cmp "$out/plain.json" "$out/both.json"
python3 - "$out/plain.json" <<'PY'
import hashlib, json, pathlib, sys
raw = pathlib.Path(sys.argv[1]).read_bytes()
data = json.loads(raw)
canonical = (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()
digest = hashlib.sha256(raw).hexdigest()
expected = "0591e8f5f01bc1923a1b0298e4d2f8fb384923dec3bc025e075fa55abcc1a552"
checks = (
    len(raw) == 42122, raw == canonical, digest == expected,
    data["result"] == "all_finite_checks_passed",
    len(data["ast"]) == 7, not any(data["ast"].values()),
    data["negatives"] == len(data["negative_controls"]) == 499,
    set(data["negative_controls"].values()) == {"rejected"},
)
if not all(checks):
    raise SystemExit("Unexpected verification output")
print(len(raw), digest)
PY
```

All four runs produce byte-identical canonical JSON, **42,122 bytes** including the final newline. The SHA-256 of standard output is `0591e8f5f01bc1923a1b0298e4d2f8fb384923dec3bc025e075fa55abcc1a552`. The syntax-tree audit reports `AST 0/0/0/0/0/0/0`. All 499 distinct named negative controls are rejected.

| Calculation | Exact scope |
| --- | --- |
| Quantitative square | 1,132 terminal boxes, minimum certified slack $6860380/10^{14}$, exact order-22 norms, and a logarithmic comparison at order 34,560 |
| Two auxiliary comparisons | 16,384 intervals for the $1/250$ gain and 239 intervals for the unscaled square |
| Reciprocal packets | 416 intervals in sizes 2–49 including 33 in size two, with an analytic tail from 50 |
| Stronger packet bound | 68 degree checks from 4 through 71, with an analytic tail from 72 |
| Operator bounds | 80 and 149 rational sum-of-squares blocks, exact spectra, the two nine-letter contractions, and 24 + 42 polynomial comparisons for the continuous families |
| Couplings | Group, sign, module, cocycle and packet examples with 91 named negative controls in this component |
| Catalogue and transpose pairs | 249 supplied entries, 885 transpose pairs and 255 intervals |

The 80 cubic trials contain 21 distinct Grams. The 60 entropy trials contain 16 distinct normalized laws. Matched tensors are bounded samples. The negative controls reject selected false alternatives. The program does not certify the analytic proofs, the companion results, the identifications with PrimGrp 5.0.0 or catalogue completeness. Section 7 lists the precise target of each calculation.

## Lean 4 formalization (`lean/`)

The [`lean/`](lean/) directory contains the self-contained Lean 4.35.0 + Mathlib package `LiebTransitive` (`24` files, `3,598` lines, `0 sorry`, `0` custom axioms, `0 native_decide`).

| Target | Formalized statement | Native Mathlib `rfl` Spec-Gate |
| --- | --- | --- |
| `LiebTransitive.lieb_transitive_reduction` | Theorem 1.1: Lieb's PDC for all $H \le S_n$ $\iff$ transitive $G \le S_m$ | `LiebTransitive.Audit.spec_gate_lieb_transitive_reduction` |
| `LiebTransitive.a9_pot_counterexample` | Explicit $A_9$ vector-state POT counterexample ($P = 9980737920$, ratio $\ge 9540608/8663835$) | `LiebTransitive.Audit.spec_gate_a9_pot_counterexample` |
| `LiebTransitive.an_pot_counterexample_all_ge_9` | Padded $A_n$ vector-state POT counterexamples for all $n \ge 9$ | `LiebTransitive.Audit.spec_gate_an_pot_counterexample_all_ge_9` |
| `LiebTransitive.Audit.verified_bundle` | Conjunction of all three theorems | Standard axioms `[propext, Classical.choice, Quot.sound]` only |

All `40,484` exported declarations (uncompressed `lean4export` SHA-256 `7f330af818e8ca42e64ddeee79bb48229a05d38a7f8447f387ac8e8d2d948712`; compressed release asset `lieb_transitive_export.ndjson.gz`, SHA-256 `751d3429a96e299cb6a148602a4715aa3d21456cdee3681bb5bde87c272c865d`) pass all four independent kernels with zero warnings and zero errors (`lean/lean_audit_report.json`, `lean/nanoda_report.txt`, `lean/axioms_report.txt`):

1. `lake --wfail build LiebTransitive` — PASS (`0` warnings, `6.53s`)
2. `leanchecker --from-export` — PASS (`83.65s`)
3. `leanchecker-paranoid --from-export` — PASS (`108.64s`)
4. Rust `nanoda_bin` — PASS (`23.84s`, `40,484` declarations, `0` errors)

Run static source hygiene locally with:

```sh
python3 lean/check_lean.py --static-only
```

To replay the full quadruple-kernel verification from scratch (requires Lean 4.35.0, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin`), run `python3 lean/check_lean.py` inside `lean/`.

## Build

Run `tectonic main.tex` in the repository root. Tectonic resolves the bibliography and cross-references and writes `main.pdf`.

