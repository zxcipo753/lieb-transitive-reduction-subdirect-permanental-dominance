# Transitive reduction, subdirect permanental dominance, and the local-degree boundary for Lieb's conjecture

**Qian Peng and Peiwei Wu** · 13 December 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Exact verification](verify.py) · [Citation](CITATION.cff)

For a finite permutation group $H \le S_n$, Lieb's conjecture asks whether every irreducible character $\chi$ and every complex Hermitian positive semidefinite matrix $A$ satisfy

$$
\frac{1}{\chi(1)}\sum_{g\in H}\chi(g)\prod_i A_{i,g(i)}
\le \operatorname{per} A.
$$

The permanent on the right uses all permutations. Our main theorem reduces this question in **all degrees** to transitive groups. The full conjecture remains open.

## Results

1. **Transitive reduction.** A failure on several orbits yields a failure on copies of one transitive action. A common translation of tensor powers gives the mean of two powers, preserving a violation in one orientation. This equivalence uses no companion theorem and can increase the degree.
2. **Local degrees two through five.** Under the explicit analytic and classification hypotheses of Section 7, universal dominance is equivalent to the permanent-packet, determinant-packet, signed coset and amplified character tests P3, P4a, P4b and P4c. Packet counts and replication parameters are unbounded.
3. **Quantitative Chollet inequality.** With $P=\operatorname{per} A$ and $D=\prod_i A_{ii}$, we obtain $\operatorname{per}(A\circ\bar A)\le P^{499/250}D^{1/250}$. Cauchy–Schwarz gives the absolute and operator-norm bounds on graphs of group isomorphisms, including different permutation degrees.
4. **Fiber products.** For arbitrary positive-type data the intermediate subgroup tests suffice for an abelian quotient precisely when its odd part is cyclic and its 2-primary part has at most five cyclic factors, at most one of order at least four. We prove transfer for $S_3$ and $S_3\times C_m$ for $\gcd(m,6)=1$. The abstract obstructions do not disprove the matrix conjecture.
5. **Vector states.** Regular, abelian and dihedral actions and all groups through degree four satisfy vector dominance. The natural symmetric groups fail from degree five. A nine-point Gram matrix gives a ratio at least $9540608/8663835$ for $A_9$ and yields failures in every larger natural alternating group (improving the $n\ge14$ bound from two copies of the order-seven witness). The degree-five result covers rank at most two and linearly dependent projectors. Unrestricted $A_5$ through $A_8$ remain undecided here.
6. **Multi-orbit diagonals, balanced binary trees, and solvable axes.** Every multi-orbit subdirect group with two disjoint determining coordinate sets satisfies absolute dominance. Splitting coordinate labels along a balanced binary tree bounds the full regular operator norm by the geometric mean of two-copy operator norms over leaf kernels $L_i$ with $L_i/N_i$ nilpotent of class at most $\lceil\log_2 k\rceil-1$. Under our cited companion estimates, every multi-orbit subdirect product with solvable coordinate axes satisfies vector dominance (for arbitrary arity and arbitrary nonsolvable projections), and every mixed-degree subdirect product of natural symmetric and alternating groups satisfies trace dominance.

## Repository layout

| File | Contents |
| --- | --- |
| [main.tex](main.tex) and [references.bib](references.bib) | Article and bibliography |
| [sec_01_intro.tex](sec_01_intro.tex) | Statements and Fourier conventions |
| [sec_02_transitive_reduction.tex](sec_02_transitive_reduction.tex) | Orbit cuts, character formula, self-pairs and amplification |
| [sec_03_quant_chollet_square.tex](sec_03_quant_chollet_square.tex) | Square inequality, entropy, rational intervals and quadratic compression |
| [sec_04_goursat_abelian_s3.tex](sec_04_goursat_abelian_s3.tex) | Quotient classification, obstructions and kernel orbits |
| [sec_05_pot_boundary_A9.tex](sec_05_pot_boundary_A9.tex) | Operator bounds, polynomial certificates and exact spectra |
| [sec_korbit.tex](sec_korbit.tex) | Multi-orbit diagonals, balanced binary trees, solvable axes and natural mixed-degree products |
| [sec_06_grand_unification_wall.tex](sec_06_grand_unification_wall.tex) | External hypotheses, primitive actions, block systems and remaining tests |
| [verify.py](verify.py) | Standalone program with embedded exact data |
| [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json) | Citation and deposit metadata |
| [LICENSE](LICENSE) | MIT license |

## Reproduce the finite calculations

Use Python 3.8 or later. The verifier uses only the standard library and reads its own source. From the repository root, run the four modes below. The output files go into a temporary directory.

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
expected = "8666187472f54d14551ce139725e322bf50ecf865956b7c2542dd72434168b3f"
checks = (
    len(raw) == 33841, raw == canonical, digest == expected,
    data["result"] == "all_finite_checks_passed",
    len(data["ast"]) == 7, not any(data["ast"].values()),
    data["negatives"] == len(data["negative_controls"]) == 257,
    set(data["negative_controls"].values()) == {"rejected"},
)
if not all(checks):
    raise SystemExit("Unexpected verification output")
print(len(raw), digest)
PY
```

All four runs produce byte-identical canonical JSON, **33,841 bytes** including the final newline. The SHA-256 of standard output is `8666187472f54d14551ce139725e322bf50ecf865956b7c2542dd72434168b3f`. The seven syntax-tree counts are zero. All 257 distinct named negative controls are rejected.

The program checks the 16,384 scalar intervals, both order-four rational sum-of-squares certificates, the spectral computations, the nine-point witness, the balanced binary tree nilpotency-class witnesses, dual-code annihilator and Fourier-cube identities, and finite group examples. It checks the supplied primitive representatives, shape data, and the 255 intervals covering 885 additional transpose pairs. The general representation theory, the analytic arguments and the induction are proved in the paper. Catalogue completeness and the named companion results in Theorems 1.2 and 1.6 are external inputs. The exploratory numerical search in Section 5 is separate from the exact computations.

## Build

Run `tectonic main.tex` in the repository root. Tectonic resolves the bibliography and cross-references and writes `main.pdf`.

