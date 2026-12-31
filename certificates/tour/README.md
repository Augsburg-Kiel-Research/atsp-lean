# Independent witness for Proposition 2

This is a new rational witness for the finite implication in [Hexagon 2612.12539v1](https://hexagonmath.org/2612.12539v1), Sections 6–7 and Appendices C–D. The v1 source package available on 30 December 2026 lacked the archive described in Appendix M. These files supply independent data and a checker. The checker establishes a numerical result about the specified inequalities. The proof that a failing graph induces a feasible point of each relevant system is separate.

The witness uses the same $B=3.585$, $\epsilon_0=10^{-8}$, bands and number of rows as v1. The 213th interval contains $5/2$ with $\lambda_{213}=0.772733$, preserving the worked example in Section 7.2. The remaining scale choices and the integer multipliers came from a new LP search. The minimum depends on multiplier scaling and differs from the original diagnostic in Appendix D.

## Check

Run the following from this directory with Python 3.10 or later. The standard library suffices. The two evaluation modes use the same definitions from the paper. The default compiles each row to integer coefficients by linearity in the five parameters $\lambda,\alpha,\beta,E,\omega/\lambda$. Direct mode substitutes the actual parameters using exact fractions. Both test the full slack interval $[0,1]$.

```sh
python3 check.py
python3 check.py --direct
```

Add `--all` to print each exact minimum with zero-based row and case numbers. The 49 price combinations give 2,400 quadratic pieces at the extremal values of $p$ and the binary flags. Every one of the 6,975 affine minima is positive. The smallest has floor 9,203 and occurs at zero-based scale 1, case 2. The final bound, rounded upward to twelve decimal places, is $\mu_{\rm tour}+B+4\epsilon_0\leq 5.663971592338$.

## Format

The file `tour.jsonl.xz` is XZ-compressed UTF-8 JSON Lines. Its SHA-256 digest is `00260cb94b81a8923e49378d4c1169fd6ef1805bc7d8b20eebf418248a7dd6fe`.

* Line one supplies the 49 pivot combinations, a table of row keys, the scale denominator and the number of scales. Each pivot combination maps Appendix D.1 keys to nonnegative integers. Its affine part is divided by $10^9$.
* Each next line starts with five integers for $(\lambda,\alpha,\beta,E,R)$ in units of $10^{-10}$. The 25 arrays after this tuple list alternating zero-based key indices and nonnegative integer multipliers. The case index is the band number at $x$ plus five times the band number at $y$, starting from zero.
* A sign followed by two letters denotes the corresponding signed distance identity in Appendix D.2. The remaining keys follow Appendix D, with fields separated by spaces. The checker constructs the rows from these keys and the scale parameters.

The checker and new witness are licensed under Apache 2.0. No part of the manuscript is bundled.

## Kernel replay

The default build includes all 70 batches and their aggregate proof. Run the commands in this section from the repository root. To check just the numerical implication and its application, run

```bash
lake build ATSP.Certificate.Tour.Application
```

To reproduce the Lean sources, generate a fresh copy in an empty temporary directory and compare it with the checked-in files. This leaves the checkout unchanged.

```bash
replay_dir=$(mktemp -d)
python3 certificates/tour/replay.py certificates/tour/tour.jsonl.xz --out "$replay_dir"
diff -qr ATSP/Certificate/Tour/Replay "$replay_dir"
sha256sum --check certificates/tour/replay.sha256
```

An empty diff means the generator reproduced all 71 files. The checksum step verifies each checked-in file against its recorded digest. Different grouping and the optional compact representation intentionally change those files. The Lean kernel checks the arithmetic independently of those hashes.

The generated `Replay.all_excluded` checks all 279 scale rows and 25 threshold choices per row. [Application.lean](../../ATSP/Certificate/Tour/Application.lean) proves three statements in `ATSP.Certificate.Tour.Table.Replay`.

* `proposition_two` joins the scale bounds, all 49 pivot price inequalities, and all 6,975 affine exclusions for the replacement data.
* `walk_for_selected` applies this result to the polynomial candidate family of Lemma 5. The geometric, support and label hypotheses are the inputs of the local theorem.
* `gate_for_selected` joins the same result with the first-gate averaging proof. Establishing the separate per-scale gate charge comparison remains a premise of this bound.

The Lean proofs use ordinary kernel reduction. The untrusted Python expansion only supplies natural-number inputs. No manuscript file is required.
