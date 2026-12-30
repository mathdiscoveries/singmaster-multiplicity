# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic zero-float exact computation script for singmaster-multiplicity. | Sections 3, 4, 5, 7 | 15 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| For all 278 remaining pairs $(i, r)$ with $15 \le i \le 75$ and $2 \le r \le 6$ not covered by Corollary 25 (each having witness prime $p > 500$), and every $x \in \mathbb{N}$, $\binom{N_i}{K_i} \ne \binom{x}{r}$. | The full claim relies on a certificate. Partial Lean result: `SingmasterMultiplicity.no_root_mod_prime_of_frobenius_bezout`. All 370 witness primes verified from scratch in exact integer arithmetic by compute.py (deterministic Miller-Rabin, matching Lucas residues of C(N_i, K_i) and C(N_i - 1, K_i + 1), and F_p[x] GCD = 1 whose soundness is proved in Lean 4). | `paper/compute.py` (Hermetic zero-float exact verification discharging the 10^30 k >= 5 box census and the 278 remaining p > 500 Lucas witness certificates through i = 75.) |
| Assuming the atomic high-column census hypothesis (no integer $t \le 10^{30}$ with $t \ne 3003$ has three distinct left-half columns $2 \le k_1 < k_2 < k_3$ with $k_3 \ge 5$), every integer $2 \le t \le 10^{30}$ satisfies $N(t) \ge 7$ if and only if $t = 3003$. | Conditional Lean proof with an external certificate. Lean 4 pure kernel deduction (standard axioms) parameterized strictly by the atomic k >= 5 box census up to 10^30, discharged externally in exact zero-float integer arithmetic by compute.py across all 3,014,786 pairs. | `paper/compute.py` (Hermetic zero-float exact verification discharging the 10^30 k >= 5 box census and the 278 remaining p > 500 Lucas witness certificates through i = 75.) |

The paper lists these external checks.

- `paper/compute.py` checks the hypothesis Discharges the atomic k >= 5 high-column box census up to 10^30 (3,014,786 left-half pairs across 5 <= k <= 51 tested against columns 2, 3, 4 and all k >= 5, confirming 3003 is the unique value with N(t) >= 7) and independently verifies all 370 carry-first Lucas + F_p[x]-GCD column exclusions for 2 <= i <= 75, 2 <= r <= 6 (92 kernel-verified pairs p <= 500 plus 278 remaining large-prime pairs p in [503, 344251]), all-g diagonal Runge polynomial reductions and shifted positivity, 2 <= g <= 10 Runge emptiness certificates, and Z[sqrt(3)] (2, 4) descent up to 10^100 in exact zero-float arithmetic.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-29-v8 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `7240b6ba23bda8f7064afd27fb2ba5a9893ad1fc8ed3313ef5363ff05a345b0f`; of this copy: `fb0f1d746b1902e3c794e360ac5c19cb6ae7dec06e76dc99f9aade11cf079a29`.
- `inputs/m1_receipt.json`: notes on our own work are left out. SHA-256 of the original: `069b9db70d80423ae3cd43a49beaeaf2ab937406852cc606cf40457d59d455a1`; of this copy: `3b7bf35466e77875f2a1a2e05f1c1b79cf614d6caec201a126ddd0c99445290f`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `b7707b4b7b47ad95b163e831f7c279516da3615d1787f25f820a6400f2470757`; of this copy: `932405c58056e3a0c66a22262dda99508a8909552e7c6327d5639d88cd626677`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `6755f130d73083da68063cb15fd721e55197e8261338dae1986bc4b6860ec9aa`; of this copy: `fb0f1d746b1902e3c794e360ac5c19cb6ae7dec06e76dc99f9aade11cf079a29`.
