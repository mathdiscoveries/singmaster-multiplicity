# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic zero-float exact computation script for singmaster-multiplicity. | Sections 3, 4, 5, 8 | 70 s |
| `paper/figures/make_rolle_and_lucas.py` | Hermetic figure generator for Figure 1 (rolle_and_lucas.png). | not named in the text | 23 s |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| For all 278 remaining pairs $(i, r)$ with $15 \le i \le 75$ and $2 \le r \le 6$ not covered by Corollary~\ref{cor:lucas-ext-500} (each having witness prime $p > 500$), and every $x \in \mathbb{N}$, $\binom{N_i}{K_i} \ne \binom{x}{r}$. | by the program, not in Lean | `paper/compute.py` |
| Assuming the atomic high-column census hypothesis (no integer $t \le 10^{30}$ with $t \ne 3003$ has three distinct left-half columns $2 \le k_1 < k_2 < k_3$ with $k_3 \ge 5$), every integer $2 \le t \le 10^{30}$ satisfies $N(t) \ge 7$ if and only if $t = 3003$. | in Lean, from a hypothesis that the program checks | `paper/compute.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-11-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the receipt as the Lean package here holds it. SHA-256 of the original: `ce886c3b371a8f5bfb2a294b02409473f431e544fea67b278d9afdd94bbdfcc6`; of this copy: `30c6c8e7c3da6f58a4c3f93933c7f854084c56b4072b8116088a87befac25397`.
- `inputs/m1_receipt.json`: notes on our own work are left out. SHA-256 of the original: `069b9db70d80423ae3cd43a49beaeaf2ab937406852cc606cf40457d59d455a1`; of this copy: `3b7bf35466e77875f2a1a2e05f1c1b79cf614d6caec201a126ddd0c99445290f`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `b7707b4b7b47ad95b163e831f7c279516da3615d1787f25f820a6400f2470757`; of this copy: `932405c58056e3a0c66a22262dda99508a8909552e7c6327d5639d88cd626677`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `receipt.json`: the receipt as the Lean package here holds it. SHA-256 of the original: `77d7b2cc583aea0f4d75c09a12175d43c8fd11b4d41eedd0fc15d93026cef20c`; of this copy: `30c6c8e7c3da6f58a4c3f93933c7f854084c56b4072b8116088a87befac25397`.
