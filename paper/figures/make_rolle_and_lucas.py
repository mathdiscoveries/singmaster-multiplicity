"""Hermetic figure generator for Figure 1 (rolle_and_lucas.png).

Reads ../inputs/m1_receipt.json and plots:
  A. Normalized Rolle critical-value barrier (8 / k!) |P_k(x)| for k = 3..6
     with exact reduced fractions for the Rolle caps 2/k (no inward rounding).
  B. Carry-first Lucas witness primes p(i) = max_{2 <= r <= 6} p(i, r) across
     2 <= i <= 75, highlighting the 92 pure-kernel Lean 4 certificates
     (65 contiguous pairs 2 <= i <= 14 plus 27 extension pairs p <= 500)
     alongside the exact decimal-digit staircase floor(log_10 N_i) + 1.
"""

# Standard Library
from fractions import Fraction
import json
import math
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np


def fib(idx: int) -> int:
    a, b = 0, 1
    for _ in range(idx):
        a, b = b, a + b
    return a


def falling_abs_normalized(k_val: int, u_vals: np.ndarray) -> np.ndarray:
    """Return (8 / k!) * |P_k((k - 1) * u)| on u in [0, 1]."""
    x_vals = (k_val - 1) * u_vals
    prod = np.ones_like(x_vals, dtype=float)
    for r in range(k_val):
        prod *= (x_vals - r)
    return (8.0 / math.factorial(k_val)) * np.abs(prod)


def main() -> None:
    fig_dir = Path(__file__).resolve().parent
    m1_path = fig_dir.parent / 'inputs' / 'm1_receipt.json'
    m1 = json.loads(m1_path.read_text())
    members = m1['prong1_pell_column_kills']['members']

    idx_list = []
    max_p_list = []
    digits_list = []
    for row in members:
        i_val = int(row['index'])
        n_val = fib(2 * i_val + 2) * fib(2 * i_val + 3)
        ps = [int(row['kills_by_r'][str(r)][0]) for r in (2, 3, 4, 5, 6)]
        idx_list.append(i_val)
        max_p_list.append(max(ps))
        digits_list.append(len(str(n_val)))

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 9.5,
        'axes.edgecolor': '#334155',
        'axes.linewidth': 0.9,
        'mathtext.fontset': 'dejavusans',
    })

    fig, (ax_a, ax_b) = plt.subplots(1, 2, figsize=(11.8, 4.35), dpi=220)
    fig.patch.set_facecolor('white')

    # --- Panel A: Rolle critical-value barrier ---
    u_grid = np.linspace(0.0, 1.0, 1200)
    palette = {
        3: '#102542',
        4: '#2c728e',
        5: '#c87314',
        6: '#b83227',
    }
    for k_val in (3, 4, 5, 6):
        y_vals = falling_abs_normalized(k_val, u_grid)
        cap = Fraction(2, k_val)
        cap_str = f'{cap.numerator}/{cap.denominator}'
        ax_a.plot(
            u_grid,
            y_vals,
            color=palette[k_val],
            linewidth=2.0,
            label=rf'$k = {k_val}$ (Rolle cap $2/k = {cap_str}$)',
        )

    ax_a.axhspan(1.0, 1.15, color='#fde8e8', alpha=0.85, zorder=0)
    ax_a.axhline(
        1.0,
        color='#111827',
        linestyle='--',
        linewidth=1.35,
        label=r'Singular threshold $= 1$ for $X_{k,2}$',
    )
    ax_a.text(
        0.50,
        1.072,
        r'Forbidden singular zone ($\frac{8}{k!}|P_k(\xi)| \geq 1$)',
        ha='center',
        va='center',
        fontsize=9.0,
        fontweight='bold',
        color='#9b2226',
    )
    ax_a.set_xlim(0.0, 1.0)
    ax_a.set_ylim(0.0, 1.15)
    ax_a.set_xlabel(
        r'Normalized coordinate $x / (k - 1)$ across roots $0, \ldots, k - 1$',
        fontweight='bold',
        labelpad=6,
    )
    ax_a.set_ylabel(
        r'Normalized magnitude $\frac{8}{k!}|P_k(x)|$',
        fontweight='bold',
        labelpad=6,
    )
    ax_a.set_title(
        r'A. Rolle critical-value barrier proving $X_{k,2}$ affine smooth',
        fontsize=10.5,
        fontweight='bold',
        color='#102542',
        pad=10,
    )
    ax_a.grid(True, linestyle=':', linewidth=0.6, color='#cbd5e1', alpha=0.85)
    ax_a.legend(
        loc='upper right',
        bbox_to_anchor=(0.98, 0.84),
        frameon=True,
        facecolor='white',
        edgecolor='#cbd5e1',
        fontsize=8.3,
    )

    # --- Panel B: Carry-first Lucas column kills ---
    ax_b.axvspan(1.5, 14.5, color='#dbeafe', alpha=0.58, zorder=0)
    ax_b.axhline(
        500,
        color='#1e3a5f',
        linestyle='--',
        linewidth=1.15,
        alpha=0.85,
        zorder=2,
    )
    ax_b.text(
        8.0,
        2.3e5,
        'Pure Lean 4\ncontiguous\n(65 certs,\n' + r'$2 \leq i \leq 14$)',
        ha='center',
        va='top',
        fontsize=7.8,
        fontweight='bold',
        color='#102542',
        linespacing=1.22,
    )
    ax_b.text(
        74.5,
        355,
        r'Lean 4 cutoff $p \leq 500$ (92 certs total)',
        ha='right',
        va='top',
        fontsize=7.8,
        fontweight='bold',
        color='#1e3a5f',
        bbox=dict(
            boxstyle='round,pad=0.22',
            facecolor='white',
            edgecolor='#94a3b8',
            alpha=0.92,
            linewidth=0.6,
        ),
    )

    sc = ax_b.scatter(
        idx_list,
        max_p_list,
        s=26,
        color='#2b6cb0',
        edgecolors='#102542',
        linewidths=0.65,
        zorder=4,
        label=r'Max witness prime $p(i)$ across $2 \leq r \leq 6$',
    )
    ax_b.set_yscale('log')
    ax_b.set_xlim(1.0, 77.0)
    ax_b.set_ylim(7.0, 9.5e5)
    ax_b.set_xlabel(
        r'Fibonacci-Pell index $i$ ($m_i = \binom{N_i}{K_i}$)',
        fontweight='bold',
        labelpad=6,
    )
    ax_b.set_ylabel(
        r'Witness prime $p$ (log scale)',
        fontweight='bold',
        color='#102542',
        labelpad=6,
    )
    ax_b.set_title(
        r'B. Carry-first Lucas column kills (370 certificates, $2 \leq i \leq 75$)',
        fontsize=10.5,
        fontweight='bold',
        color='#102542',
        pad=10,
    )
    ax_b.grid(True, which='major', linestyle=':', linewidth=0.6, color='#cbd5e1', alpha=0.85)

    ax_b2 = ax_b.twinx()
    ln = ax_b2.plot(
        idx_list,
        digits_list,
        color='#b83227',
        linewidth=2.1,
        zorder=3,
        label=r'Decimal digits of $N_i$ ($\lfloor\log_{10} N_i\rfloor + 1$)',
    )
    ax_b2.set_ylim(0, 72)
    ax_b2.set_ylabel(
        r'Decimal digits of row index $N_i$ ($\lfloor\log_{10} N_i\rfloor + 1$)',
        fontweight='bold',
        color='#b83227',
        labelpad=6,
    )
    ax_b2.tick_params(axis='y', colors='#b83227')

    handles = [sc, ln[0]]
    labels = [h.get_label() for h in handles]
    ax_b.legend(
        handles,
        labels,
        loc='lower right',
        bbox_to_anchor=(0.985, 0.025),
        frameon=True,
        facecolor='white',
        edgecolor='#cbd5e1',
        fontsize=8.0,
    )

    fig.tight_layout(pad=1.35)
    out_path = fig_dir / 'rolle_and_lucas.png'
    fig.savefig(out_path, dpi=220)
    plt.close(fig)
    print(f'Wrote {out_path}')


if __name__ == '__main__':
    main()
