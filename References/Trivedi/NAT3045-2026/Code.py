# ---
# jupyter:
#   jupytext:
#     text_representation:
#       extension: .py
#       format_name: percent
#       format_version: '1.3'
#   kernelspec:
#     display_name: Python 3
#     language: python
#     name: python3
# ---

# %% [markdown]
# # Tutorial 6, Problem 1
#
# The [[5,1,3]] code corrects any single-qubit error but no more. Under
# depolarizing noise each qubit is hit with probability p (which of X, Y, Z
# doesn't matter, they're all corrected), so a logical error happens exactly
# when two or more of the five qubits are hit.

# %%
import numpy as np
import matplotlib.pyplot as plt

# %%
# at least 2 of the 5 qubits in error
def p_log(p):
    return 1 - (1 - p) ** 5 - 5 * p * (1 - p) ** 4

# %% [markdown]
# For $C^2$ the inner blocks are decoded first, leaving each encoded qubit with
# an effective error rate $p_\mathrm{log}(p)$; the outer block then fails at that
# rate. So we just feed `p_log` into itself.

# %%
def p_log2(p):
    return p_log(p_log(p))

# %%
p = np.linspace(0, 0.5, 200)
plt.plot(p, p, "k--", lw=1, label="no encoding")
plt.plot(p, p_log(p), label="$C$")
plt.plot(p, p_log2(p), label="$C^2$")
plt.xlabel("$p$")
plt.ylabel("$p_\\mathrm{logical}$")
plt.legend()
plt.show()

# %% [markdown]
# Both curves cross the dashed line at the pseudo-threshold $p \approx 0.13$.
# Below it the encoding reduces the error ($C^2$ more so than $C$); above it the
# encoded error is larger than the bare physical rate, so encoding hurts.
