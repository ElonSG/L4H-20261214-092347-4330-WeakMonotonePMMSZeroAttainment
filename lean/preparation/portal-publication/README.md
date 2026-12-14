# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zero attainment for weakly monotone pairwise maximin share

## Original statement

    For every pair of integers $n\ge 3$ and $m\ge n+3$, does there exist a profile of normalized weakly monotone valuations for $n$ agents and $m$ indivisible goods whose optimal pairwise maximin share (PMMS) approximation factor is exactly zero?

## Source or original work

    Haoyu Wu, Zhe Hou and Jin Song Dong (2026), Sharp Nonexistence Threshold and Constant-Surplus Lifting for Pairwise Maximin Share, arXiv:2612.14349v1. Section 6, third open problem, final clause, PDF page 7.

## Definitions and assumptions

    Each valuation $v_i$ maps subsets of the goods to nonnegative reals, with $v_i(\varnothing)=0$ and $v_i(S)\le v_i(T)$ for $S\subseteq T$. An allocation $A=(A_1,\ldots,A_n)$ is a complete labelled partition, with empty bundles allowed. For an ordered pair $i\ne j$, write $U=A_i\cup A_j$ and $\mu_i^{(2)}(U)=\max_{T\subseteq U}\min\{v_i(T),v_i(U\setminus T)\}$. The allocation score is the minimum of $\min\{1,v_i(A_i)/\mu_i^{(2)}(U)\}$ over ordered pairs with positive benchmark, with minimum $1$ if there are no such pairs. The optimal factor $\rho(v)$ is the maximum of the allocation score over all complete allocations. Equivalently, $\rho(v)=0$ if every complete allocation has an ordered pair $i\ne j$ with $v_i(A_i)=0$ and a bipartition of $A_i\cup A_j$ whose two sides both have positive value for $i$.
