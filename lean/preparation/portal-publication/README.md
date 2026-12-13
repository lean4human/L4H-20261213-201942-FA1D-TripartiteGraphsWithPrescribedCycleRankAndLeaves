# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Infinitely many tripartite graphs with local antimagic total chromatic number three

## Original statement

    For every choice of integers $c\ge 1$, $\mu\ge c$, and $\ell\ge 1$, there exist infinitely many pairwise non-isomorphic finite, simple, loopless tripartite graphs $G$ with exactly $c$ connected components, exactly $\ell$ pendant vertices, cyclomatic number $\lvert E(G)\rvert-\lvert V(G)\rvert+c=\mu$, and local antimagic total chromatic number $\chi_{\mathrm{lat}}(G)=3$.
    
    Equivalently, for each fixed triple and each nonnegative integer $N$, some such graph has at least $N$ vertices. There are only finitely many isomorphism classes of simple graphs of any given order, so infinitely many isomorphism classes amount to unbounded order. The orders attained may have gaps.

## Source or original work

    Gee-Choon Lau, Cut-and-merge constructions for graphs with small local antimagic (total) chromatic number II: Graphs with pendant vertices, arXiv:2612.16288v1 (10 December 2026). Section 3, Conjecture 3.3, p. 13.

## Definitions and assumptions

    Here a tripartite graph has ordinary chromatic number three, and a pendant vertex has degree one. For a graph with $p$ vertices and $q$ edges, a total labeling is a bijection $h: V(G)\sqcup E(G)\to\{1,2,\dots,p+q\}$. The weight at a vertex $v$ is $h(v)+\sum_{e\ni v} h(e)$. The labeling is local antimagic if adjacent vertices have different weights. The local antimagic total chromatic number is the minimum number of distinct vertex weights over all such labelings of the whole graph.
