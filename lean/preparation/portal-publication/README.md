# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Davis–Simay Conjecture 2.2 on two-toned tilings ending in white tiles

## Original statement

    For positive integers $s,r,n$, let $a_s(r,n)$ count the ordered tilings of a strip of $n+r+s$ cells with exactly $r$ indistinguishable red unit squares and white tiles of arbitrary positive integer lengths. The last $s$ tiles must all be white.
    
    Set $m=r+1-s$. Does the following identity hold for every such triple?
    
    $$
    a_s(r,n)=2^{\,n-m}\sum_{j=0}^{m}\binom{m}{j}\binom{n+r-j}{n}.
    $$

## Source or original work

    Robert Davis and Greg Simay, Further Combinatorics and Applications of Two-Toned Tilings, arXiv:2001.11089v1 (29 January 2020), DOI 10.48550/arXiv.2001.11089. §2, Conjecture 2.2, printed and PDF p. 4. Definition 1.1 on p. 1 and Definition 2.1 on p. 3 specify the tilings.

## Definitions and assumptions

    Each white tile occupies one position in the ordered list of tiles, whatever its length. The index $j$ ranges over the integers with $0\le j\le m$, and the sum is zero if $m<0$. The equality is interpreted over $\mathbb{Q}$ so that a negative exponent of $2$ is allowed.
