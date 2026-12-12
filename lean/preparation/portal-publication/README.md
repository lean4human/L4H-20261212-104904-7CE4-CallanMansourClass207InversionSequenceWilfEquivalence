# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    I-Wilf equivalence for inversion sequences in Callan and Mansour’s Class 207

## Original statement

    Let $I_n(P)$ be the set of inversion sequences $e=(e_0,\ldots,e_n)$ that avoid every pattern in $P$.
    
    Prove or disprove the I-Wilf equivalence conjectured by Callan and Mansour for Class 207. For every integer $n\ge 0$,
    $$
    \bigl|I_n(\{100,101,110,201\})\bigr|
    =
    \bigl|I_n(\{101,110,120,210\})\bigr|.
    $$

## Source or original work

    David Callan and Toufik Mansour. Inversion Sequences Avoiding Quadruple Length-3 Patterns. Integers, volume 23, article A78, 2023. Section One, page two, Conjecture One, Class 207.

## Definitions and assumptions

    An inversion sequence $e=(e_0,\ldots,e_n)$ has integer entries with $0\le e_i\le i$ for every $i\in\{0,\ldots,n\}$. The index $n$ is its last index, so the sequence has $n+1$ entries.
    
    A pattern $p=p_0p_1p_2$ occurs in $e$ if there are indices $0\le i_0<i_1<i_2\le n$ such that for every $a,b\in\{0,1,2\}$,
    $$
    e_{i_a}<e_{i_b}\iff p_a<p_b,
    \qquad
    e_{i_a}=e_{i_b}\iff p_a=p_b.
    $$
    The sequence avoids $p$ if there are no such indices.
