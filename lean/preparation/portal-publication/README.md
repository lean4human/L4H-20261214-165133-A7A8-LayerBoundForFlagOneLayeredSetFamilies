# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The layer bound for flag one-layered set families

## Original statement

    Every flag one-layered family of $r$-element subsets of an $m$-element set has at most $m-r+1$ layers. Prove or disprove this bound.

## Source or original work

    Bruno Benedetti and Giuliamaria Menara, Diameter bounds for complexes that are close to flag or close to normal, arXiv preprint, version one, November 2026. Section Seven, page fifteen, Conjecture Seven dot One.

## Definitions and assumptions

    Let $m,r,N$ be integers with $m\ge r\ge 1$ and $N\ge 0$. Let $V$ be an $m$-element set and let $\mathcal F$ be a family of $r$-element subsets of $V$, partitioned into ordered nonempty layers $L_0,\ldots,L_N$.
    
    The family is one-layered if, for every nonempty $S\subseteq V$, the index set $\{i\in\{0,\ldots,N\}\mid \exists F\in L_i,\ S\subseteq F\}$ is an interval, possibly empty.
    
    Form the graph on $V$ in which two distinct vertices are adjacent if they occur together in some member of $\mathcal F$. The family is flag if no member of $\mathcal F$ is contained in a clique with $r+1$ vertices.
