# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cameron et al.’s Question 5.7 on equality in the Cartesian-product zero forcing bound

## Original statement

    Let $G$ and $H$ be finite simple undirected graphs, each containing an edge. Suppose
    $$
    Z(G\mathbin{\square}H)=Z(G)Z(H)+1.
    $$
    Must one factor be a complete graph of order at least two and the other a star-clique path?

## Source or original work

    Thomas R. Cameron, Leslie Hogben, Franklin H. J. Kenter, Seyed Ahmad Mojallal and Houston Schuerger, Forts, (fractional) zero forcing, and Cartesian products of graphs, arXiv:2310.17904v3 (4 February 2026). §5, Question 5.7, printed and PDF p. 21, after Theorem 5.6. Definition 5.2 is on p. 19, and §6.3 ties the question to Conjecture 1.2.

## Definitions and assumptions

    The vertex set of $G\mathbin{\square}H$ is $V(G)\times V(H)$. Two product vertices are adjacent if they agree in one coordinate and the other coordinates are adjacent in their factor. The zero forcing number $Z(G)$ is the minimum size of a set of initially filled vertices that can fill the whole graph by repeatedly letting a filled vertex fill its unique unfilled neighbor.
    
    A star-clique path is the union of a nonempty sequence of graphs, each a star or a clique with at least two vertices. Consecutive pieces meet in exactly one vertex, the joining vertices are distinct, and nonconsecutive pieces are vertex-disjoint. In each star piece, every joining vertex is a leaf of that piece. The two factors may be disconnected or contain isolated vertices.
