# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Eigenvalue support in regular graphs with four distinct eigenvalues

## Original statement

    Let \(\Gamma=(V,E)\) be a finite simple undirected \(k\)-regular graph with exactly four distinct adjacency eigenvalues. Let \(A\) be its adjacency matrix and \(P=A/k\) its discriminant. Does every vertex \(x\in V\) have full eigenvalue support, that is, does \(\Theta_P(e_x)=\sigma(P)\) hold for every \(x\in V\)?

## Source or original work

    Sho Kubota, Hiroto Sekido, Harunobu Yata, and Kiyoto Yoshino, Strongly regular and strongly walk-regular graphs that admit perfect state transfer, version two dated February 3, 2026. Question Four dot Eight on page thirteen.

## Definitions and assumptions

    The degree \(k\) is positive, as a graph of degree zero cannot have four distinct adjacency eigenvalues. The graph may be disconnected. For \(x\in V\), \(e_x\) is the coordinate unit vector at \(x\). The set \(\sigma(P)\) contains the distinct eigenvalues of \(P\), with multiplicities ignored. For each \(\lambda\in\sigma(P)\), let \(E_\lambda\) be the orthogonal projection onto its eigenspace. The support is \(\Theta_P(e_x)=\{\lambda\in\sigma(P)\mid E_\lambda e_x\ne 0\}\).
