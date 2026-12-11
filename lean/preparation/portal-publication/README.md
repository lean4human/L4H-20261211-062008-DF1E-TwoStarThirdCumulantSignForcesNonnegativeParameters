# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are nonnegative parameters necessary for the two-star GHS inequality?

## Original statement

    Let $n$ be a positive integer and $E_n$ the edge set of the complete simple graph on $n$ labeled vertices. Write $i\sim j$ when $i$ and $j$ are distinct edges sharing a vertex. Let $W_n=\{\{i,j\}\mid i,j\in E_n,\ i\sim j\}$ and $A_n=\{0,1\}^{E_n}$.
    
    Take real parameters $\alpha=(\alpha_{ij})_{i,j\in E_n}$ and $h=(h_i)_{i\in E_n}$. Each unordered wedge has one coefficient, so $\alpha_{ij}=\alpha_{ji}$ whenever $i\sim j$. Define the generalized two-star Gibbs law on $A_n$ by
    
    $$
    H_{n;\alpha,h}(x)
    =\frac{1}{n}\sum_{\{i,j\}\in W_n}\alpha_{ij}x_i x_j
    +\sum_{i\in E_n} h_i x_i,\qquad
    Z_{n;\alpha,h}=\sum_{y\in A_n}\exp H_{n;\alpha,h}(y),\qquad
    \mu_{n;\alpha,h}(x)=\frac{\exp H_{n;\alpha,h}(x)}{Z_{n;\alpha,h}}.
    $$
    
    For $i\in E_n$, let $X_i(x)=x_i$, and take expectation $\mathbb E$ under $\mu_{n;\alpha,h}$. The third Ursell function is
    
    $$
    \begin{aligned}
    u_3(i,j,k)
    ={}&\mathbb E[X_iX_jX_k]
    -\mathbb E[X_i]\mathbb E[X_jX_k]
    -\mathbb E[X_j]\mathbb E[X_iX_k]\\
    &-\mathbb E[X_k]\mathbb E[X_iX_j]
    +2\mathbb E[X_i]\mathbb E[X_j]\mathbb E[X_k].
    \end{aligned}
    $$
    
    The Griffiths–Hurst–Sherman inequality holds when $u_3(i,j,k)\le 0$ for every triple of edges, including triples with repeated edges. Does the implication
    
    $$
    \bigl(\forall i,j,k\in E_n,\ u_3(i,j,k)\le 0\bigr)
    \quad\Longrightarrow\quad
    \bigl(\forall i,j\in E_n,\ \alpha_{ij}\ge 0\bigr)
    \ \land\
    \bigl(\forall i\in E_n,\ h_i\ge 0\bigr)
    $$
    
    hold for every positive $n$ and every choice of the real parameter families $\alpha$ and $h$ described above?

## Source or original work

    Alessandra Bianchi, Francesca Collet, and Elena Magnanini. The GHS and other correlation inequalities for the two-star model. ALEA, volume 19, 2022, pages 1679–1695. Section Three, subsection Two, Remark Three dot Eleven, on arXiv pages ten and eleven, immediately after Theorem Three dot Ten.

## Definitions and assumptions

    The graph size $n$ is positive and finite. Interaction and field coefficients range over $\mathbb R$. The interaction coefficients are symmetric on wedges, and the edge triples in the GHS hypothesis may repeat edges.
