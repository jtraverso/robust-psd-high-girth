# Robust PSD complexity on cubic high-girth graphs

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)  
**Preprint 1.0 · January 1, 2027**  
<https://doi.org/10.5281/zenodo.25880075> · <https://github.com/jtraverso/robust-psd-high-girth>

## Abstract

There are simple cubic, 2-vertex-connected graphs of order $N$ and girth at
least $\log_2N-1$ whose matching polytopes remain difficult to represent by
semidefinite lifts under multiplicative approximation. At relative error
$1/N$, every real affine positive semidefinite lift has matrix order at least
$2^{\Omega(\sqrt{N/\log N})}$. More generally, for each fixed $a>0$, a family
can be chosen with lower bound
$2^{\Omega(N^{\min\{a,1\}/2}/\sqrt{\log N})}$ at error $N^{-a}$.
The main graph construction completes a 2-connected degree-two-or-three
graph of order $N_0$ to a cubic graph of order exactly $N_0+2^g$, while
preserving girth at least $g$ and an exposed copy of its perfect-matching
polytope. Complementary odd-cut rows give an exact approximation budget, and
a finite affine-test lemma handles arbitrary affine lifts without a
strict-feasibility assumption. The lower bound uses the positively shifted
matching-matrix theorem of OpenAI. A second graph family, independent of
$a$, gives a superpolynomial lower bound for every fixed inverse-polynomial
accuracy; a sharper common family attains
$2^{N^{1/(2\log_2\log_2N)}}$. The conclusions transfer to powered sparse PSD images through
their matching-polytope identity. A linear-size degree relaxation at error
$O(1/\log N)$ provides a comparison at a coarser accuracy. The Lean companion
verifies the proved statements, including the required fixed-shift source
theorem and its consequence, attributed to OpenAI, that exact affine PSD
lifts of the ordinary complete-graph perfect-matching polytope require
exponential matrix order.

**2020 Mathematics Subject Classification.**
Primary 90C22, 05C70; Secondary 05C38, 52B12, 68V20.

**Keywords.**
Positive semidefinite rank; extension complexity; matching polytope;
cubic graph; girth; approximation; Lean.

## 1. Introduction and main results

A graph can have few edges at each vertex and no short cycle, while the
convex hull of its matchings still requires a large semidefinite
representation. The question here is quantitative: how much of that
representation difficulty survives a small multiplicative enlargement of
the polytope?

For a finite simple graph $H$, let


$$
P_M(H)=\operatorname{conv}\{\chi^M:M\text{ is a matching of }H\}.
$$


An approximation with relative error $\varepsilon\ge0$ is a set $K$ with


$$
P_M(H)\subseteq K\subseteq(1+\varepsilon)P_M(H).
\tag{1.1}
$$


The dilation is about the origin. Write
$\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)$ for the minimum matrix order of a real
affine PSD lift of $K$; a precise definition appears in
Section 2. Both the approximating set and the lift may
be asymmetric. Throughout, *2-connected* means *2-vertex-connected*:
the graph has at least three vertices and remains connected after deletion
of any one vertex.

**Theorem 1.1 (Inverse-order accuracy).** 
There is a constant $c>0$ and a family of finite simple cubic, 2-connected
graphs $H_n$, of orders $N_n\to\infty$, such that


$$
\operatorname{girth}(H_n)\ge\log_2N_n-1
$$


and, for every set $K_n\subseteq\mathbb R^{E(H_n)}$,


$$
P_M(H_n)\subseteq K_n\subseteq
\left(1+\frac1{N_n}\right)P_M(H_n)
\quad\Longrightarrow\quad
\boxed{\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K_n)
\ge2^{\,c\sqrt{N_n/\log N_n}}.}
$$



On the same hosts, the ordinary degree inequalities already give an outer
approximation with $5N_n/2$ linear inequalities and relative error
$O(1/\log N_n)$. The PSD lower bounds of
Theorems 1.1–1.4 concern a strictly finer
accuracy scale. Table 1 summarizes the families and this
comparison; Proposition 7.2 proves the degree-relaxation
guarantee.

Here and below, $\log$ is the natural logarithm. A change of logarithm base
only changes the positive constant in the exponent. The graphs may be
indexed by all sufficiently large even source orders $n$; their orders
$N_n$ need not run through every integer.

**Theorem 1.2 (Every prescribed inverse-polynomial accuracy).** 
There is a constant $c>0$ such that, for every fixed $a>0$,
there is a family of finite simple cubic, 2-connected graphs $H_n$, with orders $N_n\to\infty$ and girth at least
$\log_2N_n-1$, such that


$$
P_M(H_n)\subseteq K_n\subseteq(1+N_n^{-a})P_M(H_n)
\quad\Longrightarrow\quad
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K_n)
\ge
2^{\,c\,N_n^{\min\{a,1\}/2}/\sqrt{\log N_n}}.
\tag{1.2}
$$


The constant $c$ is independent of $a$, and the lower bound is uniform
over all admissible $K_n$. The graph family and the starting order may
depend on $a$.
The family chosen for $a=1$ works for every $a\ge1$.

Theorem 1.1 is the case $a=1$. A different choice of
parameters gives a common family for all positive accuracy exponents.

**Theorem 1.3 (One family for all fixed exponents).** 
There is a family of finite simple cubic, 2-connected graphs $J_k$,
independent of $a$, of orders $V_k\to\infty$ and girth at least
$\log_2V_k-1$, such that, for every fixed $a>0$, eventually


$$
P_M(J_k)\subseteq K_k\subseteq(1+V_k^{-a})P_M(J_k)
\quad\Longrightarrow\quad
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K_k)
\ge2^{\,c_0\,2^{\sqrt{\log_2V_k}}}
\tag{1.3}
$$


for a constant $c_0>0$ independent of $a$.
The threshold in $k$ may depend on $a$.

The rate in (1.3) is superpolynomial in $V_k$.
The distinction between the prescribed and common families is the order of quantifiers:
Theorem 1.2 adjusts the graphs to a chosen accuracy;
Theorem 1.3 chooses the graphs first.

A slower increase of the girth parameter gives a stronger common-family
rate, with the same order of quantifiers.

**Theorem 1.4 (A faster common family).** 
There is a family of finite simple cubic, 2-connected graphs $F_k$,
independent of $a$, of orders $W_k\to\infty$ and girth at least
$\log_2W_k-1$, such that, for every fixed $a>0$, eventually


$$
P_M(F_k)\subseteq K_k\subseteq(1+W_k^{-a})P_M(F_k)
\quad\Longrightarrow\quad
\boxed{\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K_k)
\ge2^{\,W_k^{1/(2\log_2\log_2W_k)}}.}
$$


Only the threshold in $k$ may depend on $a$.

**Table 1. Lower bounds proved in this paper. All graph families are cubic and 2-connected. The first four rows require logarithmic girth; the last fixes a target girth $g\ge4$.**

| Relative error | Choice of family | Lower bound on lift order |
| --- | --- | --- |
| $N^{-a}$, $0<a<1$ | Depends on $a$ | $2^{\Omega(N^{a/2}/\sqrt{\log N})}$ |
| $N^{-a}$, $a\ge1$ | One family for $a\ge1$ | $2^{\Omega(\sqrt{N/\log N})}$ |
| $N^{-a}$, every fixed $a>0$ | One common family | $2^{\Omega(2^{\sqrt{\log_2N}})}$ |
| $N^{-a}$, every fixed $a>0$ | Faster common family | $2^{\,N^{1/(2\log_2\log_2N)}}$ |
| $1/N$, fixed $g\ge4$ | Depends on $g$ | $2^{\Omega_g(\sqrt N)}$ |

For comparison, each logarithmic-girth family above has a degree relaxation with
$5N/2$ linear inequalities at relative error $O(1/\log N)$.
This is an upper approximation guarantee at a coarser accuracy, not a
lower bound in the last column.

### 1.1. Construction and proof outline

The proof starts with the odd-cut versus perfect-matching matrix of a
complete graph. Its positively shifted version has exponential PSD rank
by the theorem of OpenAI [9]. The required shift is
fixed at $1/2$.

Each vertex of the complete graph is replaced by an odd path whose ports
are evenly spaced. A perfect matching chooses exactly one port in each
path. This parity-path reduction is classical; the relevant antecedents
are discussed in Section 3. The resulting core has maximum
degree three, large girth, and order $\Theta(n^2g)$.
At logarithmic girth, this selector cost contributes the
$\sqrt{\log N}$ denominator in the main exponent. Fixing the target
girth instead gives the stronger rate $2^{\Omega_g(\sqrt N)}$ at
error $1/N$; Corollary 6.3 makes that distinction
explicit.

The main structural step completes that core using just one exterior cycle.
For a core of order $N_0$ and target girth $g$, the completed graph has
exactly


$$
N=N_0+2^g
$$


vertices. Protected edges preserve connectivity and a fixed matching.
A remote-vertex argument allows the remaining degree deficits to be
filled without creating a short cycle. The general completion lemma is
proved in Section 4.

An approximate body need not preserve an exposed face of the exact
matching polytope. The transfer therefore uses affine functions that are
nonnegative on the whole approximate body. Their values on selected
perfect matchings are exactly the same fixed-shift matrix. Complementary
odd cuts reduce the largest coefficient in the error budget by a factor
approaching two. Section 5 proves this transfer, including
the extra scalar block needed for arbitrary affine lifts.

Finally, balancing the core against the exterior cycle gives


$$
N^{\min\{a,1\}}=\Theta_a(n^2\log N).
$$


Substitution into the exponential source bound gives
Theorem 1.2. A quadratic girth scale gives
Theorem 1.3, while the choice
$g=h\lceil\log_2 h\rceil$, with $h=k+8$, gives
Theorem 1.4.
These parameter arguments occupy Section 6.

### 1.2. Relation to sparse PSD images

For a graph $H$, let $\mathcal Q_r(H)$ be the vectors of absolute
$r$th powers of the edge entries of real symmetric matrices $Y$
supported on $H$, with zero diagonal and $I+Y\succeq0$.
Paper II [13] proves


$$
\operatorname{conv}\mathcal Q_r(H)=P_M(H)
\qquad(H\text{ triangle-free},\ r\ge2).
$$


The graph families above are triangle-free. Thus the same lower bounds
apply to multiplicative approximations of these convexified sparse PSD
images, in their original edge coordinates.

This identity concerns a nonlinear image of a PSD set. It does not itself
give a small affine PSD lift of its convex hull. The distinction is
especially visible here: the degree inequalities give a linear-size
relaxation at relative error $O(1/\log N)$, while the finer accuracies in
Table 1 require much larger PSD lifts.
Section 7 makes both statements precise.

### 1.3. The source bound and the historical SDP question

The source theorem has a substantial consequence before the graph
construction is applied: every exact real affine PSD lift of the
perfect-matching polytope of the complete graph has exponential matrix
order. Corollary 2.2 spells out this implication.
Rothvoß proved the corresponding unrestricted linear lower bound and
explicitly left the polynomial-size SDP question open
[12, Section 4.1]. The stronger question of an exponential
SDP lower bound is also recorded in
[8, Section 1.1]. A separate lower bound for
SDPs with symmetry acting by permutations of factor coordinates
[2] does not cover arbitrary affine PSD lifts.

OpenAI's source manuscript states both the exponential positive-shift
theorem and its exact-lift consequence
[9, Theorem 1.1 and Corollary 1.2]. Those mathematical
statements retain that attribution here. The selected upstream Lean
statements establish superpolynomial unshifted rank and exact-lift growth
[10]; this already excludes polynomial-size exact
lifts. The additional local source formalization proves exponential
growth at the fixed positive shift $1/2$. The distinction is in the
strength and robustness of the source bound, not merely in excluding
polynomial size.

The OpenAI collection describes model-produced research at different
verification stages [11]. Accordingly, the written
source claim, the selected upstream formal scope, and the local formal
proof are recorded separately. Section 8 gives the
reproduction evidence, and Appendix A describes the
local source proof. A clean local rebuild is not an external mathematical
review or an independent determination of priority.

### 1.4. Attribution and formal scope

Factorizations by positive semidefinite matrices provide the standard
connection between cone lifts and extension complexity
[7]. The fundamental shifted-matching rank
bound used here is attributed to OpenAI [9].
The parity-path matching reduction and the sparse-PSD identity are also
used with their original attribution. The statements proved below concern
the additive completion, its robust transfer, and the resulting
graph-size and accuracy bounds.

The Lean companion covers the mathematical statements presented as proved,
including the graph constructions, affine interfaces, quantitative
parameters, and powered-image corollaries. It also contains a proof of the
source theorem at the required fixed shift $1/2$. Formalization and
reproducibility details are concentrated in Section 8.
All conclusions concern the size of an exact representation of $K$;
they do not assert hardness of the maximum-weight matching problem.

## 2. Matching polytopes and affine PSD lifts

All graphs are finite, simple, and undirected. For a graph $G=(V,E)$ and
$U\subseteq V$, write $E_G[U]$ for the edges with both endpoints in
$U$, and $\delta_G(U)$ for the edges with exactly one endpoint in $U$.
For $x\in\mathbb R^E$ and $F\subseteq E$, put $x(F)=\sum_{e\in F}x_e$.
A perfect matching covers every vertex. Its polytope is


$$
P_{\mathrm{PM}}(G)=\operatorname{conv}\{\chi^m:m\text{ is a perfect matching of }G\}.
$$


The full matching polytope $P_M(G)$ includes the empty matching.
The girth of an acyclic graph is taken to be infinity.

Let $\mathbb S^q$ be the real symmetric $q\times q$ matrices and let
$\mathbb S_+^q$ be their positive semidefinite cone. An *affine PSD lift
of order $q$* of a set $K\subseteq\mathbb R^d$ is a representation


$$
K=\pi(\mathcal L\cap\mathbb S_+^q),
\tag{2.1}
$$


where $\mathcal L\subseteq\mathbb S^q$ is affine and
$\pi:\mathbb S^q\to\mathbb R^d$ is affine. The complexity
$\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)$ is the least such $q$, or infinity
when no finite lift exists. It measures the matrix order, not the number
of scalar entries. Several PSD blocks can be combined into one block
diagonal matrix, with order equal to the sum of their orders.

No properness or strict-feasibility condition is imposed in
(2.1). The body $K$ need not be polyhedral or closed.
For the lower bounds, it is equivalent to bound every order $q$ that
occurs in such a representation. This is the form used in the Lean
statements.
No separate convexity hypothesis on $K$ is necessary: an affine PSD
lift already has a convex image, and a set with no finite lift has
complexity infinity by definition.

For a finite nonnegative matrix $A=(A_{ij})$, its real PSD rank is the
least $r$ for which there are matrices $P_i,Q_j\in\mathbb S_+^r$ with


$$
A_{ij}=\operatorname{tr}(P_iQ_j).
$$


The row and column factors are otherwise unrestricted.

**Theorem 2.1 (Fixed-shift matching source, OpenAI).** 
For even $n$, let $\mathcal O_n$ be all odd subsets of $V(K_n)$ and
let $\mathcal M_n$ be all perfect matchings of $K_n$. Define


$$
A_n(\rho)_{S,m}=|m\cap\delta_{K_n}(S)|-1+\rho.
\tag{2.2}
$$


There is a constant $\beta>0$ such that


$$
\operatorname{rank}_{\mathrm{psd}} A_n(1/2)\ge2^{\beta n}
$$


for all sufficiently large even $n$.

This is the specialization $\rho=1/2$ of
[9, Theorem 1.1]. That source proves the bound for
each fixed $0<\rho<1$, with a threshold that may depend on $\rho$.
Only the displayed fixed-shift statement is used here. Section 8
describes its internal Lean proof and its direct formulation in terms of
arbitrary PSD factors.

Two elementary observations will be used repeatedly. If $m$ is a
perfect matching, counting its endpoints inside $U$ gives


$$
2|m\cap E_G[U]|+|m\cap\delta_G(U)|=|U|.
\tag{2.3}
$$


If $U$ is odd, every matching $M$, perfect or not, satisfies


$$
2|M\cap E_G[U]|\le |U|-1.
\tag{2.4}
$$


The latter inequality extends to the full matching polytope by convexity.
Its validity does not require the complete description of that polytope.

**Corollary 2.2 (Exact perfect-matching polytopes).** 
There are absolute constants $c>0$ and $n_0$ such that, for every even
$n\ge n_0$,


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(P_{\mathrm{PM}}(K_n))\ge2^{cn}.
$$


There is no symmetry restriction on the lift.

**Proof.** 
For each odd set $S\subseteq V(K_n)$, the affine functional


$$
f_S(x)=|S|-1+\tfrac12-2x(E_{K_n}[S])
$$


is nonnegative on $P_{\mathrm{PM}}(K_n)$: a matching uses at most
$(|S|-1)/2$ internal edges. On a perfect-matching incidence vector,
counting endpoints gives


$$
f_S(\chi^m)=|m\cap\delta_{K_n}(S)|-1+\tfrac12.
$$


Thus a lift of order $q$ gives a PSD factorization of $A_n(1/2)$
of order $q+1$, by Lemma 5.2 below. Hence
$q\ge2^{\beta n}-1\ge2^{\beta n/2}$ for all sufficiently large even
$n$, by Theorem 2.1. Take $c=\beta/2$.
 $\square$

This is the exact-lift consequence already stated in
[9, Corollary 1.2]. Its role here is to expose the
strength of the source input and the scope of the local fixed-shift
formalization. The graph restrictions and approximation bounds of
Section 1 require the additional constructions below.

## 3. Odd-path selectors

Replacing a vertex by an odd path with ports on one parity class is a
classical matching reduction. Bampis, Giannakos, Karzanov, Manoussakis, and
Milis [1, Section 1, Step T2] use such a path replacement
to reduce degree. Demaine, Karntikoon, and
Pitimanaaree [4, Section 3.3] give a
spaced version with unique perfect-matching extension. The construction
below uses the same parity mechanism, with variable spacing to control
girth.

Fix an even integer $n\ge4$ and an integer $t\ge1$. Replace each vertex
$i$ of $K_n$ by a path $P_i$ of odd order


$$
L=2t(n-2)+1.
\tag{3.1}
$$


Number the path vertices from $1$ to $L$. The ports are


$$
1,\ 1+2t,\ 1+4t,\ \ldots,\ 1+2t(n-2).
$$


Assign these $n-1$ ports bijectively to the other vertices of $K_n$.
For each base edge $ij$, join the port of $P_i$ assigned to $j$ to the
port of $P_j$ assigned to $i$. Call these edges external, and call
the path edges internal. Write $G_{n,t}$ for the resulting core.

![Figure 1](figures-md/selector-en.svg)

*Figure 1. A selector for $n=4$, $t=2$, and $L=9$. The three ports are at positions $1,5,9$. If the external matching edge at port $5$ is chosen, the two remaining even paths have the unique internal matchings shown in blue. Thin gray edges remain in the graph; dashed external edges are not chosen.*

**Lemma 3.1 (Core geometry and perfect matchings).** 
The graph $G_{n,t}$ is simple and 2-connected, has degrees two or three,
and satisfies


$$
|V(G_{n,t})|=nL,\qquad
\operatorname{girth}(G_{n,t})\ge6t+3.
\tag{3.2}
$$


Its perfect matchings are in bijection with those of $K_n$, by retaining
the external edges. Each base perfect matching has exactly one extension.
The number of degree-two vertices is


$$
d=nL-n(n-3),
\qquad
2d-nL=n\bigl(2(t-1)(n-2)+3\bigr)>0.
\tag{3.3}
$$


In particular, $nL$ and $d$ are even, and $d\ge2$.

**Proof.** 
Every endpoint port has one path neighbor and one external neighbor.
Every internal port has two path neighbors and one external neighbor.
Every nonport has two path neighbors. Thus there are $n-3$ degree-three
vertices in each selector, proving the degree count and
(3.3). The displayed parity and lower bound follow
because $n$ is even.

Delete a vertex from one selector. All the other selectors remain
connected through the complete graph on their base vertices. Each
nonempty remaining piece of the affected selector contains an original
endpoint port and hence has an external edge to an intact selector.
The graph after deletion is therefore connected.

A cycle cannot be contained in a selector, since a selector is a path.
It uses at least three external edges: one cannot return to its starting
selector, and two would require two distinct external edges between the
same pair of selectors. Between successive external edges, a cycle
traverses two distinct ports in a selector, at distance at least $2t$.
Its length is consequently at least $3(2t+1)$.

Every even-positioned vertex of a selector has only internal neighbors,
all at odd positions. In a perfect matching, all even-positioned vertices
must therefore be matched internally. There is one more odd-positioned
vertex than even-positioned vertices. Exactly one odd-positioned vertex
is matched externally. Hence the external edges form a perfect matching
of $K_n$. Conversely, a chosen external port leaves two even paths,
each with its unique perfect matching.
 $\square$

**Corollary 3.2 (Affine correspondence).** 
Projection to the external edges is an affine isomorphism


$$
P_{\mathrm{PM}}(G_{n,t})\cong P_{\mathrm{PM}}(K_n).
$$



**Proof.** 
The inverse on perfect-matching vertices is affine in the base edge
coordinates. To see this explicitly, for a path edge $k(k+1)$ let
$z_k$ be the sum of the external coordinates at ports in positions at
most $k$. Its internal coordinate is $1-z_k$ when $k$ is odd, and
$z_k$ when $k$ is even. On a perfect matching, $z_k$ indicates whether
the selected port lies at or to the left of $k$. These formulas extend
the inverse affinely to the convex hull. The two compositions are the
identity on the generating perfect matchings and hence on both polytopes.
 $\square$

For an integer target girth $g\ge4$, use the smallest spacing allowed by
the estimate in (3.2):


$$
t(g)=\max\left\{1,\left\lceil\frac{g-3}{6}\right\rceil\right\}.
\tag{3.4}
$$


From now on, write


$$
L(g)=2t(g)(n-2)+1,\qquad N_0(g)=nL(g).
\tag{3.5}
$$


The dependence on $n$ is suppressed when it is fixed.

**Lemma 3.3 (Selector size bounds).** 
For $g\ge4$ and $n\ge4$,


$$
\frac g9\le t(g)\le\frac g4,
\qquad
\boxed{\frac{n^2g}{9}\le N_0(g)\le\frac{n^2g}{2}.}
$$


The functions $t(g)$ and $N_0(g)$ are nondecreasing.

**Proof.** 
The spacing condition gives $g\le6t+3\le9t$. For integral $g\ge4$,


$$
t(g)=\left\lfloor\frac{g+2}{6}\right\rfloor
\le\frac{g+2}{6}\le\frac g4.
$$


Since $n-2\ge n/2$,


$$
N_0=n\bigl(2t(n-2)+1\bigr)\ge n^2t\ge n^2g/9.
$$


For the upper estimate,


$$
N_0\le n\bigl((g/2)(n-2)+1\bigr)
=n^2g/2-n(g-1)\le n^2g/2.
$$


Monotonicity follows directly from (3.4).
 $\square$

## 4. Additive cubic completion

The next result is independent of the selector construction. Its augmentation
uses the classical distant-edge switching idea of Erdős and Sachs
[6, proof of Satz 1]. The protected core and one exterior
cycle preserve the additional structure required for the matching-face
embedding.

**Theorem 4.1 (Additive completion).** 
Let $G$ be a finite simple 2-connected graph of even order $N_0$, with
degrees two or three and girth at least an integer $g\ge4$. Suppose that
at least two vertices have degree two. Then $G$ is a subgraph of a
finite simple cubic, 2-connected graph $H$ satisfying


$$
\boxed{|V(H)|=N_0+2^g,\qquad \operatorname{girth}(H)\ge g.}
\tag{4.1}
$$


There is a fixed perfect matching $P_0$ on the new vertices such that
every perfect matching $m$ of $G$ extends to $m\cup P_0$ in $H$.
If $G$ has a perfect matching, then $P_{\mathrm{PM}}(G)$ is affinely isomorphic
to an exposed face of each of $P_{\mathrm{PM}}(H)$ and $P_M(H)$.

The core need not be induced in $H$. In particular, the construction
may add edges between core vertices. The fixed embedded matchings use
none of those new edges.

### 4.1. Protected edges

Put $m=2^g$. Add a disjoint cycle $C_m$, with opposite vertices $p,q$.
Choose distinct degree-two vertices $u,v$ of $G$, and add $up$ and
$vq$. Call this spanning graph $B$. All edges of $B$ will be
*protected*: no later operation removes them.

The graph $B$ is 2-connected. After a core vertex is deleted, the
remaining core is connected and at least one attachment survives.
After an exterior vertex is deleted, the remaining cycle is a path and
at least one attachment survives. In either case the whole remaining
graph is connected.

The graph $B$ also has girth at least $g$. A cycle inside the core
already has that length. The exterior cycle has length $m\ge g$.
Any cycle using an attachment uses both and traverses an exterior
$p$-to-$q$ arc of length $m/2\ge g$.
Fix an alternating perfect matching $P_0$ of $C_m$.

![Figure 2](figures-md/reservoir-en.svg)

*Figure 2. The protected spanning graph, schematically. The shaded region represents the entire core, not a single cycle. Distinct deficient vertices $u,v$ are attached to opposite vertices $p,q$ of one exterior cycle. Each exterior $p$-to-$q$ arc has $2^{g-1}$ edges. All core, attachment, and cycle edges survive every augmentation.*

Let $W$ be the vertices of protected degree two. Additional edges will
always form a matching $R$ on $W$, disjoint from the protected edges.
The current graph is


$$
J=B\cup R.
$$


A vertex of $W$ not covered by $R$ is called deficient. Its current
degree is two; all other vertices have degree three.

### 4.2. A remote vertex always exists

**Lemma 4.2 (Remote-vertex count).** 
Suppose that $J=B\cup R$ is simple and has girth at least $g$, and let
$a,b$ be distinct deficient vertices. There is an exterior vertex
$w\notin\{p,q\}$ with


$$
\operatorname{dist}_J(a,w)\ge g-1,
$$


such that, if $w$ has a partner $y$ in $R$, then


$$
\operatorname{dist}_J(b,y)\ge g-1.
$$



**Proof.** 
Let $B_J(z,r)$ denote a closed graph ball. At a degree-two center,
maximum degree three gives the breadth-first bound


$$
|B_J(z,r)|\le1+2+2^2+\cdots+2^r=2^{r+1}-1.
\tag{4.2}
$$


Collisions between search paths only decrease this bound.
For a vertex set $T$, let


$$
R(T)=\{y:xy\in R\text{ for some }x\in T\}.
$$


The partner map is injective on covered vertices. Since $b$ belongs
to its own ball and is uncovered,


$$
|R(B_J(b,g-2))|
\le |B_J(b,g-2)|-1
\le 2^{g-1}-2.
$$


The forbidden set


$$
F=B_J(a,g-2)\cup R(B_J(b,g-2))\cup\{p,q\}
$$


therefore satisfies


$$
|F|\le(2^{g-1}-1)+(2^{g-1}-2)+2=2^g-1.
$$


The exterior cycle has $2^g$ vertices, so it contains a vertex
$w\notin F$. The two asserted distance conditions are exactly the
two ball exclusions.
 $\square$

The missing center $b$ in the matching image supplies one unit of
slack in the strict count. No disjointness of the forbidden sets is
required.

### 4.3. Safe augmentation

**Lemma 4.3 (One augmentation).** 
Under the hypotheses of Lemma 4.2, the matching $R$ can
be replaced by a matching $R'$ that covers exactly two additional
vertices, retains all protected edges in $B\cup R'$, and preserves
simplicity and girth at least $g$.

**Proof.** 
Choose $w$ as in Lemma 4.2. If $w$ is deficient, add
$aw$. Its endpoints are distinct and nonadjacent, and every new cycle
has length at least $\operatorname{dist}_J(a,w)+1\ge g$.
The possibility $w=b$ is allowed.

Otherwise $w$ has a unique partner $y$ in $R$. Replace


$$
wy\quad\text{by}\quad aw,\ by.
\tag{4.3}
$$


The four endpoints are distinct: $a,b$ are uncovered, whereas $w,y$
are covered. Both added edges are new, because their old distances are
at least $g-1\ge3$. The matching invariant is preserved.

A new cycle that uses exactly one added edge has length at least $g$.
If it uses both, deleting the two new edges leaves two old paths in
$J-wy$. There are two possible pairings of their endpoints.

If the paths join $a$ to $b$ and $w$ to $y$, their lengths are
at least $1$ and $g-1$, respectively. Indeed, the latter path
together with the old edge $wy$ would be a cycle in $J$. The new
cycle has length at least $g+2$.

If the paths join $a$ to $y$ and $b$ to $w$, the old edge $wy$
and the two distance conditions imply


$$
\operatorname{dist}_J(a,y)\ge g-2,\qquad
\operatorname{dist}_J(b,w)\ge g-2.
$$


The new cycle then has length at least $2(g-2)+2=2g-2\ge g$.
Thus every case preserves the girth bound.
 $\square$

![Figure 3](figures-md/augmentation-en.svg)

*Figure 3. The switch in (4.3), shown schematically. The deficient vertices $a,b$ become covered. The removable matching edge $wy$ is replaced by $aw,by$; protected edges are unchanged. The conditions below the panels refer to distances in the old graph $J$. The proof also treats cycles containing both new edges.*

### 4.4. Termination and the exposed face

**Proof of Theorem 4.1.** 
The number of degree-two vertices in any degree-two-or-three graph of
even order is even, by the degree sum. Thus, whenever a deficit remains,
there are two distinct deficient vertices. Lemmas 4.2
and 4.3 apply.

If the input core has $d$ degree-two vertices, the initial number of
deficits in $B$ is


$$
(d-2)+(2^g-2)=d+2^g-4.
$$


Every augmentation reduces this number by exactly two. The construction
therefore terminates after exactly


$$
\frac{d+2^g-4}{2}
\tag{4.4}
$$


operations. The vertex set never changes. The final graph is cubic,
simple, and of girth at least $g$. Since it contains the protected
2-connected spanning graph $B$, it is 2-connected.

The alternating exterior matching $P_0$ is protected. Hence every
perfect matching $m$ of the core extends to $m\cup P_0$.
For the face assertion, assume that such a matching exists and put


$$
E_{\mathrm{keep}}=E(G)\cup P_0,\qquad N=N_0+2^g.
$$


Every matching $M$ of $H$ satisfies


$$
\chi^M(E_{\mathrm{keep}})\le |M|\le N/2.
$$


Equality holds exactly for the perfect matchings using only
$E_{\mathrm{keep}}$. Each exterior vertex must then use its unique
available $P_0$ edge, and the core edges form a perfect matching of
$G$. Consequently


$$
P_M(H)\cap\{x:x(E_{\mathrm{keep}})=N/2\}
=\operatorname{conv}\{\chi^{m\cup P_0}:m\text{ perfect in }G\}.
\tag{4.5}
$$


The same equality holds with $P_{\mathrm{PM}}(H)$ in place of $P_M(H)$.
Both are exposed faces. Projection onto $E(G)$ and extension by the
fixed exterior coordinates are inverse affine maps.
The face in $P_M(H)$ is proper, since the empty matching has value zero.
 $\square$

**Corollary 4.4 (Completed selector host).** 
For every even $n\ge4$ and integer $g\ge4$, there is a simple cubic,
2-connected graph $H_{n,g}$ of order


$$
N=N_0(g)+2^g
\tag{4.6}
$$


and girth at least $g$. There is an exposed face of $P_M(H_{n,g})$
affinely isomorphic to $P_{\mathrm{PM}}(K_n)$. Every base perfect matching $m$
has a distinguished embedded perfect matching $\widehat m$, consisting
of its unique core extension and the fixed exterior matching $P_0$.

**Proof.** 
Apply Theorem 4.1 to the core in
Lemma 3.1 with spacing (3.4), and compose
its face isomorphism with Corollary 3.2.
 $\square$

## 5. Robust transfer through affine tests

This section separates two issues. First, a PSD lift converts valid affine
tests at finitely many points into a PSD factorization. Second, the
completed graph supplies tests that remain valid under approximation and
evaluate to the shifted matching matrix.

Positive shifts of matching slack already occur in Braun and Pokutta's
linear-programming approximation lower bounds
[3, Section 2.2.3]. Their matrix agrees with the
shifted matrix used here, up to a transpose and a positive scalar.
The present argument uses PSD factors and verifies each selected test
on the entire approximating set, with the exact budget proved below.

### 5.1. A finite factorization lemma

**Lemma 5.1 (PSD evaluations).** 
Let $B_1,\ldots,B_s\in\mathbb S_+^r$. A vector $y\in\mathbb R^s$ has the form


$$
y_j=\operatorname{tr}(AB_j)\quad(1\le j\le s)
\qquad\text{for some }A\in\mathbb S_+^r
$$


if and only if, for every $c\in\mathbb R^s$,


$$
\sum_jc_jB_j\succeq0
\quad\Longrightarrow\quad
\sum_jc_jy_j\ge0.
\tag{5.1}
$$



**Proof.** 
Necessity follows from self-duality of the PSD cone. For sufficiency,
consider the convex cone


$$
\mathcal E=\{(\operatorname{tr}(AB_j))_{j=1}^s:A\succeq0\}.
$$


This particular evaluation cone is closed. Put $S=\sum_jB_j$ and
$U=\operatorname{im}S$. Since all $B_j$ are PSD, each vanishes on
$\ker S$. Compressing $A$ to $U$ therefore preserves positivity and
all evaluations. If $U=\{0\}$, then $\mathcal E=\{0\}$.
Otherwise $S$ is positive definite on $U$. If a sequence of
evaluation vectors converges, the sums of its coordinates are bounded.
For the compressed witnesses $A_\ell\succeq0$,


$$
\lambda_{\min}(S|_U)\operatorname{tr}(A_\ell)
\le \operatorname{tr}(A_\ell S)=\sum_j\operatorname{tr}(A_\ell B_j).
$$


Their traces, and hence their norms, are bounded. A subsequence
converges to a PSD witness for the limiting evaluation vector.

If $y\notin\mathcal E$, separation of the closed convex cone gives a
vector $c$ with


$$
\sum_jc_jy_j<0,\qquad
\operatorname{tr}\!\left(A\sum_jc_jB_j\right)\ge0
\quad\text{for every }A\succeq0.
$$


Self-duality implies $\sum_jc_jB_j\succeq0$, contradicting
(5.1).
 $\square$

The positivity of the matrices $B_j$ is essential to this closedness
argument. No claim is being made that an arbitrary linear image of a
PSD cone is closed.

**Lemma 5.2 (Finite affine tests).** 
Suppose $K$ has an affine PSD lift of order $q$.
Let $v_1,\ldots,v_s\in K$, with $s\ge1$, and let
$\ell_1,\ldots,\ell_h$ be affine functions nonnegative on $K$.
Then


$$
\operatorname{rank}_{\mathrm{psd}}\bigl((\ell_i(v_j))_{i,j}\bigr)\le q+1.
\tag{5.2}
$$


No strict-feasibility, closedness, or tight-row assumption is required.

**Proof.** 
Write $K=\pi(\mathcal L\cap\mathbb S_+^q)$, and choose
$X_j\in\mathcal L\cap\mathbb S_+^q$ with $\pi(X_j)=v_j$.
Use the common column factors


$$
B_j=\operatorname{diag}(X_j,1)\in\mathbb S_+^{q+1}.
$$


Fix a row and put $f=\ell_i\circ\pi$, $y_j=f(X_j)$.
By Lemma 5.1, it suffices to verify
(5.1).

If $\sum_jc_jB_j\succeq0$, then


$$
Q:=\sum_jc_jX_j\succeq0,\qquad s_0:=\sum_jc_j\ge0.
$$


When $s_0>0$, the coefficients $c_j/s_0$ sum to one, so
$Q/s_0\in\mathcal L\cap\mathbb S_+^q$. Affinity gives


$$
0\le f(Q/s_0)=\frac1{s_0}\sum_jc_jf(X_j).
$$


When $s_0=0$, fix one index $j_0$. For all $u\ge0$,


$$
X_{j_0}+uQ\in\mathcal L\cap\mathbb S_+^q.
$$


Indeed, the coefficients of its expression in the $X_j$ sum to one,
and it is a sum of PSD matrices. Thus


$$
0\le f(X_{j_0}+uQ)
=f(X_{j_0})+u\sum_jc_jf(X_j).
$$


The slope must be nonnegative. Lemma 5.1 supplies the
row factor $A_i\succeq0$. The common $B_j$, together with these row
factors, prove (5.2).
 $\square$

### 5.2. Complementary rows

For even $n$, an odd set $S\subseteq V(K_n)$ has an odd complement,
and its cut is unchanged by complementation. Hence


$$
A_n(\rho)_{S,m}=A_n(\rho)_{S^c,m}.
\tag{5.3}
$$


Let $A_n^{\mathrm{sm}}(\rho)$ retain only rows with $|S|\le n/2$.

**Lemma 5.3 (Small rows suffice).** 
For every even $n$, $0<\rho<1$, and factor order $r$, the matrix
$A_n(\rho)$ has a PSD factorization of order $r$ if and only if
$A_n^{\mathrm{sm}}(\rho)$ does. In particular, their PSD ranks are equal.

**Proof.** 
Restricting a factorization proves one direction. For the other,
every omitted row is equal to its retained complement row by
(5.3). Reuse that row factor to extend the factorization.
 $\square$

The largest odd cardinality retained is


$$
s_*=\frac n2-\mathbf 1_{\{4\mid n\}}.
\tag{5.4}
$$


For the selector length $L=L(g)$, set


$$
D=Ls_*-1\le N_0/2-1.
\tag{5.5}
$$



### 5.3. Exact evaluations on the completed host

Fix a completed host $H=H_{n,g}$ from Corollary 4.4.
For a retained odd set $S$, let $U_S$ be the union of its entire
selector paths. It contains no exterior vertex and has odd cardinality
$|U_S|=L|S|$. Define


$$
f_S(x)=|U_S|-1+\rho-2x(E_H[U_S]).
\tag{5.6}
$$


The edge set in this expression is taken in the completed graph.
It includes any new core-to-core edges inside $U_S$.

**Proposition 5.4 (Robust shifted transfer).** 
Let $0<\rho<1$ and $\varepsilon\ge0$. If


$$
P_M(H)\subseteq K\subseteq(1+\varepsilon)P_M(H),
\qquad \varepsilon D\le\rho,
$$


then


$$
\boxed{\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)
\ge\operatorname{rank}_{\mathrm{psd}} A_n(\rho)-1.}
\tag{5.7}
$$



**Proof.** 
For $x\in K$, the odd-set inequality (2.4) and the
outer inclusion give


$$
2x(E_H[U_S])\le(1+\varepsilon)(|U_S|-1).
$$


Consequently


$$
f_S(x)\ge \rho-\varepsilon(|U_S|-1)\ge\rho-\varepsilon D\ge0.
\tag{5.8}
$$



Let $\widehat m$ be the distinguished embedded perfect matching
associated with a base perfect matching $m$. It uses no attachment
edge and no additional completion edge. Since $U_S$ is a union of
whole selectors,


$$
|\widehat m\cap\delta_H(U_S)|
=|m\cap\delta_{K_n}(S)|.
$$


Using (2.3) in (5.6) gives the exact identity


$$
f_S(\chi^{\widehat m})
=|m\cap\delta_{K_n}(S)|-1+\rho
=A_n(\rho)_{S,m}.
\tag{5.9}
$$


The shift is the same in every row. The approximation error enters
only in the validity estimate (5.8).

If $K$ has a lift of order $q$, Lemma 5.2
applied to these tests and columns gives


$$
\operatorname{rank}_{\mathrm{psd}} A_n^{\mathrm{sm}}(\rho)\le q+1.
$$


Lemma 5.3 proves (5.7). If $K$ has
no finite lift, the conclusion holds by definition.
 $\square$

The argument works on all of $K$. It does not assume that the
approximate body preserves the exposed face constructed in
Theorem 4.1.

**Proposition 5.5 (Exact budget for these tests).** 
Let $\varepsilon\ge0$ and $0<\rho<1$.
For the retained affine tests (5.6), all tests are nonnegative
on the full outer body $(1+\varepsilon)P_M(H)$ if and only if


$$
\varepsilon(Ls_*-1)\le\rho.
\tag{5.10}
$$


At $\rho=1/2$, the choice $\varepsilon=1/N_0$ is sufficient.

**Proof.** 
Sufficiency is (5.8). For necessity, choose $S$ of
odd size $s_*$. There is a base perfect matching crossing its cut
exactly once: match one vertex of $S$ to one vertex of $S^c$, then
match the remaining even number of vertices within each side.
For its extension,


$$
2\chi^{\widehat m}(E_H[U_S])=Ls_*-1=D.
$$


Evaluating the corresponding test at the scaled point gives


$$
f_S\bigl((1+\varepsilon)\chi^{\widehat m}\bigr)=\rho-\varepsilon D.
$$


Nonnegativity forces (5.10). Finally,


$$
\frac{D}{N_0}\le\frac12-\frac1{N_0}<\frac12.
$$


 $\square$

This necessity statement concerns the specified tests on the entire
outer body. It does not rule out another family of valid tests or
another transfer argument.

**Corollary 5.6 (A host-level exponential bound).** 
For sufficiently large even $n$, every integer $g\ge4$, every
$\varepsilon\ge0$, and every set $K$ satisfying


$$
P_M(H_{n,g})\subseteq K\subseteq(1+\varepsilon)P_M(H_{n,g}),
\qquad \varepsilon N_0(g)\le1,
$$


obey


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge2^{\beta n}-1,
$$


where $\beta>0$ is the source constant in Theorem 2.1.

**Proof.** 
The budget implies $\varepsilon D\le1/2$. Apply
Proposition 5.4 at $\rho=1/2$, followed by
Theorem 2.1.
 $\square$

## 6. Balancing the parameters

The graph construction has two costs: the selector core has order
$N_0(g)=\Theta(n^2g)$, and the exterior cycle has order $2^g$.
The source lower bound is exponential in $n$. This section chooses
$g$ so that the approximation budget permits the largest source size
at the required logarithmic girth.

### 6.1. A family for each prescribed accuracy

Fix $a>0$, and put


$$
b=\min\{a,1\}.
$$


For each even $n\ge4$, let $g=g(n,b)$ be the smallest integer
$g\ge4$ for which


$$
2^{bg}\ge N_0(g).
\tag{6.1}
$$


Such an integer exists: with $n$ fixed, Lemma 3.3
bounds $N_0(g)$ by a linear function of $g$, whereas $2^{bg}$
grows exponentially.

**Lemma 6.1 (The balanced size).** 
For this choice of $g$, write $X=2^g$ and $N=N_0(g)+X$.
Then


$$
N_0(g)\le X^b<2N_0(g),
\qquad
X<N\le2X.
\tag{6.2}
$$


Moreover,


$$
g\ge\log_2N-1,
\qquad
N^{-a}N_0(g)\le1.
\tag{6.3}
$$


As $n$ tends to infinity through even integers,


$$
n=\Theta_b\!\left(\frac{N^{b/2}}{\sqrt{\log N}}\right).
\tag{6.4}
$$


One explicit direction of this estimate is


$$
n\ge
\sqrt{\frac{\log 2}{2}}\,
\frac{N^{b/2}}{\sqrt{\log N}}.
\tag{6.5}
$$



**Proof.** 
At $g=4$, the core has order $n(2n-3)\ge20$, whereas
$2^{4b}\le16$. Thus the minimizing $g$ is greater than four.
Minimality and monotonicity of the core order give


$$
N_0(g)\le2^{bg}
<2^bN_0(g-1)\le2N_0(g).
$$


Since $b\le1$, this also gives $N_0(g)\le X^b\le X$.
The order bounds in (6.2) follow. In particular,
$N\le2^{g+1}$, which proves the girth-scale inequality.
Since $a\ge b$ and $N\ge X\ge1$,


$$
N^a\ge X^a\ge X^b\ge N_0(g).
$$


This is the required approximation budget.

The first pair of bounds implies


$$
N^b=\Theta_b(N_0(g))=\Theta_b(n^2g).
$$


The second pair gives $g=\log_2N+O(1)$. These two estimates prove
(6.4). For the explicit lower estimate, use
$2^b\le2$ and Lemma 3.3:


$$
N^b\le2^bX^b<4N_0(g)\le2n^2g
<\frac{2}{\log 2}\,n^2\log N.
$$


Rearranging proves (6.5).
 $\square$

**Proof of Theorems 1.2 and 1.1.** 
For each sufficiently large even $n$, choose the host $H_{n,g(n,b)}$
from Corollary 4.4. It is simple, cubic, and 2-connected.
Its girth is at least $g\ge\log_2N-1$, by
Lemma 6.1. Its order tends to infinity because
$N\ge N_0(g)\ge n$.

Take $\varepsilon=N^{-a}$. The budget in (6.3) allows
Corollary 5.6 to be applied to every body in the
stated sandwich. With $\beta>0$ from Theorem 2.1,


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge2^{\beta n}-1.
$$


For sufficiently large $n$, the right side is at least
$2^{\beta n/2}$. Equation (6.5) therefore
gives


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)
\ge
2^{\,c\,N^{b/2}/\sqrt{\log N}},
\qquad
c=\frac{\beta}{2}\sqrt{\frac{\log 2}{2}}>0.
\tag{6.6}
$$


This proves Theorem 1.2. The displayed constant can be
chosen independently of $a$; the family is chosen using $b$.
For all $a\ge1$, $b=1$, so this construction uses the same family.
Equivalently, its guarantee at error $1/N$ applies to every smaller
error $N^{-a}$.

Finally, setting $a=1$ in (6.6) gives
$N^{1/2}/\sqrt{\log N}=\sqrt{N/\log N}$, proving
Theorem 1.1.
 $\square$

The balance also determines the target girth more precisely.

**Proposition 6.2 (Critical scale).** 
For fixed $0<b\le1$, the minimal choice in
(6.1) satisfies


$$
g=\frac{2}{b}\log_2 n+
  \frac{1}{b}\log_2\log_2 n+O_b(1).
\tag{6.7}
$$


Its completed order satisfies


$$
N=\Theta_b\!\bigl(n^{2/b}(\log n)^{1/b}\bigr).
\tag{6.8}
$$



**Proof.** 
By (6.2) and Lemma 3.3,
$2^{bg}=\Theta(n^2g)$. Taking logarithms to base two gives


$$
bg=2\log_2n+\log_2g+O(1).
\tag{6.9}
$$


This first implies $g=\Omega_b(\log n)$, since $g\ge4$.
For an upper estimate, use
$\log_2g\le (b/2)g+C_b$, where $C_b$ is a constant depending
only on $b$. Substitution into (6.9) yields
$g=O_b(\log n)$. Hence


$$
\log_2g=\log_2\log_2n+O_b(1).
$$


Substitution back into (6.9) proves
(6.7). Exponentiating this estimate and using
$2^g<N\le2^{g+1}$ proves (6.8).
 $\square$

### 6.2. Fixed target girth

**Corollary 6.3 (Fixed target girth).** 
For every integer $g\ge4$, there are a constant $c_g>0$ and arbitrarily
large finite simple cubic, 2-connected graphs $H$, of order $N$ and
girth at least $g$, such that


$$
P_M(H)\subseteq K\subseteq(1+N^{-1})P_M(H)
\quad\Longrightarrow\quad
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge2^{c_g\sqrt N}.
$$



**Proof.** 
Keep $g$ fixed and let the even source order $n$ tend to infinity.
The selector and additive completion give


$$
N=N_0(n,g)+2^g,
\qquad N_0(n,g)\le n^2g/2,
\qquad N\le(g+2^g)n^2.
$$


For $\varepsilon=1/N$, the budget $\varepsilon N_0\le1$ is automatic.
Corollary 5.6 gives
$\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge2^{\beta n}-1$, which is
at least $2^{\beta n/2}$ eventually. Thus it suffices to take


$$
c_g=\frac{\beta}{2\sqrt{g+2^g}}>0.
$$


The host orders are unbounded because $N\ge n$.
 $\square$

The corollary isolates the cost of requiring logarithmic girth in this
construction. For fixed $g$, the selector order is $\Theta_g(n^2)$;
choosing $g=\Theta(\log N)$ introduces the factor $\sqrt{\log N}$
in the denominator of the source-size bound. Taking $g=4$ already
makes these hosts triangle-free, as required for the Paper II identity.

### 6.3. One family for all fixed accuracies

A larger exterior cycle permits the graph family to be fixed before
the accuracy exponent is selected. For $k\ge0$, set


$$
h=k+4,\qquad n_k=2^h,\qquad g_k=h^2,
\tag{6.10}
$$


and let $J_k=H_{n_k,g_k}$. Write


$$
C_k=N_0(g_k),\qquad V_k=C_k+2^{h^2}.
$$


Here $C_k$ is evaluated with the source size $n_k$.
These choices do not depend on $a$.

**Lemma 6.4 (Common-family estimates).** 
For every $k\ge0$,


$$
2^{h^2}<V_k\le2^{h^2+1},
\qquad
g_k\ge\log_2V_k-1.
\tag{6.11}
$$


As $k$ tends to infinity,


$$
\frac{C_k}{2^{h^2}}\longrightarrow0,
\qquad
\log_2V_k-h^2\longrightarrow0.
\tag{6.12}
$$


For every fixed $a>0$,


$$
V_k^{-a}C_k\longrightarrow0.
\tag{6.13}
$$



**Proof.** 
Lemma 3.3 gives


$$
\frac{1}{9}\,2^{2h}h^2\le C_k
\le\frac{1}{2}\,2^{2h}h^2.
$$


For integers $h\ge4$, the elementary inequality
$h^2/2\le2^h$ gives


$$
C_k\le2^{3h}\le2^{h^2}.
$$


This proves (6.11). For the limits, the sharper
core bound gives


$$
0\le\frac{C_k}{2^{h^2}}
\le\frac{h^2}{2}\,2^{2h-h^2}\longrightarrow0.
$$


The logarithmic remainder is


$$
\log_2V_k-h^2
=\log_2\!\left(1+\frac{C_k}{2^{h^2}}\right),
$$


which tends to zero by continuity. Finally, $V_k\ge2^{h^2}$
implies, for fixed $a>0$,


$$
0\le V_k^{-a}C_k
\le\frac{h^2}{2}\,2^{2h-ah^2}\longrightarrow0.
$$


The negative quadratic term dominates the linear and logarithmic
terms in the exponent.
 $\square$

**Proof of Theorem 1.3.** 
The hosts $J_k$ are simple, cubic, and 2-connected. Their orders
tend to infinity, and (6.11) gives the asserted
girth bound. Fix $a>0$ only after this family has been chosen.
Equation (6.13) gives
$V_k^{-a}C_k\le1$ for all sufficiently large $k$.
Since $n_k$ also tends to infinity,
Corollary 5.6 gives


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)
\ge2^{\beta 2^h}-1
\ge2^{(\beta/2)2^h}
$$


eventually. On the other hand, (6.11) implies


$$
2^{\sqrt{\log_2V_k}}
\le2^{\sqrt{h^2+1}}\le2^{h+1}.
$$


Thus


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)
\ge2^{\,c_0\,2^{\sqrt{\log_2V_k}}},
\qquad c_0=\beta/4>0.
$$


The constant $c_0$ is independent of $a$. Only the eventual
threshold for $k$ depends on the accuracy exponent.
 $\square$

**Corollary 6.5 (Superpolynomial complexity).** 
For every fixed $a>0$ and $d>0$, all sufficiently large members of
the common family satisfy


$$
P_M(J_k)\subseteq K\subseteq(1+V_k^{-a})P_M(J_k)
\quad\Longrightarrow\quad
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge V_k^d.
$$



**Proof.** 
Put $u=\sqrt{\log_2V_k}$, so $u$ tends to infinity.
The desired comparison of logarithms is
$c_0 2^u\ge d u^2$. It holds eventually because
$2^u/u^2$ tends to infinity. Apply Theorem 1.3.
 $\square$

### 6.4. A faster common family

**Proof of Theorem 1.4.** 
For $h=k+8$, choose source order $n_h=2^h$, target girth
$g_h=h\lceil\log_2h\rceil$, and a completed host $F_k$ before
fixing the precision exponent. Write $W_k=C_h+2^{g_h}$, where
$C_h=N_0(n_h,g_h)$. Since
$g_h\le h^2\le2^h$ for $h\ge8$, the core estimate gives


$$
C_h\le 2^{3h}.
$$


Also $g_h\ge3h$, so


$$
2^{g_h}<W_k\le2^{g_h+1}.
$$


This gives the required logarithmic girth and $W_k\to\infty$.
For any fixed $a>0$, eventually
$a\lceil\log_2h\rceil\ge3$, and then


$$
W_k^{-a}C_h\le2^{3h-ag_h}\le1.
$$


Corollary 5.6 therefore gives
$\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge2^{c2^h}$ eventually,
with a fixed $c>0$.

It remains to express the exponent in terms of the host order. Put
$M=\log_2W_k$. For $h\ge8$,


$$
h\le g_h\le M\le h(\log_2h+1)+1
\le\tfrac32h\log_2h.
$$


Since $\log_2M\ge\log_2h>0$,


$$
\frac{M}{2\log_2M}\le\frac34h,
\qquad
W_k^{1/(2\log_2\log_2W_k)}\le2^{3h/4}.
$$


Finally $2^{3h/4}\le c2^h$ for all sufficiently large $h$;
for example, $h\ge4\log_2(1/c)$ suffices. Substitution in the
transfer bound proves the stated rate. The host sequence was chosen
before $a$; only its eventual threshold depends on $a$.
 $\square$

### 6.5. The limit of the present parameter choice

The logarithmic loss has a precise interpretation for this construction.
The following statement concerns the source size accessible through the
specified selectors and affine tests.

**Proposition 6.6 (A ceiling for the present parameters).** 
Let $a>0$, $b=\min\{a,1\}$, and let $H_{n,g}$ be a completed
selector host with even $n\ge4$, $g\ge4$, and order $N$.
Suppose


$$
g\ge\log_2N-1
$$


and all the tests (5.6) with $\rho=1/2$ are nonnegative
on $(1+N^{-a})P_M(H_{n,g})$. Then


$$
N_0(g)\le\frac52N^b,
\qquad
n\le\sqrt{45\log 2}\,
       \frac{N^{b/2}}{\sqrt{\log N}}.
\tag{6.14}
$$



**Proof.** 
The maximal retained odd cardinality satisfies $s_*\ge n/4$.
Also $L\ge5$ and $s_*\ge1$, so $Ls_*\ge5$. Consequently,


$$
N_0=nL\le4Ls_*\le5(Ls_*-1)=5D.
$$


By Proposition 5.5, test validity forces
$N^{-a}D\le1/2$. Hence $N_0\le(5/2)N^a$.
Combining this with $N_0\le N$ proves the first inequality
in (6.14).

The core lower bound gives


$$
n^2g\le9N_0\le\frac{45}{2}N^b.
$$


Here $N\ge2^g\ge16$. Thus the assumed logarithmic scale implies


$$
g\ge\log_2N-1\ge\frac{\log N}{2\log 2}.
$$


Combining the last two displays and taking square roots proves
the second inequality.
 $\square$

Together, (6.4) and (6.14)
show that the balanced choice attains the available source-size scale
within constant factors. This is a restriction of the present selector
and test argument. It is not an upper bound on PSD extension complexity,
and it does not exclude a stronger lower bound from different selectors
or different valid tests.

## 7. Powered PSD images and a coarser relaxation

### 7.1. Intrinsic edge coordinates

For a graph $H$ and a real exponent $r\ge2$, define the powered
sparse PSD image directly in its edge coordinates:


$$
\mathcal Q_r(H)=
\left\{
\bigl(|Y_{uv}|^r\bigr)_{uv\in E(H)}:
\begin{array}{l}
Y\in\mathbb S^{V(H)},\quad I+Y\succeq0,\\
Y_{uu}=0\quad(u\in V(H)),\\
Y_{uv}=0\quad(u\ne v,\ uv\notin E(H))
\end{array}
\right\}.
\tag{7.1}
$$


The coordinates indexed by nonedges are absent from the ambient space.
For triangle-free $H$, the matching-polytope identity of
Paper II [13] gives


$$
\operatorname{conv}\mathcal Q_r(H)=P_M(H)\qquad(r\ge2).
\tag{7.2}
$$



**Corollary 7.1 (Powered PSD images).** 
For every $r\ge2$, Theorems 1.1,
1.2, 1.3, and 1.4,
and Corollary 6.3, remain valid when their
sandwiches are written as


$$
\operatorname{conv}\mathcal Q_r(H)\subseteq K
\subseteq(1+\varepsilon)\operatorname{conv}\mathcal Q_r(H),
$$


with the same hosts, errors, and lower bounds. The ambient space is
$\mathbb R^{E(H)}$, and the lift order is measured in the same way as before.

**Proof.** 
All the hosts have girth at least four, so they are triangle-free.
Substitute (7.2) into the relevant theorem.
The identity is already in the intrinsic edge space, so this
substitution does not require any additional coordinate or lift
dimension.
 $\square$

The map $Y\mapsto(|Y_{uv}|^r)_{uv\in E(H)}$ in
(7.1) is nonlinear. The conclusions concern the
orders of affine PSD lifts of convex sets approximating its convex
hull.

### 7.2. The degree relaxation

The same graphs admit a small linear description at a coarser accuracy.
For a graph $H$, let


$$
D(H)=\{x\in\mathbb R^{E(H)}:
x_e\ge0\ (e\in E(H)),\
x(\delta_H(v))\le1\ (v\in V(H))\}.
\tag{7.3}
$$



**Proposition 7.2 (A degree relaxation at girth scale).** 
If $H$ is a finite simple graph of girth at least an integer
$g\ge2$, then


$$
\boxed{P_M(H)\subseteq D(H)
\subseteq\left(1+\frac{1}{g-1}\right)P_M(H).}
\tag{7.4}
$$


The description (7.3) uses
$|E(H)|+|V(H)|$ inequalities. For a cubic graph on $N$ vertices,
this number is $5N/2$.

**Proof.** 
Every matching vector satisfies the nonnegativity and degree
inequalities, proving the first inclusion.
For the second, take $x\in D(H)$ and put $y=((g-1)/g)x$.
The matching-polytope theorem of Edmonds [5] states that
the degree inequalities, nonnegativity, and the odd-set inequalities


$$
z(E_H[U])\le\frac{|U|-1}{2}
\qquad(|U|\text{ odd})
$$


describe $P_M(H)$. Nonnegativity and the degree inequalities
hold for $y$. Fix an odd set $U$.

If $|U|<g$, the induced graph $H[U]$ has no cycle. It is a forest,
so it has a bipartition $U=A\mathbin{\dot\cup}B$.
Summing the degree inequalities on either part gives


$$
x(E_H[U])\le\min\{|A|,|B|\}
\le\frac{|U|-1}{2}.
$$


Edges leaving $U$ do not invalidate these estimates, because their
coordinates are nonnegative. Since $0\le(g-1)/g\le1$, the same
odd-set inequality holds for $y$.

If $|U|\ge g$, summing the degree inequalities on $U$ gives


$$
2x(E_H[U])\le |U|.
$$


Therefore


$$
2y(E_H[U])
\le\frac{g-1}{g}|U|
\le |U|-1.
$$


This verifies every odd-set inequality. Edmonds' theorem gives
$y\in P_M(H)$, so
$x\in(g/(g-1))P_M(H)$, as required.

There is one displayed nonnegativity inequality per edge and one
degree inequality per vertex. In a cubic graph, the degree sum gives
$2|E(H)|=3N$, hence $|E(H)|+N=5N/2$.
 $\square$

**Corollary 7.3 (Two accuracy scales on the same hosts).** 
Each host family in Theorems 1.2,
1.3, and 1.4 has a degree relaxation with $5N/2$ displayed
linear inequalities and relative error $O(1/\log N)$.
On the same hosts, every approximation at the corresponding
fixed inverse-polynomial accuracy satisfies the PSD lower bound
of that theorem.
Both statements also apply to the convex hulls in
(7.2).

**Proof.** 
For a host with target girth $g\ge\log_2N-1$, and for $N>4$,


$$
\frac{1}{g-1}\le\frac{1}{\log_2N-2}
=O(1/\log N).
$$


Proposition 7.2 supplies the stated linear description
and error. Apply the corresponding lower-bound theorem at error
$N^{-a}$, and then use Corollary 7.1 for the powered
PSD images.
 $\square$

For each fixed $a>0$, the error $N^{-a}$ is eventually smaller
than $1/\log N$. The two conclusions therefore concern different
accuracy scales. They do not determine the transition between them.

## 8. Formalization and reproducibility

The companion formalization verifies the statements presented as proved in
this manuscript. It includes the graph construction, the finite affine-test
argument, the fixed-shift rank input, the parameter estimates, and the
powered-image and degree-relaxation consequences. The correspondence file
`02_validation/MANUSCRIPT-COVERAGE.md` records the Lean declarations
supporting each numbered statement. This correspondence is reviewed
separately from compilation: a proof of a Lean statement is useful here only
when that statement has the intended mathematical meaning.

### 8.1. Source provenance and formal scope

The written source theorem and its exact complete-graph consequence are
attributed to OpenAI [9]. The selected upstream
formal scope establishes superpolynomial unshifted rank and exact-lift
growth [10]. The local companion additionally proves
the exponential statement at shift $1/2$; it does not treat the
source theorem for every fixed positive shift.

Appendix A describes that local proof. Its critical
steps construct the finite expanding incidence, actual matching and cut
realization, positive functional on low-degree squares, and uniform
approximation from arbitrary small PSD factors. None of these objects
or estimates is assumed as an external research input. The direct
exact-lift endpoint is exposed separately for
Corollary 2.2.

### 8.2. Definitions and terminal statements

The graph interface uses finite simple graphs. Cubicity means that every
vertex has degree exactly three; connectivity is checked after every single
vertex deletion; and the girth predicate excludes all shorter cycles.
Matching polytopes are convex hulls of actual matching incidence vectors.
An affine PSD lift is an affine image of an affine slice of the real PSD
cone, with its order equal to the matrix dimension.

The source theorem is also checked at the level of its ordinary matrix
meaning. Besides the PSD-rank interface, the companion exposes a terminal
statement quantifying directly over arbitrary real PSD row and column
factors whose trace pairings equal


$$
|m\cap\delta(S)|-1+\frac12.
$$


It proves that their common order is exponential in the source order.
Thus the required specialization of Theorem 2.1 is proved
inside the formal dependency chain. The general source theorem for other
positive shifts is not needed.

The central terminal statement has the literal error $1/N$ and the
literal exponent $\sqrt{N/\log N}$. The other terminal statements expose
both quantifier orders used in Theorems 1.2
and 1.3, as well as the faster family in
Theorem 1.4. Coordinate equivalences transfer these results to
the intrinsic edge space and to the powered sparse PSD images.
Table 2 identifies the principal modules; the full
correspondence file includes the intermediate lemmas.

**Table 2. Principal mathematical interfaces in the companion. Module names are relative to the `PSDHighGirth` namespace.**

| Mathematical result | Principal module or group |
| --- | --- |
| Fixed-shift exponential rank | `ShiftedRankSource`, `ManuscriptSource` |
| Exact complete-graph consequence | `ExactPerfectMatching` |
| Selector and additive completion | `Graph/` construction modules, including `AdditiveCompletion` |
| Affine tests and exact error budget | `AffineLiftTransfer`, `RobustTransfer` |
| Prescribed and common accuracy families | `MainTheoremA`, `MainTheoremB`, `ManuscriptCentral` |
| Fixed girth and faster common family | `FixedGirth`, `FastCommonFamily`, `FastCommonGrowth` |
| Powered images and coarser LP relaxation | `PaperTheorems`, `DegreeRelaxation`, `FastCommonConsequences` |

### 8.3. Kernel audit and pinned sources

The packaged project uses Lean 4.35.0-rc3 and Mathlib revision
`c55e6e78`. The current aggregate contains 150 project modules and
23 active local dependency modules. A clean aggregate build completed 3,829 jobs. The transitive axiom
audit checked 3,337 declarations, including 2,736 theorem declarations,
with private and generated declarations included. Such counts measure the
checked development, not independent mathematical results. The execution
receipt records the commands, compiler identity, and log hashes.

The only axioms in the audited dependency closure are


$$
\texttt{propext},\qquad
\texttt{Classical.choice},\qquad
\texttt{Quot.sound}.
$$


The audit rejects unsafe declarations and additional axioms, including
unproved placeholders. No external research theorem is introduced as
an axiom. The fixed-shift source proof and the Paper II connection retain
their mathematical attribution even though the required results are
proved within the checked development.

An independent execution on a GitHub-hosted runner rebuilt the complete
project from its pinned sources, without reusing project build objects.
It downloaded the pinned Mathlib cache and reproduced the 3,829-job build
and the complete axiom audit; the audit output matches the archived
output byte for byte. This is a reproduction in a different execution
environment, not a separate kernel implementation or a human rederivation
of every proof. The semantic correspondence review remains distinct from
the kernel audit.

The integrity records identify the compiler, Mathlib, and the upstream
source revisions. They also verify 105 pinned original source files and
distinguish them from the active local adaptations. The build log, axiom
audit, source-integrity report, and exact terminal statements are included
in the package.

### 8.4. Finite and algebraic checks

The development also used exact finite checks to exercise the graph
construction and the slack identities. The archived graph checker
constructs 16 hosts and verifies 2,106 augmentation steps, including
1,854 edge exchanges, together with 69,744 exact slack identities.
It also checks 117 parameter cases. A replay during manuscript preparation
reproduced the archived report exactly. Some exchanges create new edges
between core vertices; the checks include this behavior.

Separately, Certo Math 0.41.0, commit `2058df1`, schema 5, was used
for 28 auxiliary algebraic and optimization models. All 28 associated
solver-free certificate replays passed. These records support the specified auxiliary obligations and do not
constitute additional premises of the Lean proofs.

These checks have a limited and explicit role. Finite enumeration checks
the listed instances, while the Certo records check their stated
algebraic obligations. The universal graph statements, asymptotic
arguments, and source-rank theorem are established by the proofs and
their Lean formalization.

### 8.5. Package layout

The companion package follows the five-part layout of the author's
PSD series: manuscript, validation, reproducibility, integrity, and
formalization. The manuscript uses the same A4, 11-point Latin Modern
layout. Its figures are vector diagrams generated from the supplied
TikZ sources.

The reproducibility scripts rebuild the PDF with XeLaTeX and construct
the Lean project in a separate workspace. The package verifier checks
the file inventory, hashes, and presence of manuscript claim labels;
it does not replace the kernel audit or the semantic correspondence
review. The companion records the exact source revisions, reproducibility
instructions, and independent execution evidence for this preprint.

## 9. Further questions

The additive completion makes the cost of enforcing exact degree three
independent of the number of core deficits. The remaining size cost in
the present construction is the selector order
$N_0=\Theta(n^2g)$. At logarithmic girth, this cost produces the factor
$\sqrt{\log N}$ in the denominator of the main exponent.
Proposition 6.6 explains why changing only the
balancing parameter does not remove that factor within the current
selector and test system. Removing the loss by this route would require a
different selector encoding or different valid tests; rebalancing these
same uniformly spaced selectors is insufficient.

The accuracy scale is a second question. Theorems 1.2
and 1.3 establish difficulty at every fixed
inverse-polynomial error. Proposition 7.2 gives a
linear-size relaxation at error $O(1/\log N)$ on the same hosts.
The behavior between these scales remains open. In particular, this
paper does not determine the sharp approximation threshold or prove
a lower bound at constant error.

Finally, Theorem 1.4 improves the common-family rate
by slowing the growth of the girth parameter. The quadratic choice in
Theorem 1.3 remains a simpler example. Neither rate is
asserted to be optimal among graph families chosen before the accuracy
exponent. This quantifier question is separate from optimizing a family
for one fixed value of $a$.

## A. The internal half-shift source proof

The fixed-shift statement is the strongest source input in the paper.
This appendix records the structure and quantitative contradiction of
its local formal proof. The mathematical statement retains its
attribution to [9]. The local proof follows the
source manuscript's parity obstruction, matching realization, and
Fourier-square smoothing strategy, specialized to the shift $1/2$,
with explicit finite constructions and checked estimates in Lean.
The selected upstream scope is
described separately in [10]. The companion supplies
the finite channel, matrix, and incidence lemmas used below. No claim
about all positive shifts is made for this formalization.

### A.1. A fixed finite layout

Write $A_n=A_n(1/2)$. The argument first fixes constants independent
of the even source order $n$:


$$
\ell=2^{99},\qquad
\omega=(64\ell^4)^{1000},\qquad
\theta=(\ell\omega^2 2^{\ell-1})^{-1}.
$$


A proved channel-existence result supplies a finite radius $R\ge100$
for this positive $\theta$. Put $\kappa=4R+100$, and define


$$
T=2\left\lfloor\frac{n}{2\kappa}\right\rfloor,
\qquad u=\frac{n\bmod 2\kappa}{2}.
$$


There are $T$ cells and $2u$ remaining vertices, with
$\kappa T+2u=n$. The cell size $\kappa$ is fixed and finite.
A sufficient threshold is


$$
n\ge2\kappa\max\{1000,12(\kappa+1)+2\}.
$$


It ensures


$$
T\ge1000,\quad T\ge12(\kappa+1)+2,\quad
n+1\le(\kappa+1)(T+2),\quad T\ge\frac{n}{2\kappa}.
$$


The proof needs the existence of this finite radius; it does not
compute a useful numerical value of the exponential constant.

### A.2. From matching slack to a parity function

Suppose that $A_n$ has real PSD factors of order $s\le2^T$.
Determinant normalization preserves their pairings and gives row and
column factors with


$$
\operatorname{tr} P_S\le n+1,\qquad \operatorname{tr} Q_m\le s.
$$


This step makes no symmetry or rank-one assumption.

The proof constructs an expanding bipartite incidence of degree $100$
on the $T$ cells from $100$ permutations. Incidences, including
parallel incidences, are retained separately. Every cell subset $W$
satisfies


$$
|\delta(W)|\ge\min\{|W|,T-|W|\}.
$$


Assign Boolean charges with odd total parity. Each cell has $99$
free port bits, and its remaining bit is determined by its charge.
An assignment $y\in(\{0,1\}^{99})^T$ has a number $d(y)$ of
inconsistent incidence edges. Odd total parity implies $d(y)\ge1$.

Concrete local channels turn these assignments into actual odd vertex
cuts and perfect matchings of the complete graph on the layout. The
remaining vertices are paired. On the channel support, the matching
crossing count is exactly $d(y)$. Thus the averaged factor pairing
is, for every channel parameter, the same function


$$
f(y)=d(y)-\tfrac12,\qquad \tfrac12\le f(y)\le n.
$$


This exact identity connects the parity construction to the ordinary
matching matrix in Theorem 2.1.

### A.3. A functional positive on low-degree squares

Set $D_*=\lfloor T/1000\rfloor$. The block degree of a Fourier
character is the number of cells on which it depends. The expanding
incidence and the odd charge determine a linear functional $\Phi$
on all real functions on the assignment cube with


$$
\Phi(1)=1,\qquad
\Phi(h^2)\ge0\ \ (\deg_{\mathrm{block}}h\le D_*),
\qquad \Phi(f)=-\tfrac12,
$$


and


$$
|\Phi(h)|\le\ell^T\|h\|_\infty.
$$


For a Fourier character, the weight is zero unless its incidence
pattern is a cut and its block degree is at most $2D_*$. Otherwise the weight
is the product of the charge signs on the small side of that cut.
Expansion identifies this side in the range used by the construction.

The moment matrix is indexed by Fourier patterns of block degree at
most $D_*$. Each pattern uses at most $99D_*$ incidence edges.
The inequality $6\cdot99D_*<T$ gives consistency among the three
small cut sides in a moment-matrix triangle. Each nonzero cut-coset
block is consequently a rank-one sign Gram matrix, proving positivity
on the required squares. Each completed incidence disagreement has
functional value zero; therefore $\Phi(f)=-1/2$.
There is no conflict with $f\ge1/2$: the functional is positive only
on the specified low-degree squares.

### A.4. Smoothing, truncation, and contradiction

The local channels have the required uniform marginals and scalar
variance at most $\theta$. The choice of constants gives


$$
\ell\omega^2 2^{\ell-1}\theta=1.
$$


In particular, the non-strict bound required by the smoothing lemma holds.
The matrix-square smoothing argument selects a channel parameter and
gives a Fourier-square representation of the smoothed factors. Pairing
with the PSD column factors and truncating terms above block degree
$D_*$ produces finitely many real functions $g_i$, each of degree
at most $D_*$, such that


$$
\left\|f-\sum_i g_i^2\right\|_\infty
\le 2B\delta+B\delta^2,
\qquad B=n+1,\quad\delta=(4\ell)^{-T}.
$$


The estimate uses the assumed bound $s\le2^T$, the normalized
traces, and the exact matching realization. The large Fourier weight
$\omega$ controls the discarded terms; a tail-energy estimate and
Cauchy–Schwarz give the displayed uniform error.

Applying $\Phi$ to that error gives


$$
\left|\Phi\!\left(f-\sum_i g_i^2\right)\right|
\le \ell^T(2B\delta+B\delta^2)
\le3(\kappa+1)(T+2)4^{-T}<\tfrac12.
$$


The last inequality follows from $T\ge12(\kappa+1)+2$.
But $\Phi(f)=-1/2$ and $\Phi(\sum_i g_i^2)\ge0$, a
contradiction. Hence no PSD factorization has order at most $2^T$.
Since $T\ge n/(2\kappa)$, this proves an exponential bound with
the absolute constant $\beta=1/(2\kappa)>0$.

The companion's source-chain review records the module-by-module map,
exact terminal statements, and limits of the semantic review:
`02_validation/SOURCE-CHAIN-REVIEW.md`.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas,
Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience,
and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with developing and checking the arguments,
formalizing the results in Lean, preparing the manuscript, and conducting
additional proof and source reviews. The author also supplied review
comments from Claude and Gemini, which were checked during revision.
Python was used for exact finite graph
and slack checks. Certo Math 0.41.0 was used for auxiliary algebraic and optimization
checks, with its certificates replayed separately. These computations are
documented in Section 8; they are not additional
assumptions of the Lean proofs. The author remains responsible for the
arguments, references, code, and presentation. No AI system is listed as an
author.

## References

1. E. Bampis, A. Giannakos, A. Karzanov, Y. Manoussakis, and I. Milis. *Perfect matching in general vs. cubic graphs: a note on the planar and bipartite cases*. RAIRO — Theoretical Informatics and Applications 34(2), 87–97, 2000. [DOI](https://doi.org/10.1051/ita:2000108).

2. G. Braun, J. Brown-Cohen, A. Huq, S. Pokutta, P. Raghavendra, A. Roy, B. Weitz, and D. Zink. *The matching problem has no small symmetric SDP*. Mathematical Programming 165(2), 643–662, 2017. [DOI](https://doi.org/10.1007/s10107-016-1098-z).

3. G. Braun and S. Pokutta. *The matching problem has no fully polynomial size linear programming relaxation schemes*. IEEE Transactions on Information Theory 61(10), 5754–5764, 2015. [DOI](https://doi.org/10.1109/TIT.2015.2465864).

4. E. D. Demaine, K. Karntikoon, and N. Pitimanaaree. *2-Colorable Perfect Matching is NP-complete in 2-Connected 3-Regular Planar Graphs*. [arXiv:2309.09786v1](https://arxiv.org/abs/2309.09786v1), 2023, §3.3. Theory of Computing Systems 69, article 22, 2025. [DOI](https://doi.org/10.1007/s00224-025-10221-2).

5. J. Edmonds. *Maximum matching and a polyhedron with {0,1}-vertices*. Journal of Research of the National Bureau of Standards, Section B 69B(1–2), 125–130, 1965. [DOI](https://doi.org/10.6028/jres.069B.013).

6. P. Erdős and H. Sachs. *Reguläre Graphen gegebener Taillenweite mit minimaler Knotenzahl*. Wissenschaftliche Zeitschrift der Martin-Luther-Universität Halle-Wittenberg, Mathematisch-Naturwissenschaftliche Reihe 12(3), 251–258, 1963. [Archive](https://users.renyi.hu/~p_erdos/1963-16.pdf).

7. J. Gouveia, P. A. Parrilo, and R. R. Thomas. *Lifts of convex sets and cone factorizations*. Mathematics of Operations Research 38(2), 248–264, 2013. [DOI](https://doi.org/10.1287/moor.1120.0575).

8. S. Gribling, D. de Laat, and M. Laurent. *Lower bounds on matrix factorization ranks via noncommutative polynomial optimization*. Foundations of Computational Mathematics 19, 1013–1070, 2019. [DOI](https://doi.org/10.1007/s10208-018-09410-y).

9. OpenAI. *Exponential PSD rank of positively shifted matching matrices*. October 5, 2026, Theorem 1.1 and Corollary 1.2. [Pinned preprint](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/shifted-matching-psd.pdf).

10. OpenAI. *Formalization scope for matching polytope PSD rank, family 126*. 2026. [Pinned scope note](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/126.md).

11. OpenAI. *OpenAI Math: repository description and verification status*. 2026. [Repository](https://github.com/openai/math).

12. T. Rothvoß. *The matching polytope has exponential extension complexity*. Journal of the ACM 64(6), 41:1–41:19, 2017. [DOI](https://doi.org/10.1145/3127497).

13. J. P. Traverso Gianini. *Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization*. Paper II, Preprint 1.0, December 8, 2026. [DOI](https://doi.org/10.5281/zenodo.24988172).
