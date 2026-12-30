# Extending continuous selections for closed sets

All spaces are Hausdorff. `F(X)` is the family of all nonempty closed subsets of `X` with the Vietoris
topology; its subbasic open sets are `{S : S ⊆ U}` and `{S : S ∩ U ≠ ∅}` for open `U ⊆ X`. A *continuous
selection* for a family `D ⊆ F(X)` is a continuous map `f : D → X` with `f(S) ∈ S` for all `S ∈ D`. If `Z`
is closed in `X`, then `F(Z) ⊆ F(X)`, and one can ask if every continuous selection for `F(Z)` extends to
a continuous selection for `F(X)`.

A space is *totally disconnected* if every two points can be separated by a clopen set, *zero-dimensional*
if it has a base of clopen sets, and *strongly zero-dimensional* if every two disjoint closed sets can be
separated by a clopen set (for normal spaces: covering dimension zero). A continuous selection `f` for
`F(X)` is *monotone* if `f(S) = f(T)` whenever `f(T) ∈ S ⊆ T`.

The numbers of the questions are those of V. Gutev, *Extension of hyperspace selections*,
arXiv:2310.19085v2 ("the survey").

**Theorem 1 (Questions 21 and 23: yes).** Let `X` be completely metrizable and strongly zero-dimensional,
for example the space of irrational numbers, and let `Z ⊆ X` be closed. Then every continuous selection
for `F(Z)` extends to a continuous selection for `F(X)`.

**Theorem 2 (Question 22: yes, for continuous monotone selections).** Let `X` and `Z` be as in Theorem 1.
Then every monotone selection for `F(Z)` extends to a monotone selection for `F(X)`. (Continuity is part
of our definition of a monotone selection. Without it the answer is trivially no; see Section 6.)

**Theorem 3 (Question 20).** For a nonempty metrizable space `X` the following are equivalent. (a) For
every nonempty compact `Z ⊆ X`, every continuous selection for `F(Z)` extends to a continuous selection
for `F(X)`. (b) `X` is totally disconnected and `F(X)` has a continuous selection.

**Theorem 4 (an example).** There is a separable completely metrizable space `X` that is totally
disconnected and has a monotone selection for `F(X)`, but is not zero-dimensional. In fact Kuratowski's
set, a classical space with the other properties, has a monotone selection.

By Theorem 4 the class of spaces in Theorem 3 is larger than the class of spaces in Theorem 1. The latter
is exactly the class of metrizable spaces with the extension property for all closed sets, because the
converse of Theorem 1 is known. The survey says after Question 21: "the conditions on the space X in
Question 21 are necessary. Namely, by Theorem 4.1, such a space X must be strongly zero-dimensional.
Moreover, by Theorem 2.17, each metrizable space X with V_cs[F(X)] ≠ ∅, is completely metrizable."
(Theorem 2.17 is due to van Mill, Pelant and Pol.) In Theorem 3, that (a) implies total disconnectedness
is also known; new are the implication (b) ⇒ (a) and Theorem 4.

## 1. Tools

**(V1)** If `P ⊆ X` is clopen, then `S ↦ S ∩ P` is continuous (on all sets `S` that meet `P`), and `{S : S
∩ P ≠ ∅}` is open. Indeed `S ∩ P ⊆ U` means `S ⊆ U ∪ (X \ P)`, and `(S ∩ P) ∩ U ≠ ∅` means `S ∩ (P ∩ U) ≠
∅`.

**(V2)** If `X` is normal and `r : X → X` is continuous, then `S ↦ cl r(S)` is continuous. If `cl r(S) ⊆
U`, take an open `V` with `cl r(S) ⊆ V` and `cl V ⊆ U`. Every `T ⊆ r⁻¹(V)` satisfies `cl r(T) ⊆ U`. If `cl
r(S)` meets `U`, then `r(S)` meets `U`, and every `T` that meets `r⁻¹(U)` satisfies `cl r(T) ∩ U ≠ ∅`. If
`Z ⊆ X` is closed, then `F(Z)` is a subspace of `F(X)`; so for `r(X) ⊆ Z` this is a continuous map to
`F(Z)`.

**Classes.** Let `p = (p_0, p_1, …)` be a sequence of locally constant maps from `X` to some set. Put
`[x]_n = {y : p_k(y) = p_k(x) for all k < n}`. For fixed `n` these sets form a partition of `X` into
clopen sets. They decrease with `n`, and `[x]_0 = X`. We say that `p` *separates* `Z ⊆ X` if

* (S1) for every `z ∈ Z` and every neighbourhood `U` of `z` there is `n` with `[z]_n ∩ Z ⊆ U`, and
* (S2) for every `x ∉ Z` there is `n` with `[x]_n ∩ Z = ∅`.

Then `Z` is closed. If `p` separates `X` itself, then the classes form a base of `X`, and `p` separates
every closed set `Z ⊆ X`.

**Lemma 1 (retraction).** Let `p` separate `Z ≠ ∅`. For `x ∉ Z` let `l(x)` be the largest `n` for which
`[x]_n` meets `Z`, and choose a point `r(x) ∈ [x]_{l(x)} ∩ Z` that depends only on the set `[x]_{l(x)}`.
Put `r(z) = z` for `z ∈ Z`. Then `r : X → Z` is a continuous retraction. If `x ∉ Z`, then `[x]_{l(x)+1}`
does not meet `Z`, and `l` and `r` are constant on it.

*Proof.* The number `l(x)` exists by (S2), because `[x]_0 = X` meets `Z`. Let `x ∉ Z` and `y ∈
[x]_{l(x)+1}`. This class does not meet `Z`, so `y ∉ Z`. The classes of `x` and `y` agree up to the level
`l(x) + 1`. Hence `l(y) = l(x)` and `r(y) = r(x)`, and `r` is continuous at `x`. Now let `z ∈ Z`, let `U`
be a neighbourhood of `z`, and let `[z]_n ∩ Z ⊆ U`. Let `y ∈ [z]_n`. If `y ∈ Z`, then `r(y) = y ∈ U`.
Otherwise `[y]_n = [z]_n` meets `Z`, so `l(y) ≥ n` and `r(y) ∈ [y]_{l(y)} ∩ Z ⊆ [z]_n ∩ Z ⊆ U`. ∎

**Theorem 5 (extension theorem).** Let `X` be a normal space for which `F(X)` has a continuous selection
`h`, and let some sequence `p` of locally constant maps separate `Z ≠ ∅`. Then every continuous selection
`g` for `F(Z)` extends to a continuous selection for `F(X)`.

*Proof.* Take `r` from Lemma 1. The sets `W_n = {x : [x]_n ∩ Z ≠ ∅}` are clopen, because they are unions
of classes of level `n` and so are their complements. By (S2) their intersection is `Z`.

For `S ∈ F(X)` let `z(S) = g(cl r(S))`. By (V2) this is a continuous map from `F(X)` to `Z`, and `z(S) =
g(S)` if `S ⊆ Z`. If `S ⊄ Z`, let `k(S)` be the least `n` with `S ⊄ W_n`, and let `Q(S) =
r⁻¹([z(S)]_{k(S)})`. This set is clopen, and it meets `S` because `z(S) ∈ cl r(S)`. Put

`f(S) = g(S)` if `S ⊆ Z`, and `f(S) = h(S ∩ Q(S))` otherwise.

Then `f(S) ∈ S`, and `f` extends `g`. It remains to show that `f` is continuous at every `S_0`.

*Case 1: `S_0 ⊄ Z`.* Let `k = k(S_0)`. If `S` is close to `S_0`, then `S ⊄ W_k`, `S ⊆ W_j` for all `j <
k`, and `z(S) ∈ [z(S_0)]_k`. Hence `k(S) = k` and `Q(S) = Q(S_0)`. So `f(S) = h(S ∩ Q(S_0))` near `S_0`,
which is continuous by (V1).

*Case 2: `S_0 ⊆ Z`.* Let `z_0 = z(S_0) = g(S_0) = f(S_0)`, and let `U` be an open neighbourhood of `z_0`.
Take an open `N` with `z_0 ∈ N` and `cl N ⊆ U`, and `m` with `[z_0]_m ∩ Z ⊆ N`. The set `O = U ∪ r⁻¹(X \
cl N)` is open and contains `S_0`, because `r(x) = x` on `S_0`. If `S` is close to `S_0`, then `S ⊆ O`, `S
⊆ W_j` for all `j < m`, and `z(S) ∈ [z_0]_m`. We claim `f(S) ∈ U`. If `S ⊆ Z`, then `f(S) = z(S) ∈ [z_0]_m
∩ Z ⊆ N ⊆ U`. If `S ⊄ Z`, then `k(S) ≥ m`, and `y = f(S)` satisfies `r(y) ∈ [z(S)]_{k(S)} ⊆ [z(S)]_m =
[z_0]_m`. So `r(y) ∈ N`, and `y ∉ r⁻¹(X \ cl N)`. Since `y ∈ S ⊆ O`, we get `y ∈ U`. ∎

## 2. Proof of Theorem 1

**Lemma 2.** Let `X` be a strongly zero-dimensional metric space and `ε > 0`. There is a locally constant
map `q : X → X` with `d(y, q(y)) < ε` for all `y`.

*Proof.* Well-order `X`. Let `c(x)` be the first point with `d(x, c(x)) < ε`, and let `G_n = {x : d(x,
c(x)) + 2⁻ⁿ ≤ ε}`. The sets `G_n` cover `X`. If `x, y ∈ G_n` and `d(x, y) < 2⁻ⁿ`, then `d(y, c(x)) < ε`
and `d(x, c(y)) < ε`, so `c(y) ≤ c(x) ≤ c(y)`, and `c(x) = c(y)`. Let `O_n` be the union of the open balls
with radius `2⁻ⁿ⁻¹` and centre in `G_n`. It contains `cl G_n`, so there is a clopen set `C_n` with `cl G_n
⊆ C_n ⊆ O_n`. For `y ∈ X` let `n` be the first number with `y ∈ C_n`, take `x ∈ G_n` with `d(x, y) <
2⁻ⁿ⁻¹`, and put `q(y) = c(x)`. By the remark above `q(y)` does not depend on the choice of `x`. For `y'`
close to `y` the number `n` is the same and the same point `x` can be used, so `q` is locally constant.
Finally `d(y, c(x)) < 2⁻ⁿ⁻¹ + ε − 2⁻ⁿ < ε`. ∎

Let now `X` be strongly zero-dimensional with a complete metric `d`. By Lemma 2 there are locally constant
maps `p_n : X → X` with `d(y, p_n(y)) < 2⁻ⁿ`. The class `[x]_{n+1}` has points only at distance less than
`2 · 2⁻ⁿ` from `x`. Hence `p` separates `X` and has the following property.

(C) If `x_m ∈ [x_n]_n` for all `m ≥ n`, then the sequence `(x_n)` converges.

The family `F(X)` has a continuous selection; this is a theorem of Engelking, Heath and Michael and of
Choban (Theorem 2.16 of the survey), and it also follows from Lemmas 3 and 5 below. Since `p` separates
every closed set, Theorem 1 follows from Theorem 5 (for `Z = ∅` there is nothing to prove). The space of
irrational numbers is a `Gδ` set in the real line, so it is completely metrizable. It is separable and has
a base of clopen sets, namely the intervals with rational end points, and therefore it is strongly
zero-dimensional. ∎

## 3. Proof of Theorem 2

A *monotone order* of `X` is a linear order whose rays `{x : x < a}` and `{x : a < x}` are open and for
which every nonempty closed set has a least element.

**Lemma 3 (known).** If `<` is a monotone order of `X`, then `S ↦ min S` is a monotone selection for
`F(X)`. Every monotone selection `f` for `F(X)` arises in this way from the order `x ≤ y ⟺ f({x, y}) = x`.

This is due to Michael and to Gutev and Nogura; see Theorems 2.1 and 2.3 and Proposition 2.2 in V. Gutev,
*On the variety of hyperspace selections*, arXiv:2606.01431v3. We include a proof.

*Proof.* Let `m = min S ∈ U` with `U` open. If `S ⊆ U`, put `A = X`, `B = ∅`. Otherwise let `m'` be the
least element of the closed set `S \ U`. Then `m < m'`. If there is `c` with `m < c < m'`, put `A = {x : x
< c}` and `B = {x : c < x}`; if not, put `A = {x : x < m'}` and `B = {x : m < x}`. In all cases `A` and
`B` are open, `m ∈ A`, `S \ U ⊆ B`, and every point of `A` is smaller than every point of `B`. If `T ⊆ U ∪
B` and `T` meets `U ∩ A`, then `min T ∈ U`. So the selection is continuous, and it is clearly monotone.

Now let `f` be a monotone selection. If `x ∈ S`, then `f({f(S), x}) = f(S)`, because `f(S) ∈ {f(S), x} ⊆
S`. So `f(S) ≤ x` for all `x ∈ S`. The relation `≤` is transitive: let `x ≤ y ≤ z` and let `m = f({x, y,
z})`. If `m = x`, then `x ≤ z`. If `m = y`, then `y ≤ x`, so `x = y ≤ z`. If `m = z`, then `z ≤ y`, so `x
≤ y = z`. It is a linear order. The sets `{y : f({a, y}) = a}` and `{y : f({y, a}) = y}` are closed
because `f` is continuous, and their complements are the rays. ∎

**Lemma 4 (lexicographic infimum).** Let `p_n : X → A` be maps to a well-ordered set and let `S ⊆ X` be
nonempty. There is a sequence `c_0, c_1, …` in `A` such that (a) for every `n` there is `x ∈ S` with
`p_k(x) = c_k` for all `k < n`; (b) if `y ∈ S` and `p_k(y) ≠ c_k` for some `k`, then `p_n(y) > c_n` for
the first such number `n`.

*Proof.* Let `c_n` be the least value `p_n(x)` for all `x ∈ S` with `p_k(x) = c_k` for `k < n`. ∎

**Lemma 5.** Let `p` be a sequence of locally constant maps to a well-ordered set that separates `X` and
has property (C). Let `x <₁ y` if `p_n(x) < p_n(y)` for the first `n` with `p_n(x) ≠ p_n(y)`. This is a
monotone order.

*Proof.* Different points have different sequences of values by (S1), so this is a linear order. The rays
are open because `x <₁ y` depends only on finitely many values. Let `S` be closed and nonempty, take `c`
from Lemma 4 and `x_n ∈ S` with `p_k(x_n) = c_k` for `k < n`. By (C) the sequence converges to a point `m
∈ S`. Then `p_k(m) = c_k` for all `k`, and `m` is the least element of `S` by (b). ∎

By Lemma 3 it remains to show the following.

**Proposition.** Let `X` be as in Theorem 1, `Z ⊆ X` closed and nonempty, and `<` a monotone order of `Z`.
Then `<` extends to a monotone order `≺` of `X`.

*Proof.* Let `p` be the sequence from Section 2; its values lie in `X`, which we well-order. Let `<₁` be
the order of Lemma 5 and take `l` and `r` from Lemma 1. We write `[x]` for `[x]_{l(x)}` if `x ∉ Z`. Add a
point `∞` above all points of `Z`. For `x ∉ Z` let `y(x)` be the least element of the closed set `{v ∈ Z :
r(x) ≤ v, v ∉ [x]}`, or `∞` if this set is empty, and let `λ(x) = l(x) + 1`. For `x ∈ Z` let `y(x) = x`
and `λ(x) = 0`. We define `x ≺ x'` if

`y(x) < y(x')`, or `y(x) = y(x')` and `λ(x) > λ(x')`, or `y(x) = y(x')`, `λ(x) = λ(x')` and `x <₁ x'`.

This is the lexicographic order of the triples `(y(x), −λ(x), x)`, so it is linear, and it extends `<`
because `y(x) = x` on `Z`. For `x ∉ Z` we note:

1. `r(x) < y(x)`, because `r(x) ∈ [x]`.

2. If `w ∈ Z`, `r(x) ≤ w` and `w ∉ [x]`, then `y(x) ≤ w`.

3. `y` and `λ` are constant on `[x]_{l(x)+1}`, which is a neighbourhood of `x` without points of `Z`
(Lemma 1).

4. If `z ∈ Z` and `x ∈ [z]_m`, then `[x]_m = [z]_m` meets `Z`, so `l(x) ≥ m` and `[x] ⊆ [z]_m`. In
particular `l(x) → ∞` as `x → z`.

*The rays are open.* Let `x_0 ≠ a`. If `x_0 ∉ Z`, then by 3 and Lemma 5 all `x` close to `x_0` lie on the
same side of `a` as `x_0`. So let `x_0 ∈ Z`; below, `x` is always close to `x_0`.

Let `x_0 ≺ a`. Then `x_0 < y(a)`, since `y(a) = x_0` would give `λ(a) ≥ 0 = λ(x_0)` and hence `a = x_0` or
`a ≺ x_0`. If `x ∈ Z`, then `x < y(a)`, so `x ≺ a`. Let `x ∉ Z`. Then `y(x) ≤ y(a)`: this is clear if
`y(a) = ∞`, and otherwise it follows from 2, since `r(x) < y(a)` by continuity and `y(a) ∉ [x]` by 4. If
`y(x) < y(a)`, then `x ≺ a`. If `y(x) = y(a)`, then again `x ≺ a`, because `λ(x) > λ(a)` by 4.

Let `a ≺ x_0`. If `y(a) < x_0`, then `y(a) < r(x) ≤ y(x)`, so `a ≺ x`. Otherwise `y(a) = x_0` and `a ∉ Z`.
Then `r(a) < x_0` and `x_0 ∉ [a]`. By continuity `r(a) < r(x)` and `r(x) ∉ [a]`, so `y(a) ≤ r(x)` by 2. If
`x ∉ Z`, then `y(a) ≤ r(x) < y(x)`, so `a ≺ x`. If `x ∈ Z`, then `y(a) ≤ x = y(x)` and `λ(a) > 0 = λ(x)`,
so `a ≺ x`.

*Every nonempty closed set `S ⊆ X` has a least element.*

*Step 1: `y` has a minimum on `S`.* Let `T = {w ∈ Z : y(s) ≤ w for some s ∈ S}`. If `T = ∅`, then `y = ∞`
on `S`. If `T ≠ ∅`, let `z_0` be the least element of `cl T`. Every value `y(s) ≠ ∞` lies in `T`, so `z_0
≤ y(s)` for all `s ∈ S`. It is enough to show `z_0 ∈ T`, since then some `s ∈ S` has `y(s) = z_0`. Suppose
`z_0 ∉ T`. Then `z_0 ∉ S`, and there is `m` with `[z_0]_m ∩ S = ∅`. Let `E = {w ∈ Z : z_0 ≤ w, w ∉
[z_0]_m}`. This is a closed set without `z_0`, so there is `t ∈ T` with `t < w` for all `w ∈ E`. (If `E ≠
∅`, take `t ∈ T` below `min E > z_0`, which exists since `z_0 ∈ cl T`.) So

(∗) every `w ∈ Z` with `z_0 ≤ w ≤ t` lies in `[z_0]_m`.

Take `s ∈ S` with `y(s) ≤ t`. As `y(s) ∈ T`, we have `z_0 < y(s) ≤ t`, so `y(s) ∈ [z_0]_m` by (∗). If `s ∈
Z`, then `s = y(s) ∈ [z_0]_m`, which is impossible. So `s ∉ Z`. Let `u = max(z_0, r(s))`. Then `z_0 ≤ u ≤
t`, so `u ∈ [z_0]_m`. Also `u ∈ [s]`: if `u = r(s)` this is clear, and if `r(s) ≤ z_0 = u`, then `z_0 ∉
[s]` would give `y(s) ≤ z_0` by 2. So `[s] = [u]_{l(s)}` and `[z_0]_m = [u]_m`. If `l(s) ≥ m`, then `s ∈
[u]_m = [z_0]_m`, which is impossible. If `l(s) < m`, then `y(s) ∈ [u]_m ⊆ [u]_{l(s)} = [s]`, which
contradicts the definition of `y(s)`.

*Step 2: `λ` is bounded on `S' = {s ∈ S : y(s) = y_0}`, where `y_0` is the minimum of `y` on `S`.* Suppose
there are `s_k ∈ S'` with `λ(s_k) > k`. Then `s_k ∉ Z` and `l(s_k) ≥ k`. Let `u_k = r(s_k) < y_0`. If `u_j
≤ u_k`, then `u_k ∈ [s_j]`, since otherwise `y_0 = y(s_j) ≤ u_k` by 2. As `u_j ∈ [s_j]` too, `u_j` and
`u_k` have the same class of level `l(s_j) ≥ j`. So for all `j, k ≥ n` the points `u_j` and `u_k` lie in
the same class of level `n`. By (C) the sequence `(u_k)` converges to a point `u ∈ Z`. Since `s_k ∈
[u_k]_k` and the diameters of the classes of level `k` tend to `0`, also `s_k → u`, and `u ∈ S`. Hence
`y_0 ≤ y(u) = u`, and `y_0 ∈ Z`. If `y_0 < u`, then `y_0 < u_k` for large `k`, a contradiction. If `y_0 =
u`, then `r(s_0) < u` and `u ∉ [s_0]`, so for large `k` also `r(s_0) < u_k` and `u_k ∉ [s_0]`. By 2 we get
`y_0 = y(s_0) ≤ u_k`, a contradiction.

*Step 3.* Let `M` be the largest value of `λ` on `S'`. If `M = 0`, then `S' ⊆ Z`, so `y_0 ∈ Z` and `S' =
{y_0}`, and `y_0` is the least element of `S`. If `M > 0`, let `S'' = {s ∈ S' : λ(s) = M}`. This set is
closed: near a point outside `Z` the functions `y` and `λ` are constant, and near a point of `Z` the
values of `λ` are `0` or larger than `M`. By Lemma 5 it has a least element with respect to `<₁`, and this
is the least element of `S` with respect to `≺`. ∎

## 4. Proof of Theorem 3

A continuous selection `f` for `F(X)` defines a relation on `X`: let `x < y` if `x ≠ y` and `f({x, y}) =
x`. For all `x ≠ y` exactly one of `x < y` and `y < x` holds, and the set of all pairs with `x < y` is
open in `X × X`. (Let `x < y`, and let `U ∋ x` and `V ∋ y` be disjoint open sets. If `(x', y') ∈ U × V` is
close to `(x, y)`, then `f({x', y'}) ∈ U` by continuity, so `f({x', y'}) = x'`.) The relation need not be
transitive.

**(a) ⇒ (b).** The set `F({x})` has exactly one selection, so (a) implies that `F(X)` has a continuous
selection. Suppose that `a ≠ b` are not separated by a clopen set. If `X = {a, b}`, then `X` is discrete,
a contradiction. Otherwise take a third point `c`. The family `F({a, b, c})` is finite and discrete, so
there is a continuous selection for it with `a < b < c < a`. By (a) it extends to `F(X)`. Consider `P = {t
: c < t < b}` for the relation of the extension. This set is open. Its complement is `{t : t < c} ∪ {t : b
< t}`; here the points `t = b` and `t = c` cause no problem because `b < c`. So `P` is clopen. It contains
`a` and not `b`, a contradiction.

**(b) ⇒ (a).** Let `d` be a metric of `X`, let `f` be a continuous selection for `F(X)` with relation `<`,
and let `Z ⊆ X` be compact and nonempty.

**Lemma 6.** There are clopen sets `C_0, C_1, …` in `X` such that for every `z ∈ Z` and every `x ≠ z` some
`C_n` contains `x` and not `z`.

*Proof.* Let `ε > 0`. We show that every `z ∈ X` has a neighbourhood `N_z` and a clopen set `C_z` with

(∗∗) `z' ∉ C_z` for `z' ∈ N_z`, and `x ∈ C_z` if `z' ∈ N_z` and `t < x` for all `t` with `d(t, z') < ε`.

*Case 1: there is `y` with `z < y` and `d(y, z) < ε`.* Take a clopen set `K` with `y ∈ K` and `z ∉ K`, and
put `C_z = K ∪ {t : y < t}`. This set is open, and so is its complement `{t ∉ K : t < y}`. Let `N_z = {z'
∉ K : z' < y, d(y, z') < ε}`. If `x` is as in (∗∗), then `y < x`, so `x ∈ C_z`.

*Case 2: there is no such `y`.* Let `C_z = {t : z < t}`. The complement is the union of `{t : t < z}` and
the open ball around `z` with radius `ε`, so `C_z` is clopen. Let `N_z` be this ball. If `x` is as in
(∗∗), then `z < x`, because `d(z, z') < ε`.

Finitely many of the sets `N_z` cover `Z`. We take the corresponding sets `C_z` for `ε = 1, 1/2, 1/3, …`,
and in the same way for the reversed relation. These are countably many clopen sets. Let `z ∈ Z` and `x ≠
z`, say `z < x`. The set `{t : t < x}` is open, so for some `ε = 1/n` all `t` with `d(t, z) < ε` satisfy
`t < x`. By (∗∗) one of the sets for this `ε` contains `x` and not `z`. If `x < z`, use the reversed
relation; the proof uses only that the relation is open and that it orders every pair of points in exactly
one way. ∎

Let `p_n` be the characteristic function of `C_n`. These maps are locally constant. If `F ⊆ X` is closed
and `[x]_n` meets `Z ∩ F` for every `n`, then by compactness there is `y ∈ Z ∩ F` that lies in all classes
`[x]_n`, and `y = x` by Lemma 6. With `F = X` this gives (S2). With `F = X \ U` for an open neighbourhood
`U` of `x = z ∈ Z` it gives (S1). So `p` separates `Z`, and (a) follows from Theorem 5. ∎

## 5. Proof of Theorem 4

For `A ⊆ ℕ` with the elements `a_0 < a_1 < …` (finitely or infinitely many) let

`φ(A) = Σ_i (−1)^{a_i} 2⁻ⁱ`.

Let `X = {(A, φ(A)) : A ⊆ ℕ}`, the graph of `φ`, as a subspace of `{0,1}^ℕ × ℝ`. We often write `A` for
the point `(A, φ(A))`. This is *Kuratowski's set* (C. Kuratowski, *Une application des images de fonctions
à la construction de certains ensembles singuliers*, Mathematica 6 (1932), 120–123), up to an affine
change of the second coordinate: he takes the graph of `f(x) = Σ_{i ≥ 1} (−1)^{k_i} 2⁻ⁱ` for the points `x
= Σ_{i ≥ 1} 2 · 3^{−k_i}`, `k_1 < k_2 < …`, of the Cantor set, and with `k_{i+1} = a_i + 1` this is
`−φ(A)/2`. That the space is completely metrizable, totally disconnected and not zero-dimensional is well
known. New is only the monotone order. We prove all four properties. If `A` and `B` agree below `n` and
have `j` elements there, then `|φ(A) − φ(B)| ≤ 4 · 2⁻ʲ`. So `φ` is continuous at every infinite set. The
basic neighbourhoods of an infinite set `A` in `X` are therefore `{B : B ∩ [0, n) = A ∩ [0, n)}`.

**`X` is completely metrizable and separable.** Let `φ_n(A)` be the sum over the elements `a_i < n`, and
`j_n(A)` their number. Both are continuous in `A`. A point `(A, s)` lies in `X` if and only if `|s −
φ_n(A)| ≤ 2 · 2^{−j_n(A)}` for all `n` and, for every finite set `B`, `A ≠ B` or `s = φ(B)`. The first
condition is closed, and each condition of the second kind describes the union of an open and a closed
set. So `X` is a `Gδ` set in a separable completely metrizable space.

**`X` is totally disconnected**, because different points have different sets `A`, and these are separated
by the clopen sets `{(A, s) ∈ X : n ∈ A}`.

**`X` has a monotone order.** For `A ≠ B` let `n` be the least number that lies in exactly one of the two
sets, and let `A < B` if `n ∈ A`. This is the lexicographic order (elements come before gaps), and its
rays are open. Let `S ⊆ X` be closed and nonempty. Lemma 4, applied to the coordinates, gives a set `C ⊆
ℕ` such that `S` contains sets `A_n` with `A_n ∩ [0, n) = C ∩ [0, n)`, and `C < A` for all `A ∈ S` with `A
≠ C`. It is enough to show `C ∈ S`. If `C` is infinite, then `A_n → C` in `X`, so `C ∈ S`. Let `C` be
finite, `C ⊆ [0, n)`. If `A_n ≠ C`, then the first number in which they differ is at least `n`, so it lies
in `A_n` and not in `C`, and `A_n < C`, a contradiction. So `C = A_n ∈ S`. By Lemma 3, `F(X)` has a
monotone selection.

**`X` is not zero-dimensional.** We show that the empty set has no clopen neighbourhood `W` with `φ < 1`
on `W`. For a finite set `q ⊆ [0, N)` with `j` elements, the continuations of `(q, N)` are the sets `A`
with `A ∩ [0, N) = q`. For these `φ(A)` lies in the interval `[φ(q) − 2 · 2⁻ʲ, φ(q) + 2 · 2⁻ʲ]`. Both ends
are attained, by adding to `q` all odd or all even numbers from `N` on. We say that a clopen set `W`
*splits* `(q, N)` if there is `δ > 0` such that for all continuations `A` of `(q, N)`

* (L) `A ∈ W` if `φ(A) ≤ φ(q) − 2 · 2⁻ʲ + δ`, and
* (R) `A ∉ W` if `φ(A) ≥ φ(q) + 2 · 2⁻ʲ − δ`.

*Step.* Let `W` split `(q, N)`. Then there is `n ≥ N` such that `W` splits `(q ∪ {n}, n + 1)`. If `q ∈ W`,
only (R) is needed for this.

Assume first `q ∈ W`. There are `M ≥ N` and `η > 0` such that `W` contains all `A` with `A ∩ [0, M) = q`
and `|φ(A) − φ(q)| < η`. Let `n ≥ M` be even. For the continuations `A` of `(q ∪ {n}, n + 1)` the interval
is `[φ(q), φ(q) + 2 · 2⁻ʲ]`, since `φ(q ∪ {n}) = φ(q) + 2⁻ʲ`. If `φ(A)` is close to the lower end `φ(q)`,
then `A ∈ W` by the choice of `η`. If `φ(A)` is close to the upper end, then `A ∉ W` by (R) for `(q, N)`.
Now assume `q ∉ W`. The complement of `W` is open, and we argue in the same way with an odd number `n`:
the interval is `[φ(q) − 2 · 2⁻ʲ, φ(q)]`, (L) follows from (L) for `(q, N)`, and (R) follows because `X \
W` is a neighbourhood of `q`.

*End of the proof.* Suppose that `W` is a clopen neighbourhood of `∅` with `φ < 1` on `W`. Then `(∅, 0)`
satisfies (R) with `δ = 1`, and `∅ ∈ W`. By the step, `W` splits `({n}, n + 1)` for some `n`. Repeating
the step gives numbers `n_0 < n_1 < …` such that `W` splits `({n_0, …, n_i}, n_i + 1)` for every `i`. Let
`A = {n_0, n_1, …}`. The point `A` lies in `W` or in `X \ W`. Both sets are open and `A` is infinite, so
for some `i` all continuations of `({n_0, …, n_i}, n_i + 1)` lie in the same one of these two sets. But
continuations with `φ` at the lower end of the interval lie in `W`, and those at the upper end do not.
This contradiction proves Theorem 4. ∎

## 6. Remarks

* **Question 22 without continuity.** The survey calls a selection `f` monotone if `f(S) = f(T)` for all
  `S, T ∈ F(X)` with `f(T) ∈ S ⊆ T`, and quotes the statement that such a selection is continuous. This
  statement was corrected later: by Proposition 2.2 of arXiv:2606.01431v3 a monotone selection in this
  sense is continuous if and only if the rays of its order are open, and an example of a discontinuous one
  is given there. For a selection for `F(Z)` that is not continuous there is no continuous extension, so
  the literal answer to Question 22 is no for a trivial reason. A small example is the convergent sequence
  `X = Z = {0} ∪ {1/n : n ≥ 1}` with the well-order `0, 1, 1/2, 1/3, …`. Every nonempty closed set has a
  least element for this order, and `f(S) = min S` satisfies the condition. But `{1, 1/n}` converges to
  `{1, 0}`, and `f({1, 1/n}) = 1` does not converge to `f({1, 0}) = 0`. Theorem 2 answers the question for
  continuous monotone selections, which is clearly what is meant.
* **What was known.** That a space as in Theorem 3 (a) is totally disconnected is remarked in the survey
  after Question 20 (from its Theorem 3.1). The survey also notes that totally disconnected compact
  metrizable spaces and discrete spaces have the property in (a). Retractions onto closed subsets of
  zero-dimensional spaces go back to Engelking (*On closed images of the space of irrationals*, Proc.
  Amer. Math. Soc. 21 (1969), 583–586). Question 24, the analogous question for the space `ω₁`, was
  answered (yes, for every well-ordered set with its order topology) in the public collection
  open-math-swarm, branch `cloud/p15`, folder `work/p15/2310_19085_Question_24`; that proof also uses a
  retraction.
* **The example.** We know Kuratowski's paper only from secondary sources (the article *Kuratowski set* in
  the Encyclopedia of Mathematics, which refers also to R. Engelking, *Dimension theory* (1978), Example
  1.2.E). We found no place where this space is connected with selections for closed sets.
* **A question of Gutev and Nogura.** In the space of Theorem 4 the infinite sets are dense: to a finite
  set with `j` elements add a large even number and then all larger odd numbers; this changes `φ` by
  `2⁻ʲ(1 − 1/2 − 1/4 − …) = 0`. The infinite sets have arbitrarily small clopen neighbourhoods. So every
  nonempty open set contains a nonempty clopen set `P`. If `h` is a continuous selection for `F(X)`, then
  `f(S) = h(S ∩ P)` if `S` meets `P`, `f(S) = h(S)` otherwise, is another one by (V1), and `f(X) ∈ P`. So
  the points `f(X)`, for all continuous selections `f` for `F(X)`, are dense in `X`, although `X` is not
  zero-dimensional. (This is one half of Theorem 4.1 of arXiv:2606.01431v3, due to Gutev and Nogura.) In
  2004 they asked if there is a space of this kind (Appl. Gen. Topol. 5 (2004), 71–78, Problem 4.2).
  Examples that are not metrizable were known, among them the scattered space TBE-OP-4958 of the public
  collection topology-by-example. This one is separable and completely metrizable.
