# Erdős Problem 368 (Pólya's Theorem) via the `abc` Conjecture

Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) formalization of Pólya's 1918 theorem on the largest prime factor of $n(n+1)$:

$$\lim_{n \to \infty} P^+(n(n+1)) = \infty,$$

matching the exact verbatim statement `Erdos368.erdos_368.variants.tendsto` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/368.lean).

## Upstream Dependency & Conventions

Following the [`~drew/bridges/`](https://math.mit.edu/~drew/bridges/) convention:
- `Erdos368Polya/Upstream.lean` states the verbatim MIT-verified `Statements.abc` from [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, independently audited PASS at [`https://math.mit.edu/~drew/abc-lean/`](https://math.mit.edu/~drew/abc-lean/)) as an explicit `Prop` hypothesis (`AbcStatement`).
- The repository depends **only on Mathlib**, introduces **zero custom `axiom`s**, and contains zero `sorry`, `admit`, or `native_decide`.

## Main Results

1. **`Erdos368Polya.radical_le_of_prime_dvd`**: If every prime factor of $m > 0$ divides $P > 0$, then $\operatorname{rad}(m) \le P$.
2. **`Erdos368Polya.erdos_368_variants_tendsto`** (re-checked verbatim as **`Audit.erdos_368_variants_tendsto`**): Given `AbcStatement`, for `F n := (n * (n + 1)).maxPrimeFac`, `Filter.Tendsto F Filter.atTop Filter.atTop`.

## Proof Outline

Apply `AbcStatement` with $\varepsilon = 1$ to the coprime triple $(1, n, n + 1)$ to obtain a constant $K$ with $n + 1 \le K \cdot \operatorname{rad}(n(n+1))^2$. For any bound $M \in \mathbb{N}$, if $F(n) < M$, then every prime factor of $n(n+1)$ divides $P = \prod_{p \le M, \, p \text{ prime}} p$, hence $\operatorname{rad}(n(n+1)) \le P$ and $n + 1 \le \max(K, 0) \cdot P^2$, giving an explicit threshold $N = \max(1, \lceil \max(K, 0) P^2 \rceil + 1)$ beyond which $M \le F(n)$.

## Verification

Run `./replay.sh` (or `lake build Erdos368Polya Audit && lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Audit.lean`). All exported theorems pass `#guard_msgs in #print axioms` with strictly `[propext, Classical.choice, Quot.sound]`.
