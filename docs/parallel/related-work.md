# Related work and semantic limits

[Parallel by merge](README.md) · [D](D.md) · [AD](AD.md) · [RAD](RAD.md)

These sources compare semantic choices. They do not establish correspondence
between the published operators and this repository's lifting.

## Divergence and infeasibility

[D](D.md#the-lifted-merge) and [AD](AD.md#the-lifted-merge) release
the final observation after divergence but retain branch and merge feasibility.
Completed RD parallel additionally requires a merged witness whose trace is
a prefix of the final trace, through the completed
[`merge_rd`](../../deps/UTP-Reactive-Designs/utp_rdes_parallel.thy#L129).
The pinned [`rdes_parallel_Chaos_iff`](../../deps/UTP-Reactive-Designs/utp_srdes_parallel_laws.thy#L495)
gives the exact Chaos criterion for SRD operands and an RDM input merge.

Every generic parallel selects an observation from both operands. If one
operand has no started observation, changing the merge cannot supply it.
Thus Miracle absorbs Chaos in the installed [`des_par_miracle`](../../deps/UTP-Designs/utp_des_parallel_lift.thy#L200) and
[`ades_par_miracle`](../../angelic-designs/utp_ades_parallel_algebra.thy#L223) laws. Universal Chaos absorption on a carrier containing
Miracle would require a different operand-combination rule.

The [RAD choice-set lift](RAD.md#the-lifted-merge) applies the supplied
ordinary merge directly. Reactive skip completion belongs to the selected
ordinary merge construction; see [RD lifting](RD.md#the-lifted-merge).

## UTP sources

- Ye, Foster and Woodcock,
  [*Automated Reasoning for Probabilistic Sequential Programs with Theorem Proving*,
  §6.2](https://pure.york.ac.uk/portal/files/72526604/RAMICS2021_rev20210818.pdf#page=9)
  calculates ordinary-design parallel with a total distribution merge.
  Its precondition accounts for whether the other operand has behaviour;
  it does not justify dropping feasibility for partial merges.
- Foster et al.,
  [*Unifying Theories of Reactive Design Contracts*, Definition 6.21 and
  Theorem 6.25](https://arxiv.org/pdf/1712.10233#page=33)
  separates control flags from an inner merge and applies reactive healthiness.
  Closure uses SRD operands and an RDM inner merge.
- Foster et al.,
  [*Automated Verification of Reactive and Concurrent Programs by Calculation*,
  Theorems 7.9 and 7.41](https://arxiv.org/pdf/2007.13529#page=25)
  gives Miracle absorption and a conditional Chaos-zero law.
  The latter requires NCSP, CACC and independent state name sets;
  CACC supplies an empty-trace quiescent observation.
- Oliveira, Cavalcanti and Woodcock,
  [*A UTP Semantics for Circus*, §3.1.6](https://www.cs.york.ac.uk/circus/publications/papers/07-ocw.pdf#page=10)
  requires traces compatible with synchronisation before divergence.
  Releasing final-state guarantees does not remove that history requirement.

The pinned Circus implementation agrees:
[`Chaos_par_zero`](https://github.com/isabelle-utp/utp-main/blob/07cb0c256a90bc347289b5f5d202781b536fc640/theories/circus/utp_circus_parallel.thy#L1547)
requires NCSP, CACC and independent names;
[`parallel_miracle`](https://github.com/isabelle-utp/utp-main/blob/07cb0c256a90bc347289b5f5d202781b536fc640/theories/circus/utp_circus_parallel.thy#L1471)
requires NCSP. These are different premise sets: CACC excludes Miracle.

### Calculations, not installed correspondence theorems

For normal designs `p ⊢ R`, `q ⊢ S` and mergeable `j`, a hand calculation gives

```text
pre = (p ∨ (q ∧ ¬dom(S))) ∧ (q ∨ (p ∧ ¬dom(R)))
post(s,s') = ∃sL sR. R(s,sL) ∧ S(s,sR) ∧ j(s,sL,sR,s')
```

This recovers the feasibility-sensitive precondition above. If both
postconditions are total, it reduces to `p ∧ q`; partial merges need
additional merge witnesses.

Partial merges also explain the mergeability premise in D associativity.
For the equality merge `j(s,sL,sR,s') ≡ sL = sR ∧ s' = sL`, let C0 and C1
terminate at distinct states. Then the hand calculation is

```isabelle
(Chaos ∥D[j] C0) ∥D[j] C1 = Chaos
Chaos ∥D[j] (C0 ∥D[j] C1) = Miracle.
```

The merge is symmetric and relationally associative but not mergeable.
This is not a claim that every partial merge fails associativity.

## CSP and CCS

Van Glabbeek's [*A Branching Time Model of CSP*, §3 and Table 2](https://cgi.cse.unsw.edu.au/~rvg/pub/Roscoe.pdf#page=3)
has divergence flooding and associative parallel. Its failures carrier
requires an initial failure observation, so it does not settle how parallel
should treat an added infeasible Miracle.

Roscoe's [*The Theory and Practice of Concurrency*, §8.3.2](https://www.cs.ox.ac.uk/ucs/tpc2010.pdf#page=223)
constructs divergence from compatible component traces.
Immediate divergence can propagate against STOP, while a divergence reachable
only after an event blocked by STOP cannot.
FDR's [`DIV` and `CHAOS(A)`](https://cocotec.io/fdr/manual/cspm/prelude.html#processes)
are distinct: the former matches catastrophic divergence; the latter allows
events or deadlock.

CCS keeps transition structure and uses bisimulation
([Tian and Sangiorgi, §2](https://arxiv.org/pdf/1808.08652#page=3)).
An internally divergent component does not grant arbitrary visible actions.
A comparison therefore has to specify its equivalence; see also
[Walker on divergence-sensitive CCS bisimulation](https://www.lfcs.inf.ed.ac.uk/reports/87/ECS-LFCS-87-29/).

## Semantics outside UTP with Miracle

- Hayes, Meinicke and Evangelou-Oost,
  [*Restructuring a Concurrent Refinement Algebra*, Equation 10](https://arxiv.org/pdf/2405.05690#page=2),
  makes abort absorb every parallel operand, including magic.
  Its `chaos` is instead the unit of weak conjunction. Distribution is over
  nonempty nondeterministic choice; including empty choice would force magic absorption.
- Back and von Wright,
  [*Interpreting Nondeterminism in the Refinement Calculus*, §§1.1–1.2, 2.6](https://doi.org/10.14236/ewic/RW1996.1),
  has `magic(q) = true` and `abort(q) = false`. Its interpretation of magic
  does not establish a correspondence with CSP STOP.
- Chen's [*Cumulative Computing*, §§3–4](https://doi.org/10.1016/S1571-0661(03)50002-0)
  uses `magic = ∅`, `chaos = X` and intersection as generic parallel.
  Magic absorption follows for that operator, not automatically for the
  specialised CSP operator.
- Preoteasa, Dragomir and Tripakis,
  [*The Refinement Calculus of Reactive Systems*, Definitions 9, 13 and 19](https://arxiv.org/pdf/1710.03979#page=15),
  distinguishes Magic from guarded, non-miraculous transformers.
  From its parallel-product definition, Fail absorbs unconditionally and
  Magic absorbs an input-receptive partner. This is a hand deduction, not
  a proved identification of Fail with CSP divergence.

Abort taking priority over Miracle is therefore a possible semantic choice.
It is not obtained by changing only the merge in the current operator.

## Multirelations

At a fixed prior, an AD is an up-closed family of choice sets
([PBMH](../paper/AD.md#d15)), which is an up-closed binary multirelation. The
multirelation literature has an operator called parallel composition. That
operator is not a parallel by merge.

- Furusawa and Struth,
  [*Concurrent Dynamic Algebra*, §2](https://arxiv.org/pdf/1407.5819#page=5),
  follow Peleg: `R ∥ S = {(a, A ∪ B) | (a,A) ∈ R ∧ (a,B) ∈ S}`. Peleg's parallel
  joins one output set of each operand. The definition has no state merge, and
  the paper leaves synchronisation and communication out of scope.
- Furusawa and Struth,
  [*Taming Multirelations*, Corollary 15.3](https://arxiv.org/pdf/1501.05147#page=31),
  show `R ∥ S = R ∩ S` on up-closed multirelations, a result the paper credits to
  Rewitzky and Brink. In AD, intersection is angelic choice
  ([`angelic_rel_angelic`](../../angelic-designs/utp_ades_ops.thy#L50)). On AD
  families, Peleg's parallel is therefore `P ⊔AD Q`, not `P ∥AD[j] Q`.
- Both papers read the two choices dually to AD. In those papers the choice
  inside an output set is external and the choice between pairs is internal. In
  AD the demon chooses the set and the angel chooses inside the set.
- Both papers are mechanised in Isabelle/HOL (AFP entry *Binary Multirelations*).
  A mechanisation of multirelations therefore predates this repository; the
  angelic UTP theories are a different object.

## The refinement-calculus product

Back and Butler,
[*Applications of Summation and Product Operators in the Refinement Calculus*](https://www.brics.dk/NS/94/6/NWPT6/BB/NWPT6-BB/NWPT6-BB.html)
(NWPT 1994, the workshop version of the MPC 1995 paper), study a product of
predicate transformers due to Naumann and Martin. The product (Definition 6)
combines two statements with a common source; the fusion (Definition 8) combines
two statements with a common source and target:

```text
(S1 ⊗ S2) q = ∃q1 q2. q1 × q2 ≤ q ∧ S1 q1 ∧ S2 q2
(S1 ⊙ S2) q = ∃q1 q2. q1 ∧ q2 ≤ q ∧ S1 q1 ∧ S2 q2
```

The product models simultaneous execution on separate state components and
agrees with assignments, `⟨f1⟩ ⊗ ⟨f2⟩ = ⟨f1 ⊗ f2⟩` (Theorem 16). The fusion makes
both statements agree on one final state.

The product is not the [choice-set lift](Canonicity.md#the-shared-lift); the
product is the dual of the lift. `S q` holds where the angel of `S` can guarantee
`q`, so the product pairs sets that each angel guarantees alone: each angel
commits before the demon of the other branch moves. The lift pairs the sets that
the two demons offer, so the angels choose after both demons. For the
frame-disjoint merge of the
[geometry review](../reviews/2026-11-20-ad-parallel-geometry/README.md):

- The product is the blind product
  [`blindfd`](../reviews/2026-11-20-ad-parallel-geometry/ad/AD_Geometry_Laws.thy#L25),
  the lift taken on guaranteed postconditions. This identification is a hand
  calculation from the two definitions.
- The product and the lift agree when neither operand has angelic choice
  ([`blind_eq_par_a2`](../reviews/2026-11-20-ad-parallel-geometry/ad/AD_Geometry_Laws.thy#L364)).
- In general both sequential orders refine the blind product
  ([`blind_fref_seq_LR`](../reviews/2026-11-20-ad-parallel-geometry/ad/AD_Geometry_Laws.thy#L167)),
  and the lift refines both sequential orders
  ([`par_refines_seq_LR`](../reviews/2026-11-20-ad-parallel-geometry/ad/AD_Geometry_Probe.thy#L261)).
- The product and the lift differ. Take an angelic choice of `x1` in one branch
  and a demonic choice of `x2` in the other. The lift guarantees `x1 = x2`
  ([`probe_par_clairvoyant`](../reviews/2026-11-20-ad-parallel-geometry/ad/AD_Geometry_Probe.thy#L125));
  the product does not, by a hand calculation: the demonic branch guarantees
  only sets containing both values, so no rectangle inside `x1 = x2` is
  guaranteed.

Other differences from the installed operators:

- The paper has two fixed ways of combining final states, pairing (product) and
  equality (fusion), and no merge parameter. Theorem 12 expresses the product as
  a fusion of statements lifted to the product space.
- `S ⊗ abort = abort` (§5.1), so abort has priority over magic. Miracle absorbs
  Chaos in the installed laws above.
- The derived product is associative up to rearranging state components, for
  all statements (§5.4). The lift needs a `Functional`, `mergeable` merge for all
  AD operands
  ([`ades_par_assoc_det`](../../angelic-designs/utp_ades_parallel_algebra.thy#L351)).
- For synchronised actions of action systems the paper guards the product,
  `A1 ∥ A2 = [gd A1 × gd A2] ; (A1 × A2)` (§5.1).

The workshop version omits proofs and states no law for the product over choice
or sequential composition. Those laws, and whether the dual of the product
appears, remain to be checked in the
[MPC 1995](https://doi.org/10.1007/3-540-60117-1_8) and
[Acta Informatica 1998](https://doi.org/10.1007/s002360050148) versions.

## Not yet read

- Peleg, *Communication in Concurrent Dynamic Logic* (JCSS 35, 1987), which adds
  synchronisation to concurrent dynamic logic.
- Van Benthem, Ghosh and Liu, *Modelling Simultaneous Games in Dynamic Logic*
  (Synthese 165, 2008).

## Evidence boundary

The multirelation sources were read on 22 December 2026 from the arXiv versions.
Back and Butler was read on the same day in the 1994 workshop version; the
MPC 1995 and Acta Informatica 1998 versions were behind a publisher login.
The literature and pinned Circus revision were inspected on 15–16 October 2026;
the revision was not rebuilt. Back–von Wright and Chen were checked through
indexed copies because publisher access was unavailable. No correspondence
with these published operators has been mechanised. The calculations above
remain informal; current installed laws are cited in the layer guides.
