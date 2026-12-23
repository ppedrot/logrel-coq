Presentation
============

This repo contains a Rocq formalisation of the meta-theory of a dependent type theory with a `quote` operator providing an injection from all types into integers, by means of a logical relation. It started as the companion to the paper [*“Upon This Quote I Will Build My Church Thesis”*](https://www.xn--pdrot-bsa.fr/articles/quotett.pdf), but the theory has since diverged from the one described there (see [below](#differences-with-the-paper)).

The formalization is based on a [previous work](https://github.com/coqhott/logrel-coq/) by Adjedj et al ([*Martin-Löf à la Coq*, CPP'24](https://arxiv.org/abs/2310.06376)), which itself follows a similar [Agda formalization](https://github.com/mr-ohman/logrel-mltt/) (described in [*Decidability of conversion for Type Theory in Type Theory*, 2018](https://dl.acm.org/doi/10.1145/3158111)). In order to avoid some work on the syntax, this project uses the [AutoSubst](https://github.com/uds-psl/autosubst-ocaml) project to generate syntax-related boilerplate.

The type theory
---------------

The theory is specified in [DeclarativeTyping]. Every judgement is annotated with a sort, which is either `set` (relevant types, whose universe is written `U`) or `prop` (predicative irrelevant propositions, whose universe is written `PROP`). Any two proofs of the same proposition are convertible. The theory features:

- dependent products, with domain and codomain in arbitrary sorts, and η-conversion;
- dependent sums in `set`, with η-conversion;
- natural numbers, which can be eliminated into any sort;
- an empty type in each sort, both of which can be eliminated into any sort;
- identity types over relevant types, living in either sort. The relevant one has the usual J eliminator. The irrelevant one has a transport operator `tTransport`, which computes as soon as its endpoints are convertible, whatever the equality proof is, in the style of Gilbert et al.;
- `tSquash`, turning a relevant type into a proposition, which can only be eliminated into `prop`;
- `tBox`, turning a proposition into a relevant type, which can be eliminated into any sort;
- `tQuote`, which maps a term of any relevant type to a natural number. It computes on closed deep normal forms, up to erasure of annotations, irrelevant arguments and η-expansions;
- `tInject`, which states that `tQuote` is injective

The two latter operators imply in particular that equality is internally decidable at all types, i.e. there is a term `decide : Π(A : U) (x y : A), (x = y) + (x = y → ⊥)`.

Main results
------------

The main theorems are stated in [Main] and proved in [Consequences]:

- `consistency` and `consistency_prop`: there is no closed proof of the empty type, in either sort;
- `strong_normalization`: every well-typed term reduces to a deep normal form, for the deterministic reduction strategy of [UntypedReduction];
- `nat_canonicity_dred`: every closed natural number reduces to a numeral.

[Consequences] contains further canonicity results, for irrelevant equality, transport, squash and box.

All these results are obtained by instantiating the logical relation with the realizability model of [RealizabilityTyping], where typing roughly amounts to sort-aware scoping, and conversion to equality of normal forms.

The function used to quote terms is left abstract: [Computation] postulates `quote : term -> nat` together with its injectivity `quote_inj`. These are the only axioms the results above may depend on, as can be checked from the `Print Assumptions` commands in [Main].

Differences with the original CT paper
--------------------------------------

- The primitives internalizing evaluation of quoted functions, and thus Church's thesis, are not part of the current theory. Their former typing rules are kept as comments in [DeclarativeTyping].
- Quoting now applies to all relevant types rather than just functions, and is internally injective.
- The predicative irrelevant sort `prop` and its type formers are new.

Building
===========

The project builds with Rocq `9.0`, and depends on the Rocq standard library and on the [`smpl`](https://github.com/uds-psl/smpl/) and [Equations](https://github.com/mattam82/Coq-Equations/) libraries.

If you already have an opam set-up, dependencies can be installed by simply using `opam install . --deps-only`. Otherwise:

- Install opam through your favourite means.
- Double-check that no Rocq-related environment variables like COQBIN or COQPATH are set.
- Launch the following commands in the folder of this development.
```
opam switch create . --empty
eval $(opam env)
opam install ocaml-base-compiler=4.14.2
opam repo --this-switch add coq-released https://coq.inria.fr/opam/released
opam install . --deps-only
make
```

Once the dependencies have been installed, `make` in the root folder builds the whole development.

Documentation
-------------

The `make coqdoc` recipe renders the development as HTML in `docs/coqdoc`. It relies on [coqdocjs](https://github.com/coq-community/coqdocjs/), an independent project included as a git submodule, which must be fetched first with `git submodule update --init`.

The `make depgraph` recipe generates the dependency graph of the project as `docs/dependency_graph.png`. It requires Perl and the `dot` and `tred` tools from [Graphviz](https://graphviz.org/).

The [online documentation](https://coqhott.github.io/logrel-coq/) is that of the original development, not of this one. The same goes for the overview in `docs/index.md`.

Organisation of the development
==================

All files live in the `theories` folder. Roughly in dependency order:

| File or folder | Description |
|---|---|
| [Utils], [PERTactics], [Notations] | Generic definitions and tactics, and notations for all judgements |
| [AutoSubst/] | Syntax of terms, renamings and substitutions, mostly generated |
| [Syntax/] | Untyped properties of the syntax: normal forms, reduction, weakenings… |
| [Computation] | Encodings of the computation model, and axiomatization of the quoting function |
| [Erasure], [NormalEq] | Erasure of normal forms, and the equality on normal forms it induces |
| [Scoping] | Sort-aware scoping |
| [Simulation] | Invariance of normalization under untyped parallel reduction |
| [GenericTyping] | Abstract interface of typing, over which the logical relation is defined |
| [DeclarativeTyping] | Specification of typing and conversion |
| [DeclarativeProperties] | Declarative typing is an instance of generic typing |
| [RealizabilityTyping] | The realizability instance of generic typing |
| [LogicalRelation/] | Definition and properties of the logical relation, and reducibility of the term formers |
| [EqComplete] | Completeness of the logical relation with respect to equality of normal forms, used for `tQuote` and `tInject` |
| [Validity/] | Closure of the logical relation under substitution, and validity of the typing rules |
| [Fundamental] | Fundamental lemma: declarative typing implies validity |
| [Consequences], [Main] | Meta-theoretical results |

Syntax regeneration
====================

For simplicity, we include the syntax file ([Ast.v]) generated using [AutoSubst](https://github.com/uds-psl/autosubst-ocaml) from the signature [Ast.sig]. It is thus not necessary to install AutoSubst to build the project.

It can be re-generated using the `make autosubst` recipe, once `rocq-autosubst-ocaml` (version `>= 1.1`) has been installed.

Beware that with version `1.1` the output does not compile as is. The generated `allfv` lemmas do not handle `tIdElim`, whose predicate binds two variables, so the committed file contains manual fixes to them (see e.g. `upAllfvRenL_term_term2`). These have to be reapplied after each generation.

Note that we include modified versions of the `core` and `unscoped` files, which fix their dependencies. The recipe passes the `-no-static` option to AutoSubst to avoid overwriting them.

Getting started with using the development
=================

A few things to get accustomed to if you want to use the development.

Notations and refolding
-----------

In a style somewhat similar to the [Math Classes](https://math-classes.github.io/) project,
generic notations for typing, conversion, renaming, etc. are implemented using type-classes.
While some care has been taken to try and respect the abstractions on which the notations are
based, they might still be broken by carefree reduction performed by tactics. In this case,
the `refold` tactic can be used, as the name suggests, to refold all lost notations.

Induction principles
----------

The development relies on large, mutually-defined inductive relations. To make proofs by induction
more tractable, functions `XXXInductionConcl` are provided. These take the predicates
to be mutually proven, and construct the type of the conclusion of a proof by mutual induction.
Thus, a typical induction proof looks like the following:

``` coq
Section Foo.

Let P := … .
…

Theorem Foo : XXXInductionConcl P … .
Proof.
  apply XXXInduction.
  …
Qed.

End Section.
```
The names of the arguments printed when querying `About XXXInductionConcl` should make it clear
to which mutually-defined relation each predicate corresponds.

[Utils]: ./theories/Utils.v
[PERTactics]: ./theories/PERTactics.v
[Notations]: ./theories/Notations.v
[AutoSubst/]: ./theories/AutoSubst/
[Ast.v]: ./theories/AutoSubst/Ast.v
[Ast.sig]: ./theories/AutoSubst/Ast.sig
[Syntax/]: ./theories/Syntax/
[Computation]: ./theories/Syntax/Computation.v
[Erasure]: ./theories/Syntax/Erasure.v
[NormalEq]: ./theories/Syntax/NormalEq.v
[Scoping]: ./theories/Syntax/Scoping.v
[Simulation]: ./theories/Syntax/Simulation.v
[UntypedReduction]: ./theories/Syntax/UntypedReduction.v
[GenericTyping]: ./theories/GenericTyping.v
[DeclarativeTyping]: ./theories/DeclarativeTyping.v
[TypingProperties/]: ./theories/TypingProperties/
[DeclarativeProperties]: ./theories/TypingProperties/DeclarativeProperties.v
[RealizabilityTyping]: ./theories/RealizabilityTyping.v
[LogicalRelation/]: ./theories/LogicalRelation/
[EqComplete]: ./theories/LogicalRelation/Introductions/EqComplete.v
[Validity/]: ./theories/Validity/
[Fundamental]: ./theories/Fundamental.v
[Consequences]: ./theories/Consequences.v
[Main]: ./theories/Main.v
[AlgorithmicJudgments]: ./theories/AlgorithmicJudgments.v
[Execution]: ./theories/Execution.v
