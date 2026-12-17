(** * LogRel.Syntax.BasicAst: definitions preceding those of the AST of terms: sorts, binder annotations… *)

Inductive sort : Set :=
  | set : sort.

Definition sort_of_product (s s' : sort) := set.

(** There is currently a single sort. Every proof that needs to identify two a priori
  unrelated sorts must go through this lemma, so as to ease the addition of new sorts. *)
Lemma sort_unique (s s' : sort) : s = s'.
Proof.
  now destruct s, s'.
Defined.
