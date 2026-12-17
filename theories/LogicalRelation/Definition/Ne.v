(** * LogRel.LogicalRelation.Definition.Ne : Definition of the logical relation for neutal types and terms *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of neutral types *)

Module neRedTy.

  Record neRedTy `{ta : tag}
    `{WfType ta} `{ConvNeuConv ta} `{RedType ta}
    {Γ : context} {s : sort} {A B : term}
  : Set := {
    tyL : term;
    redL : [ Γ |- A :⤳*: tyL @ s];
    tyR : term;
    redR : [ Γ |- B :⤳*: tyR @ s];
    eq : [ Γ |- tyL ~ tyR : tSort s @ set] ;
  }.

  Arguments neRedTy {_ _ _ _}.

  Definition whredL `{GenericTypingProperties} {Γ : context} {s : sort} {A B : term} :
    neRedTy Γ s A B -> [Γ |- A ↘ @ s ].
  Proof. intros []; econstructor; tea; constructor; now eapply convneu_whne. Defined.

  Definition whredR `{GenericTypingProperties} {Γ : context} {s : sort} {A B : term} :
    neRedTy Γ s A B -> [Γ |- B ↘ @ s ].
  Proof. intros []; econstructor; tea; constructor; eapply convneu_whne; now symmetry. Defined.

End neRedTy.

Export neRedTy(neRedTy, Build_neRedTy).
Notation "[ Γ ||-ne A ≅ B @ s ]" := (neRedTy Γ s A B).

#[program]
Instance neRedTyWhRedTy `{GenericTypingProperties} {Γ s} : WhRedTyRel Γ s (neRedTy Γ s) :=
  {| whredtyL := fun A B RAB => neRedTy.whredL RAB ;
     whredtyR := fun A B RAB => neRedTy.whredR RAB ;
  |}.
Next Obligation.
  destruct h.
  eapply convty_term, convtm_convneu; tea; constructor.
Qed.


Module neRedTmEq.

  Record neRedTmEq `{ta : tag}
    `{WfType ta} `{RedType ta}
    `{Typing ta} `{ConvType ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {s : sort} {A B : term} {R : [ Γ ||-ne A ≅ B @ s]} {t u  : term}
  : Set := {
    termL     : term;
    termR     : term;
    redL      : [ Γ |- t :⤳*: termL : R.(neRedTy.tyL) @ s ];
    redR      : [ Γ |- u :⤳*: termR : R.(neRedTy.tyL) @ s ];
    eq : [ Γ |- termL ~ termR : R.(neRedTy.tyL) @ s] ;
  }.

  Arguments neRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _} _ _ _.

  Definition whredL `{GenericTypingProperties} {Γ : context} {s : sort} {t u A B : term} {R : [ Γ ||-ne A ≅ B @ s]} :
    neRedTmEq R t u -> [Γ |- t ↘  R.(neRedTy.tyL) @ s].
  Proof.  intros []; econstructor; tea; intros ->; constructor; now eapply convneu_whne. Defined.

  Definition whredR `{GenericTypingProperties} {Γ : context} {s : sort} {t u A B : term} {R : [ Γ ||-ne A ≅ B @ s]} :
    neRedTmEq R t u -> [Γ |- u ↘  R.(neRedTy.tyL) @ s].
  Proof. intros []; econstructor; tea; intros ->; constructor; eapply convneu_whne; now symmetry. Defined.

End neRedTmEq.

Export neRedTmEq(neRedTmEq, Build_neRedTmEq).
Notation "[ Γ ||-ne t ≅ u : A | R ] " := (neRedTmEq (Γ:=Γ) (A:=A) R t u).

#[program]
Instance neRedTmWhRedTm `{GenericTypingProperties} {Γ s A B} (R : [Γ ||-ne A ≅ B @ s]) : WhRedTmRel Γ s (neRedTy.tyL R) (neRedTmEq R) :=
  {| whredtmL := fun t u Rtu => neRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => neRedTmEq.whredR Rtu ;
  |}.
Next Obligation.
  destruct h; cbn; eapply convtm_convneu; tea.
  destruct R; cbn in *; constructor; now eapply convneu_whne.
Qed.

(** Any two well-formed inhabitants of a neutral proposition are convertible as neutrals,
  since all normal forms at sort [prop] are considered to be neutral. *)
Lemma convneu_prop `{GenericTypingProperties} {Γ A A' t t' u u'} :
  [Γ |- A @ prop] -> [Γ |- A ~ A' : tSort prop @ set] ->
  [Γ |- t : A @ prop] -> [Γ |- u : A @ prop] ->
  [Γ |- t ~ t' : A @ prop] -> [Γ |- u ~ u' : A @ prop] ->
  [Γ |- t ~ u : A @ prop].
Proof.
  intros ? HA ?? Ht Hu.
  assert (isPosType A) by (constructor; now eapply convneu_whne).
  eapply convneu_irrel; tea; eapply convtm_convneu; tea; now eapply lrefl.
Qed.

(** ** Reducibility of neutrals at an arbitrary type *)

Module NeNf.

  Record RedTmEq `{ta : tag} `{Typing ta} `{ConvNeuConv ta} {Γ s A k l} : Set :=
    {
      tyL : [Γ |- k : A @ s] ;
      tyR : [Γ |- l : A @ s] ;
      conv : [Γ |- k ~ l : A @ s]
    }.

  Arguments RedTmEq {_ _ _}.

  Definition whredL `{GenericTypingProperties} {Γ : context} {s : sort} {t u A : term} :
    RedTmEq Γ s A t u -> [Γ |- t ↘  A @ s].
  Proof.
    intros []; econstructor.
    1: now eapply redtmwf_refl.
    intros ->; constructor; now eapply convneu_whne.
  Defined.

  Definition whredR `{GenericTypingProperties} {Γ : context} {s : sort} {t u A : term} :
    RedTmEq Γ s A t u -> [Γ |- u ↘  A @ s].
  Proof.
    intros []; econstructor.
    1: now eapply redtmwf_refl.
    intros ->; constructor; eapply convneu_whne; now symmetry.
  Defined.

  Definition conv_ `{GenericTypingProperties} {Γ : context} {t u A B : term} {s} :
    [Γ |- A ≅ B @ s] -> RedTmEq Γ s A t u -> RedTmEq Γ s B t u.
  Proof.
    intros ? []; econstructor.
    1,2: now eapply ty_conv.
    now eapply convneu_conv.
  Qed.

End NeNf.

Notation "[ Γ ||-NeNf k ≅ l : A @ s ]" := (NeNf.RedTmEq Γ s A k l) (at level 0, Γ, k, l, A, s at level 50).


#[program]
Instance NeNfWhRedTm `{GenericTypingProperties} {Γ s A} (posA : isPosType A) : WhRedTmRel Γ s A (NeNf.RedTmEq Γ s A) :=
  {| whredtmL := fun t u Rtu => NeNf.whredL Rtu ;
     whredtmR := fun t u Rtu => NeNf.whredR Rtu ;
  |}.
Next Obligation.
  destruct h; now eapply convtm_convneu.
Defined.