(** * LogRel.LogicalRelation.Definition.Squash : Definition of the logical relation for the squash type *)
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Ne.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of squash types, which only live in sort [prop] *)

Module SquashRedTyPack.

  Record SquashRedTyPack@{i} `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta}
    {Γ : context} {A B : term}
  : Type :=
  {
    tyL : term ;
    tyR : term ;
    redL : [Γ |- A :⤳*: tSquash tyL @ prop] ;
    redR : [Γ |- B :⤳*: tSquash tyR @ prop] ;
    eq : [Γ |- tSquash tyL ≅ tSquash tyR @ prop] ;
    tyRed : LRPack@{i} Γ tyL tyR set ;
  }.

  Record SquashRedTyAdequate@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta}
    {Γ : context} {A B : term} {R : RedRel@{i j}} {SA : SquashRedTyPack@{i} (Γ:=Γ) (A:=A) (B:=B)} :=
    {
      tyAd : LRPackAdequate@{i j} R SA.(tyRed) ;
    }.

  Arguments SquashRedTyPack {_ _ _ _ _}.
  Arguments SquashRedTyAdequate {_ _ _ _ _ _ _ _}.

  Definition outTy `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta} {Γ A B} : SquashRedTyPack Γ A B -> term :=
    fun SA => tSquash SA.(tyL).

  Arguments outTy {_ _ _ _ _ _ _ _} _ /.

End SquashRedTyPack.

Export SquashRedTyPack(SquashRedTyPack, Build_SquashRedTyPack, SquashRedTyAdequate, Build_SquashRedTyAdequate).

(** ** Reducibility of the inhabitants of squash types

  Any two reducible inhabitants must be related, even when one is a constructor and the other one a
  neutral term. Hence, contrarily to the other positive types, the normal forms on each side are
  described independently, and are only required to be convertible.

  We still need to know that each of them is either a constructor applied to a reducible argument or
  a genuine neutral term, since the eliminator reduces its scrutinee. In particular, contrarily to
  [tEmpty prop] and [tId prop], it is not enough to ask for mere conversion in the latter case. *)

Module SquashRedTmEq.
Section SquashRedTmEq.
  Universe i.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta} {Γ : context} {A B: term} {SA : SquashRedTyPack@{i} Γ A B}.

  Inductive SquashProp : term -> Type :=
  | inhabitsR {A' a} :
    [Γ |- A' @ set] ->
    [Γ |- SA.(SquashRedTyPack.tyL) ≅ A' @ set] ->
    [SA.(SquashRedTyPack.tyRed) | _ ||- a ≅ a : _ @ _ ] ->
    SquashProp (tInhabits A' a)
  | neR {ne} :
    [Γ |- ne : SquashRedTyPack.outTy SA @ prop] ->
    [Γ |- ne ~ ne : SquashRedTyPack.outTy SA @ prop] ->
    SquashProp ne.

  Record SquashRedTmEq {t u : term} : Type :=
    Build_SquashRedTmEq {
      nfL : term ;
      nfR : term ;
      redL : [Γ |- t :⤳*: nfL : SquashRedTyPack.outTy SA @ prop ] ;
      redR : [Γ |- u :⤳*: nfR : SquashRedTyPack.outTy SA @ prop ] ;
      eq : [Γ |- nfL ≅ nfR : SquashRedTyPack.outTy SA @ prop] ;
      propL : SquashProp nfL ;
      propR : SquashProp nfR ;
  }.

  Section Def.
    Context `{!GenericTypingProperties _ _ _ _ _ _ _ _ _}.

    Definition whnfP {t} : SquashProp t -> whnf t.
    Proof. intros []; constructor; now eapply convneu_whne. Qed.

    Definition whredL {t u} : @SquashRedTmEq t u -> [Γ |- t ↘ SquashRedTyPack.outTy SA @ prop].
    Proof. intros []; econstructor; tea; intros ?; now eapply whnfP. Defined.

    Definition whredR {t u} : @SquashRedTmEq t u -> [Γ |- u ↘ SquashRedTyPack.outTy SA @ prop].
    Proof. intros []; econstructor; tea; intros ?; now eapply whnfP. Defined.
  End Def.

End SquashRedTmEq.
Arguments SquashRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _}.
Arguments SquashProp {_ _ _ _ _ _ _ _ _ _}.
End SquashRedTmEq.

Export SquashRedTmEq(SquashRedTmEq,Build_SquashRedTmEq, SquashProp).
