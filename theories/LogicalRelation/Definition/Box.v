(** * LogRel.LogicalRelation.Definition.Box : Definition of the logical relation for the box type *)
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Ne.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of box types, which only live in sort [set] *)

Module BoxRedTyPack.

  Record BoxRedTyPack@{i} `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta}
    {Γ : context} {A B : term}
  : Type :=
  {
    tyL : term ;
    tyR : term ;
    redL : [Γ |- A :⤳*: tBox tyL @ set] ;
    redR : [Γ |- B :⤳*: tBox tyR @ set] ;
    eq : [Γ |- tBox tyL ≅ tBox tyR @ set] ;
    tyRed : LRPack@{i} Γ tyL tyR prop ;
  }.

  Record BoxRedTyAdequate@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta}
    {Γ : context} {A B : term} {R : RedRel@{i j}} {BA : BoxRedTyPack@{i} (Γ:=Γ) (A:=A) (B:=B)} :=
    {
      tyAd : LRPackAdequate@{i j} R BA.(tyRed) ;
    }.

  Arguments BoxRedTyPack {_ _ _ _ _}.
  Arguments BoxRedTyAdequate {_ _ _ _ _ _ _ _}.

  Definition outTy `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta} {Γ A B} : BoxRedTyPack Γ A B -> term :=
    fun BA => tBox BA.(tyL).

  Arguments outTy {_ _ _ _ _ _ _ _} _ /.

End BoxRedTyPack.

Export BoxRedTyPack(BoxRedTyPack, Build_BoxRedTyPack, BoxRedTyAdequate, Build_BoxRedTyAdequate).

(** ** Reducibility of the inhabitants of box types

  This is a positive type living in [set], so contrarily to squash types, related inhabitants have
  the same shape. The contents are irrelevant, but we still remember that they are reducible. *)

Module BoxRedTmEq.
Section BoxRedTmEq.
  Universe i.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta} {Γ : context} {A B: term} {BA : BoxRedTyPack@{i} Γ A B}.

  Inductive BoxPropEq : term -> term -> Type :=
  | returnReq {A A' a a'} :
    [Γ |- A @ prop] ->
    [Γ |- A' @ prop] ->
    [Γ |- BA.(BoxRedTyPack.tyL) ≅ A @ prop] ->
    [Γ |- BA.(BoxRedTyPack.tyL) ≅ A' @ prop] ->
    [BA.(BoxRedTyPack.tyRed) | _ ||- a ≅ a' : _ @ _ ] ->
    BoxPropEq (tReturn A a) (tReturn A' a')
  | neReq {ne ne'} : [Γ ||-NeNf ne ≅ ne' : BoxRedTyPack.outTy BA @ set] -> BoxPropEq ne ne'.

  Record BoxRedTmEq {t u : term} : Type :=
    Build_BoxRedTmEq {
      nfL : term ;
      nfR : term ;
      redL : [Γ |- t :⤳*: nfL : BoxRedTyPack.outTy BA @ set ] ;
      redR : [Γ |- u :⤳*: nfR : BoxRedTyPack.outTy BA @ set ] ;
      eq : [Γ |- nfL ≅ nfR : BoxRedTyPack.outTy BA @ set] ;
      prop : BoxPropEq nfL nfR ;
  }.

  Section Def.
    Context `{!GenericTypingProperties _ _ _ _ _ _ _ _ _}.

    Definition whnfL {t u} : BoxPropEq t u -> whnf t.
    Proof.
      intros [|?? [?? conv]]; constructor.
      exact (convneuat_whne conv eq_refl).
    Qed.

    Definition whnfR {t u} : BoxPropEq t u -> whnf u.
    Proof.
      intros [|?? [?? conv]]; constructor.
      symmetry in conv; exact (convneuat_whne conv eq_refl).
    Qed.

    Definition whredL {t u} : @BoxRedTmEq t u -> [Γ |- t ↘ BoxRedTyPack.outTy BA @ set].
    Proof. intros []; econstructor; tea; intros ?; now eapply whnfL. Defined.

    Definition whredR {t u} : @BoxRedTmEq t u -> [Γ |- u ↘ BoxRedTyPack.outTy BA @ set].
    Proof. intros []; econstructor; tea; intros ?; now eapply whnfR. Defined.
  End Def.

End BoxRedTmEq.
Arguments BoxRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _}.
Arguments BoxPropEq {_ _ _ _ _ _ _ _ _ _ _}.
End BoxRedTmEq.

Export BoxRedTmEq(BoxRedTmEq,Build_BoxRedTmEq, BoxPropEq).
