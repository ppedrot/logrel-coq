(** * LogRel.LogicalRelation.Definition.Empty : Definition of the logical relation for the empty type *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Ne.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of empty type, at an arbitrary sort *)
Module EmptyRedTy.

  Record EmptyRedTy `{ta : tag} `{WfType ta} `{RedType ta}
    {Γ : context} {s : sort} {A B : term}
  : Set :=
  {
    redL : [Γ |- A :⤳*: tEmpty s @ s] ;
    redR : [Γ |- B :⤳*: tEmpty s @ s]
  }.

  Arguments EmptyRedTy {_ _ _}.
  Section EmptyRedTy.
  Context `{ta : tag} `{WfType ta} `{RedType ta}.

  Definition whredL {Γ s A B} : EmptyRedTy Γ s A B -> [Γ |- A ↘ @ s].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition whredR {Γ s A B} : EmptyRedTy Γ s A B -> [Γ |- B ↘ @ s].
  Proof. intros []; econstructor; tea; constructor. Defined.

  End EmptyRedTy.
End EmptyRedTy.

Export EmptyRedTy(EmptyRedTy, Build_EmptyRedTy).
Notation "[ Γ ||-Empty A ≅ B @ s ]" := (EmptyRedTy Γ s A B) (at level 0, Γ, A, B, s at level 50).

#[program]
Instance WhRedTyEmptyRedTy `{GenericTypingProperties} {Γ s} : WhRedTyRel Γ s (EmptyRedTy Γ s) :=
  {|
    whredtyL := fun A B RAB => EmptyRedTy.whredL RAB ;
    whredtyR := fun A B RAB => EmptyRedTy.whredR RAB ;
  |}.
Next Obligation. destruct h; gtyping. Qed.


Module EmptyRedTmEq.
Section EmptyRedTmEq.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta}.

  Record EmptyRedTmEq {Γ s t u} : Set :=
    {
      nfL : term ;
      nfR : term ;
      redL : [Γ |- t :⤳*: nfL : tEmpty s @ s] ;
      redR : [Γ |- u :⤳*: nfR : tEmpty s @ s ] ;
      eq : [Γ ||-NeNf nfL ≅ nfR : tEmpty s @ s]
  }.
  Arguments  EmptyRedTmEq : clear implicits.
  Section Def.
    Context `{!GenericTypingProperties _ _ _ _ _ _ _ _ _}.

    Definition whredL {Γ s t u} : EmptyRedTmEq Γ s t u -> [Γ |- t ↘ tEmpty s @ s].
    Proof.
      intros [???? []]; econstructor; tea; intros ?; constructor; now eapply convneuat_whne.
    Defined.

    Definition whredR {Γ s t u} : EmptyRedTmEq Γ s t u -> [Γ |- u ↘ tEmpty s @ s].
    Proof.
      intros [???? []]; econstructor; tea; intros ?; constructor; eapply convneuat_whne; [now symmetry|tea].
    Defined.
  End  Def.

End EmptyRedTmEq.
Arguments EmptyRedTmEq {_ _ _ _ _}.
End EmptyRedTmEq.

Export EmptyRedTmEq(EmptyRedTmEq,Build_EmptyRedTmEq).

Notation "[ Γ ||-Empty t ≅ u :Empty @ s ]" := (@EmptyRedTmEq _ _ _ _ _ Γ s t u).  (* (at level 0, Γ, t, u at level 50). *)

#[program]
Instance EmptyRedTmEqWhRed `{GenericTypingProperties} {Γ s} : WhRedTmRel Γ s (tEmpty s) (EmptyRedTmEq Γ s) :=
  {| whredtmL := fun t u Rtu => EmptyRedTmEq.whredL Rtu ;
    whredtmR := fun t u Rtu => EmptyRedTmEq.whredR Rtu |}.
Next Obligation.
  destruct h as [???? []].
  eapply convtm_convneuat; tea; constructor.
Qed.