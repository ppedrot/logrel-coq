(** * LogRel.LogicalRelation.Definition.Id : Definition of the logical relation for indentity types *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Ne.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Logical relation for Identity types *)

Module IdRedTyPack.

  Record IdRedTyPack@{i} `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta}
    {Γ : context} {s : sort} {A B : term}
  : Type :=
  {
    tyL : term ;
    tyR : term ;
    lhsL : term ;
    lhsR : term ;
    rhsL : term ;
    rhsR : term ;
    redL : [Γ |- A :⤳*: tId s tyL lhsL rhsL @ s] ;
    redR : [Γ |- B :⤳*: tId s tyR lhsR rhsR @ s] ;
    eq : [Γ |- tId s tyL lhsL rhsL ≅ tId s tyR lhsR rhsR @ s] ;
    tyRed : LRPack@{i} Γ tyL tyR set ;
    lhsRed : [ tyRed | Γ ||- lhsL ≅ lhsR : _ @ _ ] ;
    rhsRed : [ tyRed | Γ ||- rhsL ≅ rhsR : _ @ _ ] ;
    (* Bake in PER property for reducible conversion at ty  to cut dependency cycles *)
    tyPER : PER tyRed.(LRPack.eqTm) ;
  }.

  Record IdRedTyAdequate@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta}
    {Γ : context} {s : sort} {A B : term} {R : RedRel@{i j}} {IA : IdRedTyPack@{i} (Γ:=Γ) (s:=s) (A:=A) (B:=B)} :=
    {
      tyAd : LRPackAdequate@{i j} R IA.(tyRed) ;
    }.

  Arguments IdRedTyPack {_ _ _ _ _}.
  Arguments IdRedTyAdequate {_ _ _ _ _ _ _ _ _}.

  Definition outTy `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta} {Γ s A B} : IdRedTyPack Γ s A B -> term :=
    fun IA => tId s IA.(tyL) IA.(lhsL) IA.(rhsL).

  Arguments outTy {_ _ _ _ _ _ _ _ _} _ /.

End IdRedTyPack.

Export IdRedTyPack(IdRedTyPack, Build_IdRedTyPack, IdRedTyAdequate, Build_IdRedTyAdequate).


Module IdRedTmEq.
Section IdRedTmEq.
  Universe i.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta} {Γ : context} {s : sort} {A B: term} {IA : IdRedTyPack@{i} Γ s A B}.

  (** At sort [prop], all the inhabitants are neutral, including reflexivity proofs. *)
  Inductive IdPropEq : term -> term -> Type :=
  | reflReq {A A' x x'} :
    s = set ->
    [Γ |- A @ set] ->
    [Γ |- A' @ set] ->
    [Γ |- x : A @ set] ->
    [Γ |- x' : A' @ set] ->
    [Γ |- IA.(IdRedTyPack.tyL) ≅ A @ set] ->
    [Γ |- IA.(IdRedTyPack.tyL) ≅ A' @ set] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.lhsL) ≅ x : _ @ _ ] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.lhsL) ≅ x' : _ @ _ ] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.rhsL) ≅ x : _ @ _ ] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.rhsL) ≅ x' : _ @ _ ] ->
    IdPropEq (tRefl s A x) (tRefl s A' x')
  | neReq {ne ne'} : [Γ ||-NeNf ne ≅ ne' : IdRedTyPack.outTy IA @ s] -> IdPropEq ne ne'.


  Record IdRedTmEq  {t u : term} : Type :=
    Build_IdRedTmEq {
      nfL : term ;
      nfR : term ;
      redL : [Γ |- t :⤳*: nfL : IdRedTyPack.outTy IA @ s ] ;
      redR : [Γ |- u :⤳*: nfR : IdRedTyPack.outTy IA @ s ] ;
      eq : [Γ |- nfL ≅ nfR : IdRedTyPack.outTy IA @ s] ;
      prop : IdPropEq nfL nfR ;
  }.

  Section Def.
    Context `{!GenericTypingProperties _ _ _ _ _ _ _ _ _}.

    Lemma convneu_set_whne {s' T t u} : s' = set -> [Γ |- t ~ u : T @ s'] -> whne t.
    Proof. intros ->; eapply convneu_whne. Qed.

    Lemma IdPropEq_isId {t t'} : s = set -> IdPropEq t t' -> isId t × isId t'.
    Proof.
      intros Hs [|?? [?? conv]]; split; constructor.
      - exact (convneu_set_whne Hs conv).
      - symmetry in conv; exact (convneu_set_whne Hs conv).
    Defined.

    Definition whnfL {t u} : s = set -> IdPropEq t u -> whnf t.
    Proof. intros Hs []%IdPropEq_isId ; [|tea]; now eapply isId_whnf. Qed.

    Definition whnfR {t u} : s = set -> IdPropEq t u -> whnf u.
    Proof. intros Hs []%IdPropEq_isId ; [|tea]; now eapply isId_whnf. Qed.

    Definition whredL {t u} : @IdRedTmEq t u -> [Γ |- t ↘ IdRedTyPack.outTy IA @ s].
    Proof. intros []; econstructor; tea; intros ?; now eapply whnfL. Defined.

    Definition whredR {t u} : @IdRedTmEq t u -> [Γ |- u ↘ IdRedTyPack.outTy IA @ s].
    Proof. intros []; econstructor; tea; intros ?; now eapply whnfR. Defined.
  End Def.

End IdRedTmEq.
Arguments IdRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments IdPropEq {_ _ _ _ _ _ _ _ _ _ _}.
End IdRedTmEq.

Export IdRedTmEq(IdRedTmEq,Build_IdRedTmEq, IdPropEq, IdPropEq_isId).
