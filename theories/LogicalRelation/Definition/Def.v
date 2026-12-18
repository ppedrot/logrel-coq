(** * LogRel.LogicalRelation.Definition.Def : Definition of the logical relation *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Ne Universe Poly Pi Sig Nat Empty Id Squash Box.


Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Definition of the logical relation *)

(** This simply bundles the different cases for reducibility already defined. *)

Unset Elimination Schemes.

Inductive LR@{i j k} `{ta : tag}
  `{WfContext ta} `{WfType ta} `{Typing ta}
  `{ConvType ta} `{ConvTerm ta} `{ConvNeuConv ta}
  `{RedType ta} `{RedTerm ta}
  {l : TypeLevel} (rec : forall l', l' << l -> RedRel@{i j})
: RedRel@{j k} :=
  | LRU {Γ A B} (H : [Γ ||-U<l> A ≅ B]) :
      LR rec Γ A B set (fun t u => [ rec | Γ ||-U t ≅ u : A | H ])
  | LRPROP {Γ A B} (H : [Γ ||-PROP<l> A ≅ B]) :
      LR rec Γ A B set (fun t u => [ rec | Γ ||-PROP t ≅ u : A | H ])
  | LRne {Γ A B s} (neA : [ Γ ||-ne A ≅ B @ s]) :
      LR rec Γ A B s (fun t u =>  [ Γ ||-ne t ≅ u : A | neA])
  | LRPi {Γ : context} {A B : term} {sdom scod : sort} (ΠA : PiRedTyPack@{j} Γ A B sdom scod) (ΠAad : PiRedTyAdequate@{j k} (LR rec) ΠA) :
    LR rec Γ A B scod (PiRedTmEq ΠA)
  | LRNat {Γ A B} (NA : [Γ ||-Nat A ≅ B]) :
    LR rec Γ A B set (NatRedTmEq Γ)
  | LREmpty {Γ A B s} (NA : [Γ ||-Empty A ≅ B @ s]) :
    LR rec Γ A B s (EmptyRedTmEq Γ s)
  | LRSig {Γ : context} {A B : term} (ΣA : SigRedTyPack@{j} Γ A B) (ΣAad : SigRedTyAdequate@{j k} (LR rec) ΣA) :
    LR rec Γ A B set (SigRedTmEq ΣA)
  | LRId {Γ A B s} (IA : IdRedTyPack@{j} Γ s A B) (IAad : IdRedTyAdequate@{j k} (LR rec) IA) :
    LR rec Γ A B s (IdRedTmEq IA)
  | LRSquash {Γ A B} (SA : SquashRedTyPack@{j} Γ A B) (SAad : SquashRedTyAdequate@{j k} (LR rec) SA) :
    LR rec Γ A B prop (SquashRedTmEq SA)
  | LRBox {Γ A B} (BA : BoxRedTyPack@{j} Γ A B) (BAad : BoxRedTyAdequate@{j k} (LR rec) BA) :
    LR rec Γ A B set (BoxRedTmEq BA)
  .

Set Elimination Schemes.

(** ** Bundling of the logical relation *)

(** Boilerplate to make the relation look a bit better. *)

Section MoreDefs.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Definition rec0@{i j} (l' : TypeLevel) (h : l' << zero) : RedRel@{i j} :=
    match elim h with
    end.

  Definition LogRel0@{i j k} :=
    LR@{i j k} rec0@{i j}.

  Definition LRbuild0@{i j k} {Γ A B s tmeq} :
    LogRel0@{i j k} Γ A B s tmeq -> [ LogRel0@{i j k} | Γ ||- A ≅ B @ s ] :=
    fun H => {|
      LRAd.pack := {| LRPack.eqTm := tmeq |} ;
      LRAd.adequate := H |}.

  Definition LogRelRec@{i j k} (l : TypeLevel) : forall l', l' << l -> RedRel@{j k} :=
    match l with
      | zero => rec0@{j k}
      | one => fun _ _ => LogRel0@{i j k}
    end.

  Arguments LogRelRec l l' l_ /.

  Definition rec1 :=
    LogRelRec one.

  Definition LogRel1@{i j k l} :=
    LR@{j k l} rec1@{i j k}.

  Definition LogRel@{i j k l} (l : TypeLevel) :=
    LR@{j k l} (LogRelRec@{i j k} l).

  Definition LRbuild@{i j k l} {Γ l A B s tmeq} :
    LR@{j k l} (LogRelRec@{i j k} l) Γ A B s tmeq -> [ LogRel l | Γ ||- A ≅ B @ s] :=
    fun H => {|
      LRAd.pack := {| LRPack.eqTm := tmeq |} ;
      LRAd.adequate := H |}.

  Definition LRU_@{i j k l} {l Γ A B} (H : [Γ ||-U<l> A ≅ B])
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B @ set ] :=
    LRbuild (LRU (LogRelRec l) H).

  Definition LRPROP_@{i j k l} {l Γ A B} (H : [Γ ||-PROP<l> A ≅ B])
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B @ set ] :=
    LRbuild (LRPROP (LogRelRec l) H).

  Definition LRne_@{i j k l} l {Γ A B s} (neA : [Γ ||-ne A ≅ B @ s])
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B @ s ] :=
    LRbuild (LRne (LogRelRec l) neA).

  Definition LRPi_@{i j k l} l {Γ A B sdom scod} (ΠA : PiRedTyPack@{k} Γ A B sdom scod)
    (ΠAad : PiRedTyAdequate (LR (LogRelRec@{i j k} l)) ΠA)
    : [ LogRel@{i j k l} l | Γ ||- A  ≅ B @ scod] :=
    LRbuild (LRPi (LogRelRec l) ΠA ΠAad).

  Definition LRNat_@{i j k l} l {Γ A B} (NA : [Γ ||-Nat A ≅ B])
    : [LogRel@{i j k l} l | Γ ||- A ≅ B @ set] :=
    LRbuild (LRNat (LogRelRec l) NA).

  Definition LREmpty_@{i j k l} l {Γ A B s} (NA : [Γ ||-Empty A ≅ B @ s])
    : [LogRel@{i j k l} l | Γ ||- A ≅ B @ s] :=
    LRbuild (LREmpty (LogRelRec l) NA).

  Definition LRId_@{i j k l} l {Γ A B s} (IA : IdRedTyPack@{k} Γ s A B)
    (IAad : IdRedTyAdequate (LR (LogRelRec@{i j k} l)) IA)
    : [LogRel@{i j k l} l | Γ ||- A ≅ B @ s] :=
    LRbuild (LRId (LogRelRec l) IA IAad).

  Definition LRSquash_@{i j k l} l {Γ A B} (SA : SquashRedTyPack@{k} Γ A B)
    (SAad : SquashRedTyAdequate (LR (LogRelRec@{i j k} l)) SA)
    : [LogRel@{i j k l} l | Γ ||- A ≅ B @ prop] :=
    LRbuild (LRSquash (LogRelRec l) SA SAad).

  Definition LRBox_@{i j k l} l {Γ A B} (BA : BoxRedTyPack@{k} Γ A B)
    (BAad : BoxRedTyAdequate (LR (LogRelRec@{i j k} l)) BA)
    : [LogRel@{i j k l} l | Γ ||- A ≅ B @ set] :=
    LRbuild (LRBox (LogRelRec l) BA BAad).

End MoreDefs.

(** To be explicit with universe levels use the rhs, e.g
   [ LogRel@{i j k l} l | Γ ||- A ≅ A @ s] or [ LogRel0@{i j k} | Γ ||- A ≅ B @ s ]
 *)
Notation "[ Γ ||-< l > A ≅ B @ s ]" := [ LogRel l | Γ ||- A ≅ B @ s].
Notation "[ Γ ||-< l > A @ s ]" := [ LogRel l | Γ ||- A ≅ A @ s].
Notation "[ Γ ||-< l > t : A | RA ]" := [ LogRel l | Γ ||- t ≅ t : A | RA ].
Notation "[ Γ ||-< l > t ≅ u : A | RA ]" := [ LogRel l | Γ ||- t ≅ u : A | RA ].

(** ** Folding and unfolding lemmas of the logical relation wrt levels *)

Section LogRelRecFoldLemmas.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Lemma redTyRecFwd@{i j k l} {l Γ U0 U1 s0 A B s} (h : URedTy l Γ s0 U0 U1) :
    [LogRelRec@{j k l} l (URedTy.level h) (URedTy.lt h) | Γ ||- A ≅ B @ s] ->
    [LogRel@{i j k l} (URedTy.level h) | Γ ||- A ≅ B @ s].
  Proof.
    destruct h as [? lt]; cbn.
    pattern level, l , lt.
    (* Employ using to specify the universe level l instead of generating a fresh one *)
    induction lt using TypeLevelLt_rect@{l}.
    cbn. easy.
  Defined.

  Lemma redTyRecBwd@{i j k l} {l Γ U0 U1 s0 A B s} (h : URedTy l Γ s0 U0 U1) :
    [LogRel@{i j k l} (URedTy.level h) | Γ ||- A ≅ B @ s] ->
    [LogRelRec@{j k l} l (URedTy.level h) (URedTy.lt h) | Γ ||- A ≅ B @ s].
  Proof.
    destruct h as [? lt]; cbn.
    (* Employ using to specify the universe level l instead of generating a fresh one *)
    pattern level, l , lt; induction lt using TypeLevelLt_rect@{l}.
    cbn. easy.
  Defined.

  Lemma redTmRecFwd@{i j k l} {l Γ U0 U1 s0 A B s t u} (h : URedTy l Γ s0 U0 U1)
    (RAB : [LogRelRec@{j k l} l (URedTy.level h) (URedTy.lt h) | Γ ||- A ≅ B @ s]) :
    [RAB | _ ||- t ≅ u : _ @ _] -> [redTyRecFwd@{i j k l} h RAB | _ ||- t ≅ u : _ @ _].
  Proof.
    destruct h as [? []]; now cbn.
  Defined.

  Lemma redTmRecBwd@{i j k l} {l Γ U0 U1 s0 A B s t u} (h : URedTy l Γ s0 U0 U1)
    (RAB : [LogRel@{i j k l} (URedTy.level h) | Γ ||- A ≅ B @ s]) :
    [RAB | _ ||- t ≅ u : _ @ _] -> [redTyRecBwd h RAB | _ ||- t ≅ u : _ @ _].
  Proof.
    destruct h as [? []]; now cbn.
  Qed.

End LogRelRecFoldLemmas.
