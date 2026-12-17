(** * LogRel.LogicalRelation.Definition.Pi : Definition of the logical relation for dependent products *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Poly.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Reducibility of product types *)

Definition PiRedTyPack `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    (Γ : context) (A B : term) (sdom scod : sort) :=
  ParamRedTyPack (T:=fun dom cod => tProd dom sdom cod) Γ A B sdom scod.

Definition PiRedTyAdequate@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} {sdom scod : sort} (R : RedRel@{i j}) (ΠA : PiRedTyPack@{i} Γ A B sdom scod)
  : Type@{j} := PolyRedPackAdequate R ΠA.

Module PiRedTyPack := ParamRedTyPack.

Inductive isLRFun `{ta : tag} `{WfContext ta}
  `{WfType ta} `{ConvType ta} `{RedType ta} `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta}
  {Γ : context} {A B : term} {sdom scod : sort} (ΠA : PiRedTyPack Γ A B sdom scod) : term -> Type :=
| LamLRFun : forall A' t : term,
    [Γ |- A' @ sdom] ->
    [Γ |-  ΠA.(PiRedTyPack.domL) ≅ A' @ sdom] ->
    (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (ha : [ ΠA.(PolyRedPack.shpRed) ρ h | Δ ||- a ≅ b : ΠA.(PiRedTyPack.domL)⟨ρ⟩ @ _ ]),
      [ΠA.(PolyRedPack.posRed) ρ h ha | Δ ||- t[a .: (ρ >> tRel)] ≅ t[b .: (ρ >> tRel)] : ΠA.(PiRedTyPack.codL)[a .: (ρ >> tRel)] @ _]) ->
  isLRFun ΠA (tLambda A' sdom t)
| NeLRFun : forall f : term, [Γ |- f ~ f : PiRedTyPack.outTy ΠA @ scod] -> isLRFun ΠA f.

Module PiRedTmEq.

  Import PiRedTyPack.

  Definition appRed `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ A B sdom scod} (ΠA : PiRedTyPack Γ A B sdom scod) (nfL nfR : term) Δ a b :=
    forall (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (hab : [ΠA.(PolyRedPack.shpRed) ρ h | Δ ||- a ≅ b : ΠA.(domL)⟨ρ⟩ @ _ ] ),
      [ ΠA.(PolyRedPack.posRed) ρ h hab | Δ ||- tApp nfL⟨ρ⟩ a sdom ≅ tApp nfR⟨ρ⟩ b sdom : _ @ _ ].

  Arguments appRed /.

  Record PiRedTm `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {A B sdom scod} {ΠA : PiRedTyPack Γ A B sdom scod} {t : term}
  : Type := {
    nf : term;
    red : [ Γ |- t :⤳*: nf : outTy ΠA @ scod ];
    isfun : isLRFun ΠA nf;
  }.

  Arguments PiRedTm {_ _ _ _ _ _ _ _ _ _ _ _ _ _}.

  Definition whred `{GenericTypingProperties}
    {Γ : context} {A B sdom scod} {ΠA : PiRedTyPack Γ A B sdom scod} {t : term} :
    PiRedTm ΠA t -> [Γ |- t ↘  outTy ΠA @ scod].
  Proof.
    intros [?? isfun]; econstructor; tea; destruct isfun.
    1: gtyping.
    intros _; constructor; now eapply convneu_whne.
  Defined.

  Record PiRedTmEq `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {A B : term} {sdom scod} {ΠA : PiRedTyPack Γ A B sdom scod} {t u : term}
  : Type := {
    redL : PiRedTm ΠA t ;
    redR : PiRedTm ΠA u ;
    eq : [ Γ |- redL.(nf) ≅ redR.(nf) : outTy ΠA @ scod ];
    eqApp {Δ a b} : appRed ΠA redL.(nf) redR.(nf) Δ a b;
  }.

  Arguments PiRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _.

  Definition whredL `{GenericTypingProperties}
    {Γ : context} {A B sdom scod} {ΠA : PiRedTyPack Γ A B sdom scod} {t u : term} :
    PiRedTmEq ΠA t u -> [Γ |- t ↘  outTy ΠA @ scod].
  Proof. intros []; now eapply whred. Defined.

  Definition whredR `{GenericTypingProperties}
    {Γ : context} {A B sdom scod} {ΠA : PiRedTyPack Γ A B sdom scod} {t u : term} :
    PiRedTmEq ΠA t u -> [Γ |- u ↘  outTy ΠA @ scod].
  Proof. intros []; now eapply whred. Defined.

End PiRedTmEq.

Export PiRedTmEq(PiRedTm,Build_PiRedTm,PiRedTmEq,Build_PiRedTmEq).
