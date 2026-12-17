(** * LogRel.LogicalRelation.Definition.Poly : Definition of the logical relation for polynomial *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of a polynomial A,, B  *)

Module PolyRedPack.

  (* A polynomial is a pair (shp, pos) of a type of shapes [Γ |- shp] and
    a dependent type of positions [Γ |- pos] *)
  (* This should be used as a common entry for Π, Σ, W and M types *)

  Record PolyRedPack@{i} `{ta : tag}
    `{WfContext ta} `{WfType ta} `{ConvType ta}
    {Γ : context} {shp shp' pos pos' : term} {sdom scod : sort}
  : Type (* @ max(Set, i+1) *) := {
    shpRed {Δ} (ρ : Δ ≤ Γ) : [ |- Δ ] -> LRPack@{i} Δ shp⟨ρ⟩ shp'⟨ρ⟩ sdom;
    posRed {Δ} {a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
        [ (shpRed ρ h) |  Δ ||- a ≅ b : shp⟨ρ⟩ ≅ shp'⟨ρ⟩ @ sdom] ->
        LRPack@{i} Δ (pos[a .: (ρ >> tRel)]) (pos'[b .: (ρ >> tRel)]) scod;
  }.

  Arguments PolyRedPack {_ _ _ _}.

  (** We separate the recursive "data", ie the fact that we have reducibility data (an LRPack)
  for the domain and codomain, and the fact that these are in the graph of the logical relation.
  This is crucial for Coq to accept the definition, because it makes the nesting simple enough
  to be accepted. We later on show an induction principle that does not have this separation to
  make reasoning easier. *)
  Record PolyRedPackAdequate@{i j} `{ta : tag}
    `{WfContext ta} `{WfType ta} `{ConvType ta} {shp shp' pos pos' : term} {sdom scod}
    {Γ : context} {R : RedRel@{i j}}  {PA : PolyRedPack@{i} Γ shp shp' pos pos' sdom scod}
  : Type@{j} := {
    shpAd {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) : LRPackAdequate@{i j} R (PA.(shpRed) ρ h);
    posAd {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) (ha : [ PA.(shpRed) ρ h | Δ ||- a ≅ b : shp⟨ρ⟩ @ _])
      : LRPackAdequate@{i j} R (PA.(posRed) ρ h ha);
  }.

  Arguments PolyRedPackAdequate {_ _ _ _ _ _ _ _ _ _ _}.

End PolyRedPack.

Export PolyRedPack(PolyRedPack, Build_PolyRedPack, PolyRedPackAdequate, Build_PolyRedPackAdequate).


Module ParamRedTyPack.

  Record ParamTy {T : term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A dom cod : term} {sdom scod : sort} := {
      red : [Γ |- A :⤳*: T dom cod @ scod];
      domTy : [Γ |- dom @ sdom] ;
      codTy : [Γ,, dom @ sdom |- cod @ scod] ;
  }.

  Arguments ParamTy {_ _ _ _ _ _}.

  Definition whred {T : term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A dom cod : term} {sdom scod} :
    (forall a b, isType (T a b)) ->
    ParamTy (T:=T) Γ A dom cod sdom scod -> [Γ |- A ↘ @ scod ].
  Proof. intros h []; econstructor; tea; apply h. Defined.

  Record ParamRedTyPack {T : term -> term -> term}
    `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} {sdom scod}
  : Type := {
    domL : term ;
    domR : term ;
    codL : term ;
    codR : term ;
    redL : ParamTy (T:=T) Γ A domL codL sdom scod ;
    redR : ParamTy (T:=T) Γ B domR codR sdom scod ;
    eqdom : [Γ |- domL ≅ domR @ sdom];
    eq : [Γ |- T domL codL ≅ T domR codR @ scod];

    polyRed : PolyRedPack Γ domL domR codL codR sdom scod;
  }.


  Arguments ParamRedTyPack {_ _ _ _ _ _}.

  Definition outTy {T : term -> term -> term}
    `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} {sdom scod} (PA : ParamRedTyPack (T:=T) Γ A B sdom scod) :=
    T PA.(domL) PA.(codL).

  Arguments outTy {_ _ _ _ _ _ _ _ _ _ _} _ /.

  Definition whredL0 {T : term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} {sdom scod} :
    (forall a b, isType (T a b)) ->
    ParamRedTyPack (T:=T) Γ A B sdom scod -> [Γ |- A ↘ @ scod ].
  Proof. intros h []; now eapply whred. Defined.

  Definition whredR0 {T : term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} {sdom scod} :
    (forall a b, isType (T a b)) ->
    ParamRedTyPack (T:=T) Γ A B sdom scod -> [Γ |- B ↘ @ scod ].
  Proof. intros h []; now eapply whred. Defined.

End ParamRedTyPack.

Export ParamRedTyPack(ParamRedTyPack, Build_ParamRedTyPack, outTy).
Coercion ParamRedTyPack.polyRed : ParamRedTyPack >-> PolyRedPack.
