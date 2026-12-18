(** * LogRel.LogicalRelation.Definition.Helper: Auxilliary definitions and rebundling of structures from the logical relation *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Ne Universe Poly Pi Sig Nat Empty Id Squash Box Def.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Lemma instKripke `{GenericTypingProperties} {Γ A B l s} (wfΓ : [|-Γ])
  (h : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ B⟨ρ⟩ @ s]) : [Γ ||-<l> A ≅ B @ s].
Proof.
  specialize (h Γ wk_id wfΓ); now rewrite 2!wk_id_ren_on in h.
Qed.

(** ** Rebundling reducibility of Polynomial *)

(** The definition of reducibility of product types in the logical relation, which separates
the "adequacy" part is not nice to work with. Here we relate it to the more natural one,
which lets us later on define an induction principle that does not show the separation at all. *)

Module PolyRed.

Section PolyRed.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}
    {Γ : context} {l : TypeLevel} {shp shp' pos pos' : term} {sdom scod : sort}.

  Record PolyRed@{i j k l} : Type@{l} :=
    {
      shpRed [Δ] (ρ : Δ ≤ Γ) : [ |- Δ ] -> [ LogRel@{i j k l} l | Δ ||- shp⟨ρ⟩ ≅ shp'⟨ρ⟩ @ sdom ] ;
      posRed [Δ a b] (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
          [ (shpRed ρ h) |  Δ ||- a ≅ b : shp⟨ρ⟩ @ _] ->
          [ LogRel@{i j k l} l | Δ ||- pos[a .: (ρ >> tRel)] ≅ pos'[b .: (ρ >> tRel)] @ scod] ;
    }.

  Definition from@{i j k l} {PA : PolyRedPack@{k} Γ shp shp' pos pos' sdom scod}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : PolyRed@{i j k l}.
  Proof.
    unshelve econstructor; intros.
    - econstructor; unshelve eapply (PolyRedPack.shpAd PAad); tea.
    - econstructor; unshelve eapply (PolyRedPack.posAd PAad); tea.
  Defined.

  Definition toPack@{i j k l} (PA : PolyRed@{i j k l}) : PolyRedPack@{k} Γ shp shp' pos pos' sdom scod.
  Proof.
    unshelve econstructor.
    - now eapply shpRed.
    - intros; now eapply posRed.
  Defined.

  Definition toAd@{i j k l} (PA : PolyRed@{i j k l}) : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) (toPack PA).
  Proof.
    unshelve econstructor; intros.
    - eapply LRAd.adequate; eapply posRed.
    - eapply LRAd.adequate; eapply shpRed.
  Defined.

  Lemma eta@{i j k l} (PA : PolyRed@{i j k l}) : from (toAd PA) = PA.
  Proof. destruct PA; reflexivity. Qed.

  Lemma beta_pack@{i j k l} {PA : PolyRedPack@{k} Γ shp shp' pos pos' sdom scod}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toPack (from PAad) = PA.
  Proof. destruct PA, PAad; reflexivity. Qed.

  Lemma beta_ad@{i j k l} {PA : PolyRedPack@{k} Γ shp shp' pos pos' sdom scod}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toAd (from PAad) = PAad.
  Proof. destruct PA, PAad; reflexivity. Qed.

End PolyRed.

Arguments PolyRed : clear implicits.
Arguments PolyRed {_ _ _ _ _ _ _ _ _} _ _ _ _ _ _ _ _.

End PolyRed.

Export PolyRed(PolyRed,Build_PolyRed).
Coercion PolyRed.toPack : PolyRed >-> PolyRedPack.

Module ParamRedTy.
Section ParamRedTy.
  Context {T : term -> term -> term} `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}
    {Γ : context} {l : TypeLevel} {A B : term} {sdom scod : sort}.

  Record ParamRedTy@{i j k l} : Type@{l} :=
    {
      domL : term ;
      domR : term ;
      codL : term ;
      codR : term ;
      redL : ParamRedTyPack.ParamTy (T:=T) Γ A domL codL sdom scod ;
      redR : ParamRedTyPack.ParamTy (T:=T) Γ B domR codR sdom scod ;
      eqdom : [Γ |- domL ≅ domR @ sdom];
      eq : [Γ |- T domL codL ≅ T domR codR @ scod] ;
      polyRed :> PolyRed@{i j k l} Γ l domL domR codL codR sdom scod
    }.

  Definition from@{i j k l} {PA : ParamRedTyPack@{k} (T:=T) Γ A B sdom scod}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA) :
    ParamRedTy@{i j k l}.
  Proof.
    exists (ParamRedTyPack.domL PA) (ParamRedTyPack.domR PA)
      (ParamRedTyPack.codL PA) (ParamRedTyPack.codR PA).
    - eapply ParamRedTyPack.redL.
    - eapply ParamRedTyPack.redR.
    - eapply ParamRedTyPack.eqdom.
    - eapply ParamRedTyPack.eq.
    - now eapply PolyRed.from.
  Defined.

  Definition toPack@{i j k l} (PA : ParamRedTy@{i j k l}) :
    ParamRedTyPack@{k} (T:=T) Γ A B sdom scod.
  Proof.
    exists (domL PA) (domR PA) (codL PA) (codR PA).
    - now eapply redL.
    - now eapply redR.
    - apply eqdom.
    - now eapply eq.
    - exact (PolyRed.toPack PA).
  Defined.

  Definition toAd@{i j k l} (PA : ParamRedTy@{i j k l}) :
    PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) (toPack PA) :=
    PolyRed.toAd PA.

  Lemma eta@{i j k l} (PA : ParamRedTy@{i j k l}) : from (toAd PA) = PA.
  Proof. destruct PA; reflexivity. Qed.

  Lemma beta_pack@{i j k l} {PA : ParamRedTyPack@{k} (T:=T) Γ A B sdom scod}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toPack (from PAad) = PA.
  Proof. destruct PA, PAad; reflexivity. Qed.

  Lemma beta_ad@{i j k l} {PA : ParamRedTyPack@{k} (T:=T) Γ A B sdom scod}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toAd (from PAad) = PAad.
  Proof. destruct PA, PAad; reflexivity. Qed.

  Definition outTyL (PA : ParamRedTy)  := ParamRedTyPack.outTy (toPack PA).
  Definition outTyR (PA : ParamRedTy)  := T PA.(domR) PA.(codR).

End ParamRedTy.

Arguments ParamRedTy : clear implicits.
Arguments ParamRedTy _ {_ _ _ _ _ _ _ _ _}.

End ParamRedTy.

(** ** Rebundling reducibility of product and sigma types *)

Export ParamRedTy(ParamRedTy, Build_ParamRedTy, outTyL, outTyR).
Coercion ParamRedTy.polyRed : ParamRedTy >-> PolyRed.
Coercion ParamRedTy.toPack : ParamRedTy >-> ParamRedTyPack.
Arguments outTyL _ /.
Arguments outTyR _ /.

Section EvenMoreDefs.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Definition PiRedTy@{i j k l} Γ l A B sdom scod := ParamRedTy@{i j k l} (fun dom cod => tProd dom sdom cod) Γ l A B sdom scod.
  Definition SigRedTy@{i j k l} Γ l A B := ParamRedTy@{i j k l} tSig Γ l A B set set.

  Definition LRPi'@{i j k l} {l Γ A B sdom scod} (ΠA : PiRedTy@{i j k l} Γ l A B sdom scod)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B @ scod ] :=
    LRbuild (LRPi (LogRelRec l) _ (ParamRedTy.toAd ΠA)).

  Definition LRSig' @{i j k l} {l Γ A B} (ΠA : SigRedTy@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B @ set] :=
    LRbuild (LRSig (LogRelRec l) _ (ParamRedTy.toAd ΠA)).

End EvenMoreDefs.

(** The sorts are respectively those of the domain and of the codomain. *)
Notation "[ Γ ||-Π< l > A ≅ B @ sdom , scod ]" := (PiRedTy Γ l A B sdom scod) (at level 0, Γ, l, A, B, sdom, scod at level 50).
Notation "[ Γ ||-Σ< l > A ≅ B ]" := (SigRedTy Γ l A B) (at level 0, Γ, l, A, B at level 50).
Notation "[ Γ ||-Π t ≅ u : A | ΠA ]" := (PiRedTmEq (Γ:=Γ) (A:=A) t u (ParamRedTy.toPack ΠA)).
Notation "[ Γ ||-Σ t ≅ u : A | ΣA ]" := (SigRedTmEq (Γ:=Γ) (A:=A) t u (ParamRedTy.toPack ΣA)).

Module PiRedTy.
  Include ParamRedTyPack.

  Section PiRedTy.
  Context `{GenericTypingProperties}.
  Definition whredL  {l Γ A B sdom scod} : PiRedTy Γ l A B sdom scod -> [Γ |- A ↘ @ scod ] :=
    ParamRedTyPack.whredL0 (T:=fun dom cod => tProd dom sdom cod) ltac:(intros; constructor).
  Definition whredR  {l Γ A B sdom scod} : PiRedTy Γ l A B sdom scod -> [Γ |- B ↘ @ scod ] :=
    ParamRedTyPack.whredR0 (T:=fun dom cod => tProd dom sdom cod) ltac:(intros; constructor).
  Definition wf_outTyL {l Γ A B sdom scod} (ΠA : PiRedTy Γ l A B sdom scod) : [Γ |- outTyL ΠA @ scod] :=
    tyr_wf_r (ParamRedTyPack.red (ParamRedTy.redL (T:=fun dom cod => tProd dom sdom cod) ΠA)).
  End PiRedTy.
End PiRedTy.

#[program]
Instance PiRedTyWhRed `{GenericTypingProperties} {Γ l sdom scod} : WhRedTyRel Γ scod (fun A B => PiRedTy Γ l A B sdom scod) :=
  {| whredtyL := fun A B RAB => PiRedTy.whredL RAB ;
     whredtyR := fun A B RAB => PiRedTy.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

Instance PiRedTmWhRed `{GenericTypingProperties} {Γ l A B sdom scod} (ΠA : [Γ ||-Π<l> A ≅ B @ sdom, scod])
  : WhRedTm Γ scod (outTyL ΠA) (PiRedTm ΠA) := fun t Rt => PiRedTmEq.whred Rt.

#[program]
Instance PiRedTmWhRedRel `{GenericTypingProperties} {Γ l A B sdom scod} (ΠA : [Γ ||-Π<l> A ≅ B @ sdom, scod])
  : WhRedTmRel Γ scod (outTyL ΠA) (PiRedTmEq ΠA) :=
  {| whredtmL := fun t u Rtu => PiRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => PiRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

Module SigRedTy.
  Include ParamRedTyPack.

  Section SigRedTy.
  Context `{GenericTypingProperties}.
  Definition whredL  {l Γ A B} : SigRedTy Γ l A B -> [Γ |- A ↘ @ set ] :=
    ParamRedTyPack.whredL0 (T:=tSig) ltac:(intros; constructor).
  Definition whredR  {l Γ A B} : SigRedTy Γ l A B -> [Γ |- B ↘ @ set ] :=
    ParamRedTyPack.whredR0 (T:=tSig) ltac:(intros; constructor).
  End SigRedTy.
End SigRedTy.

#[program]
Instance SigRedTyWhRed `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ set (SigRedTy Γ l) :=
  {| whredtyL := fun A B RAB => SigRedTy.whredL RAB ;
     whredtyR := fun A B RAB => SigRedTy.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

Instance SigRedTmWhRed `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Σ<l> A ≅ B])
  : WhRedTm Γ set (outTyL ΠA) (SigRedTm ΠA) := fun t Rt => SigRedTmEq.whred Rt.

#[program]
Instance SigRedTmWhRedRel `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Σ<l> A ≅ B])
  : WhRedTmRel Γ set (outTyL ΠA) (SigRedTmEq ΠA) :=
  {| whredtmL := fun t u Rtu => SigRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => SigRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.


Module IdRedTy.
Section IdRedTy.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Record IdRedTy@{i j k l} {Γ : context} {l} {s : sort} {A B : term}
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
    tyRed : [ LogRel@{i j k l} l | Γ ||- tyL ≅ tyR @ set ] ;
    lhsRed : [ tyRed | Γ ||- lhsL ≅ lhsR : _ @ _ ] ;
    rhsRed : [ tyRed | Γ ||- rhsL ≅ rhsR : _ @ _ ] ;
    (* Bake in PER property for reducible conversion at ty  to cut dependency cycles *)
    tyPER : PER tyRed.(LRPack.eqTm) ;
  }.



  Definition from@{i j k l} {Γ l s A B} {IA : IdRedTyPack@{k} Γ s A B} (IAad : IdRedTyAdequate@{k l} (LogRel@{i j k l} l) IA)
    : @IdRedTy@{i j k l} Γ l s A B.
  Proof.
    unshelve econstructor; try (exact IA.(IdRedTyPack.redL) + exact IA.(IdRedTyPack.redR)).
    - econstructor; apply IAad.
    - exact IA.(IdRedTyPack.eq).
    - exact IA.(IdRedTyPack.lhsRed).
    - exact IA.(IdRedTyPack.rhsRed).
    - exact IA.(IdRedTyPack.tyPER).
  Defined.

  Definition toPack@{i j k l} {Γ l s A B} (IA : @IdRedTy@{i j k l} Γ l s A B) : IdRedTyPack@{k} Γ s A B.
  Proof.
    unshelve econstructor; try (exact IA.(IdRedTy.redL) + exact IA.(IdRedTy.redR)).
    - apply IA.(tyRed).
    - exact IA.(eq).
    - exact IA.(lhsRed).
    - exact IA.(rhsRed).
    - exact IA.(IdRedTy.tyPER).
  Defined.

  Definition to@{i j k l} {Γ l s A B} (IA : @IdRedTy@{i j k l} Γ l s A B) : IdRedTyAdequate@{k l} (LogRel@{i j k l} l) (toPack IA).
  Proof.
    econstructor; apply IA.(tyRed).
  Defined.

  Lemma beta_pack@{i j k l} {Γ l s A B} {IA : IdRedTyPack@{k} Γ s A B} (IAad : IdRedTyAdequate@{k l} (LogRel@{i j k l} l) IA) :
    toPack (from IAad) = IA.
  Proof. reflexivity. Qed.

  Lemma beta_ad@{i j k l} {Γ l s A B} {IA : IdRedTyPack@{k} Γ s A B} (IAad : IdRedTyAdequate@{k l} (LogRel@{i j k l} l) IA) :
    to (from IAad) = IAad.
  Proof. reflexivity. Qed.

  Lemma eta@{i j k l} {Γ l s A B} (IA : @IdRedTy@{i j k l} Γ l s A B) : from  (to IA) = IA.
  Proof. reflexivity. Qed.

  Definition IdRedTmEq {Γ l s A B} (IA : @IdRedTy Γ l s A B) := IdRedTmEq (toPack IA).
  Definition IdPropEq {Γ l s A B} (IA : @IdRedTy Γ l s A B) := IdPropEq (toPack IA).

  Definition LRId'@{i j k l} {l Γ s A B} (IA : @IdRedTy@{i j k l} Γ l s A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B @ s] :=
    LRbuild (LRId (LogRelRec l) _ (to IA)).
End IdRedTy.

Arguments IdRedTy {_ _ _ _ _ _ _ _ _}.

  Definition whredL `{GenericTypingProperties} {l Γ s A B} : IdRedTy Γ l s A B -> [Γ |- A ↘ @ s ].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition whredR `{GenericTypingProperties} {l Γ s A B} : IdRedTy Γ l s A B -> [Γ |- B ↘ @ s ].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition outTy `{GenericTypingProperties} {l Γ s A B} (IA : IdRedTy Γ l s A B) := IdRedTyPack.outTy (toPack IA).

End IdRedTy.

Export IdRedTy(IdRedTy, Build_IdRedTy,IdRedTmEq,IdPropEq,LRId').
Arguments IdRedTy.outTy _ /.

Notation "[ Γ ||-Id< l > A ≅ B @ s ]" := (IdRedTy Γ l s A B) (at level 0, Γ, l, s, A, B at level 50).
Notation "[ Γ ||-Id< l > t : A | RA ]" := (IdRedTmEq (Γ:=Γ) (l:=l) (A:=A) RA t t) (at level 0, Γ, l, t, A, RA at level 50).
Notation "[ Γ ||-Id< l > t ≅ u : A | RA ]" := (IdRedTmEq (Γ:=Γ) (l:=l) (A:=A) RA t u) (at level 0, Γ, l, t, u, A, RA at level 50).

#[program]
Instance IdRedTyWhRed `{GenericTypingProperties} {Γ l s} : WhRedTyRel Γ s (IdRedTy Γ l s) :=
  {| whredtyL := fun A B RAB => IdRedTy.whredL RAB ;
     whredtyR := fun A B RAB => IdRedTy.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

#[program]
Instance IdRedTmWhRedRel `{GenericTypingProperties} {Γ l s A B} (IA : [Γ ||-Id<l> A ≅ B @ s])
  : WhRedTmRel Γ s (IdRedTy.outTy IA) (IdRedTmEq IA) :=
  {| whredtmL := fun t u Rtu => IdRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => IdRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

Module SquashRedTy.
Section SquashRedTy.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Record SquashRedTy@{i j k l} {Γ : context} {l} {A B : term} : Type :=
  {
    tyL : term ;
    tyR : term ;
    redL : [Γ |- A :⤳*: tSquash tyL @ prop] ;
    redR : [Γ |- B :⤳*: tSquash tyR @ prop] ;
    eq : [Γ |- tSquash tyL ≅ tSquash tyR @ prop] ;
    tyRed : [ LogRel@{i j k l} l | Γ ||- tyL ≅ tyR @ set ] ;
  }.

  Definition from@{i j k l} {Γ l A B} {SA : SquashRedTyPack@{k} Γ A B} (SAad : SquashRedTyAdequate@{k l} (LogRel@{i j k l} l) SA)
    : @SquashRedTy@{i j k l} Γ l A B.
  Proof.
    unshelve econstructor; try (exact SA.(SquashRedTyPack.redL) + exact SA.(SquashRedTyPack.redR)).
    - exact SA.(SquashRedTyPack.eq).
    - econstructor; apply SAad.
  Defined.

  Definition toPack@{i j k l} {Γ l A B} (SA : @SquashRedTy@{i j k l} Γ l A B) : SquashRedTyPack@{k} Γ A B.
  Proof.
    unshelve econstructor; try (exact SA.(SquashRedTy.redL) + exact SA.(SquashRedTy.redR)).
    - exact SA.(eq).
    - apply SA.(tyRed).
  Defined.

  Definition to@{i j k l} {Γ l A B} (SA : @SquashRedTy@{i j k l} Γ l A B) : SquashRedTyAdequate@{k l} (LogRel@{i j k l} l) (toPack SA).
  Proof.
    econstructor; apply SA.(tyRed).
  Defined.

  Definition SquashRedTmEq {Γ l A B} (SA : @SquashRedTy Γ l A B) := SquashRedTmEq (toPack SA).
  Definition SquashProp {Γ l A B} (SA : @SquashRedTy Γ l A B) := SquashProp (toPack SA).

  Definition LRSquash'@{i j k l} {l Γ A B} (SA : @SquashRedTy@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B @ prop] :=
    LRbuild (LRSquash (LogRelRec l) _ (to SA)).
End SquashRedTy.

Arguments SquashRedTy {_ _ _ _ _ _ _ _ _}.

  Definition whredL `{GenericTypingProperties} {l Γ A B} : SquashRedTy Γ l A B -> [Γ |- A ↘ @ prop ].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition whredR `{GenericTypingProperties} {l Γ A B} : SquashRedTy Γ l A B -> [Γ |- B ↘ @ prop ].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition outTy `{GenericTypingProperties} {l Γ A B} (SA : SquashRedTy Γ l A B) := SquashRedTyPack.outTy (toPack SA).

End SquashRedTy.

Export SquashRedTy(SquashRedTy, Build_SquashRedTy,SquashRedTmEq,SquashProp,LRSquash').
Arguments SquashRedTy.outTy {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _ /.

Notation "[ Γ ||-Squash< l > A ≅ B ]" := (SquashRedTy Γ l A B) (at level 0, Γ, l, A, B at level 50).

#[program]
Instance SquashRedTyWhRed `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ prop (SquashRedTy Γ l) :=
  {| whredtyL := fun A B RAB => SquashRedTy.whredL RAB ;
     whredtyR := fun A B RAB => SquashRedTy.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

#[program]
Instance SquashRedTmWhRedRel `{GenericTypingProperties} {Γ l A B} (SA : [Γ ||-Squash<l> A ≅ B])
  : WhRedTmRel Γ prop (SquashRedTy.outTy SA) (SquashRedTmEq SA) :=
  {| whredtmL := fun t u Rtu => SquashRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => SquashRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

Module BoxRedTy.
Section BoxRedTy.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Record BoxRedTy@{i j k l} {Γ : context} {l} {A B : term} : Type :=
  {
    tyL : term ;
    tyR : term ;
    redL : [Γ |- A :⤳*: tBox tyL @ set] ;
    redR : [Γ |- B :⤳*: tBox tyR @ set] ;
    eq : [Γ |- tBox tyL ≅ tBox tyR @ set] ;
    tyRed : [ LogRel@{i j k l} l | Γ ||- tyL ≅ tyR @ prop ] ;
  }.

  Definition from@{i j k l} {Γ l A B} {BA : BoxRedTyPack@{k} Γ A B} (BAad : BoxRedTyAdequate@{k l} (LogRel@{i j k l} l) BA)
    : @BoxRedTy@{i j k l} Γ l A B.
  Proof.
    unshelve econstructor; try (exact BA.(BoxRedTyPack.redL) + exact BA.(BoxRedTyPack.redR)).
    - exact BA.(BoxRedTyPack.eq).
    - econstructor; apply BAad.
  Defined.

  Definition toPack@{i j k l} {Γ l A B} (BA : @BoxRedTy@{i j k l} Γ l A B) : BoxRedTyPack@{k} Γ A B.
  Proof.
    unshelve econstructor; try (exact BA.(BoxRedTy.redL) + exact BA.(BoxRedTy.redR)).
    - exact BA.(eq).
    - apply BA.(tyRed).
  Defined.

  Definition to@{i j k l} {Γ l A B} (BA : @BoxRedTy@{i j k l} Γ l A B) : BoxRedTyAdequate@{k l} (LogRel@{i j k l} l) (toPack BA).
  Proof.
    econstructor; apply BA.(tyRed).
  Defined.

  Definition BoxRedTmEq {Γ l A B} (BA : @BoxRedTy Γ l A B) := BoxRedTmEq (toPack BA).
  Definition BoxPropEq {Γ l A B} (BA : @BoxRedTy Γ l A B) := BoxPropEq (toPack BA).

  Definition LRBox'@{i j k l} {l Γ A B} (BA : @BoxRedTy@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B @ set] :=
    LRbuild (LRBox (LogRelRec l) _ (to BA)).
End BoxRedTy.

Arguments BoxRedTy {_ _ _ _ _ _ _ _ _}.

  Definition whredL `{GenericTypingProperties} {l Γ A B} : BoxRedTy Γ l A B -> [Γ |- A ↘ @ set ].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition whredR `{GenericTypingProperties} {l Γ A B} : BoxRedTy Γ l A B -> [Γ |- B ↘ @ set ].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition outTy `{GenericTypingProperties} {l Γ A B} (BA : BoxRedTy Γ l A B) := BoxRedTyPack.outTy (toPack BA).

End BoxRedTy.

Export BoxRedTy(BoxRedTy, Build_BoxRedTy,BoxRedTmEq,BoxPropEq,LRBox').
Arguments BoxRedTy.outTy {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _ /.

Notation "[ Γ ||-Box< l > A ≅ B ]" := (BoxRedTy Γ l A B) (at level 0, Γ, l, A, B at level 50).

#[program]
Instance BoxRedTyWhRed `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ set (BoxRedTy Γ l) :=
  {| whredtyL := fun A B RAB => BoxRedTy.whredL RAB ;
     whredtyR := fun A B RAB => BoxRedTy.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

#[program]
Instance BoxRedTmWhRedRel `{GenericTypingProperties} {Γ l A B} (BA : [Γ ||-Box<l> A ≅ B])
  : WhRedTmRel Γ set (BoxRedTy.outTy BA) (BoxRedTmEq BA) :=
  {| whredtmL := fun t u Rtu => BoxRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => BoxRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

#[program]
Instance URedTmEqWhRedRel  `{GenericTypingProperties} {Γ l A B} (UA : [Γ ||-U<l> A ≅ B])
  : WhRedTmRel Γ set U (URedTmEq (LogRelRec l) Γ _ _ UA) :=
  {| whredtmL := fun t u Rtu => URedTm.whredL Rtu ;
     whredtmR := fun t u Rtu => URedTm.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

#[program]
Instance PROPRedTmEqWhRedRel  `{GenericTypingProperties} {Γ l A B} (PA : [Γ ||-PROP<l> A ≅ B])
  : WhRedTmRel Γ set PROP (PROPRedTmEq (LogRelRec l) Γ _ _ PA) :=
  {| whredtmL := fun t u Rtu => PROPRedTm.whredL Rtu ;
     whredtmR := fun t u Rtu => PROPRedTm.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.
