(** * LogRel.LogicalRelation.Irrelevance: symmetry and irrelevance of the logical relation. *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Induction Escape Irrelevance.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.


Section Symmetry.
  Context `{GenericTypingProperties}.

  Section SymLemmas.

  Universe i j k l v.

  Notation "A <≈> B" := (prod@{v v} (A -> B) (B -> A)) (at level 90).

  Record sym {Γ l s A B} {R : [LogRel@{i j k l} l | Γ ||- A ≅ B @ s]} :=
    { symRed : [LogRel@{i j k l} l | Γ ||- B ≅ A @ s] ;
      symRedTm : forall {t u}, [Γ ||-<l> t ≅ u : _ | symRed] <≈> [Γ ||-<l> u ≅ t : _ | R] }.

  Arguments sym : clear implicits.
  Arguments sym {_ _ _ _ _}.

  Definition symPoly {Γ l A A' B B' sdom scod} (ΠA : PolyRed Γ l A A' B B' sdom scod)
    (ihdom: forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]), sym (PolyRed.shpRed ΠA ρ h))
    (ihcod: forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
      (ha : [PolyRed.shpRed ΠA ρ h | Δ ||- a ≅ b : _ @ _]), sym (PolyRed.posRed ΠA ρ h ha))
      : PolyRed Γ l A' A B' B sdom scod.
  Proof.
    unshelve econstructor.
    * intros; now unshelve eapply symRed, ihdom.
    * intros; (unshelve eapply symRed, ihcod); tea.
      now eapply symRedTm.
  Defined.

  Definition symParamRedTy {T Γ l A A' sdom scod} (ΠA : ParamRedTy T Γ l A A' sdom scod)
    (ihdom: forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]), sym (PolyRed.shpRed ΠA ρ h))
    (ihcod: forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
      (ha : [PolyRed.shpRed ΠA ρ h | Δ ||- a ≅ b : _ @ _]), sym (PolyRed.posRed ΠA ρ h ha))
      : ParamRedTy T Γ l A' A sdom scod.
  Proof.
    destruct ΠA; cbn in *; unshelve econstructor.
    5,6: eassumption.
    1,2: now symmetry.
    now eapply symPoly.
  Defined.

  Section SymΠ.
    Context {Γ l A A' sdom scod} (ΠA : [Γ ||-Π<l> A ≅ A' @ sdom, scod])
      (ihdom: forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]), sym (PolyRed.shpRed ΠA ρ h))
      (ihcod: forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
        (ha : [PolyRed.shpRed ΠA ρ h | Δ ||- a ≅ b : _ @ _]), sym (PolyRed.posRed ΠA ρ h ha)).

    Let symΠ := symParamRedTy ΠA ihdom ihcod.

    Definition symIsLRFun {t} : isLRFun ΠA t <≈> isLRFun symΠ t.
    Proof.
      split.
      - intros [???? Rbody|].
        * constructor; tea.
          1: etransitivity; tea; eapply ParamRedTy.eqdom.
          intros; eapply ihcod, Rbody.
        * constructor; eapply convneu_conv; tea; first [exact (ParamRedTy.eq ΠA)|exact (ParamRedTy.eq symΠ)].
      - intros [???? Rbody|].
        * constructor; tea.
          1: etransitivity; tea; eapply ParamRedTy.eqdom.
          intros ? a b ρ h ha.
          unshelve eapply ihcod, irrLR, Rbody; tea.
          now eapply ihdom.
        * constructor; eapply convneu_conv; tea; first [exact (ParamRedTy.eq ΠA)|exact (ParamRedTy.eq symΠ)].
    Qed.

    Definition symPiRedTm {t} : PiRedTm ΠA t <≈> PiRedTm symΠ t.
    Proof.
      split; intros [?? ?%symIsLRFun]; econstructor; tea.
      all: eapply redtmwf_conv; tea; first [exact (ParamRedTy.eq ΠA)|exact (ParamRedTy.eq symΠ)].
    Defined.

    Definition symPiRedTmEq {t u} : PiRedTmEq ΠA t u <≈> PiRedTmEq symΠ u t.
    Proof.
      split; intros []; unshelve econstructor; try now eapply symPiRedTm.
      1,3: cbn; eapply convtm_conv; [now symmetry| first [exact (ParamRedTy.eq ΠA)|exact (ParamRedTy.eq symΠ)]].
      all: cbn; intros; unshelve eapply ihcod, irrLR, eqApp; tea; now eapply ihdom.
    Qed.

    Definition symLRΠ : sym (LRPi' ΠA).
    Proof. exists (LRPi' symΠ); intros; cbn; split; eapply symPiRedTmEq. Qed.
  End SymΠ.


  Lemma symNe {Γ A B s} : [Γ ||-ne A ≅ B @ s] -> [Γ ||-ne B ≅ A @ s].
  Proof.
    intros []; unshelve econstructor.
    3,4: tea.
    now symmetry.
  Defined.

  Lemma symNeNf {Γ t u A s} : [Γ ||-NeNf t ≅ u : A @ s] -> [Γ ||-NeNf u ≅ t : A @ s].
  Proof.
    intros []; econstructor; tea; now symmetry.
  Qed.

  Lemma symNatRedTmEq {Γ} :
    (forall t u, NatRedTmEq Γ t u -> NatRedTmEq Γ u t) ×
    (forall t u, NatPropEq Γ t u -> NatPropEq Γ u t).
  Proof.
    eapply NatRedEqInduction.
    - intros; econstructor; tea; now symmetry.
    - constructor.
    - intros; now constructor.
    - intros; constructor; now eapply symNeNf.
  Qed.


  Section SymΣ.
    Context {Γ l A A'} (ΣA : [Γ ||-Σ<l> A ≅ A'])
      (ihdom: forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]), sym (PolyRed.shpRed ΣA ρ h))
      (ihcod: forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
        (ha : [PolyRed.shpRed ΣA ρ h | Δ ||- a ≅ b : _ @ _]), sym (PolyRed.posRed ΣA ρ h ha)).

    Let symΣ := symParamRedTy ΣA ihdom ihcod.

    Definition symIsLRPair {t} : isLRPair ΣA t <≈> isLRPair symΣ t.
    Proof.
      split.
      - intros [????????? r1 r2|].
        * unshelve eapply PairLRPair; tea.
          2: etransitivity; tea; eapply ParamRedTy.eqdom.
          + intros; now eapply ihdom.
          + etransitivity; tea; erewrite 2!eq_subst_scons.
            symmetry; eapply escapeEq.
            unshelve eapply PolyRed.posRed, r1; gtyping.
          + intros.
            etransitivity; [symmetry|].
            { cbn; unshelve eapply escapeEq, PolyRed.posRed, ihdom, ha. }
            { eapply rtycod, ihdom, ha. }
          + intros; (unshelve now eapply ihcod, irrLR); tea.
        * constructor; eapply convneu_conv; tea; eapply ParamRedTy.eq.
      - intros [????????? r1 r2|].
        * unshelve eapply PairLRPair; tea.
          2: etransitivity; tea; eapply ParamRedTy.eqdom.
          + intros; now eapply ihdom.
          + etransitivity; tea; erewrite 2!eq_subst_scons.
            symmetry; eapply escapeEq.
            unshelve eapply PolyRed.posRed, r1; gtyping.
          + intros.
            etransitivity; [symmetry|].
            { eapply escapeEq, ihcod, ha. }
            { eapply rtycod, ihdom, ha. }
          + intros; (unshelve now eapply ihcod, irrLR); tea.
        * constructor; eapply convneu_conv; tea; eapply ParamRedTy.eq.
    Qed.

    Definition symSigRedTm {t} : SigRedTm ΣA t <≈> SigRedTm symΣ t.
    Proof.
      split; intros [?? ?%symIsLRPair]; econstructor; tea.
      all: eapply redtmwf_conv; tea; apply ParamRedTy.eq.
    Defined.

    Definition symSigRedTmEq {t u} : SigRedTmEq ΣA t u <≈> SigRedTmEq symΣ u t.
    Proof.
      split; intros []; unshelve econstructor; try now eapply symSigRedTm.
      3,5: cbn; eapply convtm_conv; [now symmetry| eapply PiRedTy.eq].
      1,2: cbn; intros; now eapply ihdom.
      all: cbn; intros; unshelve (now eapply ihcod, irrLR); tea.
    Qed.

    Definition symLRΣ : sym (LRSig' ΣA).
    Proof. exists (LRSig' symΣ); intros; cbn; split; eapply symSigRedTmEq. Qed.
  End SymΣ.

  Section SymId.
  Context {Γ l s A B} (IA: [Γ ||-Id< l > A ≅ B @ s]) (ihdom:  sym (IdRedTy.tyRed IA)).

  Lemma symId : [Γ ||-Id<l> B ≅ A @ s].
  Proof.
    destruct IA; unshelve econstructor.
    8,9: tea.
    * now eapply ihdom.
    * now symmetry.
    * now eapply ihdom.
    * now eapply ihdom.
    * constructor.
      1: intros ?? ?%ihdom; eapply ihdom; cbn in *; now symmetry.
      intros ??? ?%ihdom ?%ihdom; eapply ihdom; cbn in *; now etransitivity.
  Defined.

  #[local] Instance : PER _ := IA.(IdRedTy.tyPER).
  #[local] Instance : PER _ := symId.(IdRedTy.tyPER).

  Lemma symIdPropEq {t u} : IdPropEq IA t u <≈> IdPropEq symId u t.
  Proof.
    pose proof (escapeEq (IA.(IdRedTy.tyRed))).
    split; intros []; constructor; tea.
    - etransitivity; tea; now symmetry.
    - etransitivity; tea; now symmetry.
    - eapply ihdom; etransitivity;[| eapply IdRedTy.lhsRed]; now symmetry.
    - eapply ihdom; etransitivity;[| eapply IdRedTy.lhsRed]; now symmetry.
    - eapply ihdom; etransitivity;[| eapply IdRedTy.rhsRed]; now symmetry.
    - eapply ihdom; etransitivity;[| eapply IdRedTy.rhsRed]; now symmetry.
    - eapply symNeNf, NeNf.conv_; tea; eapply IdRedTy.eq.
    - etransitivity; tea.
    - etransitivity; tea.
    - eapply ihdom; etransitivity; [|apply symId.(IdRedTy.lhsRed)]; now symmetry.
    - eapply ihdom; etransitivity;[| apply symId.(IdRedTy.lhsRed)]; now symmetry.
    - eapply ihdom; etransitivity;[| apply symId.(IdRedTy.rhsRed)]; now symmetry.
    - eapply ihdom; etransitivity;[| apply symId.(IdRedTy.rhsRed)]; now symmetry.
    - eapply symNeNf, NeNf.conv_; tea; eapply IdRedTy.eq.
  Qed.

  Lemma symIdRedTmEq {t u} : IdRedTmEq IA t u <≈> IdRedTmEq symId u t.
  Proof.
    split; intros [????? ?%symIdPropEq]; econstructor; tea.
    3,6: eapply convtm_conv; [now symmetry|]; eapply IdRedTy.eq.
    all: eapply redtmwf_conv; tea; eapply IdRedTy.eq.
  Qed.

  Lemma symLRId : sym (LRId' IA).
  Proof.
    exists (LRId' symId).
    intros; split; eapply symIdRedTmEq.
  Qed.

  End SymId.

  Section SymSquash.
  Context {Γ l A B} (SA: [Γ ||-Squash< l > A ≅ B]) (ihdom:  sym (SquashRedTy.tyRed SA)).

  Lemma symSquash : [Γ ||-Squash<l> B ≅ A].
  Proof.
    destruct SA as [tyL tyR]; exists tyR tyL; [tea|tea|now symmetry|now eapply ihdom].
  Defined.

  Lemma symSquashProp {t} : SquashProp SA t <≈> SquashProp symSquash t.
  Proof.
    pose proof (escapeEq (SA.(SquashRedTy.tyRed))).
    pose proof (SA.(SquashRedTy.eq)).
    split; intros []; [apply SquashRedTmEq.inhabitsR|apply SquashRedTmEq.neR|apply SquashRedTmEq.inhabitsR|apply SquashRedTmEq.neR]; tea.
    - etransitivity; tea; now symmetry.
    - now eapply ihdom.
    - now eapply ty_conv.
    - now eapply convneu_conv.
    - now etransitivity.
    - now eapply ihdom.
    - eapply ty_conv; tea; now symmetry.
    - eapply convneu_conv; tea; now symmetry.
  Qed.

  Lemma symSquashRedTmEq {t u} : SquashRedTmEq SA t u <≈> SquashRedTmEq symSquash u t.
  Proof.
    split; intros [nt nu ??? ?%symSquashProp ?%symSquashProp]; exists nu nt; tea.
    3,6: eapply convtm_conv; [now symmetry|]; eapply SquashRedTy.eq.
    all: eapply redtmwf_conv; tea; eapply SquashRedTy.eq.
  Qed.

  Lemma symLRSquash : sym (LRSquash' SA).
  Proof.
    exists (LRSquash' symSquash).
    intros; split; eapply symSquashRedTmEq.
  Qed.

  End SymSquash.

  Section SymBox.
  Context {Γ l A B} (BA: [Γ ||-Box< l > A ≅ B]) (ihdom:  sym (BoxRedTy.tyRed BA)).

  Lemma symBox : [Γ ||-Box<l> B ≅ A].
  Proof.
    destruct BA as [tyL tyR]; exists tyR tyL; [tea|tea|now symmetry|now eapply ihdom].
  Defined.

  Lemma symBoxPropEq {t u} : BoxPropEq BA t u <≈> BoxPropEq symBox u t.
  Proof.
    pose proof (escapeEq (BA.(BoxRedTy.tyRed))).
    split; intros []; constructor; tea.
    - etransitivity; tea; now symmetry.
    - etransitivity; tea; now symmetry.
    - now eapply ihdom.
    - eapply symNeNf, NeNf.conv_; tea; eapply BoxRedTy.eq.
    - now etransitivity.
    - now etransitivity.
    - now eapply ihdom.
    - eapply symNeNf, NeNf.conv_; tea; eapply BoxRedTy.eq.
  Qed.

  Lemma symBoxRedTmEq {t u} : BoxRedTmEq BA t u <≈> BoxRedTmEq symBox u t.
  Proof.
    split; intros [nt nu ??? ?%symBoxPropEq]; exists nu nt; tea.
    3,6: eapply convtm_conv; [now symmetry|]; eapply BoxRedTy.eq.
    all: eapply redtmwf_conv; tea; eapply BoxRedTy.eq.
  Qed.

  Lemma symLRBox : sym (LRBox' BA).
  Proof.
    exists (LRBox' symBox).
    intros; split; eapply symBoxRedTmEq.
  Qed.

  End SymBox.

  End SymLemmas.

  Arguments sym : clear implicits.
  Arguments sym {_ _ _ _ _}.

  Theorem symLR_rec@{h i j k l v} {l}
    (ih : forall l', l' << l -> forall {Γ A B s} (R : [Γ ||-<l'> A ≅ B @ s]), sym@{h i j k v} R)
    {Γ A B s} (R : [Γ ||-<l> A ≅ B @ s]) : sym@{i j k l v} R.
  Proof.
    revert ih; indLR R.
    - intros h ih; unshelve econstructor.
      + destruct h; apply LRU_; now unshelve econstructor.
      + cbn; intros ??; split; intros []; cbn in *.
        all: unshelve econstructor; tea;[now symmetry|]; cbn.
        1,2: eapply redTyRecBwd.
        1,2: unshelve eapply symRed, ih, URedTy.lt.
        1,2: now eapply redTyRecFwd.
    - intros h ih; unshelve econstructor.
      + destruct h; apply LRPROP_; now unshelve econstructor.
      + cbn; intros ??; split; intros []; cbn in *.
        all: unshelve econstructor; tea;[now symmetry|]; cbn.
        1,2: eapply redTyRecBwd.
        1,2: unshelve eapply symRed, ih, URedTy.lt.
        1,2: now eapply redTyRecFwd.
    - intros s h _ ; unshelve econstructor.
      1: now eapply LRne_, symNe.
      + pose proof (convty_term (convtm_convneu UnivPos (neRedTy.eq h))).
        cbn; intros ??; split; intros []; cbn in *.
        all: unshelve econstructor; cbn.
        5,6,8,9: eapply redtmwf_conv;tea; now symmetry.
        1,2: eapply convneuat_conv; [now symmetry|]; tea; now symmetry.
    - intros sdom scod ΠA ihdom ihcod ih.
      eapply symLRΠ.
      all: intros; eauto.
    - intros NA _; unshelve econstructor.
      + eapply LRNat_; destruct NA; now econstructor.
      + intros; cbn; split; eapply symNatRedTmEq.
    - intros s EA _; unshelve econstructor.
      + eapply LREmpty_; destruct EA; now econstructor.
      + intro; cbn; split; intros []; econstructor; tea; now eapply symNeNf.
    - intros ΣA ihdom ihcod ih; eapply symLRΣ; intros; eauto.
    - intros s IA ihdom ih; eapply symLRId; eauto.
    - intros SA ihdom ih; eapply symLRSquash; eauto.
    - intros BA ihdom ih; eapply symLRBox; eauto.
  Qed.


  Theorem symLR0@{i j k l v} : forall {Γ A B s} (R : [Γ ||-<zero> A ≅ B @ s]), sym@{i j k l v} R.
  Proof.
    eapply symLR_rec; intros ? h; inversion h.
  Qed.

  Theorem symLR@{h i j k l v} : forall {l Γ A B s} (R : [Γ ||-<l> A ≅ B @ s]), sym@{i j k l v} R.
  Proof.
    intros []; [intros; eapply symLR0| apply symLR_rec].
    intros ? h; inversion h; intros; eapply symLR0.
  Qed.

End Symmetry.

