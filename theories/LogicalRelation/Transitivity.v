From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Induction Escape Irrelevance Symmetry.
From Equations Require Import Equations.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.


Section Transitivity.
  Context `{GenericTypingProperties}.

  Section TransitivityLemmas.
  Universe i j k l i' j' k' l' v.

  Notation "A <≈> B" := (prod@{v v} (A -> B) (B -> A)) (at level 90).

  Record trans {Γ l1 l2 s A B C}
   {RAB : [LogRel@{i j k l} l1 | Γ ||- A ≅ B @ s]}
   {RBC : [LogRel@{i' j' k' l'} l2 | Γ ||- B ≅ C @ s]}
  := {
    transRed : [LogRel@{i j k l} l1 | Γ ||- A ≅ C @ s] ;
    transRedTm : forall t u v,
      [_ ||-<l1> t ≅ u : _ | RAB] ->
      [_ ||-<l2> u ≅ v : _ | RBC] ->
      [_ ||-<l1> t ≅ v : _ | transRed ]
  }.

  Arguments trans {_ _ _ _ _ _ _}.

  Section ConducheHelper.
    Context {Γ l1 l2 s A B C}
      {RAB : [LogRel@{i j k l} l1 | Γ ||- A ≅ B @ s]}
      {RBC : [LogRel@{i' j' k' l'} l2 | Γ ||- B ≅ C @ s]}
      (RAC : trans RAB RBC)
      {a b} (hab : [Γ ||-<l1> a ≅ b : _ | RAC.(transRed)]).

      #[local]
      Lemma factor_right : [Γ ||-<l2> a ≅ b : _ | RBC].
      Proof.
        now eapply (symLR RBC).(symRedTm), irrLR, (symLR RAC.(transRed)).(symRedTm).
      Qed.

      #[local]
      Lemma factor_left : [Γ ||-<l1> a ≅ a : _ | RAB].
      Proof.
        eapply irrLR, RAC.(transRedTm).
        2: eapply irrLR, (symLR RAB).(symRedTm).
        all: now eapply irrLR.
      Qed.

      Definition factor : [Γ ||-<l1> a ≅ a : _ | RAB] × [Γ ||-<l2> a ≅ b : _ | RBC] :=
        (factor_left, factor_right).
  End ConducheHelper.



  (** Proof irrelevance: any two reducible inhabitants of a proposition are related *)
  Lemma irrelRedTmProp {Γ l A B} (RAB : [Γ ||-<l> A ≅ B @ prop]) {t t' u u'} :
    [Γ ||-<l> t ≅ t' : _ | RAB] -> [Γ ||-<l> u ≅ u' : _ | RAB] -> [Γ ||-<l> t ≅ u' : _ | RAB].
  Proof.
    set (s := prop) in *; assert (Hs : s = prop) by reflexivity; clearbody s.
    revert Hs t t' u u'; indLR RAB; try discriminate.
    + intros s neA -> ???? [tn tn' redt ? eqt] [un un' redu ? equ]; cbn in *.
      econstructor; cbn; [tea|tea|].
      destruct neA as [? []]; cbn in *.
      eapply convneuat_prop; [tea|..].
      1,2: now eapply tmr_wf_r.
      1: tea.
      now symmetry.
    + intros sdom scod ΠA _ ihcod -> ???? [rt rt' eqt appt] [ru ru' equ appu]; cbn in *.
      exists rt ru'; cbn.
      - eapply convtm_irrel.
        * exact (PiRedTy.wf_outTyL ΠA).
        * exact (tmr_wf_r (PiRedTmEq.red rt)).
        * exact (tmr_wf_r (PiRedTmEq.red ru')).
        * now eapply lrefl.
        * now eapply urefl.
      - intros; eapply ihcod; [reflexivity|eapply appt|eapply appu].
    + intros s EA -> ???? [???? []] [???? []]; cbn in *.
      econstructor; tea.
      constructor; tea.
      eapply convneuat_prop; [apply EA|..]; tea; now symmetry.
    + intros s IA _ -> ???? [nt nt' ??? pt] [nu nu' ??? pu]; cbn in *.
      destruct pt as [???? Hs|nt nt' [?? et]]; [discriminate|].
      destruct pu as [???? Hs|nu nu' [?? eu]]; [discriminate|].
      assert (ConvNeuAt Γ prop (IdRedTy.outTy IA) nt nu').
      { eapply convneuat_prop; [apply IA|..]; tea; now symmetry. }
      econstructor; tea.
      - now do 2 constructor.
    + intros SA _ _ ???? [nt nt' ????] [nu nu' ????]; cbn in *.
      exists nt nu'; tea.
      eapply convtm_irrel.
      - eapply tyr_wf_r, SA.(SquashRedTy.redL).
      - now eapply tmr_wf_r.
      - now eapply tmr_wf_r.
      - now eapply lrefl.
      - now eapply urefl.
  Qed.

  Definition transPolyRed {Γ l1 l2 A1 B1 C1 A2 B2 C2 sdom scod}
    (PAB : PolyRed@{i j k l} Γ l1 A1 B1 A2 B2 sdom scod)
    (PBC : PolyRed@{i' j' k' l'} Γ l2 B1 C1 B2 C2 sdom scod)
    (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > B1⟨ρ⟩ ≅ C @ sdom]),
      trans (PolyRed.shpRed PAB ρ h) RBC)
    (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
      (ha : [PolyRed.shpRed PAB ρ h | Δ ||- a ≅ b: _ @ _]) l2 C
      (RBC : [Δ ||-< l2 > B2[b .: ρ >> tRel] ≅ C @ scod]),
      trans (PolyRed.posRed PAB ρ h ha) RBC) :
    PolyRed@{i j k l} Γ l1 A1 C1 A2 C2 sdom scod.
  Proof.
    unshelve econstructor.
    - intros; unshelve eapply transRed, ihdom.
      2: eapply PBC.(PolyRed.shpRed).
      all: tea.
    - cbn; intros ????? hab.
      pose proof (factor _ hab) as [haa hab'].
      unshelve eapply transRed, ihcod.
      2: now eapply PBC.(PolyRed.posRed).
      all: tea.
  Qed.


  Context {Γ : context} {l1 l2 : TypeLevel} {A B C : term}.

  Definition transLRne {s} (neAB : [Γ ||-ne A ≅ B @ s]) (neBC : [Γ ||-ne B ≅ C @ s]) :
    neRedTy.tyL neBC = neRedTy.tyR neAB ->
    trans (LRne_ l1 neAB) (LRne_ l2 neBC).
  Proof.
    unshelve econstructor.
    + apply LRne_; destruct neAB, neBC;  unshelve econstructor.
      3,4: tea.
      cbn in *; subst; now etransitivity.
    + cbn; intros ??? rtu ruv.
      assert [Γ |- neRedTy.tyL neBC ≅ neRedTy.tyL neAB @ s].
      1:{ symmetry; destruct neBC, neAB; cbn in *; subst;
        eapply convty_term, convtm_convneu; tea; constructor. }
      destruct s.
      * pose proof (whredtm_det (whredtmR rtu) (whredtmL ruv)).
        destruct rtu, ruv; cbn in *; subst.
        econstructor; cbn; [tea|..].
        -- eapply redtmwf_conv; tea.
        -- etransitivity; tea; now eapply convneu_conv.
      * (* Normal forms are not unique in prop, rely on irrelevance instead *)
        destruct rtu as [tn un redt redu eqtu], ruv as [un' vn redu' redv equv]; cbn in *.
        assert [Γ |- vn ≅ un' : neRedTy.tyL neAB @ prop] by (eapply convtm_conv; tea; now symmetry).
        assert (redv' : [Γ |- v :⤳*: vn : neRedTy.tyL neAB @ prop]) by now eapply redtmwf_conv.
        econstructor; cbn; [tea|tea|].
        destruct neAB as [? []]; cbn in *.
        eapply convneuat_prop; tea; now eapply tmr_wf_r.
  Qed.


  Section transΠ.
    Context {sdom scod : sort} (ΠAB : [Γ ||-Π<l1> A ≅ B @ sdom, scod]) (ΠBC : [Γ ||-Π<l2> B ≅ C @ sdom, scod])
      (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > (ParamRedTy.domR ΠAB)⟨ρ⟩ ≅ C @ sdom]),
        trans (PolyRed.shpRed ΠAB ρ h) RBC)
      (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
        (ha : [PolyRed.shpRed ΠAB ρ h | Δ ||- a ≅ b: _ @ _]) l2 C
        (RBC : [Δ ||-< l2 > (ParamRedTy.codR ΠAB) [b .: ρ >> tRel] ≅ C @ scod]),
        trans (PolyRed.posRed ΠAB ρ h ha) RBC)
      (eqdom : ParamRedTy.domL ΠBC = ParamRedTy.domR ΠAB)
      (eqcod : ParamRedTy.codL ΠBC = ParamRedTy.codR ΠAB).

    Let eqΠ : outTyL ΠBC = outTyR ΠAB.
    Proof. cbn; now rewrite eqdom, eqcod. Qed.

    Definition transΠ : [Γ ||-Π<l1> A ≅ C @ sdom, scod].
    Proof.
      destruct ΠAB, ΠBC; econstructor; tea; cbn in *; subst.
      1,2: now etransitivity.
      now eapply transPolyRed.
    Defined.

    #[local]
    Definition piRedTmLeft {t} : PiRedTm ΠAB t -> PiRedTm transΠ t.
    Proof.
      intros [?? isfun]; cbn in *; econstructor; tea.
      destruct isfun as [???? eqbody|]; constructor; tea.
      intros; unshelve eapply irrLR, eqbody; tea.
      now eapply irrLR.
    Defined.

    #[local]
    Definition piRedTmRight {t} : PiRedTm ΠBC t -> PiRedTm transΠ t.
    Proof.
      intros [?? isfun]; econstructor; cbn in *.
      1: eapply redtmwf_conv; tea; rewrite eqΠ; symmetry; eapply (ParamRedTy.eq ΠAB).
      destruct isfun as [???? eqbody|]; constructor; tea.
      - etransitivity; tea; cbn; rewrite eqdom; apply ParamRedTy.eqdom.
      - intros ??? ρ h hab.
        cbn in *; destruct ΠAB; cbn in *; subst; cbn.
        unshelve epose proof (factor (ihdom _ ρ h _ _ (PolyRed.shpRed ΠBC ρ h)) _) as [haa hab'].
        3: eapply irrLR, hab.
        unshelve eapply irrLR, ihcod.
        9: now unshelve eapply eqbody.
        1,2: tea.
        eapply (symLR _).(symRedTm).
        unshelve eapply irrLR, eqbody; tea.
        now eapply irrLR, (symLR _).(symRedTm).
      - eapply convneu_conv; tea; cbn; rewrite eqΠ; symmetry; apply (ParamRedTy.eq ΠAB).
    Defined.

    Definition transLRΠ : trans (LRPi' ΠAB) (LRPi' ΠBC).
    Proof.
      exists (LRPi' transΠ); intros t u v Rtu Ruv.
      (* Normal forms are not unique in prop, rely on irrelevance instead *)
      assert (equ : scod = set -> PiRedTmEq.nf (PiRedTmEq.redR Rtu) = PiRedTmEq.nf (PiRedTmEq.redL Ruv)).
      { intros Hs; clear ihdom ihcod eqdom eqcod eqΠ; revert Rtu Ruv; subst scod; intros.
        exact (whredtm_det (whredtmR Rtu) (whredtmL Ruv)). }
      destruct Rtu as [rt ru eqtu appl], Ruv as [ru' rv equv appr]; cbn in equ.
      unshelve econstructor.
      - now eapply piRedTmLeft.
      - now eapply piRedTmRight.
      - assert (equv' : [Γ |- PiRedTmEq.nf ru' ≅ PiRedTmEq.nf rv : outTyL ΠAB @ scod]).
        { eapply convtm_conv; tea; cbn in *; rewrite eqΠ; symmetry;apply (ParamRedTy.eq ΠAB). }
        pose proof (wfv := tmr_wf_r (PiRedTmEq.red (piRedTmRight rv))).
        cbn in *; destruct scod.
        + etransitivity; tea; now rewrite equ.
        + eapply convtm_irrel.
          * exact (PiRedTy.wf_outTyL ΠAB).
          * exact (tmr_wf_r (PiRedTmEq.red rt)).
          * exact wfv.
          * now eapply lrefl.
          * now eapply urefl.
      - intros ????? hab.
        cbn in *; destruct ΠAB; cbn in *; subst; cbn.
        unshelve epose proof (factor (ihdom _ ρ h _ _ (PolyRed.shpRed ΠBC ρ h)) _) as [haa hab'].
        3: eapply irrLR, hab.
        unshelve eapply irrLR, ihcod.
        8: eapply appl.
        3,4: tea.
        3: now eapply PolyRed.posRed.
        pose proof (appr' := appr _ _ _ ρ h hab').
        destruct scod.
        + rewrite equ by reflexivity; exact appr'.
        + eapply irrelRedTmProp; [|exact appr'].
          pose proof (appl' := appl _ _ _ ρ h haa).
          eapply (symLR _).(symRedTm) in appl'.
          eapply irrLR, appl'.
    Qed.

  End transΠ.

  Section transΣ.
    Context (ΣAB : [Γ ||-Σ<l1> A ≅ B]) (ΣBC : [Γ ||-Σ<l2> B ≅ C])
      (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > (ParamRedTy.domR ΣAB)⟨ρ⟩ ≅ C @ set]),
        trans (PolyRed.shpRed ΣAB ρ h) RBC)
      (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
        (ha : [PolyRed.shpRed ΣAB ρ h | Δ ||- a ≅ b: _ @ _]) l2 C
        (RBC : [Δ ||-< l2 > (ParamRedTy.codR ΣAB) [b .: ρ >> tRel] ≅ C @ set]),
        trans (PolyRed.posRed ΣAB ρ h ha) RBC)
      (eqdom : ParamRedTy.domL ΣBC = ParamRedTy.domR ΣAB)
      (eqcod : ParamRedTy.codL ΣBC = ParamRedTy.codR ΣAB).

    Let eqΣ : outTyL ΣBC = outTyR ΣAB.
    Proof. cbn; now rewrite eqdom, eqcod. Qed.

    Definition transΣ : [Γ ||-Σ<l1> A ≅ C].
    Proof.
      destruct ΣAB, ΣBC; econstructor; tea; cbn in *; subst.
      1,2: now etransitivity.
      now eapply transPolyRed.
    Defined.

    #[local]
    Definition sigRedTmLeft {t} : SigRedTm ΣAB t -> SigRedTm transΣ t.
    Proof.
      intros [?? ispair]; cbn in *; econstructor; tea.
      destruct ispair as [????????? rfst rsnd|].
      2:now constructor.
      unshelve eapply PairLRPair; tea.
      - intros ; now unshelve eapply irrLR, rfst.
      - intros; now unshelve eapply rtycod, irrLR, ha.
      - intros ; now unshelve eapply irrLR, rsnd.
    Defined.

    #[local]
    Definition sigRedTmRight {t} : SigRedTm ΣBC t -> SigRedTm transΣ t.
    Proof.
      intros [?? ispair]; econstructor; cbn in *.
      1: eapply redtmwf_conv; tea; rewrite eqΣ; symmetry; eapply ParamRedTy.eq.
      destruct ispair as [????????? rfst rsnd|].
      2: constructor; eapply convneu_conv; tea; cbn; rewrite eqΣ; symmetry; apply ParamRedTy.eq.
      unshelve eapply PairLRPair; tea.
      1,5: intros; now unshelve now eapply (symLR _).(symRedTm), irrLR, (symLR _).(symRedTm).
      1: etransitivity; tea; cbn; rewrite eqdom; apply ParamRedTy.eqdom.
      etransitivity; tea; cbn; destruct ΣAB as [???????? PAB]; cbn in *; subst.
      erewrite 2!eq_subst_scons; eapply escapeEq.
      unshelve eapply PAB.(PolyRed.posRed).
      2: unshelve eapply (symLR _).(symRedTm), irrLR, rfst.
      1-2: gtyping.
      { intros; cbn.
        assert (rBC : [Δ ||-< l2 > (ParamRedTy.domR ΣAB)⟨ρ⟩ ≅ (ParamRedTy.domR ΣBC)⟨ρ⟩ @ set]).
        { rewrite <- eqdom; now eapply (PolyRed.shpRed ΣBC). }
        edestruct (factor (ihdom _ ρ h _ _ rBC) (a := a0) (b := a0)) as [haL haR].
        { unshelve eapply irrLR, ha. }
        etransitivity; [|unshelve eapply rtycod; tea].
        + cbn; rewrite eqcod.
          unshelve eapply escapeEq, PolyRed.posRed, haL.
        + eapply (symLR _).(symRedTm), irrLR, (symLR _).(symRedTm).
          eapply haR. }
    Defined.

    Definition transLRΣ : trans (LRSig' ΣAB) (LRSig' ΣBC).
    Proof.
      exists (LRSig' transΣ); intros ??? [? ru ? fsttu sndtu] [ru' ? ? fstuv snduv].
      pose proof (equ := whredtm_det (whredtm ru) (whredtm ru')); cbn in equ.
      unshelve econstructor.
      - now eapply sigRedTmLeft.
      - now eapply sigRedTmRight.
      - intros.
        cbn in *; destruct ΣAB; cbn in *; subst; cbn.
        unshelve (eapply irrLR, ihdom; [eapply fsttu|]).
        5: replace (SigRedTmEq.nf ru) with (SigRedTmEq.nf ru'); now unshelve apply fstuv.
        tea.
      - cbn; etransitivity; tea.
        replace (SigRedTmEq.nf ru) with (SigRedTmEq.nf ru').
        eapply convtm_conv; tea; cbn in *; rewrite eqΣ; symmetry;apply ParamRedTy.eq.
      - intros.
        cbn in *; destruct ΣAB; cbn in *; subst; cbn.
        unshelve (eapply irrLR, ihcod; [eapply sndtu|]).
        4: replace (SigRedTmEq.nf ru) with (SigRedTmEq.nf ru'); eapply PolyRed.posRed, fstuv.
        1: tea.
        eapply (symLR _).(symRedTm), irrLR, (symLR _).(symRedTm).
        replace (SigRedTmEq.nf ru) with (SigRedTmEq.nf ru').
        eapply snduv.
        Unshelve. all: tea.
    Qed.

  End transΣ.

  Section transId.
  Context {s} (IAB : [Γ ||-Id<l1> A ≅ B @ s]) (IBC : [Γ ||-Id<l2> B ≅ C @ s])
    (ihty: forall l2 C (RBC : [Γ ||-< l2 > IdRedTy.tyR IAB ≅ C @ set]), trans (IdRedTy.tyRed IAB) RBC)
    (* (ihkr: forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > (IdRedTy.tyR IAB)⟨ρ⟩ ≅ C]),
      trans (IdRedTy.tyKripke IAB ρ wfΔ) RBC) *)
    ( eqty: IdRedTy.tyL IBC = IdRedTy.tyR IAB )
    ( eqlhs: IdRedTy.lhsL IBC = IdRedTy.lhsR IAB )
    ( eqrhs: IdRedTy.rhsL IBC = IdRedTy.rhsR IAB ).

  Arguments IdRedTy.outTy _ /.

  Let eqId : IdRedTy.outTy IBC = tId s (IdRedTy.tyR IAB) (IdRedTy.lhsR IAB) (IdRedTy.rhsR IAB).
  Proof. cbn; now rewrite eqty, eqlhs, eqrhs. Qed.

  Definition transId : [Γ ||-Id<l1> A ≅ C @ s].
  Proof.
    unshelve econstructor.
    8: exact (IdRedTy.redL IAB).
    5: exact (IdRedTy.redR IBC).
    1: eapply ihty; rewrite <- eqty; eapply IdRedTy.tyRed.
    all: destruct IAB, IBC; cbn in *; subst; tea.
    - now etransitivity.
    - now eapply ihty.
    - now eapply ihty.
    - cbn; constructor.
      + intros ?? ?%(irrLR tyRed) ; eapply (irrLR _ tyRed); now symmetry.
      + intros ??? ?%(irrLR tyRed) ?%(irrLR tyRed); eapply (irrLR _ tyRed); now etransitivity.
  Defined.

  Definition transIdPropEq {t u v} : s = set -> IdPropEq IAB t u -> IdPropEq IBC u v -> IdPropEq transId t v.
  Proof.
    intros Hs [|?? [?? conv]].
    - intros ruv; inversion ruv as [| ?? [?? whr] ]; subst.
      2: eapply convneuat_whne in whr; [inversion whr|exact Hs].
      constructor; cbn in *; destruct IAB as [????? rhsR], IBC ; cbn in *; subst; tea.
      2,4: now eapply irrLR.
      + etransitivity; [|tea]; now eapply escapeEq.
      + eapply ihty; [|tea]; tea.
      + unshelve eapply ihty. 1: exact rhsR. all: tea.
    - intros ruv; inversion ruv as [|?? []]; subst.
      1: symmetry in conv; eapply convneuat_whne in conv; [inversion conv|tea].
      constructor; cbn in *; destruct IAB, IBC; cbn in *; subst; tea.
      constructor; tea.
      1: now eapply ty_conv.
      etransitivity; tea; now eapply convneuat_conv.
  Qed.

  (* Everything is irrelevant at sort [prop], the middle term is thus not needed. *)
  Definition transIdPropEq_prop {t u u' v} : s = prop -> IdPropEq IAB t u -> IdPropEq IBC u' v ->
    [Γ ||-NeNf t ≅ v : IdRedTy.outTy IAB @ s].
  Proof.
    intros Hs Htu Huv.
    assert (Hne : forall T t t' u u', [Γ |- T @ s] ->
      [Γ ||-NeNf t ≅ t' : T @ s] -> [Γ ||-NeNf u ≅ u' : T @ s] -> [Γ ||-NeNf t ≅ u' : T @ s]).
    { clear -Hs H H0 H1 H2 H3 H4 H5 H6 H7; revert Hs; generalize s; intros ? -> T x x' z z' ? [] []; econstructor; tea.
      eapply convneuat_prop; tea; now symmetry. }
    destruct Htu as [???? Hs' | ??]; [rewrite Hs in Hs'; discriminate|].
    destruct Huv as [???? Hs' | ??]; [rewrite Hs in Hs'; discriminate|].
    eapply Hne; tea.
    - eapply IdRedTy.redL.
    - eapply NeNf.conv_; tea; cbn; rewrite eqty, eqlhs, eqrhs; symmetry; apply IAB.(IdRedTy.eq).
  Qed.

  Definition transIdRedTmEq {t u v} : [Γ ||-Id<l1> t ≅ u : _ | IAB] -> [Γ ||-Id<l2> u ≅ v : _ | IBC] -> [Γ ||-Id<l1> t ≅ v : _ | transId].
  Proof.
    intros rtu ruv.
    assert (eqs : s = set -> IdRedTmEq.nfR rtu = IdRedTmEq.nfL ruv).
    { intros ->; exact (whredtm_det (whredtmR rtu) (whredtmL ruv)). }
    assert ((s = set × IdRedTmEq.nfR rtu = IdRedTmEq.nfL ruv) + (s = prop)) as [[Hs eqs']|Hs]; [|clear eqs|].
    { revert eqs; generalize (IdRedTmEq.nfR rtu), (IdRedTmEq.nfL ruv); clear; destruct s; [left|right]; eauto. }
    - destruct rtu, ruv; cbn in *; subst; econstructor.
      + tea.
      + eapply redtmwf_conv; tea; rewrite eqId; symmetry; apply IAB.(IdRedTy.eq).
      + etransitivity; tea; eapply convtm_conv; tea.
        rewrite eqId; symmetry; apply IAB.(IdRedTy.eq).
      + now eapply transIdPropEq.
    - destruct rtu as [????? rtu], ruv as [????? ruv]; cbn in *.
      pose proof (Hne := transIdPropEq_prop Hs rtu ruv).
      econstructor.
      + tea.
      + eapply redtmwf_conv; tea; rewrite eqId; symmetry; apply IAB.(IdRedTy.eq).
      + destruct Hne; eapply convtm_convneuat; tea; constructor.
      + now constructor.
  Qed.

  Definition transLRId : trans (LRId' IAB) (LRId' IBC).
  Proof. exists (LRId' transId). intros; now eapply transIdRedTmEq. Qed.

  End transId.

  Section transSquash.
  Context (SAB : [Γ ||-Squash<l1> A ≅ B]) (SBC : [Γ ||-Squash<l2> B ≅ C])
    (ihty: forall l2 C (RBC : [Γ ||-< l2 > SquashRedTy.tyR SAB ≅ C @ set]), trans (SquashRedTy.tyRed SAB) RBC)
    (eqty: SquashRedTy.tyL SBC = SquashRedTy.tyR SAB).

  Definition transSquash : [Γ ||-Squash<l1> A ≅ C].
  Proof.
    exists (SquashRedTy.tyL SAB) (SquashRedTy.tyR SBC).
    - exact (SquashRedTy.redL SAB).
    - exact (SquashRedTy.redR SBC).
    - destruct SAB, SBC; cbn in *; subst; now etransitivity.
    - eapply ihty; rewrite <- eqty; eapply SquashRedTy.tyRed.
  Defined.

  #[local]
  Lemma squashPropLeft {t} : SquashProp SAB t -> SquashProp transSquash t.
  Proof.
    intros []; [apply SquashRedTmEq.inhabitsR|apply SquashRedTmEq.neR]; tea.
    cbn in *; now eapply irrLR.
  Qed.

  #[local]
  Lemma squashPropRight {t} : SquashProp SBC t -> SquashProp transSquash t.
  Proof.
    pose proof (escapeEq SAB.(SquashRedTy.tyRed)).
    assert [Γ |- tSquash (SquashRedTy.tyL SBC) ≅ tSquash (SquashRedTy.tyL SAB) @ prop].
    { rewrite eqty; symmetry; apply SquashRedTy.eq. }
    intros []; [apply SquashRedTmEq.inhabitsR|apply SquashRedTmEq.neR]; tea; cbn in *.
    - etransitivity; tea; now rewrite <- eqty.
    - destruct SBC; cbn in *; subst.
      now eapply (symLR _).(symRedTm), irrLR, (symLR _).(symRedTm).
    - now eapply ty_conv.
    - now eapply convneu_conv.
  Qed.

  Definition transLRSquash : trans (LRSquash' SAB) (LRSquash' SBC).
  Proof.
    exists (LRSquash' transSquash); intros t u v Rtu Ruv.
    (* Normal forms are not unique in prop, rely on irrelevance instead *)
    assert (Rvv : [Γ ||-<l1> v ≅ v : _ | LRSquash' transSquash]).
    { destruct Ruv as [? nv ?? eqv ? pv%squashPropRight]; cbn in *.
      assert [Γ |- tSquash (SquashRedTy.tyL SBC) ≅ tSquash (SquashRedTy.tyL SAB) @ prop].
      { rewrite eqty; symmetry; apply SquashRedTy.eq. }
      exists nv nv; tea; cbn.
      1,2: now eapply redtmwf_conv.
      eapply convtm_conv; tea; now eapply urefl. }
    assert (Rtt : [Γ ||-<l1> t ≅ t : _ | LRSquash' transSquash]).
    { destruct Rtu as [nt ??? eqt pt%squashPropLeft ?]; cbn in *.
      exists nt nt; tea; cbn; now eapply lrefl. }
    now eapply irrelRedTmProp.
  Qed.

  End transSquash.

  Section transBox.
  Context (BAB : [Γ ||-Box<l1> A ≅ B]) (BBC : [Γ ||-Box<l2> B ≅ C])
    (ihty: forall l2 C (RBC : [Γ ||-< l2 > BoxRedTy.tyR BAB ≅ C @ prop]), trans (BoxRedTy.tyRed BAB) RBC)
    (eqty: BoxRedTy.tyL BBC = BoxRedTy.tyR BAB).

  Definition transBox : [Γ ||-Box<l1> A ≅ C].
  Proof.
    exists (BoxRedTy.tyL BAB) (BoxRedTy.tyR BBC).
    - exact (BoxRedTy.redL BAB).
    - exact (BoxRedTy.redR BBC).
    - destruct BAB, BBC; cbn in *; subst; now etransitivity.
    - eapply ihty; rewrite <- eqty; eapply BoxRedTy.tyRed.
  Defined.

  Definition transBoxPropEq {t u v} : BoxPropEq BAB t u -> BoxPropEq BBC u v -> BoxPropEq transBox t v.
  Proof.
    pose proof (Hconv := escapeEq BAB.(BoxRedTy.tyRed)).
    intros [|?? [?? conv]] ruv.
    - inversion ruv as [|?? [?? whr]]; subst.
      2: eapply convneuat_whne in whr; [inversion whr|reflexivity].
      constructor; cbn in *; tea.
      + destruct BAB, BBC; cbn in *; subst; etransitivity; [exact Hconv|tea].
      + destruct BAB, BBC; cbn in *; subst.
        eapply ihty; tea.
    - inversion ruv as [|?? []]; subst.
      1: symmetry in conv; eapply convneuat_whne in conv; [inversion conv|reflexivity].
      assert [Γ |- tBox (BoxRedTy.tyL BBC) ≅ tBox (BoxRedTy.tyL BAB) @ set].
      { rewrite eqty; symmetry; apply BoxRedTy.eq. }
      do 2 constructor; cbn in *; tea.
      1: now eapply ty_conv.
      etransitivity; [tea|now eapply convneu_conv].
  Qed.

  Definition transLRBox : trans (LRBox' BAB) (LRBox' BBC).
  Proof.
    exists (LRBox' transBox); intros t u v rtu ruv.
    assert (eqs : BoxRedTmEq.nfR rtu = BoxRedTmEq.nfL ruv) by exact (whredtm_det (whredtmR rtu) (whredtmL ruv)).
    assert [Γ |- tBox (BoxRedTy.tyL BBC) ≅ tBox (BoxRedTy.tyL BAB) @ set].
    { rewrite eqty; symmetry; apply BoxRedTy.eq. }
    destruct rtu as [nt], ruv as [? nv]; cbn in *; subst; exists nt nv; cbn; tea.
    - now eapply redtmwf_conv.
    - etransitivity; tea; now eapply convtm_conv.
    - now eapply transBoxPropEq.
  Qed.

  End transBox.

  End TransitivityLemmas.

  Arguments trans : clear implicits.
  Arguments trans {_ _ _ _ _ _ _}.

  Lemma transNatRedTmEq {Γ} :
    (forall t u, NatRedTmEq Γ t u -> forall v, NatRedTmEq Γ u v -> NatRedTmEq Γ t v) ×
    (forall t u, NatPropEq Γ t u -> forall v, NatPropEq Γ u v -> NatPropEq Γ t v).
  Proof.
    apply NatRedEqInduction.
    - intros * rL rR eq prop ih ? Ruv.
      set (Rtu := Build_NatRedTmEq _ _ rL rR eq prop).
      pose proof (equ := whredtm_det (whredtmR Rtu) (whredtmL Ruv)); cbn in equ; subst.
      depelim Ruv; cbn in *; econstructor; tea.
      + etransitivity; tea.
      + now eapply ih.
    - intros ? h; inversion h as [| | ?? [?? whz]]; subst;
        try (eapply convneuat_whne in whz; [|reflexivity]).
      1: constructor.
      inversion whz.
    - intros ??? ih ? h; inversion h as [| | ?? [?? whs]]; subst;
        try (eapply convneuat_whne in whs; [|reflexivity]).
      2: inversion whs.
      constructor; eauto.
    - intros ?? [?? conv] ? h; inversion h as [ | |??  []]; subst.
      1,2: symmetry in conv; eapply convneuat_whne in conv; [inversion conv|reflexivity].
      do 2 constructor; tea; now etransitivity.
  Qed.


  Definition transLRU@{h i j k l h' i' j' k' l' v} {l1}
    (ih : forall l', l' << l1 ->
      forall Γ l2 A B C s (RAB : [Γ ||-<l'> A ≅ B @ s]) (RBC : [Γ ||-<l2> B ≅ C @ s]),
        trans@{h i j k h' i' j' k' v} RAB RBC)
    {Γ l2 A B C}
    (h : [Γ ||-U<l1> A ≅ B]) (h' : [Γ ||-U<l2> B ≅ C]) :
    trans@{i j k l i' j' k' l' v} (LRU_ h) (LRU_ h').
  Proof.
    unshelve econstructor.
    + apply LRU_; destruct h, h'; now econstructor.
    + assert (eq : h.(URedTy.level) = h'.(URedTy.level)) by now destruct h.(URedTy.lt), h'.(URedTy.lt).
      cbn; intros ??? [? ru] [ru' rv]; unshelve econstructor; tea; cbn.
      * destruct rv; now econstructor.
      * cbn; etransitivity; tea.
        replace (URedTm.te ru) with (URedTm.te ru'); tea.
        refine (whredtm_det (whredtm ru') (whredtm ru)).
      * eapply redTyRecBwd; eapply ih.
        1: apply URedTy.lt.
        all: now eapply redTyRecFwd.
  Qed.

  Definition transLRPROP@{h i j k l h' i' j' k' l' v} {l1}
    (ih : forall l', l' << l1 ->
      forall Γ l2 A B C s (RAB : [Γ ||-<l'> A ≅ B @ s]) (RBC : [Γ ||-<l2> B ≅ C @ s]),
        trans@{h i j k h' i' j' k' v} RAB RBC)
    {Γ l2 A B C}
    (h : [Γ ||-PROP<l1> A ≅ B]) (h' : [Γ ||-PROP<l2> B ≅ C]) :
    trans@{i j k l i' j' k' l' v} (LRPROP_ h) (LRPROP_ h').
  Proof.
    unshelve econstructor.
    + apply LRPROP_; destruct h, h'; now econstructor.
    + assert (eq : h.(URedTy.level) = h'.(URedTy.level)) by now destruct h.(URedTy.lt), h'.(URedTy.lt).
      cbn; intros ??? [? ru] [ru' rv]; unshelve econstructor; tea; cbn.
      * destruct rv; now econstructor.
      * cbn; etransitivity; tea.
        replace (PROPRedTm.te ru) with (PROPRedTm.te ru'); tea.
        refine (whredtm_det (whredtm ru') (whredtm ru)).
      * eapply redTyRecBwd; eapply ih.
        1: apply URedTy.lt.
        all: now eapply redTyRecFwd.
  Qed.

  Lemma transLR_rec@{h i j k l h' i' j' k' l' v} {l}
    (ih : forall l', l' << l ->
      forall Γ l2 A B C s (RAB : [Γ ||-<l'> A ≅ B @ s]) (RBC : [Γ ||-<l2> B ≅ C @ s]),
        trans@{h i j k h' i' j' k' v} RAB RBC)
    Γ l2 A B C s (RAB : [Γ ||-<l> A ≅ B @ s]) (RBC : [Γ ||-<l2> B ≅ C @ s]) :
    trans@{i j k l i' j' k' l' v} RAB RBC.
  Proof.
    pose (i := invLREqL_whred' RAB RBC).
    revert ih l2 C RBC i; indLR RAB.
    - intros h ih ? ? ? [h']; subst; now eapply transLRU.
    - intros h ih ? ? ? [h']; subst; now eapply transLRPROP.
    - intros s neAB _ ??? i; destruct s, i as [neBC []]; subst; now eapply transLRne.
    - intros sdom scod ΠAB ? ihdom ihcod ??? i.
      assert (∑ ΠBC : [Γ ||-Π<l2> B ≅ C @ sdom, scod],
        [× RBC = LRPi' ΠBC, ParamRedTy.domL ΠBC = ParamRedTy.domR ΠAB & ParamRedTy.codL ΠBC = ParamRedTy.codR ΠAB])
        as [ΠBC [-> ??]] by now destruct scod.
      eapply transLRΠ; eauto.
    - intros NAB _ ??? [NBC]; subst; unshelve econstructor.
      + apply LRNat_; destruct NAB, NBC; now econstructor.
      + intros ???; cbn; intros ?; now eapply transNatRedTmEq.
    - intros s EAB _ ??? i.
      assert (∑ EBC, RBC = LREmpty_ l2 EBC) as [EBC ->] by now destruct s.
      unshelve econstructor.
      + apply LREmpty_; destruct EAB, EBC; now econstructor.
      + intros ???; cbn; intros Rtu Ruv.
        destruct s.
        * pose proof (equ := whredtm_det (whredtmR Rtu) (whredtmL Ruv)); cbn in equ.
          destruct Rtu as [???? []], Ruv as [???? []] ; econstructor; tea.
          constructor; tea; subst; now etransitivity.
        * destruct Rtu as [???? []], Ruv as [???? []] ; econstructor; tea.
          constructor; tea.
          eapply convneuat_prop; [apply EAB|..]; tea; now symmetry.
    - intros ΣAB ? ihdom ihcod ??? [ΣBC []]; cbn in *; subst; eapply transLRΣ; eauto.
    - intros s IAB ihty ???? i.
      assert (∑ IBC, [× RBC = LRId' IBC, IBC.(IdRedTy.tyL) = IAB.(IdRedTy.tyR), IBC.(IdRedTy.lhsL) = IAB.(IdRedTy.lhsR) & IBC.(IdRedTy.rhsL) = IAB.(IdRedTy.rhsR)])
        as [IBC [-> ???]] by (destruct s, i as [? []]; eexists; split; eassumption).
      eapply transLRId; eauto.
    - intros SAB ihty ???? [SBC [-> ?]]; cbn in *; eapply transLRSquash; eauto.
    - intros BAB ihty ???? [BBC [-> ?]]; cbn in *; eapply transLRBox; eauto.
  Qed.

  Theorem transLR0@{i j k l i' j' k' l' v}  {Γ l2 s A B C} (RAB : [Γ ||-<zero> A ≅ B @ s]) (RBC : [Γ ||-<l2> B ≅ C @ s]) :
    trans@{i j k l i' j' k' l' v} RAB RBC.
  Proof.
    eapply transLR_rec; intros ? h; inversion h.
  Qed.

  Theorem transLR@{h i j k l h' i' j' k' l' v} {Γ l1 l2 s A B C}
    (RAB : [Γ ||-<l1> A ≅ B @ s]) (RBC : [Γ ||-<l2> B ≅ C @ s]) :
    trans@{i j k l i' j' k' l' v} RAB RBC.
  Proof.
    destruct l1; [eapply transLR0| apply transLR_rec].
    intros ? h; inversion h; intros; eapply transLR0.
  Qed.

End Transitivity.

Instance perLRTy `{GenericTypingProperties} {Γ l s} : PER (LRAdequate Γ (LogRel l) s).
Proof.
  constructor.
  - intros A B RAB; exact (symLR RAB).(symRed).
  - intros A B C RAB RBC; exact (transLR RAB RBC).(transRed).
Defined.

Section Consequences.
Context `{GenericTypingProperties}.

Lemma lreflRedTm  {Γ l s A B} {RAB : [Γ ||-<l> A ≅ B @ s]} {t u} : [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l> t ≅ t : _ | RAB].
Proof. intros Rtu; eapply irrLR, (transLR RAB _).(transRedTm); tea; now eapply (symLR _).(symRedTm). Qed.

Lemma ureflRedTm  {Γ l s A B} {RAB : [Γ ||-<l> A ≅ B @ s]} {t u} : [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l> u ≅ u : _ | RAB].
Proof. intros Rtu%((symLR _).(symRedTm)); eapply (symLR _).(symRedTm); now eapply lreflRedTm. Qed.

Lemma symRedTm' {Γ l s A B} {RAB : [Γ ||-<l> A ≅ B @ s]} {t u} : [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l> u ≅ t : _ | RAB].
Proof.
  intros Rtu. eapply irrLR, (transLR RAB _).(transRedTm).
  2: now eapply (symLR _).(symRedTm).
  now eapply ureflRedTm.
Qed.

Lemma irrLRConv {Γ l s A A' B B'} (RAB : [Γ ||-<l> A ≅ B @ s]) (RA : [Γ ||-<l> A ≅ A' @ s]) (RB : [Γ ||-<l> B ≅ B' @ s]) {t u} :
  [Γ ||-<l> t ≅ u : _ | RA ] -> [Γ ||-<l> t ≅ u : _ | RB ].
Proof.
  intros Rtu%(irrLR _ RAB)%((symLR _).(symRedTm))%symRedTm'; now eapply irrLR.
Qed.

Lemma irrLRCum@{i j k l i' j' k' l' i0 j0 k0 l0} {Γ l0 l s l' A A' B B'}
  (RAB : [LogRel@{i0 j0 k0 l0} l0 | Γ ||- A ≅ B @ s])
  (RA : [LogRel@{i j k l} l | Γ ||- A ≅ A' @ s])
  (RB : [LogRel@{i' j' k' l'} l' | Γ ||- B ≅ B' @ s]) {t u} :
  [Γ ||-<l> t ≅ u : _ | RA ] -> [Γ ||-<l'> t ≅ u : _ | RB ].
Proof.
  intros Rtu%(irrLR _ RAB)%((symLR _).(symRedTm))%symRedTm'; now eapply irrLR.
Qed.

Lemma irrLRSym {Γ l s A B} (RAB : [Γ ||-<l> A ≅ B @ s]) (RBA : [Γ ||-<l> B ≅ A @ s]) {t u} :
  [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l> t ≅ u : _ | RBA].
Proof. intros; now eapply irrLRConv. Qed.

Lemma irrLREq {Γ l s A A' B B'} (RAB : [Γ ||-<l> A ≅ B @ s]) (RAB' : [Γ ||-<l> A' ≅ B' @ s]) (eqA : A = A') {t u}
  : [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l> t ≅ u : _ | RAB'].
Proof. eapply irrLRConv; subst; now eapply lrefl. Qed.

Lemma irrLREqCum@{i j k l i' j' k' l'} {Γ l s l' A A' B B'}
  (RAB : [LogRel@{i j k l} l | Γ ||- A ≅ B @ s])
  (RAB' : [LogRel@{i' j' k' l'} l' | Γ ||- A' ≅ B' @ s])
   (eqA : A = A') {t u}
  : [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l'> t ≅ u : _ | RAB'].
Proof. eapply irrLRCum; subst; now eapply lrefl. Qed.

End Consequences.

Instance perLRTm `{GenericTypingProperties} {Γ l s A B} (RAB : [Γ ||-<l> A ≅ B @ s]) :
  PER (RAB.(LRPack.eqTm)).
Proof.
  constructor.
  - intros ?? Rtu; now eapply symRedTm'.
  - intros ??? Rtu Ruv; eapply irrLR, (transLR _ _).(transRedTm); tea.
    now eapply irrLRConv.
    Unshelve. 2: now symmetry.
Qed.

Instance iperLRTm `{GenericTypingProperties} {Γ l s} :
  IPER (LRAdequate Γ (LogRel l) s) (fun _ => term) (fun _ _ RA => RA.(LRPack.eqTm)).
Proof.
  constructor.
  - intros; now eapply symLR.
  - intros; now eapply transLR.
Qed.

Lemma kripkeLRlrefl `{GenericTypingProperties} {Γ l s s' A A' B B'}
  {hA : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩ @ s]}
  (hB : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
    (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _ @ _]),
    [Δ ||-<l> B[a .: ρ >> tRel] ≅ B'[b .: ρ >> tRel] @ s'])
  [Δ a b] (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _ @ _]) :
  [Δ ||-<l> B[a .: ρ >> tRel] ≅ B[b .: ρ >> tRel] @ s'].
Proof.
  etransitivity; [eauto|].
  symmetry; now eapply hB, urefl.
Qed.

Lemma kripkeLRurefl `{GenericTypingProperties} {Γ l s s' A A' B B'}
  {hA : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩ @ s]}
  (hB : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
    (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _ @ _]),
    [Δ ||-<l> B[a .: ρ >> tRel] ≅ B'[b .: ρ >> tRel] @ s'])
  [Δ a b] (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _ @ _]) :
  [Δ ||-<l> B'[a .: ρ >> tRel] ≅ B'[b .: ρ >> tRel] @ s'].
Proof.
  eapply kripkeLRlrefl; tea; intros; symmetry; eapply hB; now symmetry.
Qed.