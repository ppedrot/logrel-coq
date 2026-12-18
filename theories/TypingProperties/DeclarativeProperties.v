(** * LogRel.TypingProperties.DeclarativeProperties: basic properties of declarative typing, showing it is an instance of generic typing. *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping.

Import DeclarativeTypingData.

(** ** Stability by weakening *)

Lemma shift_up_ren {Γ Δ t} (ρ : Δ ≤ Γ) : t⟨ρ⟩⟨↑⟩ = t⟨↑ >> up_ren ρ⟩.
Proof. now asimpl. Qed.

Section TypingWk.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) (s : sort) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- A⟨ρ⟩ @ s].
  Let PTm (Γ : context) (s : sort) (A t : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- t⟨ρ⟩ : A⟨ρ⟩ @ s].
  Let PTyEq (Γ : context) (s : sort) (A B : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩ @ s].
  Let PTmEq (Γ : context) (s : sort) (A t u : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩ @ s].

  Theorem typing_wk : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    subst PCon PTy PTm PTyEq PTmEq.
    apply WfDeclInduction.
    - trivial.
    - trivial.
    - intros ? ? IH.
      now econstructor.
    - intros ? ? IH.
      now econstructor.
    - intros * HA IHA HB IHB Δ ρ HΔ.
      econstructor ; fold ren_term.
      1: now eapply IHA.
      eapply IHB with (ρ := wk_up _ _ ρ).
      now econstructor.
    - intros; now econstructor.
    - intros; now econstructor.
    - intros ?????? ih ** ; rewrite <- wk_sig.
      econstructor; eauto.
      eapply ih; econstructor; eauto.
    - intros * _ IHA _ IHx _ IHy **; rewrite <- wk_Id.
      econstructor; eauto.
    - intros; cbn; econstructor; eauto.
    - intros; cbn; econstructor; eauto.
    - intros * _ IHA ? * ?.
      econstructor.
      now eapply IHA.
    - intros * _ IHΓ Hnth ? * ?.
      eapply typing_meta_conv.
      1: econstructor ; tea.
      1: eapply in_ctx_wk ; tea.
      reflexivity.
    - intros * _ IHA _ IHB ? ρ ?.
      cbn.
      econstructor.
      1: now eapply IHA.
      eapply IHB with (ρ := wk_up _ _ ρ).
      econstructor ; tea.
      econstructor.
      now eapply IHA.
    - intros * _ IHA _ IHt ? ρ ?.
      econstructor.
      1: now eapply IHA.
      eapply IHt with (ρ := wk_up _ _ ρ).
      econstructor ; tea.
      now eapply IHA.
    - intros * _ IHf _ IHu ? ρ ?.
      cbn.
      red in IHf.
      cbn in IHf.
      eapply typing_meta_conv.
      1: econstructor.
      1: now eapply IHf.
      1: now eapply IHu.
      now asimpl.
    - intros; now econstructor.
    - intros; now econstructor.
    - intros; cbn; econstructor; eauto.
    - intros * ? ihP ? ihhz ? ihhs ? ihn **; cbn.
      erewrite (subst_ren_wk_up (s := set)); eapply wfTermNatElim.
      * eapply ihP; econstructor; tea; now econstructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * now eapply ihn.
    - intros; now econstructor.
    - intros * ? ihP ? ihe **; cbn.
      erewrite (subst_ren_wk_up (s := s)); eapply wfTermEmptyElim.
      * eapply ihP; econstructor; tea; now econstructor.
      * now eapply ihe.
    - intros ???? ih1 ? ih2 ** ; rewrite <- wk_sig; cbn.
      econstructor.
      1: now eapply ih1.
      eapply ih2 ; econstructor; eauto.
      now econstructor.
    - intros ?????? ihA ? ihB ? iha ? ihb **.
      rewrite <- wk_sig; rewrite <- wk_pair.
      econstructor; eauto.
      1: eapply ihB; econstructor; eauto.
      rewrite <- subst_ren_wk_up.
      now eapply ihb.
    - intros; cbn; econstructor; eauto.
    - intros ????? ih **.
      unshelve erewrite (subst_ren_wk_up (s := set)); tea.
      econstructor; now eapply ih.
    - intros * _ IHA _ IHx _ IHy **; rewrite <- wk_Id.
      econstructor; eauto.
    - intros * _ IHA _ IHx **; rewrite <- wk_Id, <- wk_refl.
      econstructor; eauto.
    - intros * _ IHA _ IHx _ IHP _ IHhr _ IHy _ IHe **.
      rewrite <- wk_idElim.
      erewrite (subst_ren_wk_up2 (s := set) (s' := set)).
      assert [|- Δ ,, A⟨ρ⟩ @ set] by (econstructor; tea; eauto).
      econstructor; eauto.
      + rewrite 2!(wk_up_wk1 ρ).
        eapply IHP; econstructor; tea.
        rewrite <- wk_Id; econstructor.
        * rewrite <- wk_up_wk1, wk_step_wk1; eauto.
        * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; eauto.
        * rewrite <- wk_up_wk1, wk1_ren_on; cbn; econstructor; tea; econstructor.
      + rewrite wk_refl, <- subst_ren_wk_up2; eauto.
    - intros * _ IHA _ IHx _ IHP _ IHhr _ IHy _ IHe **.
      rewrite <- wk_transport; erewrite (subst_ren_wk_up (s := set)).
      assert [|- Δ ,, A⟨ρ⟩ @ set] by (econstructor; tea; eauto).
      econstructor; eauto.
      + rewrite <- subst_ren_wk_up; eauto.
    - intros; cbn; econstructor; eauto.
    - intros; cbn; econstructor; eauto.
    - intros * _ IHA _ IHP _ IHh _ IHt **.
      rewrite <- wk_squashElim; erewrite (subst_ren_wk_up (s := prop)).
      assert [|- Δ ,, (tSquash A)⟨ρ⟩ @ prop] by (econstructor; tea; cbn; econstructor; eauto).
      eapply wfTermSquashElim; [now apply IHA|now apply IHP| |now apply IHt].
      rewrite wk_elimInhabitsHypTy; now apply IHh.
    - intros; cbn; econstructor; eauto.
    - intros; cbn; econstructor; eauto.
    - intros * _ IHA _ IHP _ IHh _ IHt **.
      rewrite <- wk_boxElim; erewrite (subst_ren_wk_up (s := set)).
      assert [|- Δ ,, (tBox A)⟨ρ⟩ @ set] by (econstructor; tea; cbn; econstructor; eauto).
      eapply wfTermBoxElim; [now apply IHA|now apply IHP| |now apply IHt].
      rewrite wk_elimBoxHypTy; now apply IHh.
    - intros; cbn; now econstructor.
    - intros; cbn; econstructor; eauto.
      now apply H6.
(*
    - intros * _ IH **; cbn.
      econstructor.
      now apply IH.
    - intros; cbn; constructor; eauto.
      + now change (arr tNat tNat) with (arr tNat tNat)⟨ρ⟩.
      + rewrite <- run_ren with (ρ := ρ); now apply H4.
    - intros * **.
      unfold ren1, Ren1_well_wk; rewrite tTotal_ren.
      cbn in *; constructor; eauto.
      rewrite <- run_ren with (ρ := ρ); eauto.
*)
    - intros * _ IHt _ IHAB ? ρ ?.
      econstructor.
      1: now eapply IHt.
      now eapply IHAB.
    - intros * _ IHA _ IHAA' _ IHBB' ? ρ ?.
      cbn.
      econstructor.
      + now eapply IHA.
      + now eapply IHAA'.
      + eapply IHBB' with (ρ := wk_up _ _ ρ).
        econstructor ; tea.
        now eapply IHA.
    - intros ?????????? ih **.
      do 2 rewrite <- wk_sig; econstructor; eauto.
      eapply ih; econstructor; eauto.
    - intros * _ IHA _ IHx _ IHy **.
      rewrite <- 2!wk_Id; econstructor; eauto.
    - intros; cbn; econstructor; eauto.
    - intros; cbn; econstructor; eauto.
    - intros * _ IHA ? ρ ?.
      eapply TypeRefl.
      now eapply IHA.
    - intros * _ IH ? ρ ?.
      econstructor.
      now eapply IH.
    - intros * _ IH ? ρ ?.
      now econstructor ; eapply IH.
    - intros * _ IHA _ IHB ? ρ ?.
      eapply TypeTrans.
      + now eapply IHA.
      + now eapply IHB.
    - intros * _ IHA _ IHt _ IHu ? ρ ?.
      cbn.
      eapply convtm_meta_conv.
      1: econstructor.
      + now eapply IHA.
      + eapply IHt with (ρ := wk_up _ _ ρ).
        econstructor ; tea.
        now eapply IHA.
      + now eapply IHu.
      + now asimpl.
      + now asimpl.
    - intros; cbn.
      unfold ren1, Ren1_well_wk; rewrite (quote_ren t ρ); [|tea].
      econstructor; eauto using closed0_ren, dnf_ren, wk_inj.
    - intros; cbn; now econstructor.
    - intros; cbn; now econstructor.
    - intros; cbn; econstructor; eauto.
      now apply H8.
(*
    - intros * H IH **; cbn.
      unfold ren1, Ren1_well_wk.
      rewrite quote_ren; eauto using wk_inj.
      constructor; [now apply IH|now apply dnf_ren|now apply closed0_ren].
    - intros * * He IHe **; cbn.
      constructor.
      now apply IHe.
    - intros * ? IHt ? IHrun ?? ? IHnil ? IHval **.
      cbn; unfold ren1, Ren1_well_wk.
      rewrite !qNat_ren.
      eapply TermStepRed.
      + now apply IHt.
      + now rewrite <- run_ren with (ρ := ρ); apply IHrun.
      + now apply dnf_ren.
      + now apply closed0_ren.
      + intros k' Hk.
        unshelve eassert (Hnil := IHnil k' Hk Δ ρ _); [tea|].
        rewrite <- qRun_ren; [|tea].
        apply Hnil.
      + cbn - [qRun] in IHval.
        unshelve eassert (Hval := IHval Δ ρ _); [tea|].
        rewrite <- qRun_ren; [|tea].
        rewrite !qNat_ren in Hval.
        apply Hval.
    - intros; cbn.
      constructor; eauto using dnf_ren, closed0_ren.
      + change (arr tNat tNat) with (arr tNat tNat)⟨ρ⟩; now eauto.
      + rewrite <- run_ren with (ρ := ρ); now apply H4.
    - intros * ? IHt ? IHrun ?? ? IHnil ? IHval **.
      cbn - [tTotal].
      unfold ren1, Ren1_well_wk.
      rewrite tTotal_ren, qEvalTm_ren, !qNat_ren.
      apply TermReflectRed.
      + now apply IHt.
      + now rewrite <- run_ren with (ρ := ρ); apply IHrun.
      + now apply dnf_ren.
      + now apply closed0_ren.
      + intros k' Hk.
        unshelve eassert (Hnil := IHnil k' Hk Δ ρ _); [tea|].
        rewrite <- qRun_ren; [|tea].
        apply Hnil.
      + cbn - [qRun] in IHval.
        unshelve eassert (Hval := IHval Δ ρ _); [tea|].
        rewrite <- qRun_ren; [|tea].
        rewrite !qNat_ren in Hval.
        apply Hval.
    - intros.
      unfold ren1, Ren1_well_wk.
      rewrite tTotal_ren; cbn in *; constructor; eauto using dnf_ren, closed0_ren.
      rewrite <- run_ren with (ρ := ρ); eauto.
*)
    - intros * _ IHA _ IHAA' _ IHBB' ? ρ ?.
      cbn.
      econstructor.
      + now eapply IHA.
      + now eapply IHAA'.
      + eapply IHBB' with (ρ := wk_up _ _ ρ).
        pose (IHA _ ρ H).
        econstructor; tea; now econstructor.
    - intros * _ IHf _ IHu ? ρ ?.
      cbn.
      red in IHf.
      cbn in IHf.
      eapply convtm_meta_conv.
      1: econstructor.
      + now eapply IHf.
      + now eapply IHu.
      + now asimpl.
      + now asimpl.
    - intros * _ IHA _ IHA' _ IHA'' _ IHe ? ρ ?.
      cbn; econstructor; try easy.
      apply (IHe _ (wk_up _ _ ρ)).
      now econstructor.
    - intros * _ IHf ? ρ ?.
      cbn.
      rewrite <- shift_upRen.
      now apply TermFunEta, IHf.
    - intros * ? ih **; cbn; econstructor; now apply ih.
    - intros * ? ihP ? ihhz ? ihhs ? ihn **; cbn.
      erewrite (subst_ren_wk_up (s := set)).
      eapply TermNatElimCong.
      * eapply ihP; econstructor; tea; now econstructor.
      * eapply convtm_meta_conv.
        1: now eapply ihhz.
        2: reflexivity.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * now eapply ihn.
    - intros * ? ihP ? ihhz ? ihhs **.
      erewrite (subst_ren_wk_up (s := set)).
      eapply TermNatElimZero; fold ren_term.
      * eapply ihP; econstructor; tea; now econstructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
    - intros * ? ihP ? ihhz ? ihhs ? ihn **.
      erewrite (subst_ren_wk_up (s := set)).
      eapply TermNatElimSucc; fold ren_term.
      * eapply ihP; econstructor; tea; now econstructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * now eapply ihn.
    - intros * ? ihP ? ihe **; cbn.
      erewrite (subst_ren_wk_up (s := s)).
      eapply TermEmptyElimCong.
      * eapply ihP; econstructor; tea; now econstructor.
      * now eapply ihe.
    - intros * ????? ih ** ; do 2 rewrite <- wk_sig.
      econstructor; eauto.
      eapply ih; econstructor; tea; econstructor; eauto.
    - intros * ? ihA₀ ? ihA ? ihA' ? ihB ? ihB' ? iha ? ihb Δ ρ **.
      rewrite <- wk_sig, <- !wk_pair.
      assert [|-[de] Δ,, A⟨ρ⟩ @ set] by now econstructor.
      econstructor; eauto.
      rewrite <- subst_ren_wk_up; now apply ihb.
    - intros * ? ihp Δ ρ **.
      rewrite <- wk_sig, <- wk_pair.
      econstructor; rewrite wk_sig; eauto.
    - intros * ? ih **. econstructor; now eapply ih.
    - intros * ??? ihB ** ; rewrite <- wk_fst; rewrite <- wk_pair; econstructor; eauto.
      1: eapply ihB; econstructor; eauto.
      rewrite <- subst_ren_wk_up; eauto.
    - intros * ? ih **.
      unshelve erewrite (subst_ren_wk_up (s := set)); tea; cbn.
      econstructor; now eapply ih.
    - intros * ??? ihB **.
      rewrite <- wk_snd; rewrite <- wk_pair.
      unshelve erewrite (subst_ren_wk_up (s := set)).
      2:econstructor; eauto.
      1: eapply ihB; econstructor; eauto.
      rewrite <- subst_ren_wk_up; eauto.
    - intros * _ IHA _ IHx _ IHy **.
      rewrite <- 2! wk_Id; econstructor; eauto.
    - intros * _ IHA _ IHx **.
      rewrite <- 2!wk_refl, <- wk_Id; econstructor; eauto.
    - intros * _ IHA0 _ IHx0 _ IHA _ IHx _ IHP _ IHhr _ IHy _ IHe **.
      rewrite <- 2!wk_idElim; erewrite (subst_ren_wk_up2 (s := set) (s' := set)).
      assert [|- Δ ,, A⟨ρ⟩ @ set] by (econstructor; tea; eauto).
      econstructor; eauto.
      + rewrite 2!(wk_up_wk1 ρ).
        eapply IHP; econstructor; tea.
        rewrite <- wk_Id; econstructor.
        * rewrite <- wk_up_wk1, wk_step_wk1; eauto.
        * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; eauto.
        * rewrite <- wk_up_wk1, wk1_ren_on; cbn; econstructor; tea; econstructor.
      + rewrite wk_refl, <- subst_ren_wk_up2; eauto.
    - intros * _ IHA _ IHx _ IHP _ IHhr _ IHy _ IHA' _ IHz _ IHAA' _ IHxy _ IHxz **.
      rewrite <- wk_idElim; erewrite (subst_ren_wk_up2 (s := set) (s' := set)).
      assert [|- Δ ,, A⟨ρ⟩ @ set] by (econstructor; tea; eauto).
      econstructor; eauto.
      + rewrite 2!(wk_up_wk1 ρ).
        eapply IHP; econstructor; tea.
        rewrite <- wk_Id; econstructor.
        * rewrite <- wk_up_wk1, wk_step_wk1; eauto.
        * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; eauto.
        * rewrite <- wk_up_wk1, wk1_ren_on; cbn; econstructor; tea; econstructor.
      + rewrite wk_refl, <- subst_ren_wk_up2; eauto.
    - intros * _ IHA0 _ IHA _ IHx _ IHP _ IHhr _ IHy _ IHe **.
      rewrite <- 2!wk_transport; erewrite (subst_ren_wk_up (s := set)).
      assert [|- Δ ,, A⟨ρ⟩ @ set] by (econstructor; tea; eauto).
      econstructor; eauto.
      + rewrite <- subst_ren_wk_up; eauto.
    - intros * _ IHA _ IHP _ IHhr _ IHxy _ IHe **.
      rewrite <- wk_transport; erewrite (subst_ren_wk_up (s := set)).
      assert [|- Δ ,, A⟨ρ⟩ @ set] by (econstructor; tea; eauto).
      econstructor; eauto.
      + rewrite <- subst_ren_wk_up; eauto.
    - intros; cbn; econstructor; eauto.
    - intros; cbn; econstructor; eauto.
    - intros * _ IHA0 _ IHA _ IHP _ IHh _ IHt **.
      rewrite <- 2!wk_squashElim; erewrite (subst_ren_wk_up (s := prop)).
      assert [|- Δ ,, (tSquash A)⟨ρ⟩ @ prop] by (econstructor; tea; cbn; econstructor; eauto).
      eapply TermSquashElimCong; [now apply IHA0|now apply IHA|now apply IHP| |now apply IHt].
      rewrite wk_elimInhabitsHypTy; now apply IHh.
    - intros * _ IHA _ IHP _ IHh _ IHA' _ IHAA' _ IHa **.
      rewrite <- wk_squashElim; erewrite (subst_ren_wk_up (s := prop)).
      assert [|- Δ ,, (tSquash A)⟨ρ⟩ @ prop] by (econstructor; tea; cbn; econstructor; eauto).
      eapply TermSquashElimInhabits; [now apply IHA|now apply IHP| |now apply IHA'|now apply IHAA'|now apply IHa].
      rewrite wk_elimInhabitsHypTy; now apply IHh.
    - intros; cbn; econstructor; eauto.
    - intros; cbn; econstructor; eauto.
    - intros * _ IHA0 _ IHA _ IHP _ IHh _ IHt **.
      rewrite <- 2!wk_boxElim; erewrite (subst_ren_wk_up (s := set)).
      assert [|- Δ ,, (tBox A)⟨ρ⟩ @ set] by (econstructor; tea; cbn; econstructor; eauto).
      eapply TermBoxElimCong; [now apply IHA0|now apply IHA|now apply IHP| |now apply IHt].
      rewrite wk_elimBoxHypTy; now apply IHh.
    - intros * _ IHA _ IHP _ IHh _ IHA' _ IHAA' _ IHa **.
      rewrite <- wk_boxElim; erewrite (subst_ren_wk_up (s := set)).
      assert [|- Δ ,, (tBox A)⟨ρ⟩ @ set] by (econstructor; tea; cbn; econstructor; eauto).
      eapply TermBoxElimReturn; [now apply IHA|now apply IHP| |now apply IHA'|now apply IHAA'|now apply IHa].
      rewrite wk_elimBoxHypTy; now apply IHh.
    - intros * _ IHt ? ρ ?.
      now econstructor.
    - intros * _ IHt _ IHA ? ρ ?.
      now econstructor.
    - intros * _ IHt ? ρ ?.
      now econstructor.
    - intros * _ IHt _ IHt' ? ρ ?.
      now econstructor.
    - intros * _ IHt _ IHt' ? ρ ?.
      eapply TermPropIrrel; [now eapply IHt|now eapply IHt'].
  Qed.

End TypingWk.

(** ** A first set of boundary conditions *)

(** These lemmas assert that various boundary conditions, ie that if a certain typing-like relation
holds, some of its components are themselves well-formed. For instance, if [Γ |- t ⤳* u : A @ s] then
[Γ |- t : A @ s ]. The tactic boundary automates usage of these lemmas. *)

(** We cannot prove yet that all boundaries are well-typed: this needs stability of typing
by substitution and injectivity of type constructors, which we get from the logical relation.*)

Section Boundaries.
  Import DeclarativeTypingData.

  Section TypingBoundaries.

    Let PCon (Γ : context) := True.
    Let PTy (Γ : context) (A : term) (s : sort) := [|- Γ].
    Let PTm (Γ : context) (s : sort) (A t : term) := [|- Γ].
    Let PTyEq (Γ : context) (s : sort) (A B : term) := [|- Γ].
    Let PTmEq (Γ : context) (s : sort) (A t u : term) := [|- Γ].

    Theorem typing_boundary : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
    Proof.
      subst PCon PTy PTm PTyEq PTmEq.
      apply WfDeclInduction; eauto.
    Qed.

  End TypingBoundaries.

  Definition boundary_ctx_ctx {Γ A s} : [|- Γ,, A @ s] -> [|- Γ].
  Proof.
    now inversion 1.
  Qed.

  Definition boundary_ctx_tip {Γ A s} : [|- Γ,, A @ s] -> [Γ |- A @ s].
  Proof.
    now inversion 1.
  Qed.

  Definition boundary_tm_ctx {Γ} {t A s} :
      [ Γ |- t : A @ s ] ->
      [ |- Γ ].
  Proof.
    apply typing_boundary.
  Qed.

  Definition boundary_ty_ctx {Γ} {A s} :
      [ Γ |- A @ s ] ->
      [ |- Γ ].
  Proof.
    induction 1; now eauto using boundary_tm_ctx.
  Qed.

  Definition boundary_tm_conv_ctx {Γ} {t u A s} :
      [ Γ |- t ≅ u : A @ s ] ->
      [ |- Γ ].
  Proof.
      induction 1 ; now eauto using boundary_tm_ctx, boundary_ty_ctx.
  Qed.

  Definition boundary_ty_conv_ctx {Γ} {A B s} :
      [ Γ |- A ≅ B @ s ] ->
      [ |- Γ ].
  Proof.
    induction 1 ; now eauto using boundary_ty_ctx, boundary_tm_conv_ctx.
  Qed.


  Definition boundary_red_l {Γ t u K} :
    [ Γ |- t ⤳* u ∈ K] ->
    match K with istype s => [ Γ |- t @ s ] | isterm A s => [ Γ |- t : A @ s ] end.
  Proof.
    destruct 1; assumption.
  Qed.

  Definition boundary_red_tm_l {Γ t u A s} :
    [ Γ |- t ⤳* u : A @ s] ->
    [ Γ |- t : A @ s ].
  Proof.
    apply @boundary_red_l with (K := isterm A s).
  Qed.

  Definition boundary_red_ty_l {Γ s A B} :
    [ Γ |- A ⤳* B @ s ] ->
    [ Γ |- A @ s ].
  Proof.
    apply @boundary_red_l with (K := istype s).
  Qed.

End Boundaries.

#[export] Hint Resolve
  boundary_ctx_ctx boundary_ctx_tip boundary_tm_ctx
  boundary_ty_ctx boundary_tm_conv_ctx boundary_ty_conv_ctx
  boundary_red_tm_l
  boundary_red_ty_l : boundary.


(** ** Typed reduction implies untyped reduction *)

Section TypeErasure.
  Import DeclarativeTypingData.

Lemma redtmdecl_red Γ t u A {s} :
  [Γ |- t ⤳* u : A @ s] ->
  [t ⤳* u].
Proof.
apply reddecl_red.
Qed.

Lemma redtydecl_red Γ A B {s} :
  [Γ |- A ⤳* B @ s] ->
  [A ⤳* B].
Proof.
apply reddecl_red.
Qed.

End TypeErasure.

(** ** Inclusion of the various reductions in conversion *)

Definition RedConvC {Γ} {t u : term} {K} :
    [Γ |- t ⤳* u ∈ K] ->
    match K with istype s => [Γ |- t ≅ u @ s] | isterm A s => [Γ |- t ≅ u : A @ s] end.
Proof.
apply reddecl_conv.
Qed.

Definition RedConvTeC {Γ s} {t u A : term} :
    [Γ |- t ⤳* u : A @ s] ->
    [Γ |- t ≅ u : A @ s].
Proof.
apply @RedConvC with (K := isterm A s).
Qed.

Definition RedConvTyC {Γ s} {A B : term} :
    [Γ |- A ⤳* B @ s] ->
    [Γ |- A ≅ B @ s].
Proof.
apply @RedConvC with (K := istype s).
Qed.

(** Some derived rules *)

Lemma simple_TermApp : forall Γ A B t u,
  [Γ |- t : arr A B @ set] -> [Γ |- u : A @ set] -> [Γ |- tApp t u set : B @ set].
Proof.
intros.
replace B with B⟨↑⟩[u..] by now bsimpl.
eapply wfTermApp; tea.
Qed.

Lemma simple_TermAppCong : forall Γ A B t t' u u',
  [Γ |- t ≅ t' : arr A B @ set] -> [Γ |- u ≅ u' : A @ set] -> [Γ |- tApp t u set ≅ tApp t' u' set : B @ set].
Proof.
intros.
replace B with B⟨↑⟩[u..] by now bsimpl.
eapply TermAppCong; tea.
Qed.

Lemma simple_TermLambdaCong : forall Γ A B t t',
  [Γ |- A @ set] ->
  [Γ,, A @ set |- t ≅ t' : B⟨↑⟩ @ set] -> [Γ |- tLambda A set t ≅ tLambda A set t' : arr A B @ set].
Proof.
intros; eapply TermLambdaCong; tea; now apply TypeRefl.
Qed.

Lemma wfTermAnd : forall Γ A B,
  [Γ |- A : U @ set] -> [Γ |- B : U @ set] -> [Γ |- tAnd A B : U @ set].
Proof.
intros.
apply wfTermSig; [tea|].
rewrite <- (@wk1_ren_on Γ set A).
change U with U⟨@wk1 Γ set A⟩.
apply typing_wk; [tea|].
econstructor; [|now econstructor].
now eapply boundary_tm_ctx.
Qed.

#[local] Ltac auto_type :=
  try match goal with
  | |- [|-[de] _] => do 2 red
  | |- [_ |-[de] _ @ _] => do 2 red
  | |- [_ |-[de] _ : _ @ _] => do 2 red
  end; eauto using WfContextDecl, TypingDecl, WfTypeDecl.

Lemma tEval_decl_cong : forall Γ t t' k k' v v',
  [Γ |- t ≅ t' : arr tNat tNat @ set] ->
  [Γ |- k ≅ k' : tNat @ set] ->
  [Γ |- v ≅ v' : tNat @ set] ->
  [Γ |- tEval t k v ≅ tEval t' k' v' : U @ set].
Proof.
intros.
assert [|- Γ] by now eapply boundary_tm_conv_ctx.
assert [|- Γ,, tNat @ set] by (econstructor; [tea|now econstructor]).
assert [Γ,, tNat @ set |- tNat @ set] by now econstructor.
assert [Γ |- arr tNat tNat @ set].
{ eapply wfTypeProd; tea. now econstructor. }
eapply simple_TermAppCong; tea.
change (arr (arr tNat tNat) U) with (arr (arr tNat tNat) U)[k..].
eapply TermNatElimCong.
+ eapply TypeRefl.
  eapply wfTypeProd; [eapply wfTypeProd|]; tea.
  - do 2 econstructor; [tea|now econstructor].
  - do 2 econstructor; [tea|eapply wfTypeProd]; cbn; auto_type.
+ change (arr (arr tNat tNat) U)[tZero..] with (arr (arr tNat tNat) U).
  eapply simple_TermLambdaCong; tea.
  apply TermIdCong.
  - apply TermRefl; auto_type.
  - apply TermRefl.
    change tNat with tNat[tZero..].
    eapply wfTermApp; [|auto_type].
    eapply wfVar; [|econstructor].
    auto_type.
  - apply TermSuccCong.
    repeat rewrite <- (@wk1_ren_on Γ set tPNat).
    change tNat with tNat⟨@wk1 Γ set tPNat⟩.
    eapply typing_wk; [tea|].
    auto_type.
+ apply TermRefl.
  change (elimSuccHypTy (arr (arr tNat tNat) U)) with (arr tNat (arr (arr (arr tNat tNat) U) (arr (arr tNat tNat) U))).
  eapply wfTermLam; [auto_type|cbn].
  eapply wfTermLam; [eauto 10 using WfContextDecl, TypingDecl, WfTypeDecl|].
  eapply wfTermLam; [repeat econstructor; tea|].
  match goal with |- TypingDecl ?Γ _ _ _ => assert [|- Γ] end.
  { repeat econstructor; tea. }
  apply wfTermAnd.
  - apply wfTermId; auto_type.
    eapply simple_TermApp with tNat; first [eapply wfVar|apply wfTermZero]; tea.
    econstructor.
  - change U with U[(tShift (tRel 0))..]; eapply (wfTermApp (A := tPNat)).
    * eapply wfVar; [auto_type|].
      change (tProd tPNat set U) with (tProd tPNat set U)⟨↑⟩⟨↑⟩ at 1.
      do 2 econstructor.
    * eapply wfTermLam; [auto_type|].
      match goal with |- TypingDecl ?Γ _ _ _ => assert [|- Γ] by auto_type end.
      apply simple_TermApp with tNat; [|econstructor]; eapply wfVar; tea.
      { change (arr tNat tNat⟨↑⟩) with (arr tNat tNat)⟨↑⟩⟨↑⟩; do 2 econstructor. }
      { change tNat with tNat⟨↑⟩ at 7; econstructor. }
+ tea.
Qed.

(*
Lemma tTotal_decl_cong : forall Γ t t' u u',
  [Γ |- run : arr tNat (arr tNat (arr tNat tNat)) @ set] ->
  [Γ |- t ≅ t' : arr tNat tNat @ set] ->
  [Γ |- u ≅ u' : tNat @ set] ->
  [Γ |- tTotal t u ≅ tTotal t' u' : U @ set].
Proof.
intros.
assert [|- Γ] by now eapply boundary_tm_conv_ctx.
assert [|- Γ,, tNat @ set] by (constructor; [tea|now constructor]).
apply tEval_decl_cong.
- eapply simple_TermAppCong with tNat; tea.
  eapply simple_TermAppCong with tNat.
  * now apply TermRefl.
  * now apply TermQuoteCong.
- apply TermStepCong; tea.
- cbn; now eapply simple_TermAppCong with tNat.
Qed.
*)

(** ** Weakenings of reduction *)

Lemma redtmdecl_wk {Γ Δ t u A s} (ρ : Δ ≤ Γ) :
  [|- Δ ] -> [Γ |- t ⤳* u : A @ s] -> [Δ |- t⟨ρ⟩ ⤳* u⟨ρ⟩ : A⟨ρ⟩ @ s].
Proof.
  intros * ? []; split.
  - now apply typing_wk.
  - apply credalg_wk; now eauto using wk_inj.
  - now apply typing_wk.
Qed.

Lemma redtydecl_wk {Γ Δ A B s} (ρ : Δ ≤ Γ) :
  [|- Δ ] -> [Γ |- A ⤳* B @ s] -> [Δ |- A⟨ρ⟩ ⤳* B⟨ρ⟩ @ s].
Proof.
  intros * ? []; split.
  - now apply typing_wk.
  - apply credalg_wk; now eauto using wk_inj.
  - now apply typing_wk.
Qed.

(** ** Derived rules for multi-step reduction *)

Lemma redtmdecl_app Γ A sA B sB f f' t :
  [ Γ |- f ⤳* f' : tProd A sA B @ sB ] ->
  [ Γ |- t : A @ sA ] ->
  [ Γ |- tApp f t sA ⤳* tApp f' t sA : B[t..] @ sB ].
Proof.
  intros [] ?; split.
  + now econstructor.
  + now apply redalg_app.
  + econstructor; [tea|now apply TermRefl].
Qed.

Lemma redtmdecl_conv Γ t u A A' {s} :
  [Γ |- t ⤳* u : A @ s] ->
  [Γ |- A ≅ A' @ s] ->
  [Γ |- t ⤳* u : A' @ s].
Proof.
  intros [] ?; split.
  + now econstructor.
  + assumption.
  + now econstructor.
Qed.

Lemma redtydecl_term Γ A B s :
  [ Γ |- A ⤳* B : tSort s @ set] -> [Γ |- A ⤳* B @ s ].
Proof.
  intros []; split.
  + now econstructor.
  + assumption.
  + now econstructor.
Qed.

#[export] Instance RedTermTrans Γ s A : Transitive (red_tm Γ s A).
Proof.
  intros t u r [] []; split.
  + assumption.
  + now etransitivity.
  + now eapply TermTrans.
Qed.

#[export] Instance RedTypeTrans Γ s : Transitive (red_ty Γ s).
Proof.
  intros t u r [] []; split.
  + assumption.
  + now etransitivity.
  + now eapply TypeTrans.
Qed.

(** ** Bundling the properties together in an instance *)

Module WeakDeclarativeTypingProperties.
  Export DeclarativeTypingData.

  Import WeakDeclarativeTypingData.

  #[export, refine] Instance WfCtxDeclProperties : WfContextProperties (ta := de) := {}.
  Proof.
    1-2: now econstructor.
    all: boundary.
  Qed.

  #[export, refine] Instance WfTypeDeclProperties : WfTypeProperties (ta := de) := {}.
  Proof.
    all: try now econstructor.
    - intros.
      now eapply typing_wk.
  Qed.

  #[export, refine] Instance TypingDeclProperties : TypingProperties (ta := de) := {}.
  Proof.
    all: try (intros; now econstructor).
    - intros.
      now eapply typing_wk.
(*
    - intros.
      eapply wfTermConv; [constructor; tea|].
      + eapply TermTrans; [|eapply TermSym]; tea.
      + eapply TermTrans; [|eapply TermSym]; tea.
      + now apply convUniv, tTotal_decl_cong.*)
    - intros.
      econstructor ; tea.
      now apply TypeSym, RedConvTyC.
  Qed.

  #[export, refine] Instance ConvTypeDeclProperties : ConvTypeProperties (ta := de) := {}.
  Proof.
  - now econstructor.
  - intros.
    econstructor ; red ; intros.
    all: now econstructor.
  - intros.
    now apply typing_wk.
  - intros.
    eapply TypeTrans ; [eapply TypeTrans | ..].
    2: eassumption.
    2: eapply TypeSym.
    all: now eapply RedConvTyC.
  - econstructor.
    now econstructor.
  - econstructor.
    now econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  Qed.

  #[export, refine] Instance ConvTermDeclProperties : ConvTermProperties (ta := de) := {}.
  Proof.
  - intros.
    econstructor ; red ; intros.
    all: now econstructor.
  - intros.
    now econstructor.
  - intros.
    now eapply typing_wk.
  - intros.
    econstructor; [|tea].
    eapply TermTrans ; [eapply TermTrans |..].
    2: eassumption.
    2: eapply TermSym.
    all: now eapply RedConvTeC.
  - intros * ? H; apply H.
  - intros.
    now econstructor.
  - intros.
    now econstructor.
  - intros.
    econstructor; tea; now eapply TypeRefl.
  - intros.
    eapply TermTrans; [|now eapply TermFunEta].
    eapply TermTrans; [now eapply TermSym, TermFunEta|].
    econstructor; tea.
    all: now econstructor.
  - now do 2 econstructor.
  - now do 2 econstructor.
  - now econstructor.
  - intros.
    eapply TermTrans; [|now econstructor].
    eapply TermTrans; [eapply TermSym; now econstructor|].
    econstructor; tea; now apply TypeRefl.
  - now do 2 econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  - intros; now eapply TermPropIrrel.
  Qed.

  #[export, refine] Instance ConvNeuDeclProperties : ConvNeuProperties (ta := de) := {}.
  Proof.
  - split; red.
    + intros ?? []; split; tea; now eapply TermSym.
    + intros ??? [] []; split; tea; now eapply TermTrans.
  - intros ?????? [] ?; split; tea; now eapply TermConv.
  - intros * ? []; split.
    + intros; eapply whne_ren; eauto using wk_inj.
    + intros; eapply whne_ren; eauto using wk_inj.
    + now eapply typing_wk.
  - intros * []; eauto.
  - intros *; split; now econstructor.
  - intros * [] ?; split; [now constructor|now constructor|now eapply TermAppCong].
  - intros ???????????? []; split; now econstructor.
  - intros ??????? []; split; now econstructor.
  - intros; split; [constructor|constructor|]; now econstructor.
  - intros ????? []; split; now econstructor.
  - intros ????? []; split; now econstructor.
  - intros * ??????? []; split; now econstructor.
  - intros * ? HA Hx Hx' HP Hhr Hy Hy' He **; split; [now constructor|now constructor|].
    assert (Hl : [Γ |- tTransport A x P hr y e ≅ tTransport A x₀ P hr y₀ e : P[y..] @ s]).
    { eapply TermTransportCong; tea.
      + now eapply TypeRefl.
      + eapply TypeTrans; [tea|now eapply TypeSym].
      + eapply TermTrans; [tea|now eapply TermSym].
      + eapply TermTrans; [tea|now eapply TermSym]. }
    eapply TermTrans; [eapply TermSym; exact Hl|].
    now eapply TermTransportCong.
  - intros * ???? []; split; [now constructor|now constructor|].
    now eapply TermSquashElimCong.
  - intros * ???? []; split; [now constructor|now constructor|].
    now eapply TermBoxElimCong.
  - intros * ???????; econstructor; eauto using whne.
    econstructor; tea.
  - intros * ???? []; split; eauto using whne.
    econstructor; tea.
(*
  - intros; econstructor; now econstructor.
  - intros; econstructor; eauto using whne.
    eapply TermConv; [now constructor|].
    assert [|- Γ] by gen_typing.
    now eapply convUniv, convtm_nat.
  - intros; econstructor; eauto using whne.
    eapply TermConv; [now constructor|].
    assert [|- Γ] by gen_typing.
    eapply convUniv, tTotal_decl_cong; [tea|tea|now symmetry].
*)
  Qed.

  #[export, refine] Instance RedTermDeclProperties : RedTermProperties (ta := de) := {}.
  Proof.
  - intros.
    now eapply redtmdecl_wk.
  - intros; now eapply redtmdecl_red.
  - intros. now eapply boundary_red_tm_l.
  - intros; split.
    + repeat (econstructor; tea).
    + eapply redalg_one_step; econstructor.
    + now econstructor.
  - intros; split.
    + repeat (econstructor; tea).
      now eapply boundary_tm_ctx.
    + eapply redalg_one_step; econstructor.
    + now econstructor.
  - intros; split.
    + repeat (econstructor; tea).
    + eapply redalg_one_step; econstructor.
    + now econstructor.
  - intros; now eapply redtmdecl_app.
  - intros * ??? []; split.
    + repeat (econstructor; tea).
    + now eapply redalg_natElim.
    + econstructor; first [eassumption|now apply TermRefl|now apply TypeRefl].
  - intros * ? []; split.
    + repeat (econstructor; tea).
    + now eapply redalg_natEmpty.
    + econstructor; first [eassumption|now apply TermRefl|now apply TypeRefl].
  - intros; split; refold.
    + econstructor; now econstructor.
    + eapply redalg_one_step; econstructor.
    + now econstructor.
  - intros * [? r ?]; split; refold.
    + now econstructor.
    + now apply redalg_fst.
    + now econstructor.
  - intros; split; refold.
    + econstructor; now econstructor.
    + eapply redalg_one_step; econstructor.
    + now econstructor.
  - intros * [? r ?]; split; refold.
    + now econstructor.
    + now apply redalg_snd.
    + now econstructor.
  - intros **; split; refold.
    + econstructor; tea.
      econstructor.
      1: econstructor; tea; now econstructor.
      econstructor.
      1: now econstructor.
      1,2: econstructor; tea.
      1: now econstructor.
      eapply TermTrans; tea; now econstructor.
    + eapply redalg_one_step; econstructor.
    + now econstructor.
  - intros * ????? []; split; refold.
    + now econstructor.
    + now eapply redalg_idElim.
    + econstructor; tea; now (eapply TypeRefl + eapply TermRefl).
(*
  - intros; split.
    + now constructor.
    + econstructor; [|reflexivity].
      now constructor.
    + now constructor.
  - intros; split.
    + econstructor; now eapply lrefl.
    + now apply redalg_quote.
    + now constructor.
  - intros.
    assert [|- Γ] by gen_typing.
    split.
    + constructor; eauto using convtm_qNat.
      now apply convtm_qNat.
    + apply redalg_one_step.
      match goal with H : EvalStep _ _ _ _ _ |- _ => destruct H as [[]] end.
      econstructor; tea.
    + match goal with H : EvalStep _ _ _ _ _ |- _ => destruct H end.
      eapply TermStepRed; tea.
  - intros; split.
    + constructor; [now eapply lrefl|now eapply lrefl|tea].
    + apply redalg_step; tea.
    + constructor; tea.
  - intros.
    assert [|- Γ] by gen_typing.
    assert [Γ |- tTotal t (qNat u) ≅ tTotal t₀ (qNat u)].
    { eapply convUniv, tTotal_decl_cong; tea.
      now apply convtm_qNat. }
    split. 
    + eapply wfTermConv; [apply wfTermReflect|now eapply TypeSym]; eauto.
      * eapply TermTrans; [eapply TermSym|]; tea.
      * now apply convtm_qNat.
    + apply redalg_one_step.
      match goal with H : EvalStep _ _ _ _ _ |- _ => destruct H as [[]] end.
      econstructor; tea.
    + match goal with H : EvalStep _ _ _ _ _ |- _ => destruct H end.
      eapply TermConv; [eapply TermReflectRed; tea|].
      * eapply TermTrans; [eapply TermSym|]; tea.
      * now apply TypeSym.
  - intros; split.
    + constructor; [now eapply lrefl|now eapply lrefl|tea].
    + apply redalg_reflect; tea.
    + constructor; tea.
*)
  - intros; split.
    + eapply wfTermTransport; tea.
      * eapply TermTrans; [tea|now eapply TermSym].
      * eapply TermTrans; [tea|now eapply TermSym].
    + now apply redalg_transport.
    + econstructor; tea; now (eapply TypeRefl + eapply TermRefl).
  - intros; split.
    + eapply wfTermTransport; tea.
      * eapply TermTrans; [tea|now eapply TermSym].
      * eapply TermTrans; [now eapply TermSym|tea].
    + now eapply redalg_transport_eval.
    + now econstructor.
  - intros; split.
    + eapply wfTermSquashElim; tea.
      eapply wfTermConv; [|eapply TypeSquashCong, TypeSym; tea].
      econstructor; [tea|now eapply wfTermConv].
    + apply redalg_one_step; now econstructor.
    + now econstructor.
  - intros * ??? []; split.
    + now econstructor.
    + now apply redalg_squashElim.
    + eapply TermSquashElimCong; first [eassumption|now apply TermRefl|now apply TypeRefl].
  - intros; split.
    + eapply wfTermBoxElim; tea.
      eapply wfTermConv; [|eapply TypeBoxCong, TypeSym; tea].
      econstructor; [tea|now eapply wfTermConv].
    + apply redalg_one_step; now econstructor.
    + now econstructor.
  - intros * ??? []; split.
    + now econstructor.
    + now apply redalg_boxElim.
    + eapply TermBoxElimCong; first [eassumption|now apply TermRefl|now apply TypeRefl].
  - intros; split.
    + econstructor; tea; now eapply lrefl.
    + now apply redalg_quote.
    + econstructor; tea.
      now econstructor.
  - intros; split.
    + econstructor; tea.
      eapply ty_conv; [econstructor|]; tea.
      symmetry; apply convty_Id; now symmetry.
    + apply redalg_one_step; now econstructor.
    + econstructor; tea.
  - intros * ??? []; split.
    + econstructor; tea.
    + now apply redalg_inject.
    + econstructor; tea; now econstructor.
  - intros; split.
    + econstructor; tea.
    + apply redalg_one_step; now econstructor.
    + now econstructor.
  - intros; now eapply redtmdecl_conv.
  - intros; split.
    + assumption.
    + reflexivity.
    + now econstructor.
  Qed.

  #[export, refine] Instance RedTypeDeclProperties : RedTypeProperties (ta := de) := {}.
  Proof.
  - intros.
    now eapply redtydecl_wk.
  - intros; now eapply redtydecl_red.
  - intros. now eapply boundary_red_ty_l.
  - intros.
    now eapply redtydecl_term.
  - intros; split.
    + assumption.
    + reflexivity.
    + now econstructor.
  Qed.

  #[export] Instance DeclarativeTypingProperties : GenericTypingProperties de _ _ _ _ _ _ _ _ := {}.

End WeakDeclarativeTypingProperties.
