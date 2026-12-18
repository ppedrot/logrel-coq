(** * LogRel.LogicalRelation.Introductions.Box: reducibility of the box type, its constructor and eliminator. *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe Application.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section BoxRed.
Context `{GenericTypingProperties}.

Lemma BoxRed0 {Γ l A A'} (RA : [Γ ||-<l> A ≅ A' @ prop]) :
  [Γ ||-Box<l> tBox A ≅ tBox A'].
Proof.
  escape; exists A A'; tea.
  1,2: eapply redtywf_refl; gtyping.
  gtyping.
Defined.

Lemma BoxRed {Γ l A A'} (RA : [Γ ||-<l> A ≅ A' @ prop]) :
  [Γ ||-<l> tBox A ≅ tBox A' @ set].
Proof. now apply LRBox', BoxRed0. Defined.

Lemma BoxCongRedU@{i j k l} {Γ l A A'}
    (RP : [LogRel@{i j k l} l | Γ ||- PROP ≅ PROP @ set])
    (RU : [LogRel@{i j k l} l | Γ ||- U ≅ U @ set])
    (RU' := invLRU RU)
    (RA : [LogRel@{i j k l} (URedTy.level RU') | Γ ||- A ≅ A' @ prop]) :
  [RP | _ ||- A ≅ A' : PROP @ _] ->
  [RU | _ ||- tBox A ≅ tBox A' : U @ _].
Proof.
  intros RAP.
  enough [LRU_ RU' | _ ||- tBox A ≅ tBox A' : U @ set] by now eapply irrLREq.
  escape.
  unshelve eexists {| URedTm.te := tBox A |} {| URedTm.te := tBox A' |}; cbn.
  2,4: constructor.
  1,2: eapply redtmwf_refl; now eapply ty_box.
  1: now eapply convtm_box.
  unshelve eapply redTyRecBwd, BoxRed.
  now eapply cumLR.
Qed.

(** The annotation on the right need not be reducible *)
Lemma returnRed0 {Γ l A A0 A' B t t'}
  (RA : [Γ ||-<l> A ≅ A0 @ prop])
  (wfA' : [Γ |- A' @ prop])
  (eqA : [Γ |- A ≅ A' @ prop])
  (Rt : [RA | _ ||- t ≅ t' : _ @ _])
  (RB : [Γ ||-<l> tBox A ≅ B @ set]) :
  [RB | _ ||- tReturn A t ≅ tReturn A' t' : _ @ _].
Proof.
  set (RB' := normRedBoxl (invLRBox RB)).
  enough [LRBox' RB' | _ ||- tReturn A t ≅ tReturn A' t' : _ @ _] by now eapply irrLREq.
  escape.
  assert [Γ |- tBox A' ≅ tBox A @ set] by (symmetry; gtyping).
  assert [Γ |- t' : A' @ prop] by now eapply ty_conv.
  exists (tReturn A t) (tReturn A' t'); cbn.
  1,2: eapply redtmwf_refl.
  - now eapply ty_return.
  - eapply ty_conv; [|tea]; now eapply ty_return.
  - now eapply convtm_return.
  - eapply BoxRedTmEq.returnReq; cbn; tea.
    + now eapply lrefl.
    + now eapply irrLREq.
Qed.

Lemma returnRed {Γ l A A' B t t'}
  (RA : [Γ ||-<l> A ≅ A' @ prop])
  (Rt : [RA | _ ||- t ≅ t' : _ @ _])
  (RB : [Γ ||-<l> tBox A ≅ B @ set]) :
  [RB | _ ||- tReturn A t ≅ tReturn A' t' : _ @ _].
Proof. escape; now eapply returnRed0. Qed.

#[local]
Lemma boxElimPropCongRed {Γ l s A A' P P' h h' t t'}
  (RA : [Γ ||-<l> A ≅ A' @ prop])
  (RB : [Γ ||-<l> tBox A ≅ tBox A' @ set])
  (WP : [Γ ,, tBox A @ set |- P @ s])
  (WP' : [Γ ,, tBox A' @ set |- P' @ s])
  (WPP : [Γ ,, tBox A @ set |- P ≅ P' @ s])
  (RP : forall {t t'} (Rt : [RB | _ ||- t ≅ t' : _ @ _]), [Γ ||-<l> P[t..] ≅ P'[t'..] @ s])
  (Rhyp : [Γ ||-<l> elimBoxHypTy A P ≅ elimBoxHypTy A' P' @ s])
  (Rh : [Rhyp | _ ||- h ≅ h' : _ @ _])
  (Rt : [RB | _ ||- t ≅ t' : _ @ _])
  (Pt : BoxPropEq (normRedBox RB) t t') :
  [RP Rt | _ ||- tBoxElim A P h t ≅ tBoxElim A' P' h' t' : _ @ _].
Proof.
  assert (Rhtm : [Γ |- h : elimBoxHypTy A P @ s] × [Γ |- h' : elimBoxHypTy A' P' @ s] × [Γ |- h ≅ h' : elimBoxHypTy A P @ s]).
  { pose proof (escapeEq Rhyp); escape; prod_splitter; tea; now eapply ty_conv. }
  destruct Rhtm as (?&?&?).
  pose proof (RPt := RP _ _ Rt).
  destruct Pt as [B B' a a' ???? Ra|]; cbn in *.
  - assert (Ra' : [RA | _ ||- a ≅ a' : _ @ _]) by now eapply irrLREq.
    assert (Rret : [RB | _ ||- tReturn A a ≅ tReturn A' a' : _ @ _]) by now eapply returnRed.
    assert (Rret' : [RB | _ ||- tReturn A a ≅ tReturn B' a' : _ @ _]) by now eapply returnRed0.
    assert (RPa : [Γ ||-<l> P[tReturn A⟨↑⟩ (tRel 0)]⇑[a..] ≅ P'[tReturn A'⟨↑⟩ (tRel 0)]⇑[a'..] @ s]).
    { rewrite 2!elimBoxHypTy_cod; exact (RP _ _ Rret). }
    pose proof (Rapp := appcongTerm Rhyp Rh Ra' RPa).
    assert (RPconv : [Γ ||-<l> P[(tReturn A a)..] ≅ P[(tReturn B a)..] @ s]).
    { etransitivity; [exact (RP _ _ Rret')|symmetry; exact RPt]. }
    escape.
    eapply redSubstTmEq; cycle 1.
    + now eapply redtm_boxElimReturn.
    + eapply redtm_boxElimReturn; tea.
      2: now eapply ty_conv.
      etransitivity; [symmetry|]; tea.
    + eapply (irrLRConv RPconv (RP _ _ Rret)).
      eapply irrLREq, Rapp; now rewrite elimBoxHypTy_cod.
  - escape; eapply reflectLR.
    + now eapply ty_boxElim.
    + eapply ty_conv; [|symmetry; tea].
      eapply ty_boxElim; tea; now eapply ty_conv.
    + eapply convneu_boxElim; tea.
      destruct r; now cbn in *.
Qed.

Lemma boxElimCongRed {Γ l s A A' P P' h h' t t'}
  (RA : [Γ ||-<l> A ≅ A' @ prop])
  (RB : [Γ ||-<l> tBox A ≅ tBox A' @ set])
  (WP : [Γ ,, tBox A @ set |- P @ s])
  (WP' : [Γ ,, tBox A' @ set |- P' @ s])
  (WPP : [Γ ,, tBox A @ set |- P ≅ P' @ s])
  (RP : forall {t t'} (Rt : [RB | _ ||- t ≅ t' : _ @ _]), [Γ ||-<l> P[t..] ≅ P'[t'..] @ s])
  (Rhyp : [Γ ||-<l> elimBoxHypTy A P ≅ elimBoxHypTy A' P' @ s])
  (Rh : [Rhyp | _ ||- h ≅ h' : _ @ _])
  (Rt : [RB | _ ||- t ≅ t' : _ @ _]) :
  [RP Rt | _ ||- tBoxElim A P h t ≅ tBoxElim A' P' h' t' : _ @ _].
Proof.
  assert (nRt : [LRBox' (normRedBox RB) | Γ ||- t ≅ t' : _ @ _]) by now eapply irrLREq.
  pose proof (redTmFwd' nRt) as [Rtl%(irrLREq _ RB eq_refl) Rnf%(irrLREq _ RB eq_refl) _ _ _].
  assert (RPconv : [Γ ||-<l> P[(whredtmL nRt).(tmred_whnf)..] ≅ P[t..] @ s]).
  { etransitivity; [exact (RP _ _ Rnf)|symmetry; eapply RP].
    etransitivity; [exact Rtl|exact Rnf]. }
  assert (redl := tmr_wf_red (whredtmL nRt).(tmred_whnf_red)).
  assert (redr := tmr_wf_red (whredtmR nRt).(tmred_whnf_red)).
  eapply redSubstTmEq.
  - eapply (irrLRConv RPconv (RP _ _ Rnf)).
    eapply boxElimPropCongRed; tea.
    exact (nRt.(BoxRedTmEq.prop)).
  - escape; eapply redtm_boxElim; tea.
  - pose proof (escapeEq Rhyp); escape; eapply redtm_boxElim; tea.
    + now eapply ty_conv.
    + eapply redtm_conv; [exact redr|]; cbn; gtyping.
Qed.

End BoxRed.
