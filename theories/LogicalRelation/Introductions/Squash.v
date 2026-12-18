(** * LogRel.LogicalRelation.Introductions.Squash: reducibility of the squash type, its constructor and eliminator. *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe Application.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section SquashRed.
Context `{GenericTypingProperties}.

Lemma SquashRed0 {Γ l A A'} (RA : [Γ ||-<l> A ≅ A' @ set]) :
  [Γ ||-Squash<l> tSquash A ≅ tSquash A'].
Proof.
  escape; exists A A'; tea.
  1,2: eapply redtywf_refl; gtyping.
  gtyping.
Defined.

Lemma SquashRed {Γ l A A'} (RA : [Γ ||-<l> A ≅ A' @ set]) :
  [Γ ||-<l> tSquash A ≅ tSquash A' @ prop].
Proof. now apply LRSquash', SquashRed0. Defined.

Lemma SquashCongRedPROP@{i j k l} {Γ l A A'}
    (RU0 : [LogRel@{i j k l} l | Γ ||- U ≅ U @ set])
    (RU : [LogRel@{i j k l} l | Γ ||- PROP ≅ PROP @ set])
    (RU' := invLRPROP RU)
    (RA : [LogRel@{i j k l} (URedTy.level RU') | Γ ||- A ≅ A' @ set]) :
  [RU0 | _ ||- A ≅ A' : U @ _] ->
  [RU | _ ||- tSquash A ≅ tSquash A' : PROP @ _].
Proof.
  intros RAU.
  enough [LRPROP_ RU' | _ ||- tSquash A ≅ tSquash A' : PROP @ set] by now eapply irrLREq.
  escape.
  unshelve eexists {| PROPRedTm.te := tSquash A |} {| PROPRedTm.te := tSquash A' |}; cbn.
  2,4: constructor.
  1,2: eapply redtmwf_refl; now eapply ty_squash.
  1: now eapply convtm_squash.
  unshelve eapply redTyRecBwd, SquashRed.
  now eapply cumLR.
Qed.

Lemma inhabitsRed {Γ l A A' B t t'}
  (RA : [Γ ||-<l> A ≅ A' @ set])
  (Rt : [RA | _ ||- t ≅ t' : _ @ _])
  (RS : [Γ ||-<l> tSquash A ≅ B @ prop]) :
  [RS | _ ||- tInhabits A t ≅ tInhabits A' t' : _ @ _].
Proof.
  set (RS' := normRedSquashl (invLRSquash RS)).
  enough [LRSquash' RS' | _ ||- tInhabits A t ≅ tInhabits A' t' : _ @ _] by now eapply irrLREq.
  escape.
  assert [Γ |- tSquash A' ≅ tSquash A @ prop] by (symmetry; gtyping).
  assert [Γ |- t' : A' @ set] by now eapply ty_conv.
  exists (tInhabits A t) (tInhabits A' t'); cbn.
  1,2: eapply redtmwf_refl.
  - now eapply ty_inhabits.
  - eapply ty_conv; [|tea]; now eapply ty_inhabits.
  - now eapply convtm_inhabits.
  - eapply SquashRedTmEq.inhabitsR; cbn; tea.
    + now eapply lrefl.
    + now eapply irrLREq, lrefl.
  - eapply SquashRedTmEq.inhabitsR; cbn; tea.
    now eapply irrLREq, urefl.
Qed.

(** Since two related inhabitants may have distinct shapes, we first show that the eliminator is
  reducible on each side, and then conclude by proof irrelevance. *)
#[local]
Lemma squashElimRed0 {Γ l A P h t}
  (RA : [Γ ||-<l> A @ set])
  (RS : [Γ ||-<l> tSquash A @ prop])
  (WP : [Γ ,, tSquash A @ prop |- P @ prop])
  (WPP : [Γ ,, tSquash A @ prop |- P ≅ P @ prop])
  (RP : forall {t t'} (Rt : [RS | _ ||- t ≅ t' : _ @ _]), [Γ ||-<l> P[t..] ≅ P[t'..] @ prop])
  (Rhyp : [Γ ||-<l> elimInhabitsHypTy A P @ prop])
  (Rh : [Rhyp | _ ||- h ≅ h : _ @ _])
  (Rt : [RS | _ ||- t ≅ t : _ @ _]) :
  [RP Rt | _ ||- tSquashElim A P h t ≅ tSquashElim A P h t : _ @ _].
Proof.
  assert (Rt' : [LRSquash' (normRedSquash RS) | _ ||- t ≅ t : _ @ _]) by now eapply irrLREq.
  pose proof (redTmFwd' Rt') as [Rtnf%(irrLREq _ RS eq_refl) Rnf%lrefl%(irrLREq _ RS eq_refl) _ _ _].
  destruct Rt' as [nf ? red ?? propnf ?]; cbn in *.
  pose proof (RPconv := RP _ _ (symmetry Rtnf)).
  assert (Rh' : [Γ |- h : elimInhabitsHypTy A P @ prop]) by now escape.
  assert (Rhh : [Γ |- h ≅ h : elimInhabitsHypTy A P @ prop]) by now escape.
  assert (redt : [Γ |- tSquashElim A P h t ⤳* tSquashElim A P h nf : P[t..] @ prop]).
  { escape; eapply redtm_squashElim; tea; now eapply tmr_wf_red. }
  eapply redSubstTmEq; [|exact redt|exact redt].
  eapply (irrLRConv RPconv (RP _ _ Rnf)).
  destruct propnf as [A' a ?? Ra|ne]; cbn in *.
  - assert (Ra' : [RA | _ ||- a ≅ a : _ @ _]) by now eapply irrLREq.
    pose proof (Rinh := inhabitsRed RA Ra' RS).
    pose proof (RPconv' := RP _ _ (irrelRedTmProp RS Rinh Rnf)).
    assert (RPa : [Γ ||-<l> P[tInhabits A⟨↑⟩ (tRel 0)]⇑[a..] @ prop]).
    { rewrite elimInhabitsHypTy_cod; exact (RP _ _ Rinh). }
    pose proof (Rapp := appcongTerm Rhyp Rh Ra' RPa).
    assert (redi : [Γ |- tSquashElim A P h (tInhabits A' a) ⤳* tApp h a set : P[(tInhabits A' a)..] @ prop]).
    { escape; now eapply redtm_squashElimInhabits. }
    eapply redSubstTmEq; [|exact redi|exact redi].
    eapply (irrLRConv RPconv' (RP _ _ Rinh)).
    eapply irrLREq, Rapp; now rewrite elimInhabitsHypTy_cod.
  - escape; eapply reflectLR.
    1,2: now eapply ty_squashElim.
    now eapply convneu_squashElim.
Qed.

Lemma squashElimCongRed {Γ l A A' P P' h h' t t'}
  (RA : [Γ ||-<l> A ≅ A' @ set])
  (RS : [Γ ||-<l> tSquash A ≅ tSquash A' @ prop])
  (WP : [Γ ,, tSquash A @ prop |- P @ prop])
  (WP' : [Γ ,, tSquash A' @ prop |- P' @ prop])
  (WPP : [Γ ,, tSquash A @ prop |- P ≅ P @ prop])
  (WPP' : [Γ ,, tSquash A' @ prop |- P' ≅ P' @ prop])
  (RP : forall {t t'} (Rt : [RS | _ ||- t ≅ t' : _ @ _]), [Γ ||-<l> P[t..] ≅ P'[t'..] @ prop])
  (Rhyp : [Γ ||-<l> elimInhabitsHypTy A P ≅ elimInhabitsHypTy A' P' @ prop])
  (Rh : [Rhyp | _ ||- h ≅ h' : _ @ _])
  (Rt : [RS | _ ||- t ≅ t' : _ @ _]) :
  [RP Rt | _ ||- tSquashElim A P h t ≅ tSquashElim A' P' h' t' : _ @ _].
Proof.
  assert (RAl : [Γ ||-<l> A @ set]) by now eapply lrefl.
  assert (RAr : [Γ ||-<l> A' @ set]) by now eapply urefl.
  assert (RSl : [Γ ||-<l> tSquash A @ prop]) by now eapply lrefl.
  assert (RSr : [Γ ||-<l> tSquash A' @ prop]) by now eapply urefl.
  assert (Rhypl : [Γ ||-<l> elimInhabitsHypTy A P @ prop]) by now eapply lrefl.
  assert (Rhypr : [Γ ||-<l> elimInhabitsHypTy A' P' @ prop]) by now eapply urefl.
  assert (RPl : forall t t' (Rt : [RSl | _ ||- t ≅ t' : _ @ _]), [Γ ||-<l> P[t..] ≅ P[t'..] @ prop]).
  { intros u u' Ru%(irrLREq _ RS eq_refl).
    etransitivity; [now eapply RP|symmetry; eapply RP; now eapply urefl]. }
  assert (RPr : forall t t' (Rt : [RSr | _ ||- t ≅ t' : _ @ _]), [Γ ||-<l> P'[t..] ≅ P'[t'..] @ prop]).
  { intros u u' Ru; assert (Ru' : [RS | _ ||- u ≅ u' : _ @ _]).
    { eapply (irrLRConv (symmetry RS)); exact Ru. }
    etransitivity; [symmetry; eapply RP; now eapply lrefl|now eapply RP]. }
  assert (Rtl : [RSl | _ ||- t ≅ t : _ @ _]).
  { eapply (irrLREq RS); [reflexivity|now eapply lrefl]. }
  assert (Rtr : [RSr | _ ||- t' ≅ t' : _ @ _]).
  { eapply (irrLRConv RS RS); now eapply urefl. }
  assert (Rhl : [Rhypl | _ ||- h ≅ h : _ @ _]).
  { eapply (irrLREq Rhyp); [reflexivity|now eapply lrefl]. }
  assert (Rhr : [Rhypr | _ ||- h' ≅ h' : _ @ _]).
  { eapply (irrLRConv Rhyp Rhyp); now eapply urefl. }
  pose proof (Rl := squashElimRed0 RAl RSl WP WPP RPl Rhypl Rhl Rtl).
  pose proof (Rr := squashElimRed0 RAr RSr WP' WPP' RPr Rhypr Rhr Rtr).
  eapply irrelRedTmProp.
  - eapply irrLREq; [reflexivity|exact Rl].
  - eapply (irrLRConv (symmetry (RP _ _ Rt))); exact Rr.
Qed.

End SquashRed.
