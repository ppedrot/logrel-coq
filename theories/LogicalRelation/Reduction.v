From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Induction Escape Irrelevance Transitivity.

Set Universe Polymorphism.

Section Reduction.
Context `{GenericTypingProperties}.

Set Printing Primitive Projection Parameters.

Lemma red_redtywf_trans {Γ A B C s} : [Γ |- A ⤳* B @ s] -> [Γ |- B :⤳*: C @ s] -> [Γ |- A :⤳*: C @ s].
Proof.
  intros ? []; constructor; tea; now etransitivity.
Qed.

Lemma red_redtmwf_trans {Γ t u v A B s} : [Γ |- A ≅ B @ s] -> [Γ |- t ⤳* u : A @ s] -> [Γ |- u :⤳*: v : B @ s] -> [Γ |- t :⤳*: v : B @ s].
Proof.
  intros ?? []; constructor; tea; etransitivity; tea; now eapply redtm_conv.
Qed.

Lemma redSubst {Γ A B B' l s} :
  [Γ ||-<l> B ≅ B' @ s] ->
  [Γ |- A ⤳* B @ s] ->
  [Γ ||-<l> A ≅ B' @ s].
Proof.
  intros lr; revert A; indLR lr.
  - intros [] **; apply LRU_.
    econstructor; tea; now eapply red_redtywf_trans.
  - intros [] **; apply LRPROP_.
    econstructor; tea; now eapply red_redtywf_trans.
  - intros s [] **; apply LRne_.
    econstructor; tea; now eapply red_redtywf_trans.
  - intros ?? [???? []] **; cbn in *; eapply LRPi'.
    econstructor; tea; constructor; tea; now eapply red_redtywf_trans.
  - intros [] **; apply LRNat_.
    constructor; tea; now eapply red_redtywf_trans.
  - intros s [] **; apply LREmpty_.
    constructor; tea; now eapply red_redtywf_trans.
  - intros [???? []] **; cbn in *; apply LRSig'.
    econstructor; tea; constructor; tea; now eapply red_redtywf_trans.
  - intros s [] **; cbn in *; apply LRId'.
    econstructor; tea; now eapply red_redtywf_trans.
  - intros [] **; cbn in *; apply LRSquash'.
    econstructor; tea; now eapply red_redtywf_trans.
  - intros [] **; cbn in *; apply LRBox'.
    econstructor; tea; now eapply red_redtywf_trans.
Qed.

Lemma redwfSubst {Γ A B B' l s} :
  [Γ ||-<l> B ≅ B' @ s] ->
  [Γ |- A :⤳*: B @ s] ->
  [Γ ||-<l> A ≅ B' @ s].
Proof.
  intros ? []; now eapply redSubst.
Qed.


Lemma redURedTm {Γ l l' A B t u} {h : [Γ ||-U<l> A ≅ B]} :
  [Γ |- t ⤳* u : A @ set] ->
  URedTm l' Γ u ->
  URedTm l' Γ t.
Proof.
  intros redtu ru; pose proof (whredL_conv (LRU_ h)).
  assert [Γ |- t : U @ set] by (eapply ty_conv; [gen_typing| now escape]).
  destruct ru as [nf]; exists nf; tea.
  now eapply red_redtmwf_trans.
Defined.

Lemma redPROPRedTm {Γ l l' A B t u} {h : [Γ ||-PROP<l> A ≅ B]} :
  [Γ |- t ⤳* u : A @ set] ->
  PROPRedTm l' Γ u ->
  PROPRedTm l' Γ t.
Proof.
  intros redtu ru; pose proof (whredL_conv (LRPROP_ h)).
  assert [Γ |- t : PROP @ set] by (eapply ty_conv; [gen_typing| now escape]).
  destruct ru as [nf]; exists nf; tea.
  now eapply red_redtmwf_trans.
Defined.

Lemma redPiRedTm {Γ l A B sdom scod t u} {h : [Γ ||-Π<l> A ≅ B @ sdom, scod]} :
  [Γ |- t ⤳* u : A @ scod] ->
  PiRedTm h u ->
  PiRedTm h t.
Proof.
  intros redtu ru; pose proof (whredL_conv (LRPi' h)).
  destruct ru as [nf]; exists nf; tea.
  now eapply red_redtmwf_trans.
Defined.

Lemma redSigRedTm {Γ l A B t u} {h : [Γ ||-Σ<l> A ≅ B]} :
  [Γ |- t ⤳* u : A @ set] ->
  SigRedTm h u ->
  SigRedTm h t.
Proof.
  intros redtu ru; pose proof (whredL_conv (LRSig' h)).
  destruct ru as [nf]; exists nf; tea.
  now eapply red_redtmwf_trans.
Defined.

Lemma redSubstLeftTmEq {Γ A B t u v l s} (RA : [Γ ||-<l> A ≅ B @ s]) :
  [Γ ||-<l> u ≅ v : A | RA] ->
  [Γ |- t ⤳* u : A @ s ] ->
  [Γ ||-<l> t ≅ v : A | RA].
Proof.
  intros Ruv redtu.
  pose proof (conv:= whredL_conv RA).
  revert t u v Ruv conv redtu ; indLR RA.
  - intros * [] **; unshelve econstructor; tea.
    1: (unshelve now eapply redURedTm); [| |tea].
    1: tea.
    assert (redtytu : [Γ |-[ ta ] t ⤳* u @ _]) by (eapply redty_term; cbn in *; gtyping).
    eapply redTyRecBwd, redSubst; tea; now eapply redTyRecFwd.
  - intros * [] **; unshelve econstructor; tea.
    1: (unshelve now eapply redPROPRedTm); [| |tea].
    1: tea.
    assert (redtytu : [Γ |-[ ta ] t ⤳* u @ _]) by (eapply redty_term; cbn in *; gtyping).
    eapply redTyRecBwd, redSubst; tea; now eapply redTyRecFwd.
  - intros * [] **; econstructor; tea.
    now eapply red_redtmwf_trans.
  - intros ??? ?? * [] **; unshelve econstructor; tea.
    1: now eapply redPiRedTm.
    all: cbn; eauto.
  - intros * [] **; econstructor; tea.
    now eapply red_redtmwf_trans.
  - intros * [] **; econstructor; tea.
    now eapply red_redtmwf_trans.
  - intros * ?? * [] **; unshelve econstructor; tea.
    1: now eapply redSigRedTm.
    all: cbn; eauto.
  - intros * ? * [] **; unshelve econstructor.
    4: tea.
    2: now eapply red_redtmwf_trans.
    all: cbn; eauto.
  - intros * ? * [] **; unshelve econstructor.
    4: tea.
    2: now eapply red_redtmwf_trans.
    all: cbn; eauto.
  - intros * ? * [] **; unshelve econstructor.
    4: tea.
    2: now eapply red_redtmwf_trans.
    all: cbn; eauto.
Qed.



Lemma redSubstTmEq {Γ A A' tl tr ul ur l s} (RA : [Γ ||-<l> A ≅ A' @ s]) :
  [Γ ||-<l> ul ≅ ur : A | RA] ->
  [Γ |- tl ⤳* ul : A @ s ] ->
  [Γ |- tr ⤳* ur : A' @ s ] ->
  [Γ ||-<l> tl ≅ tr : A | RA].
Proof.
  intros.
  assert [Γ |- tr ⤳* ur : A @ s ].
  1: eapply redtm_conv; tea; escape; now symmetry.
  eapply redSubstLeftTmEq; tea; symmetry.
  eapply redSubstLeftTmEq; tea; now symmetry.
Qed.

Lemma redSubstTmEq' {Γ A A' tl tr ul ur l s} (RA : [Γ ||-<l> A ≅ A' @ s]) :
  [Γ ||-<l> ul ≅ ur : A | RA] ->
  [Γ |- tl ⤳* ul : A @ s ] ->
  [Γ |- tr ⤳* ur : A' @ s ] ->
  [Γ ||-<l> tl ≅ tr : A | RA] × [Γ ||-<l> tl ≅ ul : _ | lrefl RA] × [Γ ||-<l> tr ≅ ur : _ | urefl RA].
Proof.
  intros; split; [|split].
  + now eapply redSubstTmEq.
  + eapply redSubstLeftTmEq; tea; now eapply lrefl, irrLR.
  + eapply redSubstLeftTmEq; tea; now eapply urefl, irrLRConv.
Qed.

Lemma redwfSubstTmEq {Γ A t u v l s} (RA : [Γ ||-<l> A @ s]) :
  [Γ ||-<l> u ≅ v : A | RA] ->
  [Γ |- t :⤳*: u : A @ s ] ->
  [Γ ||-<l> t ≅ v : A | RA].
Proof.
  intros ? []; now eapply redSubstLeftTmEq.
Qed.

Lemma redFwd {Γ l s A B} (lr : [Γ ||-<l> A ≅ B @ s]) :
  [Γ ||-<l> (whredtyL lr).(tyred_whnf) ≅ (whredtyR lr).(tyred_whnf) @ s].
Proof.
  indLR lr.
  - intros []; cbn in *; apply LRU_; econstructor; tea; gtyping.
  - intros []; cbn in *; apply LRPROP_; econstructor; tea; gtyping.
  - intros s []; cbn in *; apply LRne_; econstructor.
    1,2: eapply redtywf_refl; gtyping.
    tea.
  - intros ?? [???? [] []] _ _; cbn in *; eapply LRPi'; econstructor.
    1,2: econstructor; [eapply redtywf_refl|..]; tea; gtyping.
    all: tea.
  - intros []; cbn in *; apply LRNat_; econstructor; gtyping.
  - intros s []; cbn in *; apply LREmpty_; econstructor; gtyping.
  - intros [???? [] []] _ _; cbn in *; apply LRSig'; econstructor.
    1,2: econstructor; [eapply redtywf_refl|..]; tea; gtyping.
    all: tea.
  - intros s [] _; cbn in *; apply LRId'; econstructor.
    1,2: eapply redtywf_refl; gtyping.
    all: tea.
  - intros [] _; cbn in *; apply LRSquash'; econstructor.
    1,2: eapply redtywf_refl; gtyping.
    all: tea.
  - intros [] _; cbn in *; apply LRBox'; econstructor.
    1,2: eapply redtywf_refl; gtyping.
    all: tea.
Qed.

Lemma redFwd' {Γ l s A B} (lr : [Γ ||-<l> A ≅ B @ s]) :
  [Γ ||-<l> A ≅ (whredtyL lr).(tyred_whnf) @ s] × [Γ ||-<l> B ≅ (whredtyR lr).(tyred_whnf) @ s].
Proof.
  split.
  - eapply redSubst; [eapply lrefl, redFwd|]; gtyping.
  - eapply redSubst; [eapply urefl, redFwd|]; gtyping.
Qed.

Arguments IdRedTy.outTy {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ /.

Lemma redFwdURedTm {Γ l l' A B t} {h : [Γ ||-U<l> A ≅ B]}
  (Rt : URedTm l' Γ t) : URedTm l' Γ (URedTm.te Rt).
Proof.
  destruct Rt; econstructor; cbn; tea.
  eapply redtmwf_refl; gtyping.
Defined.

Lemma redFwdPROPRedTm {Γ l l' A B t} {h : [Γ ||-PROP<l> A ≅ B]}
  (Rt : PROPRedTm l' Γ t) : PROPRedTm l' Γ (PROPRedTm.te Rt).
Proof.
  destruct Rt; econstructor; cbn; tea.
  eapply redtmwf_refl; gtyping.
Defined.

Lemma redFwdPiRedTm {Γ l A B sdom scod t} {ΠA : [Γ ||-Π<l> A ≅ B @ sdom, scod]}
  (Rt : PiRedTm ΠA t) : PiRedTm ΠA (PiRedTmEq.nf Rt).
Proof.
  destruct Rt; econstructor; cbn; tea.
  cbn in *; eapply redtmwf_refl; gtyping.
Defined.

Lemma redFwdSigRedTm {Γ l A B t} {ΣA : [Γ ||-Σ<l> A ≅ B]}
  (Rt : SigRedTm ΣA t) : SigRedTm ΣA (SigRedTmEq.nf Rt).
Proof.
  destruct Rt; econstructor; cbn; tea.
  cbn in *; eapply redtmwf_refl; gtyping.
Defined.

Lemma redTmFwd {Γ l s A B t u} {RA : [Γ ||-<l> A ≅ B @ s]}
  (Rtu : [Γ ||-<l> t ≅ u : A | RA]) :
  [Γ ||-<l> (whredtmL Rtu).(tmred_whnf) ≅ (whredtmR Rtu).(tmred_whnf) : _  | RA].
Proof.
  revert Rtu; caseLR RA; [| |intros s|intros sdom scod| |intros s| |intros s| |]; intros h []; cbn in *; unshelve econstructor.
  all: try match goal with
    | [|- URedTm _ _ _] => tea ; (unshelve now eapply redFwdURedTm) ; [| | | tea]
    | [|- PROPRedTm _ _ _] => tea ; (unshelve now eapply redFwdPROPRedTm) ; [| | | tea]
    | [|- PiRedTm _ _] => tea ; now eapply redFwdPiRedTm
    | [|- SigRedTm _ _] => tea; now eapply redFwdSigRedTm
    | [|- [_ |-[ _ ] _ :⤳*: _ : _ @ _]] => apply redtmwf_refl ; cbn; gtyping end.
  all: tea.
  all: pose proof (Rtu := redTyRecFwd _ relEq).
  all: pose proof (eql := whredtm_ty_det (whredtyL Rtu) (whredtm redL)).
  all: pose proof (eqr := whredtm_ty_det (whredtyR Rtu) (whredtm redR)).
  all: cbn in eql, eqr; rewrite <-eql, <-eqr.
  all: eapply redTyRecBwd, redFwd.
Qed.

Lemma redTmFwd' {Γ l s A B t u} {RA : [Γ ||-<l> A ≅ B @ s]}
  (Rtu : [Γ ||-<l> t ≅ u : A | RA]) :
  [× [Γ ||-<l> t ≅ (whredtmL Rtu).(tmred_whnf) : _| RA],
    [Γ ||-<l> (whredtmL Rtu).(tmred_whnf) ≅ (whredtmR Rtu).(tmred_whnf) : _  | RA],
    [Γ ||-<l> (whredtmR Rtu).(tmred_whnf) ≅ u : _ | RA],
    [Γ ||-<l> A ≅ (whredtyL RA).(tyred_whnf) @ s] &
    [Γ ||-<l> A ≅ (whredtyR RA).(tyred_whnf) @ s] ].
Proof.
  pose proof (redTmFwd Rtu); pose proof (redFwd' RA) as [RAwh RBwh].
  split; tea.
  + eapply redSubstLeftTmEq; [now eapply lrefl|].
    eapply redtm_conv; [|symmetry; now eapply escapeEq ].
    eapply tmred_whnf_red.
  + symmetry; eapply redSubstLeftTmEq; [now eapply urefl|].
    eapply redtm_conv; [|symmetry; now eapply escapeEq ].
    eapply tmred_whnf_red.
  + etransitivity;[|tea]; tea.
Qed.

End Reduction.
