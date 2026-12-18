From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Induction Escape Irrelevance Symmetry Transitivity.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Neutral.
Context `{GenericTypingProperties}.

Definition neu {l s Γ A B} : [Γ |- A @ s] -> [Γ |- B @ s] -> [ Γ |- A ~ B : tSort s @ set] -> [Γ ||-<l> A ≅ B @ s].
Proof.
  intros; apply LRne_.
  exists A B ; tea; gtyping.
Defined.

Lemma neU {l l' Γ A B n n'} (h : [Γ ||-U<l> A ≅ B]) :
  [Γ |- n : A @ set] ->
  [Γ |- n ~ n' : A @ set] ->  URedTm l' Γ n.
Proof.
  assert [Γ |- A ≅ U @ set] by (destruct h; gen_typing).
  intros; exists n.
  * eapply redtmwf_conv; tea; now eapply redtmwf_refl.
  * now eapply NeType, convneu_whne.
Defined.

Lemma nePROP {l l' Γ A B n n'} (h : [Γ ||-PROP<l> A ≅ B]) :
  [Γ |- n : A @ set] ->
  [Γ |- n ~ n' : A @ set] ->  PROPRedTm l' Γ n.
Proof.
  assert [Γ |- A ≅ PROP @ set] by (destruct h; gen_typing).
  intros; exists n.
  * eapply redtmwf_conv; tea; now eapply redtmwf_refl.
  * now eapply NeType, convneu_whne.
Defined.

Definition reflect {l s Γ A B} (RA : [Γ ||-<l> A ≅ B @ s]) :=
 forall n n',
    [Γ |- n : A @ s] ->
    [Γ |- n' : A @ s] ->
    [Γ |- n ~ n' : A @ s] ->
    [Γ ||-<l> n ≅ n' : _ | RA].


Lemma reflect_diag {l s Γ A B} (RA : [Γ ||-<l> A ≅ B @ s]) (c : reflect RA) :
  forall n, [Γ |- n : A @ s] -> [Γ |- n ~ n : A @ s] -> [Γ ||-<l> n : A | RA].
Proof.
  intros; eapply c.
  all: eassumption.
Qed.

Lemma reflect_var0 {l s Γ A A' B'} (RA : [Γ ,, A @ s ||-<l> A' ≅ B' @ s]) :
  reflect RA ->
  [Γ ,, A @ s |- A⟨↑⟩ ≅ A' @ s] ->
  [Γ |- A @ s] ->
  [Γ ,, A @ s ||-<l> tRel 0 : A' | RA].
Proof.
  intros cRA conv HA.
  assert [Γ ,, A @ s |- tRel 0 : A' @ s].
  1:{
    eapply ty_conv; tea; escape.
    unshelve eapply (ty_var _ (in_here _ _ _)).
    now eapply wfc_wft.
  }
  eapply reflect_diag; tea.
  eapply convneu_var; tea.
Qed.


Lemma reflect_U {l Γ A B} (h : [Γ ||-U<l> A ≅ B]) : reflect (LRU_ h).
Proof.
  assert [Γ |- A ≅ U @ set] by (destruct h; gen_typing).
  intros n n' tyn tyn' conv.
  exists (neU h tyn conv) (neU h tyn' (symmetry conv)).
  * cbn; eapply convtm_convneu; [constructor|]; now eapply convneu_conv.
  * eapply redTyRecBwd, neu.
    1,2: gtyping.
    now eapply convneu_conv.
Qed.


Lemma reflect_PROP {l Γ A B} (h : [Γ ||-PROP<l> A ≅ B]) : reflect (LRPROP_ h).
Proof.
  assert [Γ |- A ≅ PROP @ set] by (destruct h; gen_typing).
  intros n n' tyn tyn' conv.
  exists (nePROP h tyn conv) (nePROP h tyn' (symmetry conv)).
  * cbn; eapply convtm_convneu; [constructor|]; now eapply convneu_conv.
  * eapply redTyRecBwd, neu.
    1,2: gtyping.
    now eapply convneu_conv.
Qed.


Lemma reflect_ne {l s Γ A B} (RA : [Γ ||-ne A ≅ B @ s]) : reflect (LRne_ l RA).
Proof.
  intros ? **. pose proof (h := whredL_conv (LRne_ l RA)); cbn in h.
  exists n n'; cbn.
  1,2: eapply redtmwf_refl ; eapply ty_conv; gen_typing.
  eapply convneuat_convneu.
  - destruct RA; cbn in *; constructor; now eapply convneu_whne.
  - now eapply convneu_conv.
Qed.


Section ReflectPi.
Context {l Γ A B sdom scod} (RA : [Γ ||-Π< l > A ≅ B @ sdom, scod]).

Let convΠ : [Γ |- A ≅ outTyL RA @ scod] := whredL_conv (LRPi' RA).

#[local]
Definition funred {n} : [Γ |- n : A @ scod] -> [Γ |- n ~ n : A @ scod] -> PiRedTm RA n.
Proof.
  intros. exists n; cbn.
  - now eapply redtmwf_refl, ty_conv.
  - constructor; now eapply convneu_conv.
Defined.

Lemma reflect_Pi
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
          (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _ @ _]),
        reflect (PolyRed.posRed RA ρ h ha))
  : reflect (LRPi' RA).
Proof.
  destruct (ParamRedTy.redL RA).
  intros ???? h.
  pose proof (lrefl h); pose proof (urefl h).
  unshelve econstructor.
  1,2: now apply funred.
  * cbn; eapply convtm_eta ; tea.
    1-4: first [now eapply ty_conv| constructor; now eapply convneu_conv].
    rewrite <-(@var0_wk1_id Γ sdom RA.(ParamRedTy.domL) RA.(ParamRedTy.codL)).
    assert [Γ,, PiRedTy.domL RA @ sdom |-[ ta ] tRel 0 : (PiRedTy.domL RA)⟨@wk1 Γ sdom (PiRedTy.domL RA)⟩ @ sdom]
    by (rewrite wk1_ren_on; eapply ty_var0; now destruct RA as [???? []]).
    unshelve eapply escapeTm, ihcod.
    2: gtyping.
    2: eapply reflect_var0; [eapply ihdom| | eassumption].
    all: erewrite <-!wk1_ren_on.
    2,3: now eapply ty_app_ren.
    1: apply convty_wk; [gtyping| destruct RA; now eapply lrefl].
    eapply convneu_app_ren; tea.
    eapply escapeTm, ihdom; tea; now apply convneu_var.
    Unshelve. gtyping.
  * cbn; intros; apply ihcod; cbn.
    + escape; now eapply ty_app_ren.
    + eapply ty_conv.
      1: escape; now eapply ty_app_ren.
      pose proof (kripkeLRlrefl (PolyRed.posRed RA) _ _ hab).
      escape; now symmetry.
    + eapply convneu_app_ren.
      1,2: eassumption.
      now escape.
Qed.

End ReflectPi.

Section ReflectSig.
Context {l Γ A B} (RA : [Γ ||-Σ< l > A ≅ B]).

Let convΣ : [Γ |- A ≅ outTyL RA @ set] := whredL_conv (LRSig' RA).

#[local]
Definition sigred {n} : [Γ |- n : A @ set] -> [Γ |- n ~ n : A @ set] -> SigRedTm RA n.
Proof.
  intros. exists n; cbn.
  - now eapply redtmwf_refl, ty_conv.
  - constructor; now eapply convneu_conv.
Defined.

#[local]
Definition hconv_fst
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  {n n' Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ])  :
  [Γ |- n : A @ set] -> [Γ |- n' : A @ set] -> [Γ |- n ~ n' : A @ set] ->
  [PolyRed.shpRed RA ρ h | Δ ||- tFst n⟨ρ⟩ ≅ tFst n'⟨ρ⟩ : _ @ _].
Proof.
  intros; eapply ihdom; rewrite !wk_fst.
  1,2: eapply ty_wk; tea; now eapply ty_fst, ty_conv.
  eapply convneu_wk; tea; now eapply convneu_fst, convneu_conv.
Qed.

#[local]
Definition hconv_snd
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
          (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _ @ _]),
        reflect (PolyRed.posRed RA ρ h ha))
  {n n' Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ])
  (tyn : [Γ |- n : A @ set]) (tyn' : [Γ |- n' : A @ set]) (convnn' : [Γ |- n ~ n' : A @ set])
  (hfst := hconv_fst ihdom ρ h tyn tyn' convnn') :
  [PolyRed.posRed RA ρ h hfst | Δ ||- tSnd n⟨ρ⟩ ≅ tSnd n'⟨ρ⟩ : _ @ _].
Proof.
  intros; eapply ihcod; rewrite !wk_fst, !wk_snd, <-subst_ren_subst_mixed.
  1,2: eapply ty_wk; tea.
  * now eapply ty_snd, ty_conv.
  * eapply ty_conv.
    1: now eapply ty_snd, ty_conv.
    assert (wfΓ : [|-Γ]) by gtyping.
    pose (hfst' := hconv_fst ihdom wk_id wfΓ tyn tyn' convnn').
    pose proof (kr := kripkeLRlrefl (PolyRed.posRed RA) wk_id wfΓ hfst').
    rewrite 2!wk_fst,<-2!eq_subst_scons in kr; escape; now symmetry.
  * eapply convneu_wk; tea; now eapply convneu_snd, convneu_conv.
Qed.

Lemma reflect_Sig
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
          (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _ @ _]),
        reflect (PolyRed.posRed RA ρ h ha))
  : reflect (LRSig' RA).
Proof.
  destruct (ParamRedTy.redL RA).
  intros ???? h.
  pose proof (lrefl h); pose proof (urefl h).
  unshelve econstructor.
  1,2: now apply sigred.
  * intros; now eapply hconv_fst.
  * assert (wfΓ : [|-Γ]) by gtyping.
    unshelve epose proof (hfst := hconv_fst ihdom wk_id wfΓ _ _ h); tea.
    unshelve epose proof (hsnd := hconv_snd ihdom ihcod wk_id wfΓ _ _ h); tea.
    cbn in hsnd; escape.
    rewrite !wk_fst,<-?eq_subst_scons,!wk_id_ren_on in *.
    eapply convtm_eta_sig ; cbn in * ; tea.
    all: first [now eapply ty_conv| constructor; now eapply convneu_conv].
  * intros; now eapply hconv_snd.
Qed.
End ReflectSig.

Lemma reflect_Nat {l Γ A B} (NA : [Γ ||-Nat A ≅ B]) : reflect (LRNat_ l NA).
Proof.
  red; intros; pose proof (whredL_conv (LRNat_ l NA)).
  assert [Γ |- n : tNat @ set] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  2: do 2 constructor; tea.
  1: eapply convtm_convneu ; [now constructor|..].
  1,3: eapply convneu_conv; [|eassumption]; tea.
  eapply ty_conv; eassumption.
Qed.

Lemma reflect_Empty {l Γ A B s} (NA : [Γ ||-Empty A ≅ B @ s]) : reflect (LREmpty_ l NA).
Proof.
  red; intros; pose proof (whredL_conv (LREmpty_ l NA)).
  assert [Γ |- n : tEmpty s @ s] by now eapply ty_conv.
  assert [Γ |- n' : tEmpty s @ s] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  constructor; tea; eapply convneuat_convneu; [constructor|]; now eapply convneu_conv.
Qed.

Lemma reflect_Id {l s Γ A B} (IA : [Γ ||-Id<l> A ≅ B @ s]) :
  reflect (LRId' IA).
Proof.
  red; intros; pose proof (whredL_conv (LRId' IA)).
  assert [Γ |- n : IdRedTy.outTy IA @ s] by now eapply ty_conv.
  assert [Γ |- n' : IdRedTy.outTy IA @ s] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  2: do 2 constructor; tea.
  1: eapply convtm_convneu ; [now constructor|..].
  2: eapply convneuat_convneu; [now constructor|..].
  all: now eapply convneu_conv.
Qed.

Lemma reflect_Squash {l Γ A B} (SA : [Γ ||-Squash<l> A ≅ B]) :
  reflect (LRSquash' SA).
Proof.
  red; intros; pose proof (whredL_conv (LRSquash' SA)).
  assert [Γ |- n : SquashRedTy.outTy SA @ prop] by now eapply ty_conv.
  assert [Γ |- n' : SquashRedTy.outTy SA @ prop] by now eapply ty_conv.
  assert [Γ |- n ~ n' : SquashRedTy.outTy SA @ prop] by now eapply convneu_conv.
  exists n n'.
  1,2: now eapply redtmwf_refl.
  - eapply convtm_convneu; [constructor|tea].
  - apply SquashRedTmEq.neR; tea; now eapply lrefl.
  - apply SquashRedTmEq.neR; tea; now eapply urefl.
Qed.

Lemma reflect_Box {l Γ A B} (BA : [Γ ||-Box<l> A ≅ B]) :
  reflect (LRBox' BA).
Proof.
  red; intros; pose proof (whredL_conv (LRBox' BA)).
  assert [Γ |- n : BoxRedTy.outTy BA @ set] by now eapply ty_conv.
  assert [Γ |- n' : BoxRedTy.outTy BA @ set] by now eapply ty_conv.
  assert [Γ |- n ~ n' : BoxRedTy.outTy BA @ set] by now eapply convneu_conv.
  exists n n'.
  1,2: now eapply redtmwf_refl.
  - eapply convtm_convneu; [constructor|tea].
  - do 2 constructor; tea; now eapply convneuat_convneu.
Qed.

Lemma reflectLR {l s Γ A B} (RA : [Γ ||-<l> A ≅ B @ s]) : reflect RA.
Proof.
  indLR RA; intros.
  - now apply reflect_U.
  - now apply reflect_PROP.
  - now apply reflect_ne.
  - now apply reflect_Pi.
  - now apply reflect_Nat.
  - now apply reflect_Empty.
  - now apply reflect_Sig.
  - now apply reflect_Id.
  - now apply reflect_Squash.
  - now apply reflect_Box.
Qed.

Definition neuTerm {l s Γ A B} (RA : [Γ ||-<l> A ≅ B @ s]) {n} :=
  reflect_diag RA (reflectLR RA) n.

Lemma neTermEq {Γ l s A n n'} (RA : [Γ ||-<l> A @ s]) :
  [Γ |- n : A @ s] -> [Γ |- n' : A @ s] -> [Γ |- n ~ n' : A @ s] -> [RA | Γ ||- n ≅ n' : A @ _].
Proof. apply reflectLR. Qed.

Lemma neNfTermEq {Γ l A n n'} (RA : [Γ ||-<l> A @ set]) : [Γ ||-NeNf n ≅ n' : A @ set] -> [RA | Γ ||- n ≅ n' : A @ _].
Proof. intros []; now eapply reflectLR. Qed.


Lemma var0conv {l s Γ A A' B'} (RA : [Γ ,, A @ s ||-<l> A' ≅ B' @ s]) :
  [Γ,, A @ s |- A⟨↑⟩ ≅ A' @ s] ->
  [Γ |- A @ s] ->
  [Γ ,, A @ s ||-<l> tRel 0 : A' | RA].
Proof.
  apply reflect_var0 ; now eapply reflectLR.
Qed.

Lemma var0 {l s Γ A A' B'} (RA : [Γ ,, A @ s ||-<l> A' ≅ B' @ s]) :
  A⟨↑⟩ = A' ->
  [Γ |- A @ s] ->
  [Γ ,, A @ s ||-<l> tRel 0 : A' | RA].
Proof.
  intros; subst; apply var0conv; tea.
  eapply lrefl; now escape.
Qed.

End Neutral.


