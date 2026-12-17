From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.Validity Require Import Validity Irrelevance Properties Pi Application Var ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Lemma isLRFun_isWfFun `{GenericTypingProperties}
  {l Γ F F' sF G G' sG t} (RΠFG : [Γ ||-< l > tProd F sF G ≅ tProd F' sF G' @ sG])
  (Rt : isLRFun (normRedΠ RΠFG) t)
  : isWfFun Γ F sF G sG t.
Proof.
  assert (wfΓ: [|- Γ]) by (escape ; gen_typing).
  destruct Rt as [?? wtA convtyA eqt|]; cbn in *.
  2: now constructor.
  epose proof (instKripkeFamTm wfΓ eqt).
  escape; econstructor; tea.

  replace t with t[tRel 0 .: @wk1 Γ sF A' >> tRel] by now bsimpl.
  replace G with G[tRel 0 .: @wk1 Γ sF A' >> tRel] by now bsimpl.
  assert [ |- Γ,, A' @ sF] by gen_typing.
  unshelve eapply escapeTm, eqt; tea.
  eapply reflect_var0; [apply reflectLR|..]; tea.
  rewrite <- wk1_ren_on with (Γ := Γ) (s := sF) (F := A').
  apply convty_wk; tea; now symmetry.
Qed.

Section LambdaValid.
Context `{GenericTypingProperties}.

  Lemma irrPiRedTm {l l1 l2 Γ A1 A2 B1 B2 sdom scod} {t} (ΠA1: [Γ ||-Π< l1 > A1 ≅ B1 @ sdom, scod]) (ΠA2: [Γ ||-Π< l2 > A2 ≅ B2 @ sdom, scod]) :
    [Γ ||-<l> A1 ≅ A2 @ scod] -> PiRedTm ΠA1 t -> PiRedTm ΠA2 t.
  Proof.
    intros RA Rt; exists Rt.(PiRedTmEq.nf); destruct Rt.
    all: assert (∑ R : [Γ ||-Π<l> A1 ≅ A2 @ sdom, scod],
      [× ParamRedTy.domL R = ParamRedTy.domL ΠA1, ParamRedTy.codL R = ParamRedTy.codL ΠA1,
        ParamRedTy.domR R = ParamRedTy.domL ΠA2 & ParamRedTy.codR R = ParamRedTy.codL ΠA2]) as [R [e1 e2 e3 e4]].
    1,3: destruct scod; pose proof (invLREqL_whred (LRPi' ΠA1) RA) as (R&[? e1 e2]); subst; cbn in e1,e2;
      pose proof (whredty_det (whredtyR R) (whredtyL ΠA2)) as [= e3 e4]; exists R; now split.
    all: assert [Γ |- PiRedTy.outTy ΠA1 ≅ PiRedTy.outTy ΠA2 @ _ ]
    by (cbn; rewrite <-e1,<-e2,<-e3,<-e4; exact (ParamRedTy.eq R)).
    all: assert [Γ |- PiRedTy.domL ΠA1 ≅ PiRedTy.domL ΠA2 @ sdom ]
    by (cbn; rewrite <-e1,<-e3; apply R.(ParamRedTy.eqdom)).
    1: now eapply redtmwf_conv.
    destruct isfun as [???? app|]; constructor; tea.
    3: now eapply convneu_conv.
    1: etransitivity ; tea; cbn; now symmetry.
    intros; eapply irrLRCum; [|eapply app].
    rewrite <-e2,<-e4; eapply R.(PolyRed.posRed), lrefl, irrLRCum; tea.
    rewrite <-e3; symmetry; now eapply R.(PolyRed.shpRed).
    Unshelve.
    2: now eapply irrLRCum; tea; symmetry; rewrite <-e1,<-e3; eapply R.(PolyRed.shpRed).
    all: tea.
  Defined.

Lemma consWkEq' {Δ Ξ} σ (ρ : Δ ≤ Ξ) a Z : Z[up_term_term σ][a .: ρ >> tRel] = Z[a .: σ⟨ρ⟩].
Proof. bsimpl; cbn; now rewrite rinstInst'_term_pointwise. Qed.


Lemma lamPiRedTm
  {Γ Γ' F F' sF G G' sG l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VF : [Γ ||-v<l> F ≅ F' @ sF | VΓ]}
  (VΓF := validSnoc VΓ VF)
  {VG : [Γ ,, F @ sF ||-v<l> G ≅ G' @ sG | VΓF]}
  {t t'} (Vtt' : [Γ ,, F @ sF ||-v<l> t ≅ t' : G | VΓF | VG])
  {Δ} {wfΔ : [|-Δ]} {σ σ'} (Vσσ' : [VΓ | Δ ||-v σ ≅ σ' : Γ | wfΔ])
  (R0 : [Δ ||-<l> (tProd F sF G)[σ] ≅ (tProd F' sF G')[σ'] @ sG])
  (R := normRedΠ R0)
  : PiRedTm R (tLambda F sF t)[σ].
Proof.
  exists (tLambda F[σ] sF t[up_term_term σ]);
  instValid (liftSubst' VF  Vσσ'); instValid Vσσ'; escape.
  1: now eapply redtmwf_refl, ty_lam.
  constructor; tea; [now eapply lrefl|].
  intros; rewrite 2!consWkEq'.
  pose (Vaσ := consWkSubstEq VF (lrefl Vσσ') ρ h ha).
  eapply irrLREq.
  2: now unshelve eapply (validTmExt (lrefl Vtt')).
  cbn; now rewrite consWkEq'.
Defined.

Lemma lamPiRedTm'
  {Γ Γ' F F' sF G G' sG l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VF : [Γ ||-v<l> F ≅ F' @ sF | VΓ]}
  (VΓF := validSnoc VΓ VF)
  {VG : [Γ ,, F @ sF ||-v<l> G ≅ G' @ sG | VΓF]}
  (VΠFG := PiValid VΓ VF VG)
  {t t'} (Vtt' : [Γ ,, F @ sF ||-v<l> t ≅ t' : G | VΓF | VG])
  {Δ} {wfΔ : [|-Δ]} {σ σ'} (Vσσ' : [VΓ | Δ ||-v σ ≅ σ' : Γ | wfΔ])
  (R0 : [Δ ||-<l> (tProd F sF G)[σ] ≅ (tProd F' sF G')[σ'] @ sG])
  (R := normRedΠ R0)
  : PiRedTm R (tLambda F' sF t')[σ'].
Proof.
  eapply irrPiRedTm; [|eapply lamPiRedTm]; refold.
  + symmetry; rewrite <-2!subst_prod; now eapply validTyExt.
  + now eapply symValidTm.
  + now eapply symSubst.
  Unshelve. 1-3: irrValid.
  1: now symmetry.
  tea.
Defined.

Lemma consWkEq {Δ Ξ F s} σ (ρ : Δ ≤ Ξ) a Z : Z[up_term_term σ]⟨wk_up s F[σ] ρ⟩[a..] = Z[a .: σ⟨ρ⟩].
Proof. bsimpl; cbn; now rewrite rinstInst'_term_pointwise. Qed.

Lemma eq_subst_3 t a ρ σ : t[up_term_term σ][a .: ρ >> tRel] = t[up_term_term σ⟨ρ⟩][a..].
Proof.
  bsimpl ; now substify.
Qed.

Lemma eq_subst_4 t a σ : t[up_term_term σ][a..] = t[a .: σ].
Proof.
  bsimpl ; now substify.
Qed.

Lemma eq_upren t σ ρ : t[up_term_term σ]⟨upRen_term_term ρ⟩ = t[up_term_term σ⟨ρ⟩].
Proof. asimpl; unfold Ren1_subst; asimpl; substify; now asimpl. Qed.

Lemma eq_substren {Γ Δ} t σ (ρ : Γ ≤ Δ) : t[σ]⟨ρ⟩ = t[σ⟨ρ⟩].
Proof. now asimpl. Qed.

Context {Γ Γ' F F' sF G G' sG l}
  {VΓ : [||-v Γ ≅ Γ']}
  (VF : [Γ ||-v<l> F ≅ F' @ sF | VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ ,, F @ sF ||-v<l> G ≅ G' @ sG | VΓF])
  (VΠFG := PiValid VΓ VF VG).

Lemma lamCongValid {t t'} (Vtt' : [Γ ,, F @ sF ||-v<l> t ≅ t' : G | VΓF | VG]) :
  [Γ ||-v<l> tLambda F sF t ≅ tLambda F' sF t' : tProd F sF G | VΓ | VΠFG ].
Proof.
  constructor; intros.
  match goal with | [|- [LRAd.pack ?R | _ ||- ?t ≅ ?t' : _ @ _]] =>
    enough [_ ||-<_> t ≅ t' : _| LRPi' (normRedΠ R)] by now eapply irrLREq
  end; refold.
  exists (lamPiRedTm Vtt' Vσσ' _)  (lamPiRedTm' Vtt' Vσσ' _); cbn; refold.
  + pose proof (Vuσ := liftSubst' VF Vσσ').
    pose proof (Vuσ' := liftSubstSym' VF Vσσ').
    pose proof (symValidTm' Vtt'); pose proof (symValidTy' VG).
    instValid Vσσ'; instValid Vuσ'; instValid Vuσ; escape.
    eapply lambda_cong; tea; now symmetry.
  + cbn; intros.
    set (RF := PolyRed.shpRed _ _ _) in hab.
    pose proof (Vσρ := wkSubst VΓ wfΔ h ρ Vσσ').
    pose proof (symValidTm' Vtt'); pose proof (symValidTy' VG).
    instValid Vσρ; instValid (liftSubst' VF Vσρ); instValid (liftSubstSym' VF Vσρ).
    instValid (consWkSubstEq VF Vσσ' ρ h hab).
    escape. eapply irrLREq.
    1: now rewrite eq_subst_3.
    eapply redSubstTmEq; cycle 1.
    * eapply redtm_beta; tea.
      all: now rewrite ?eq_upren, eq_substren.
    * eapply (redtm_beta (B := G'[up_term_term σ'⟨ρ⟩])).
      1: now rewrite eq_substren.
      2: eapply ty_conv; tea; cbn; now rewrite eq_substren.
      now rewrite eq_upren, eq_substren.
      Unshelve. now rewrite 2!eq_subst_4.
    * now rewrite !eq_upren, !eq_subst_4.
  Qed.


Lemma lamValid {t t'} (Vtt' : [Γ ,, F @ sF ||-v<l> t ≅ t' : G | VΓF | VG]) :
  [Γ ||-v<l> tLambda F sF t : tProd F sF G | VΓ | VΠFG ].
Proof.
  now eapply lrefl, lamCongValid.
Qed.


Lemma singleSubst_subst_eq t a σ : t[a..][σ] = t[up_term_term σ][a[σ]..].
Proof. now bsimpl. Qed.

Lemma singleSubst_subst_eq' t a σ : t[a..][σ] = t[a[σ] .: σ].
Proof. now bsimpl. Qed.

Lemma betaValid {t t' a a'} (Vt : [Γ ,, F @ sF ||-v<l> t ≅ t' : G | VΓF | VG])
  (Va : [Γ ||-v<l> a ≅ a' : F | VΓ | VF]) :
  [Γ ||-v<l> tApp (tLambda F sF t) a sF ≅ t[a..] : G[a..] | VΓ | substS VG Va].
Proof.
  eapply redSubstValid.
  2: now eapply lrefl, substSTm.
  constructor; intros; cbn.
  rewrite 2!singleSubst_subst_eq.
  instValid (lrefl Vσσ').
  instValid (liftSubst' VF (lrefl Vσσ')).
  escape; now eapply redtm_beta.
Qed.


Lemma redtm_app_helper {Δ Δ' f nf a σ} (ρ : Δ' ≤ Δ) :
  [|- Δ'] ->
  [Δ |- f[σ] ⤳* nf : (tProd F sF G)[σ] @ sG] ->
  [Δ' |- a : F[σ]⟨ρ⟩ @ sF] ->
  [Δ' |- tApp f[σ]⟨ρ⟩ a sF ⤳* tApp nf⟨ρ⟩ a sF : G[up_term_term σ][a .: ρ >> tRel] @ sG].
Proof.
  intros red tya.
  rewrite eq_subst_3; eapply redtm_app; tea.
  eapply redtm_meta_conv; [now eapply redtm_wk| | reflexivity].
  cbn; now rewrite eq_upren.
Qed.


Lemma ηeqEqTermNf {σ Δ f} (ρ := @wk1 Γ sF F)
  (wfΔ : [|- Δ]) (Vσ : [Δ ||-v σ : Γ | VΓ| wfΔ])
  (RΠFG := normRedΠ (validTyExt VΠFG wfΔ Vσ))
  (RGσ : [Δ ,, F[σ] @ sF ||-<l> G[up_term_term σ] @ sG])
  (Rf : [Δ ||-<l> f[σ] : (tProd F sF G)[σ] | LRPi' RΠFG ]) :
  [RGσ | Δ ,, F[σ] @ sF ||- tApp f⟨ρ⟩[up_term_term σ] (tRel 0) sF ≅ tApp Rf.(PiRedTmEq.redR).(PiRedTmEq.nf)⟨↑⟩ (tRel 0) sF : G[up_term_term σ] @ _].
Proof.
  refold.
  pose (VσUp :=  liftSubst' VF Vσ).
  instValid Vσ; instValid VσUp; escape.
  assert (wfΔF : [|- Δ,, F[σ] @ sF]) by gen_typing.
  unshelve epose proof (r := PiRedTmEq.eqApp Rf (@wk1 Δ sF F[σ]) wfΔF (var0 _ _ _)); tea.
  1: now rewrite wk1_ren_on.
  eapply irrLREq; [ erewrite <-(var0_wk1_id (t:=G[_])); reflexivity|].
  eapply redSubstLeftTmEq.
  + erewrite <- wk1_ren_on; now eapply irrLREq.
  + clear r; destruct Rf.(PiRedTmEq.redL) as [? [? red] ?]; cbn -[wk1] in *.
    replace f⟨ρ⟩[up_term_term σ] with f[σ]⟨@wk1 Δ sF F[σ]⟩.
    eapply redtm_app_helper; tea.
    1: rewrite wk1_ren_on; now eapply ty_var0.
    unfold ρ; now bsimpl.
    Unshelve. 2: now rewrite var0_wk1_id.
Qed.


Lemma ηeqEqTermConvNf {σ Δ f} (ρ := @wk1 Γ sF F)
  (wfΔ : [|- Δ]) (Vσ : [Δ ||-v σ : Γ | VΓ| wfΔ])
  (RΠFG := normRedΠ (validTyExt VΠFG wfΔ Vσ))
  (Rf : [Δ ||-<l> f[σ] : (tProd F sF G)[σ] | LRPi' RΠFG ]) :
  [Δ ,, F[σ] @ sF |- tApp f⟨ρ⟩[up_term_term σ] (tRel 0) sF ≅ tApp Rf.(PiRedTmEq.redR).(PiRedTmEq.nf)⟨↑⟩ (tRel 0) sF : G[up_term_term σ] @ sG].
Proof.
  refold.
  pose (VσUp :=  liftSubst' VF Vσ); instValid VσUp.
  unshelve eapply escapeEqTerm, ηeqEqTermNf; now eapply lrefl.
Qed.

Ltac normRedΠin Rt :=
  match type of Rt with
  | [LRAd.pack ?R | _ ||- ?t ≅ ?t' : _ @ _] =>
    apply (irrLREq _ (LRPi' (normRedΠ R)) eq_refl) in Rt
  end; refold.


Lemma ηeqEqTerm {σ Δ f g} (ρ := @wk1 Γ sF F)
  (Vfg : [Γ ,, F @ sF ||-v<l> tApp f⟨ρ⟩ (tRel 0) sF ≅ tApp g⟨ρ⟩ (tRel 0) sF : G | VΓF | VG ])
  (wfΔ : [|- Δ]) (Vσ : [Δ ||-v σ : Γ | VΓ| wfΔ])
  (RΠFG := validTyExt VΠFG wfΔ Vσ)
  (Rf : [Δ ||-<l> f[σ] : (tProd F sF G)[σ] | RΠFG ])
  (Rg : [Δ ||-<l> g[σ] : (tProd F sF G)[σ] | RΠFG ]) :
  [Δ ||-<l> f[σ] ≅ g[σ] : (tProd F sF G)[σ] | RΠFG ].
Proof.
  normRedΠin Rf; normRedΠin Rg; set (RΠ := normRedΠ _) in Rf, Rg.
  enough [Δ ||-<l> f[σ] ≅ g[σ] : (tProd F sF G)[σ] | LRPi' RΠ ] by now eapply irrLREq.
  pose (Rf0 := Rf.(PiRedTmEq.redR)); pose (Rg0 := Rg.(PiRedTmEq.redR)).
  exists Rf0 Rg0.
  - cbn; pose (VσUp := liftSubst' VF Vσ).
    instValid Vσ; instValid VσUp; escape.
    eapply convtm_eta; tea.
    2,4: eapply isLRFun_isWfFun, PiRedTmEq.isfun.
    + destruct Rf0; cbn in *; gen_typing.
    + destruct Rg0; cbn in *; gen_typing.
    + etransitivity ; [symmetry| etransitivity]; tea; eapply ηeqEqTermConvNf.
  - cbn; intros ??? ρ' h ha.
    epose (Vν := consWkSubstEq VF Vσ ρ' h (lrefl ha)); instValid Vν.
    assert (eq : forall t a, t⟨ρ⟩[a .: σ⟨ρ'⟩] = t[σ]⟨ρ'⟩) by (intros; unfold ρ; now bsimpl).
    cbn in RVfg; rewrite 2!eq in RVfg.
    etransitivity; [| etransitivity].
    + symmetry; eapply redSubstLeftTmEq.
      1: pose proof (urefl (PiRedTmEq.eqApp Rf ρ' h (lrefl ha))); now eapply irrLREq.
      eapply redtm_app_helper; tea; [| now escape].
      now destruct (PiRedTmEq.redR Rf) as [? []].
    + eapply irrLREq; tea; now rewrite Poly.eq_subst_2.
    + eapply redSubstLeftTmEq.
      1: pose proof (rg := PiRedTmEq.eqApp Rg ρ' h ha); now eapply irrLREq.
      eapply redtm_app_helper; tea; [| now escape].
      now destruct (PiRedTmEq.redL Rg) as [? []].
Qed.

Lemma etaeqValid {f g} (ρ := @wk1 Γ sF F)
  (Vf : [Γ ||-v<l> f : tProd F sF G | VΓ | VΠFG ])
  (Vg : [Γ ||-v<l> g : tProd F sF G | VΓ | VΠFG ])
  (Vfg : [Γ ,, F @ sF ||-v<l> tApp f⟨ρ⟩ (tRel 0) sF ≅ tApp g⟨ρ⟩ (tRel 0) sF : G | VΓF | VG ]) :
  [Γ ||-v<l> f ≅ g : tProd F sF G | VΓ | VΠFG].
Proof.
  constructor; intros ???? Vσ; instValid Vσ; instValid (lrefl Vσ).
  etransitivity.
  + eapply irrLREq; [reflexivity|];eapply ηeqEqTerm; tea.
  + now eapply irrLREq.
Qed.

Lemma etaExpandValid {f} (ρ := @wk1 Γ sF F)
  (Vf : [Γ ||-v<l> f : tProd F sF G | VΓ | VΠFG ]) :
  [Γ ,, F @ sF ||-v<l> eta_expand sF f : G | VΓF | VG].
Proof.
  unshelve epose (VF' := wkValidTy ρ _ _ VF); [|tea|].
  unshelve epose (wkValidTy ρ _ _ VΠFG); [|tea|].
  unshelve epose (wkValidTm ρ _ _ _ Vf); [|tea|].
  eapply irrValidTmRfl; cycle 1.
  + eapply appcongValid; erewrite <-wk1_ren_on.
    eapply irrValidTmRfl; tea; reflexivity.
  + refold; unfold ρ; now erewrite <-(wk_up_ren_on _ _ _ sF), <-subst1_ren_wk_up, var0_wk1_id.
  Unshelve.
  1: tea.
  3: tea.
  all: refold.
  1: pose (var0Valid _ VF); now eapply irrValidTmRfl.
  tea.
Qed.

End LambdaValid.

Section EtaValid.
Context `{GenericTypingProperties}.

Context {Γ F sF G sG l}
  {VΓ : [||-v Γ]}
  (VF : [Γ ||-v<l> F @ sF | VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ ,, F @ sF ||-v<l> G @ sG | VΓF])
  (VΠFG := PiValid VΓ VF VG).


Lemma subst_rel0 t : t⟨↑⟩[(tRel 0)..] = t.
Proof. now bsimpl. Qed.

Lemma etaValid {f} (ρ := @wk1 Γ sF F)
  (Vf : [Γ ||-v<l> f : tProd F sF G | VΓ | VΠFG ]) :
  [Γ ||-v<l> (tLambda F sF (eta_expand sF f)) ≅ f : tProd F sF G | VΓ | VΠFG].
Proof.
  assert [||-v Γ,, F @ sF] by now eapply validSnoc.
  unshelve epose (wkValidTm ρ _ _ _ Vf); [|tea|].
  unshelve epose (VF' := wkValidTy ρ _ _ VF); [|tea|].
  unshelve epose (VG' := wkValidTy (wk_up sF F ρ) _ _ VG).
  2:now eapply validSnoc.
  unshelve epose (wkValidTy ρ _ _ VΠFG); [|tea|].
  eapply etaeqValid; tea.
  1: now eapply lamValid, etaExpandValid.
  unshelve epose (x := betaValid VF'  VG' (t:=(eta_expand sF f⟨ρ⟩)) (t':=(eta_expand sF f⟨ρ⟩)) (a:=(tRel 0)) (a':=(tRel 0)) _ _).
  3: eapply irrValidTmRfl; cycle 1.
  + eapply etaExpandValid; now eapply irrValidTmRfl.
  + pose (var0Valid _ VF); now eapply irrValidTmRfl.
  + cbn -[wk1] in x |- *.
    rewrite subst_rel0 in x.
    replace f⟨↑⟩⟨upRen_term_term (wk1 sF F)⟩ with f⟨ρ⟩⟨↑⟩.
    2: clear; unfold ρ; now bsimpl.
    apply x.
  + rewrite wk_up_wk1_ren_on; now bsimpl.
Qed.

End EtaValid.
