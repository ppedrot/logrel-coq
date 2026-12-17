From Stdlib Require Import ssrbool.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Poly Pi.
From LogRel.Validity Require Import Validity Irrelevance Properties Universe Poly ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section PiValidity.

  Context `{GenericTypingProperties}.

  Lemma validΠdom {Γ Γ' F F' sF G G' sG l}
    {VΓ : [||-v Γ ≅ Γ']}
    (VΠ : [Γ ||-v<l> tProd F sF G ≅ tProd F' sF G' @ sG | VΓ]) :
    [Γ ||-v<l> F ≅ F' @ sF | VΓ].
  Proof.
    constructor; intros ? wfΔ ?? Vσ.
    pose proof (RΠ := validTyExt VΠ wfΔ Vσ).
    rewrite 2!subst_prod in RΠ.
    now unshelve eapply (instKripke _ (normRedΠ RΠ).(PolyRed.shpRed)).
  Qed.

  Lemma validΠcod {Γ Γ' F F' sF G G' sG l}
    {VΓ : [||-v Γ ≅ Γ']}
    (VΠ : [Γ ||-v<l> tProd F sF G ≅ tProd F' sF G' @ sG | VΓ]) :
    [Γ,, F @ sF ||-v<l> G ≅ G' @ sG | validSnoc VΓ (validΠdom VΠ)].
  Proof.
    constructor; intros ? wfΔ ?? [Vσ hd].
    pose proof (RΠ := validTyExt VΠ wfΔ Vσ).
    rewrite 2!subst_prod in RΠ.
    generalize (instKripkeSubst (normRedΠ RΠ).(PolyRed.posRed) _ hd).
    cbn -[wk1]; now rewrite 2!eta_up_single_subst.
  Qed.

  Lemma substSΠ {Γ Γ' F F' sF G G' sG t u l}
    {VΓ : [||-v Γ ≅ Γ']}
    (VΠ : [Γ ||-v<l> tProd F sF G ≅ tProd F' sF G' @ sG | VΓ])
    (Vt : [Γ ||-v<l> t ≅ u : F | VΓ | validΠdom VΠ]) :
    [_ ||-v<l> G[t..] ≅ G'[u..] @ sG | VΓ].
  Proof. eapply substS ; tea; eapply validΠcod. Qed.

  Definition PiValid {l Γ Γ' F F' sF G G' sG} (VΓ : [||-v Γ ≅ Γ'])
    (VF : [Γ ||-v< l > F ≅ F' @ sF | VΓ ])
    (VG : [Γ ,, F @ sF ||-v< l > G ≅ G' @ sG | validSnoc VΓ VF]) :
    [Γ ||-v< l > tProd F sF G ≅ tProd F' sF G' @ sG | VΓ].
  Proof.
    constructor; intros; rewrite 2!subst_prod.
    eapply LRPi', (substParamRedTy VΓ VF VG wfΔ vσσ' (T:=fun dom cod => tProd dom sF cod)); intros; gtyping.
  Qed.


  Lemma PiValidU {Γ Γ' F F' sF G G' sG}
    (VΓ : [||-v Γ ≅ Γ'])
    (VF : [ Γ ||-v< one > F ≅ F' @ sF | VΓ ])
    (VΓF := validSnoc VΓ VF)
    (VU : [ Γ ||-v< one > tSort sF @ set | VΓ ])
    (VU' : [ Γ ,, F @ sF ||-v< one > tSort sG @ set | VΓF ])
    (VFU : [ Γ ||-v< one > F ≅ F' : tSort sF | VΓ | VU ])
    (VGU : [ Γ ,, F @ sF ||-v< one > G ≅ G' : tSort sG | VΓF | VU' ]) :
    [ Γ ||-v< one > tProd F sF G ≅ tProd F' sF G' : tSort sG | VΓ | sortValid sG VΓ ].
  Proof.
    constructor; intros ? wfΔ0 ?? Vσ.
    pose proof (univValid zero VFU) as VF0.
    pose proof (univValid zero VGU) as VG0.
    pose (v := validSnoc VΓ (urefl VF)).
    assert [_ ||-v<one> G ≅ G' : _ | _ | sortValid sG v] by irrValid.
    pose proof (Vuσ := liftSubst' VF Vσ).
    pose proof (Vuσ' := liftSubst' (urefl VF) (urefl Vσ)).
    assert (h : [ Δ ||-< zero > (tProd F sF G)[σ] ≅ (tProd F' sF G')[σ'] @ sG]).
    { eapply validTyExt; tea; unshelve eapply PiValid; tea.
      eapply convValidTy; exact VG0. }
    instValid Vuσ'.
    instValid Vuσ; instValid Vσ; escape.
    destruct sG.
    - unshelve econstructor.
      1,2: econstructor; [apply redtmwf_refl; cbn; now eapply ty_prod| constructor].
      1: cbn in *; now eapply convtm_prod.
      exact (cumLR h).
    - unshelve econstructor.
      1,2: econstructor; [apply redtmwf_refl; cbn; now eapply ty_prod| constructor].
      1: cbn in *; now eapply convtm_prod.
      exact (cumLR h).
  Qed.

End PiValidity.
