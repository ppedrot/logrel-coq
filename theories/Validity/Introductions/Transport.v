(** * LogRel.Validity.Introductions.Transport: validity of the eliminator of [tId prop]. *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Id EqComplete Transport.
From LogRel.Validity Require Import Validity Irrelevance Properties ValidityTactics.
From LogRel.Validity.Introductions Require Import Universe Var Id.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section TransportValid.

Context `{GenericTypingProperties}.
Context {SN : SNTypingProperties ta _ _ _ _ _}.

Lemma transportReflValid {Γ l s A x P hr y e}
  (VΓ : [||-v Γ])
  (VA : [_ ||-v<l> A @ set | VΓ])
  (VP : [_ ||-v<l> P @ s | validSnoc VΓ VA])
  (Vxy : [_ ||-v<l> x ≅ y : _ | _ | VA])
  (VPx := substS VP (lrefl Vxy))
  (VPy := substS VP (urefl Vxy))
  (Vhr : [_ ||-v<l> hr : _ | _ | VPx])
  (VId : [_ ||-v<l> tId prop A x y @ prop | VΓ])
  (Ve : [_ ||-v<l> e : _ | _ | VId]) :
  [_ ||-v<l> tTransport A x P hr y e ≅ hr : _ | _ | VPy].
Proof.
eapply redSubstValid.
+ constructor; intros; cbn; rewrite singleSubstComm'.
  pose proof (Vuσ := liftSubst' VA Vσσ').
  instValid (lrefl Vσσ'); instValid Vuσ; escape.
  eapply redtm_transport_conv; tea.
  now rewrite <- singleSubstComm'.
+ unshelve (eapply irrValidTm; [|tea]); tea.
  now eapply substS.
Qed.

Context {SNC : SNCompleteTypingProperties ta _ _ _ _ _ _}.

Lemma transportCongValid {Γ Γ' l s A A' x x' P P' hr hr' y y' e e'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' @ set | VΓ])
  (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
  (VP : [_ ||-v<l> P ≅ P' @ s | validSnoc VΓ VA])
  (VPx := substS VP Vx)
  (Vhr : [_ ||-v<l> hr ≅ hr' : _ | _ | VPx])
  (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA])
  (VId : [_ ||-v<l> tId prop A x y ≅ tId prop A' x' y' @ prop | VΓ])
  (Ve : [_ ||-v<l> e ≅ e' : _ | _ | VId])
  (VPy := substS VP Vy) :
  [_ ||-v<l> tTransport A x P hr y e ≅ tTransport A' x' P' hr' y' e' : _ | _ | VPy].
Proof.
constructor; intros; cbn.
pose proof (Vuσ := liftSubst' VA Vσσ').
pose proof (Vuσ' := liftSubst' (symValidTy' VA) (symSubst _ _ _ wfΔ Vσσ')).
instValid Vσσ'; instValid Vuσ.
assert (RP : forall z z', [RVA | Δ ||- z ≅ z' : _ @ _] ->
  [Δ ||-<l> P[up_term_term σ][z..] ≅ P'[up_term_term σ'][z'..] @ s]).
{ intros; rewrite 2!up_single_subst; eapply validTyExt; tea.
  now unshelve econstructor. }
eapply irrLREq; [now rewrite singleSubstComm'|].
unshelve eapply (transportCongRed RVA RVx _ _ _ RP _ RVy); tea.
- now eapply escape.
- unshelve eapply (escape (validTyExt (symValidTy' VP) _ (irrelevanceSubst _ _ _ _ Vuσ'))).
  escape; gtyping.
- now eapply escapeEq.
- eapply irrLREq; [|tea]; now rewrite singleSubstComm'.
- now escape.
- escape; now eapply ty_conv.
- now escape.
Qed.

End TransportValid.
