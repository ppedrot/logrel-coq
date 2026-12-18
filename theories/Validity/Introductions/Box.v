(** * LogRel.Validity.Introductions.Box: validity of the box type, its constructor and eliminator. *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Application Box.
From LogRel.Validity Require Import Validity Irrelevance Properties ValidityTactics.
From LogRel.Validity.Introductions Require Import Universe Pi Var.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section BoxValid.

Context `{GenericTypingProperties}.

Lemma boxValid {Γ Γ' l A A'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' @ prop | VΓ]) :
  [_ ||-v<l> tBox A ≅ tBox A' @ set | VΓ].
Proof.
  constructor; intros; instValid vσσ'; now eapply BoxRed.
Qed.

Lemma boxValidU {Γ Γ' A A'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VAP : [_ ||-v<one> A ≅ A' : PROP | VΓ | PROPValid VΓ]) :
  [_ ||-v<one> tBox A ≅ tBox A' : U | VΓ | UValid VΓ].
Proof.
  constructor; intros; instValid Vσσ'.
  unshelve eapply BoxCongRedU; refold; tea.
  now eapply univValid.
Qed.

Lemma returnValid {Γ Γ' l A A' B t t'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' @ prop | VΓ])
  (Vt : [_ ||-v<l> t ≅ t' : _ | _ | VA])
  (VB : [_ ||-v<l> tBox A ≅ B @ set | VΓ]) :
  [_ ||-v<l> tReturn A t ≅ tReturn A' t' : _ | _ | VB].
Proof.
  constructor; intros; instValid Vσσ'; now eapply returnRed.
Qed.

Lemma elimBoxHypTyValid {Γ Γ' l s A A' P P'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' @ prop | VΓ])
  (VB : [_ ||-v<l> tBox A ≅ tBox A' @ set | VΓ])
  (VP : [_ ||-v<l> P ≅ P' @ s | validSnoc VΓ VB]) :
  [_ ||-v<l> elimBoxHypTy A P ≅ elimBoxHypTy A' P' @ s | VΓ].
Proof.
  assert (Hsubst : forall Q B σ,
    Q[tReturn B⟨↑⟩ (tRel 0)]⇑[σ] = Q[tReturn B[↑ >> σ] (σ var_zero) .: (↑ >> σ)]).
  { intros; now asimpl. }
  unshelve eapply PiValid; [exact VA|].
  constructor; intros Δ wfΔ σ σ' [Vσ Vσ0]; rewrite 2!Hsubst.
  unshelve eapply (validTyExt VP wfΔ), consSubst; [exact Vσ|].
  exact (returnRed (validTyExt VA wfΔ Vσ) Vσ0 _).
Qed.

Lemma boxElimCongValid {Γ Γ' l s A A' P P' h h' t t'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' @ prop | VΓ])
  (VB : [_ ||-v<l> tBox A ≅ tBox A' @ set | VΓ])
  (VP : [_ ||-v<l> P ≅ P' @ s | validSnoc VΓ VB])
  (Vhyp : [_ ||-v<l> elimBoxHypTy A P ≅ elimBoxHypTy A' P' @ s | VΓ])
  (Vh : [_ ||-v<l> h ≅ h' : _ | _ | Vhyp])
  (Vt : [_ ||-v<l> t ≅ t' : _ | _ | VB])
  (VPt := substS VP Vt) :
  [_ ||-v<l> tBoxElim A P h t ≅ tBoxElim A' P' h' t' : _ | _ | VPt].
Proof.
  constructor; intros; cbn -[elimBoxHypTy].
  pose proof (Vuσ := liftSubst' VB Vσσ').
  pose proof (Vuσ' := liftSubst' (symValidTy' VB) (symSubst _ _ _ wfΔ Vσσ')).
  instValid Vσσ'; instValid Vuσ.
  assert (RP : forall z z', [RVB | Δ ||- z ≅ z' : _ @ _] ->
    [Δ ||-<l> P[up_term_term σ][z..] ≅ P'[up_term_term σ'][z'..] @ s]).
  { intros; rewrite 2!up_single_subst; eapply validTyExt; tea.
    now unshelve econstructor. }
  assert (WP' : [Δ ,, tBox A'[σ'] @ set ||-<l> P'[up_term_term σ'] @ s]).
  { unshelve eapply (lrefl (validTyExt (symValidTy' VP) _ (irrelevanceSubst _ _ _ _ Vuσ'))).
    escape; gtyping. }
  eapply irrLREq; [now rewrite singleSubstComm'|].
  unshelve eapply (boxElimCongRed RVA RVB _ _ _ RP); tea.
  - now eapply escape.
  - now eapply escape.
  - now eapply escapeEq.
  - now rewrite <- 2!elimBoxHypTy_subst.
  - eapply irrLREq; [|tea]; now rewrite elimBoxHypTy_subst.
Qed.

Lemma boxElimReturnValid {Γ l s A A' P h a}
  (VΓ : [||-v Γ])
  (VA : [_ ||-v<l> A ≅ A' @ prop | VΓ])
  (VB : [_ ||-v<l> tBox A @ set | VΓ])
  (VP : [_ ||-v<l> P @ s | validSnoc VΓ VB])
  (Vhyp : [_ ||-v<l> elimBoxHypTy A P @ s | VΓ])
  (Vh : [_ ||-v<l> h : _ | _ | Vhyp])
  (Va : [_ ||-v<l> a : _ | _ | VA])
  (VPa : [_ ||-v<l> P[(tReturn A' a)..] @ s | VΓ])
  (Vapp : [_ ||-v<l> tApp h a prop : _ | _ | VPa]) :
  [_ ||-v<l> tBoxElim A P h (tReturn A' a) ≅ tApp h a prop : _ | _ | VPa].
Proof.
  eapply redSubstValid; [|tea].
  constructor; intros; cbn -[elimBoxHypTy]; rewrite singleSubstComm'.
  pose proof (Vuσ := liftSubst' VB Vσσ').
  instValid (lrefl Vσσ'); instValid Vuσ; escape.
  cbn; eapply redtm_boxElimReturn; tea.
  now rewrite <- elimBoxHypTy_subst.
Qed.

End BoxValid.
