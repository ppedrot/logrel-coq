(** * LogRel.Validity.Introductions.Squash: validity of the squash type, its constructor and eliminator. *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Application Squash.
From LogRel.Validity Require Import Validity Irrelevance Properties ValidityTactics.
From LogRel.Validity.Introductions Require Import Universe Pi Var.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section SquashValid.

Context `{GenericTypingProperties}.

Lemma squashValid {Γ Γ' l A A'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' @ set | VΓ]) :
  [_ ||-v<l> tSquash A ≅ tSquash A' @ prop | VΓ].
Proof.
  constructor; intros; instValid vσσ'; now eapply SquashRed.
Qed.

Lemma squashValidPROP {Γ Γ' A A'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VAU : [_ ||-v<one> A ≅ A' : U | VΓ | UValid VΓ]) :
  [_ ||-v<one> tSquash A ≅ tSquash A' : PROP | VΓ | PROPValid VΓ].
Proof.
  constructor; intros; instValid Vσσ'.
  unshelve eapply SquashCongRedPROP; refold; tea.
  now eapply univValid.
Qed.

Lemma inhabitsValid {Γ Γ' l A A' B t t'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' @ set | VΓ])
  (Vt : [_ ||-v<l> t ≅ t' : _ | _ | VA])
  (VS : [_ ||-v<l> tSquash A ≅ B @ prop | VΓ]) :
  [_ ||-v<l> tInhabits A t ≅ tInhabits A' t' : _ | _ | VS].
Proof.
  constructor; intros; instValid Vσσ'; now eapply inhabitsRed.
Qed.

Lemma elimInhabitsHypTyValid {Γ Γ' l A A' P P'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' @ set | VΓ])
  (VS : [_ ||-v<l> tSquash A ≅ tSquash A' @ prop | VΓ])
  (VP : [_ ||-v<l> P ≅ P' @ prop | validSnoc VΓ VS]) :
  [_ ||-v<l> elimInhabitsHypTy A P ≅ elimInhabitsHypTy A' P' @ prop | VΓ].
Proof.
  assert (Hsubst : forall Q B σ,
    Q[tInhabits B⟨↑⟩ (tRel 0)]⇑[σ] = Q[tInhabits B[↑ >> σ] (σ var_zero) .: (↑ >> σ)]).
  { intros; now asimpl. }
  unshelve eapply PiValid; [exact VA|].
  constructor; intros Δ wfΔ σ σ' [Vσ Vσ0]; rewrite 2!Hsubst.
  unshelve eapply (validTyExt VP wfΔ), consSubst; [exact Vσ|].
  exact (inhabitsRed (validTyExt VA wfΔ Vσ) Vσ0 _).
Qed.

Lemma squashElimCongValid {Γ Γ' l A A' P P' h h' t t'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' @ set | VΓ])
  (VS : [_ ||-v<l> tSquash A ≅ tSquash A' @ prop | VΓ])
  (VP : [_ ||-v<l> P ≅ P' @ prop | validSnoc VΓ VS])
  (Vhyp : [_ ||-v<l> elimInhabitsHypTy A P ≅ elimInhabitsHypTy A' P' @ prop | VΓ])
  (Vh : [_ ||-v<l> h ≅ h' : _ | _ | Vhyp])
  (Vt : [_ ||-v<l> t ≅ t' : _ | _ | VS])
  (VPt := substS VP Vt) :
  [_ ||-v<l> tSquashElim A P h t ≅ tSquashElim A' P' h' t' : _ | _ | VPt].
Proof.
  constructor; intros; cbn -[elimInhabitsHypTy].
  pose proof (Vuσ := liftSubst' VS Vσσ').
  pose proof (Vuσ' := liftSubst' (symValidTy' VS) (symSubst _ _ _ wfΔ Vσσ')).
  instValid Vσσ'; instValid Vuσ.
  assert (RP : forall z z', [RVS | Δ ||- z ≅ z' : _ @ _] ->
    [Δ ||-<l> P[up_term_term σ][z..] ≅ P'[up_term_term σ'][z'..] @ prop]).
  { intros; rewrite 2!up_single_subst; eapply validTyExt; tea.
    now unshelve econstructor. }
  assert (WP' : [Δ ,, tSquash A'[σ'] @ prop ||-<l> P'[up_term_term σ'] @ prop]).
  { unshelve eapply (lrefl (validTyExt (symValidTy' VP) _ (irrelevanceSubst _ _ _ _ Vuσ'))).
    escape; gtyping. }
  eapply irrLREq; [now rewrite singleSubstComm'|].
  unshelve eapply (squashElimCongRed RVA RVS _ _ _ _ RP); tea.
  - now eapply escape.
  - now eapply escape.
  - now eapply escapeEq, lrefl.
  - now eapply escapeEq.
  - now rewrite <- 2!elimInhabitsHypTy_subst.
  - eapply irrLREq; [|tea]; now rewrite elimInhabitsHypTy_subst.
Qed.

Lemma squashElimInhabitsValid {Γ l A A' P h a}
  (VΓ : [||-v Γ])
  (VA : [_ ||-v<l> A ≅ A' @ set | VΓ])
  (VS : [_ ||-v<l> tSquash A @ prop | VΓ])
  (VP : [_ ||-v<l> P @ prop | validSnoc VΓ VS])
  (Vhyp : [_ ||-v<l> elimInhabitsHypTy A P @ prop | VΓ])
  (Vh : [_ ||-v<l> h : _ | _ | Vhyp])
  (Va : [_ ||-v<l> a : _ | _ | VA])
  (VPa : [_ ||-v<l> P[(tInhabits A' a)..] @ prop | VΓ])
  (Vapp : [_ ||-v<l> tApp h a set : _ | _ | VPa]) :
  [_ ||-v<l> tSquashElim A P h (tInhabits A' a) ≅ tApp h a set : _ | _ | VPa].
Proof.
  eapply redSubstValid; [|tea].
  constructor; intros; cbn -[elimInhabitsHypTy]; rewrite singleSubstComm'.
  pose proof (Vuσ := liftSubst' VS Vσσ').
  instValid (lrefl Vσσ'); instValid Vuσ; escape.
  cbn; eapply redtm_squashElimInhabits; tea.
  now rewrite <- elimInhabitsHypTy_subst.
Qed.

End SquashValid.
