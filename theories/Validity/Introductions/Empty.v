From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import  Properties.
From LogRel.LogicalRelation.Introductions Require Import Empty.
From LogRel.Validity Require Import Validity Irrelevance Properties Universe Pi SimpleArr Var Application.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Empty.
Context `{GenericTypingProperties}.

Lemma emptyValid {Γ Γ' l s} (VΓ : [||-v Γ ≅ Γ']) : [Γ ||-v<l> tEmpty s @ s | VΓ].
Proof.
  constructor; intros; now apply emptyRed.
Defined.

Lemma emptyValidSort {Γ Γ' s} (VΓ : [||-v Γ ≅ Γ']):  [Γ ||-v<one> tEmpty s : tSort s | VΓ | sortValid s VΓ].
Proof.
  destruct s; constructor; intros; [eapply emptyTermRed|eapply emptyPropTermRed].
Qed.


Section EmptyElimValid.
  Context {Γ Γ' l s s'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VN := emptyValid (l:=l) (s:=s) VΓ)
    (VΓN := validSnoc VΓ VN)
    { P P' }
    (VP : [Γ ,, tEmpty s @ s ||-v<l> P ≅ P' @ s' | VΓN]).

  Lemma emptyElimCongValid {n n'}
    (Vn : [Γ ||-v<l> n ≅ n' : tEmpty s | VΓ | VN])
    (VPn := substS VP Vn)
    : [Γ ||-v<l> tEmptyElim s P n ≅ tEmptyElim s P' n' : _ | VΓ | VPn].
  Proof.
    constructor; intros; instValid Vσσ'; epose proof (Vuσ := liftSubst' VN Vσσ').
    instValid Vuσ; cbn in *; escape.
    eapply irrLREq. 1: now rewrite singleSubstComm'.
    unshelve eapply emptyElimRedEq; rewrite ?elimSuccHypTy_subst; tea.
    + now apply emptyRedTy.
    + intros ; rewrite 2!up_single_subst; eapply validTyExt; tea.
      now unshelve econstructor.
  Qed.
End EmptyElimValid.

Lemma emptyElimValid {Γ l s s' P n n'}
    (VΓ : [||-v Γ])
    (VN := emptyValid (l:=l) (s:=s) VΓ)
    (VΓN := validSnoc VΓ VN)
    (VP : [Γ ,, tEmpty s @ s ||-v<l> P @ s' | VΓN])
    (Vn : [Γ ||-v<l> n ≅ n' : _ | VΓ | VN])
    (VPn := substS VP Vn):
    [Γ ||-v<l> tEmptyElim s P n : _ | VΓ | VPn].
Proof.
  eapply lrefl , emptyElimCongValid; tea.
Qed.

End Empty.
