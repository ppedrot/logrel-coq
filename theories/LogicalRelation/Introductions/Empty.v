From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe SimpleArr Application.
From Equations Require Import Equations.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Empty.
Context `{GenericTypingProperties}.


Lemma emptyRedTy {Γ s} : [|- Γ] -> [Γ ||-Empty tEmpty s ≅ tEmpty s @ s].
Proof. intros; constructor; eapply redtywf_refl; gen_typing. Defined.

Lemma emptyRed {Γ l s} : [|- Γ] -> [Γ ||-<l> tEmpty s @ s].
Proof. intros; now apply LREmpty_, emptyRedTy. Defined.

Lemma emptyURedTm {Δ l} (wfΔ : [|-Δ]) : URedTm l Δ (tEmpty set).
Proof.
  exists (tEmpty set); [| constructor].
  eapply redtmwf_refl; gen_typing.
Defined.

Lemma emptyTermRed {Δ} (wfΔ : [|-Δ]) : [Δ ||-<one> tEmpty set : U | LRU_ (redUOneCtx wfΔ)].
Proof.
  unshelve eexists (emptyURedTm wfΔ) (emptyURedTm wfΔ); cbn.
  1: gtyping.
  now eapply (emptyRed (l:=zero)).
Defined.

Lemma emptyPROPRedTm {Δ l} (wfΔ : [|-Δ]) : PROPRedTm l Δ (tEmpty prop).
Proof.
  exists (tEmpty prop); [| constructor].
  eapply redtmwf_refl; gen_typing.
Defined.

Lemma emptyPropTermRed {Δ} (wfΔ : [|-Δ]) : [Δ ||-<one> tEmpty prop : PROP | LRPROP_ (redUOneCtx wfΔ)].
Proof.
  unshelve eexists (emptyPROPRedTm wfΔ) (emptyPROPRedTm wfΔ); cbn.
  1: gtyping.
  now eapply (emptyRed (l:=zero)).
Defined.

Section EmptyElimRedEq.
  Context {Γ l s s' P Q}
    (wfΓ : [|- Γ])
    (NN : [Γ ||-Empty tEmpty s ≅ tEmpty s @ s])
    (RN := LREmpty_ _ NN)
    (WtP : [Γ,, tEmpty s @ s |- P @ s'])
    (WtQ : [Γ,, tEmpty s @ s |- Q @ s'])
    (eqPQ : [Γ,, tEmpty s @ s |- P ≅ Q @ s'])
    (RPQext : forall n n', [Γ ||-<l> n ≅ n' : _ | RN] -> [Γ ||-<l> P[n..] ≅ Q[n'..] @ s']).

  #[local]
  Lemma RPext : forall n n' (Rn : [Γ ||-<l> n ≅ n' : _ | RN]),
      [Γ ||-<l> P[n..] ≅ P[n'..] @ s' ].
  Proof.
    intros; etransitivity; [|symmetry];  eapply RPQext; tea; now eapply urefl.
  Qed.

  Lemma emptyElimRedEq n n' (Rnn' : [Γ ||-<l> n ≅ n' : _ | RN]) :
    [Γ ||-<l> tEmptyElim s P n ≅ tEmptyElim s Q n' : _ | RPQext _ _ Rnn' ].
  Proof.
    pose proof (RPext' := RPext); destruct s.
    2:{ (* The argument is irrelevant, so the eliminator is already neutral *)
      assert [Γ |- n ≅ n' : tEmpty prop @ prop] by now eapply escapeEqTerm in Rnn'.
      assert [Γ |- n : tEmpty prop @ prop] by now eapply lrefl, escapeTerm in Rnn'.
      assert [Γ |- n' : tEmpty prop @ prop] by now eapply urefl, escapeTerm in Rnn'.
      eapply irrLRConv; [|eapply neNfTermEq; constructor; [now eapply ty_emptyElim |..]].
      - now eapply lrefl, RPQext.
      - eapply ty_conv; [now eapply ty_emptyElim|].
        symmetry; now eapply escapeEq, RPQext.
      - now eapply convneu_emptyPropElim.
      Unshelve. now eapply lrefl, RPQext. }
    pose proof (redTmFwd' Rnn') as [].
    depelim Rnn' ; eapply redSubstTmEq; cycle 1.
    + eapply redtm_emptyelim; tea; gen_typing.
    + eapply redtm_emptyelim; tea; gen_typing.
    + destruct eq; eapply irrLRConv.
      (* gtyping/gen_typing not working well here... *)
      2: eapply neNfTermEq; constructor; [now eapply ty_emptyElim |..].
      - eapply RPext'; now symmetry.
      - eapply ty_conv; [now eapply ty_emptyElim|].
        symmetry; now eapply escapeEq, RPQext.
      - now eapply convneu_emptyElim.
      Unshelve. now eapply lrefl, RPQext.
  Qed.
End EmptyElimRedEq.

End Empty.

