(** * LogRel.Introductions.Var : Validity of variables. *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe.
From LogRel.Validity Require Import Validity Irrelevance Properties.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Var.
  Context `{GenericTypingProperties}.

  Lemma var0Valid {Γ Γ' l s A A'} (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v<l> A ≅ A' @ s| VΓ]) :
    [Γ,, A ||-v<l> tRel 0 : _ | validSnoc VΓ VA | wk1ValidTy _ VA ].
  Proof.
    constructor; intros; cbn; epose (eqHead Vσσ').
    eapply irrLREq; tea; now bsimpl.
  Qed.

  Lemma var0Valid' {Γ Γ' l s A A'} (VΓ : [||-v Γ,,A ≅ Γ']) (VA : [Γ,,A ||-v<l> A⟨↑⟩ ≅ A' @ s | VΓ]) :
    [Γ,, A ||-v<l> tRel 0 : _ | VΓ | VA ].
  Proof.
    pose proof (invValidity VΓ) as (?&s'&?&?&?&VA'&?&h) ; subst; cbn in h; subst.
    pose proof (VAw := wk1ValidTy VA' VA'); rewrite wk1_ren_on in VAw.
    destruct (validTy_sort_unique VAw VA).
    constructor; intros; cbn; eapply irrLREqCum;[| exact (eqHead Vσσ')].
    now asimpl.
  Qed.

  Lemma in_ctx_valid {Γ A n} (hin : in_ctx Γ n A)
    : forall {Γ'} (VΓ : [||-v Γ ≅ Γ']), ∑ l s B, [Γ ||-v<l> A ≅ B @ s | VΓ].
  Proof.
    induction hin as [| ???? hin ih] ; intros ? VΓ;
    pose proof (invValidity VΓ) as (?&?&?&?&VΓ'&VA &?&?); subst; cbn in *; subst.
    2: destruct (ih _ VΓ') as (?&?&?&?).
    all: eexists _, _, _; erewrite <- wk1_ren_on; now eapply wk1ValidTy.
  Qed.


  Lemma varnValid {Γ A n} (hin : in_ctx Γ n A) :  forall l s {Γ' A'} (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v<l> A ≅ A' @ s | VΓ]),
    [Γ ||-v<l> tRel n : _ | VΓ | VA ].
  Proof.
    induction hin as [| ???? hin ih]; intros l s ?? VΓ VA.
    1: eapply var0Valid'.
    pose proof (invValidity VΓ) as  (?&?&?&?&VΓ'&VA'&?&h) ; subst; cbn in h; subst.
    destruct (in_ctx_valid hin VΓ') as (?&s'&?&h).
    pose proof (hw := wk1ValidTy VA' h); rewrite wk1_ren_on in hw.
    destruct (validTy_sort_unique hw VA).
    pose proof (h' := wk1ValidTm VA' _ (ih _ _ _ _ _ h)).
    cbn -[wk1] in h'; rewrite wk1_ren in h'; unfold shift in h'.
    eapply irrValidTm; tea; change (ren_term ↑ d) with d⟨↑⟩.
    erewrite <- wk1_ren_on; eapply wk1ValidTy.
    eapply irrValidTy; tea; now eapply lrefl.
    Unshelve. 4: now eapply lrefl, convValidTy. now eapply lrefl.
  Qed.

  Lemma var1Valid {Γ l s A B} (VΓ : [||-v (Γ,, A) ,, B]) (VA : [_ ||-v<l> A⟨↑⟩⟨↑⟩ @ s | VΓ]) :
    [(Γ,, A) ,, B ||-v<l> tRel 1 : _ | VΓ | VA ].
  Proof.
    eapply varnValid; do 2 constructor.
  Qed.

End Var.