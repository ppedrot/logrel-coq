(** * LogRel.LogicalRelation.Escape: the logical relation implies conversion/typing. *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All LogicalRelation GenericTyping.
From LogRel.LogicalRelation Require Import Induction.

Set Universe Polymorphism.

Section Escapes.
  Context `{GenericTypingProperties}.

  Lemma escapeTy {l s Γ A B} (lr : [Γ ||-< l > A ≅ B @ s]) :
      [Γ |- A @ s] × [Γ |- B @ s] × [Γ |- A ≅ B @ s].
  Proof.
    indLR lr.
    - intros []; prod_splitter; [ | | eapply convty_exp]; gen_typing.
    - intros []; prod_splitter; [ | | eapply convty_exp]; gen_typing.
    - intros s []; prod_splitter; [ | | eapply convty_exp]; gen_typing.
    - intros ?? [???? [] []] _ _; prod_splitter;[ | | eapply convty_exp]; gtyping.
    - intros []; prod_splitter; [| |eapply convty_exp]; gtyping.
    - intros s []; prod_splitter; [| |eapply convty_exp]; gtyping.
    - intros [???? [] []] _ _; prod_splitter; [| |eapply convty_exp]; gtyping.
    - intros s [] _ ; prod_splitter; [| |eapply convty_exp]; gtyping.
    - intros [] _ ; prod_splitter; [| |eapply convty_exp]; gtyping.
    - intros [] _ ; prod_splitter; [| |eapply convty_exp]; gtyping.
  Qed.

  Lemma escape {l s Γ A B} :
      [Γ ||-< l > A ≅ B @ s] ->
      [Γ |- A @ s].
  Proof.
    apply escapeTy.
  Qed.

  Lemma escapeEq {l s Γ A B} (lr : [Γ ||-< l > A ≅ B @ s]) :
      [Γ |- A ≅ B @ s].
  Proof.
    now eapply escapeTy.
  Qed.

  Lemma escapeTm {l s Γ A B t u} (lr : [Γ ||-< l > A ≅ B @ s]) :
    [Γ ||-< l > t ≅ u : A | lr ] ->
    [Γ |- t : A @ s] × [Γ |- u : A @ s] × [Γ |- t ≅ u : A @ s].
  Proof.
    generalize (whredL_conv lr); caseLR lr.
    - intros RU ? [[] []]; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct RU; eapply convtm_wfexp; gtyping.
    - intros RP ? [[] []]; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct RP; eapply convtm_wfexp; gtyping.
    - intros s neA ? []; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct neA; cbn in *; eapply convtm_wfexp.
      1-3: gtyping.
      2: now eapply urefl.
      eapply convtm_convneuat; tea.
      constructor; now eapply convneu_whne.
    - intros sdom scod ΠA ? [[] []]; cbn in *; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct ΠA as [???? []]; cbn in *.
      eapply convtm_wfexp.
      1-3: gtyping.
      2: now eapply lrefl.
      tea.
    - intros NA ? []; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct NA; eapply convtm_wfexp.
      1-3: gen_typing.
      2: now eapply urefl.
      tea.
    - intros s EA ? [???? []]; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct EA; eapply convtm_wfexp.
      1-3: gen_typing.
      2: now eapply urefl.
      eapply convtm_convneuat; tea; constructor.
    - intros ΣA ? [[] []]; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct ΣA as [???? []]; cbn in *; eapply convtm_wfexp.
      1-3: gtyping.
      2: now eapply urefl.
      tea.
    - intros s IA ? []; cbn in *; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct IA as []; cbn in *; eapply convtm_wfexp.
      1-3: gtyping.
      2: now eapply urefl.
      tea.
    - intros SA ? []; cbn in *; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct SA as []; cbn in *; eapply convtm_wfexp.
      1-3: gtyping.
      2: now eapply urefl.
      tea.
    - intros BA ? []; cbn in *; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct BA as []; cbn in *; eapply convtm_wfexp.
      1-3: gtyping.
      2: now eapply urefl.
      tea.
  Qed.


  Definition escapeTerm {l s Γ t u A} (lr : [Γ ||-< l > A @ s ]) :
    [Γ ||-< l > t ≅ u : A | lr ] ->
    [Γ |- t : A @ s].
  Proof. apply escapeTm. Qed.

  Definition escapeEqTerm {l s Γ t u A} (lr : [Γ ||-< l > A @ s ]) :
    [Γ ||-< l > t ≅ u : A | lr ] ->
    [Γ |- t ≅ u : A @ s].
  Proof. apply escapeTm. Qed.

  Lemma escapeConv {l s Γ A B} (RA : [Γ ||-<l> A ≅ B @ s]) :
    [Γ ||-<l> A ≅ B @ s] ->
    [Γ |- B @ s].
  Proof. apply escapeTy. Qed.

End Escapes.


Ltac escape :=
  repeat lazymatch goal with
  | [H : [_ ||-< _ > _ ≅ _ @ _] |-  _ ] =>
    try
     (let Xl := fresh "EscL" H in
      let Xr := fresh "EscR" H in
      let X := fresh "Esc" H in
      pose proof (escapeTy H) as (Xl & Xr & X) );
    block H
  | [H : [_ ||-<_> _ ≅ _  : _ | ?RA ] |- _] =>
    try
     (let Xl := fresh "EscL" H in
      let Xr := fresh "EscR" H in
      let X := fresh "Esc" H in
      pose proof (escapeTm RA H) as (Xl & Xr & X) );
      block H
  end; unblock.
