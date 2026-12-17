(** * LogRel.LogicalRelation.Definition.Ne : Definition of the logical relation for neutal types and terms *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Conversion of neutrals, up to irrelevance *)

(** Inhabitants of a positive type are related when they are convertible neutrals. This is too strong
  for propositions, whose inhabitants are all related. In that case, we just ask for conversion. *)

Definition ConvNeuAt `{ta : tag} `{ConvTerm ta} `{ConvNeuConv ta} Γ s A t u :=
  match s with
  | set => [Γ |- t ~ u : A @ set]
  | prop => [Γ |- t ≅ u : A @ prop]
  end.

Section ConvNeuAt.
  Context `{GenericTypingProperties}.

  #[global] Instance convneuat_equiv {Γ s A} : PER (ConvNeuAt Γ s A).
  Proof. destruct s; split; red; cbn; intros; first [now symmetry|now etransitivity]. Qed.

  Lemma convneuat_conv {Γ t u A A' s} : ConvNeuAt Γ s A t u -> [Γ |- A ≅ A' @ s] -> ConvNeuAt Γ s A' t u.
  Proof. destruct s; cbn; [apply convneu_conv|apply convtm_conv]. Qed.

  Lemma convneuat_wk {Γ Δ t u A s} (ρ : Δ ≤ Γ) :
    [|- Δ ] -> ConvNeuAt Γ s A t u -> ConvNeuAt Δ s A⟨ρ⟩ t⟨ρ⟩ u⟨ρ⟩.
  Proof. destruct s; cbn; [apply convneu_wk|apply convtm_wk]. Qed.

  Lemma convneuat_whne {Γ A t u s} : ConvNeuAt Γ s A t u -> s = set -> whne t.
  Proof. intros h ->; now eapply convneu_whne. Qed.

  Lemma convtm_convneuat {Γ t u A s} : isPosType A -> ConvNeuAt Γ s A t u -> [Γ |- t ≅ u : A @ s].
  Proof. destruct s; cbn; [apply convtm_convneu|trivial]. Qed.

  Lemma convneuat_convneu {Γ t u A s} : isPosType A -> [Γ |- t ~ u : A @ s] -> ConvNeuAt Γ s A t u.
  Proof. destruct s; cbn; [trivial|apply convtm_convneu]. Qed.

  (** Any two well-formed inhabitants of a proposition are related. *)
  Lemma convneuat_prop {Γ A t t' u u'} :
    [Γ |- A @ prop] ->
    [Γ |- t : A @ prop] -> [Γ |- u : A @ prop] ->
    ConvNeuAt Γ prop A t t' -> ConvNeuAt Γ prop A u u' ->
    ConvNeuAt Γ prop A t u.
  Proof.
    cbn; intros ??? Ht Hu.
    eapply convtm_irrel; tea; now eapply lrefl.
  Qed.

End ConvNeuAt.

(** ** Reducibility of neutral types *)

Module neRedTy.

  Record neRedTy `{ta : tag}
    `{WfType ta} `{ConvNeuConv ta} `{RedType ta}
    {Γ : context} {s : sort} {A B : term}
  : Set := {
    tyL : term;
    redL : [ Γ |- A :⤳*: tyL @ s];
    tyR : term;
    redR : [ Γ |- B :⤳*: tyR @ s];
    eq : [ Γ |- tyL ~ tyR : tSort s @ set] ;
  }.

  Arguments neRedTy {_ _ _ _}.

  Definition whredL `{GenericTypingProperties} {Γ : context} {s : sort} {A B : term} :
    neRedTy Γ s A B -> [Γ |- A ↘ @ s ].
  Proof. intros []; econstructor; tea; constructor; now eapply convneu_whne. Defined.

  Definition whredR `{GenericTypingProperties} {Γ : context} {s : sort} {A B : term} :
    neRedTy Γ s A B -> [Γ |- B ↘ @ s ].
  Proof. intros []; econstructor; tea; constructor; eapply convneu_whne; now symmetry. Defined.

End neRedTy.

Export neRedTy(neRedTy, Build_neRedTy).
Notation "[ Γ ||-ne A ≅ B @ s ]" := (neRedTy Γ s A B).

#[program]
Instance neRedTyWhRedTy `{GenericTypingProperties} {Γ s} : WhRedTyRel Γ s (neRedTy Γ s) :=
  {| whredtyL := fun A B RAB => neRedTy.whredL RAB ;
     whredtyR := fun A B RAB => neRedTy.whredR RAB ;
  |}.
Next Obligation.
  destruct h.
  eapply convty_term, convtm_convneu; tea; constructor.
Qed.


Module neRedTmEq.

  Record neRedTmEq `{ta : tag}
    `{WfType ta} `{RedType ta}
    `{Typing ta} `{ConvType ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {s : sort} {A B : term} {R : [ Γ ||-ne A ≅ B @ s]} {t u  : term}
  : Set := {
    termL     : term;
    termR     : term;
    redL      : [ Γ |- t :⤳*: termL : R.(neRedTy.tyL) @ s ];
    redR      : [ Γ |- u :⤳*: termR : R.(neRedTy.tyL) @ s ];
    eq : ConvNeuAt Γ s R.(neRedTy.tyL) termL termR ;
  }.

  Arguments neRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _} _ _ _.

  Definition whredL `{GenericTypingProperties} {Γ : context} {s : sort} {t u A B : term} {R : [ Γ ||-ne A ≅ B @ s]} :
    neRedTmEq R t u -> [Γ |- t ↘  R.(neRedTy.tyL) @ s].
  Proof.  intros []; econstructor; tea; intros ?; constructor; now eapply convneuat_whne. Defined.

  Definition whredR `{GenericTypingProperties} {Γ : context} {s : sort} {t u A B : term} {R : [ Γ ||-ne A ≅ B @ s]} :
    neRedTmEq R t u -> [Γ |- u ↘  R.(neRedTy.tyL) @ s].
  Proof. intros []; econstructor; tea; intros ?; constructor; eapply convneuat_whne; [now symmetry|tea]. Defined.

End neRedTmEq.

Export neRedTmEq(neRedTmEq, Build_neRedTmEq).
Notation "[ Γ ||-ne t ≅ u : A | R ] " := (neRedTmEq (Γ:=Γ) (A:=A) R t u).

#[program]
Instance neRedTmWhRedTm `{GenericTypingProperties} {Γ s A B} (R : [Γ ||-ne A ≅ B @ s]) : WhRedTmRel Γ s (neRedTy.tyL R) (neRedTmEq R) :=
  {| whredtmL := fun t u Rtu => neRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => neRedTmEq.whredR Rtu ;
  |}.
Next Obligation.
  destruct h; cbn; eapply convtm_convneuat; tea.
  destruct R; cbn in *; constructor; now eapply convneu_whne.
Qed.

(** ** Reducibility of neutrals at an arbitrary type *)

Module NeNf.

  Record RedTmEq `{ta : tag} `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta} {Γ s A k l} : Set :=
    {
      tyL : [Γ |- k : A @ s] ;
      tyR : [Γ |- l : A @ s] ;
      conv : ConvNeuAt Γ s A k l
    }.

  Arguments RedTmEq {_ _ _ _}.

  Definition whredL `{GenericTypingProperties} {Γ : context} {s : sort} {t u A : term} :
    RedTmEq Γ s A t u -> [Γ |- t ↘  A @ s].
  Proof.
    intros []; econstructor.
    1: now eapply redtmwf_refl.
    intros ?; constructor; now eapply convneuat_whne.
  Defined.

  Definition whredR `{GenericTypingProperties} {Γ : context} {s : sort} {t u A : term} :
    RedTmEq Γ s A t u -> [Γ |- u ↘  A @ s].
  Proof.
    intros []; econstructor.
    1: now eapply redtmwf_refl.
    intros ?; constructor; eapply convneuat_whne; [now symmetry|tea].
  Defined.

  Definition conv_ `{GenericTypingProperties} {Γ : context} {t u A B : term} {s} :
    [Γ |- A ≅ B @ s] -> RedTmEq Γ s A t u -> RedTmEq Γ s B t u.
  Proof.
    intros ? []; econstructor.
    1,2: now eapply ty_conv.
    now eapply convneuat_conv.
  Qed.

End NeNf.

Notation "[ Γ ||-NeNf k ≅ l : A @ s ]" := (NeNf.RedTmEq Γ s A k l) (at level 0, Γ, k, l, A, s at level 50).


#[program]
Instance NeNfWhRedTm `{GenericTypingProperties} {Γ s A} (posA : isPosType A) : WhRedTmRel Γ s A (NeNf.RedTmEq Γ s A) :=
  {| whredtmL := fun t u Rtu => NeNf.whredL Rtu ;
     whredtmR := fun t u Rtu => NeNf.whredR Rtu ;
  |}.
Next Obligation.
  destruct h; now eapply convtm_convneuat.
Defined.