From Coq Require Import ssreflect.
From smpl Require Import Smpl.
From LogRel Require Import Utils Syntax.All GenericTyping.

Set Primitive Projections.

(** Terms are realized when they are sort-scoped: variables may only be used at the sort they were
  bound with. Types always live in [set]. *)

Definition well_scoped (Γ : context) (s : sort) (t : term) := sscoped (ctx_sorts Γ) s t.

Lemma well_scoped_ren {Γ Δ} s t (ρ : Δ ≤ Γ) : well_scoped Γ s t -> well_scoped Δ s t⟨ρ⟩.
Proof.
apply sscoped_wk.
Qed.

Lemma well_scoped_subst1 : forall Γ A s s' t u,
  well_scoped (Γ,, A @ s') s t -> well_scoped Γ s' u -> well_scoped Γ s t[u..].
Proof.
intros; now eapply sscoped_subst1.
Qed.

Lemma well_scoped_subst2 : forall γ s s₁ s₂ t u v,
  sscoped (s₂ :: s₁ :: γ) s t -> sscoped γ s₂ u -> sscoped γ s₁ v -> sscoped γ s t[u .: v..].
Proof.
intros * Ht Hu Hv; eapply sscoped_subst; [|exact Ht].
intros [|[|]] ?; cbn; [intros [= <-]; tea|intros [= <-]; tea|eauto].
Qed.

Create HintDb rzbltyping.

Inductive WfContextRzbl : context -> Set :=
| wf_ctx_nil : WfContextRzbl nil
| wf_ctx_cons : forall Γ A s, WfContextRzbl Γ -> well_scoped Γ set A -> WfContextRzbl (Γ,, A @ s).

Lemma wf_in_ctx_scoped : forall Γ n decl s, WfContextRzbl Γ -> in_ctx Γ n decl s -> well_scoped Γ set decl.
Proof.
intros * HΓ; revert n decl s.
induction HΓ; intros n decl s' H; inversion H; subst.
+ now apply sscoped_shift.
+ now eapply sscoped_shift, IHHΓ.
Qed.

Hint Constructors WfContextRzbl : rzbltyping.

Record WfTypeRzbl (Γ : context) (A : term) (s : sort) := {
  wfty_ctx_scoped : WfContextRzbl Γ;
  wfty_ty_scoped : well_scoped Γ set A;
}.

Hint Resolve wfty_ctx_scoped wfty_ty_scoped : rzbltyping.

Lemma isNf_well_scoped : forall Γ s t t₀, isNf t t₀ -> well_scoped Γ s t -> well_scoped Γ s t₀.
Proof.
intros * [] H; eapply sscoped_red; tea.
Qed.

Record TypingRzbl (Γ : context) (s : sort) (A t : term) := {
  typ_ctx_scoped : WfContextRzbl Γ;
  typ_ty_scoped : well_scoped Γ set A;
  typ_tm_scoped : well_scoped Γ s t;
}.

Hint Resolve typ_ctx_scoped typ_ty_scoped typ_tm_scoped : rzbltyping.

Record ConvTypeRzbl (Γ : context) (s : sort) (A B : term) := {
  cvty_ctx_scoped : WfContextRzbl Γ;
  cvty_lhs_scoped : well_scoped Γ set A;
  cvty_rhs_scoped : well_scoped Γ set B;
  cvty_eqn : eqNf A B;
}.

Hint Resolve cvty_ctx_scoped cvty_lhs_scoped cvty_rhs_scoped : rzbltyping.

Record ConvTermRzbl (Γ : context) (s : sort) (A t u : term) := {
  cvtm_ctx_scoped : WfContextRzbl Γ;
  cvtm_typ_scoped : well_scoped Γ set A;
  cvtm_lhs_scoped : well_scoped Γ s t;
  cvtm_rhs_scoped : well_scoped Γ s u;
  (* Irrelevant terms only need to be normalizing *)
  cvtm_eqn : eqNfAt s t u;
  (* ... except for proofs of void propositions, which must be hereditarily neutral *)
  cvtm_hne : s = prop -> isVoid A -> HNe t × HNe u;
}.

Hint Resolve cvtm_ctx_scoped cvtm_typ_scoped cvtm_lhs_scoped cvtm_rhs_scoped : rzbltyping.

Record TypeRedClosure (Γ : context) (s : sort) (A B : term) := {
  tyred_ctx_scoped : WfContextRzbl Γ;
  tyred_lhs_scoped : well_scoped Γ set A;
  tyred_rhs_scoped : well_scoped Γ set B;
  tyred_red : [A ⤳* B];
}.

Record TermRedClosure (Γ : context) (s : sort) (A t u : term) := {
  tmred_ctx_scoped : WfContextRzbl Γ;
  tmred_typ_scoped : well_scoped Γ set A;
  tmred_lhs_scoped : well_scoped Γ s t;
  tmred_rhs_scoped : well_scoped Γ s u;
  tmred_red : [t ⤳* u];
}.

Record RzblNeutralConversion (Γ : context) (s : sort) (A : term) (m n : term) := {
  cvne_ctx_scoped : WfContextRzbl Γ;
  cvne_typ_scoped : well_scoped Γ set A;
  cvne_lhs_whne   : whne m;
  cvne_lhs_scoped : well_scoped Γ s m;
  cvne_rhs_whne   : whne n;
  cvne_rhs_scoped : well_scoped Γ s n;
  cvne_eqn : eqNfAt s m n;
  cvne_hne : HNe m × HNe n;
}.

Lemma eqNfAt_refl_l : forall s t u, eqNfAt s t u -> eqNf t t.
Proof.
intros [] **; cbn in *; [now eapply eqNf_refl_l|tauto].
Qed.

Lemma eqNfAt_refl_r : forall s t u, eqNfAt s t u -> eqNf u u.
Proof.
intros [] **; cbn in *; [now eapply eqNf_refl_r|tauto].
Qed.

Module RealizabilityTypingData.

  Definition rz : tag.
  Proof.
  constructor.
  Qed.

  #[export] Instance WfContext_Rzbl : WfContext rz := WfContextRzbl.
  #[export] Instance WfType_Rzbl : WfType rz := WfTypeRzbl.
  #[export] Instance Typing_Rzbl : Typing rz := TypingRzbl.
  #[export] Instance ConvType_Rzbl : ConvType rz := ConvTypeRzbl.
  #[export] Instance ConvTerm_Rzbl : ConvTerm rz := ConvTermRzbl.
  #[export] Instance RedType_Rzbl : RedType rz := TypeRedClosure.
  #[export] Instance RedTerm_Rzbl : RedTerm rz := TermRedClosure.
  #[export] Instance ConvNeuConv_Rzbl : ConvNeuConv rz := RzblNeutralConversion.

  Ltac fold_rzbl :=
    change WfContextRzbl with (wf_context (ta := rz)) in * ;
    change WfTypeRzbl with (wf_type (ta := rz)) in *;
    change TypingRzbl with (typing (ta := rz)) in * ;
    change ConvTypeRzbl with (conv_type (ta := rz)) in * ;
    change ConvTermRzbl with (conv_term (ta := rz)) in * ;
    change TypeRedClosure with (red_ty (ta := rz)) in *;
    change TermRedClosure with (red_tm (ta := rz)) in *;
    change RzblNeutralConversion with (conv_neu_ty (ta := rz)) in *.

  Ltac unfold_rzbl :=
    change (wf_context (ta := rz)) with WfContextRzbl in * ;
    change (wf_type (ta := rz)) with WfTypeRzbl in *;
    change (typing (ta := rz)) with TypingRzbl in * ;
    change (conv_type (ta := rz)) with ConvTypeRzbl in * ;
    change (conv_term (ta := rz)) with ConvTermRzbl in * ;
    change (red_ty (ta := rz)) with TypeRedClosure in *;
    change (red_tm (ta := rz)) with TermRedClosure in *;
    change (conv_neu_ty (ta := rz)) with RzblNeutralConversion in *.

  Smpl Add fold_rzbl : refold.

End RealizabilityTypingData.

Module RealizabilityTypingProperties.

Import RealizabilityTypingData.

Local Ltac case_rzbl := repeat match goal with
| [ H : wf_type (ta := rz) _ _ _ |- _ ] => destruct H
| [ H : typing (ta := rz) _ _ _ _ |- _ ] => destruct H
| [ H : conv_type (ta := rz) _ _ _ _ |- _ ] => destruct H
| [ H : conv_term (ta := rz) _ _ _ _ _ |- _ ] => destruct H
| [ H : red_ty (ta := rz) _ _ _ _ |- _ ] => destruct H
| [ H : red_tm (ta := rz) _ _ _ _ _ |- _ ] => destruct H
| [ H : conv_neu_ty (ta := rz) _ _ _ _ _ |- _ ] => destruct H
end.

#[export, refine] Instance WfContextRzblProperties : WfContextProperties (ta := rz) := {}.
Proof.
all: intros; case_rzbl; auto with rzbltyping.
+ constructor.
+ now constructor.
Qed.

#[local] Ltac scoping := unfold well_scoped in *; cbn in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | |- _ /\ _ => split
  end; eauto using sscoped_wk, sscoped_subst1, well_scoped_subst2, sscoped_shift, sscoped_qNat.

#[export, refine] Instance WfTypeRzblProperties : WfTypeProperties (ta := rz) := {}.
Proof.
all: intros; case_rzbl; split; scoping.
Qed.

#[export, refine] Instance TypingRzblProperties : TypingProperties (ta := rz) := {}.
Proof.
all: intros; case_rzbl; split; scoping.
+ now eapply wf_in_ctx_scoped.
+ now eapply in_ctx_sorts.
+ eapply sscoped_subst1; [tea|now split].
Qed.

#[export, refine] Instance ConvTypeRzblProperties : ConvTypeProperties (ta := rz) := {}.
Proof.
all: intros; case_rzbl; split; scoping.
+ intros t u []; split; eauto.
  now symmetry.
+ intros t u v [] []; split; eauto.
  now etransitivity.
+ now apply eqNf_wk.
+ now eapply eqNf_exp.
+ eauto using isNf_eqNf, dnf_isNf, dnf, dne.
+ eauto using isNf_eqNf, dnf_isNf, dnf, dne.
+ now eapply eqNf_tProd.
+ now eapply eqNf_tSig.
+ now eapply eqNf_tId.
+ now eapply eqNf_tSquash.
+ now eapply eqNf_tBox.
Qed.

#[export, refine] Instance ConvTermRzblProperties : ConvTermProperties (ta := rz) := {}.
Proof.
all: intros; case_rzbl; split; scoping; auto using eqNf_eqNfAt, isNf_eqNf, dnf_isNf, dnf, dne.
all: try discriminate.
+ split; case_rzbl; eauto; [now symmetry|].
  intros; split; now apply cvtm_hne0.
+ split; case_rzbl; eauto; [now etransitivity|].
  intros; split; [now apply cvtm_hne1|now apply cvtm_hne0].
+ intros; now eapply cvtm_hne0, eqNf_isVoid.
+ now apply eqNfAt_wk.
+ intros ? HA%isVoid_wk_rev; split; now apply HNe_wk, cvtm_hne0.
+ now eapply eqNfAt_exp.
+ intros; split; eapply HNe_exp; tea; apply cvtm_hne0; tea; now eapply isNf_red.
+ now apply eqNf_tProd.
+ now apply eqNf_tSig.
+ now apply eqNfAt_tLambda.
+ intros _ []%isVoid_tProd.
+ now eapply eqNfAt_eta_tLambda.
+ intros _ []%isVoid_tProd.
+ now apply eqNf_tSucc.
+ now apply eqNf_eta_tPair.
+ now apply eqNf_tId.
+ now apply eqNf_eqNfAt, eqNf_tRefl.
+ intros _ Hv; apply isVoid_tId_refl in Hv; [tauto|now eapply eqNf_refl_l].
+ now apply eqNf_tSquash.
+ now apply (eqNf_eqNfAt prop), eqNf_tInhabits.
+ intros _ []%isVoid_tSquash.
+ now apply eqNf_tBox.
+ now apply eqNf_tReturn.
+ intros; split; [now apply cvtm_hne1|now apply cvtm_hne0].
Qed.

#[export, refine] Instance ConvNeuRzblProperties : ConvNeuProperties (ta := rz) := {}.
Proof.
all: intros; case_rzbl; try (constructor; scoping; auto using whne, whne_ren_wl).
all: repeat match goal with H : HNe _ × HNe _ |- _ => destruct H end; tea.
+ split; case_rzbl; eauto; now symmetry.
+ split; case_rzbl; eauto; now etransitivity.
+ now apply eqNfAt_wk.
+ split; now apply HNe_wk.
+ eauto using eqNf_eqNfAt, isNf_eqNf, dnf_isNf, dnf, dne.
+ split; apply HNe_tRel.
+ now apply eqNfAt_tApp.
+ split; apply HNe_tApp; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ now apply eqNfAt_tNatElim.
+ split; apply HNe_tNatElim; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ now apply eqNf_eqNfAt, eqNf_tEmptyElim.
+ split; apply HNe_tEmptyElim; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ now apply eqNf_eqNfAt, eqNf_tEmptyPropElim.
+ destruct cvtm_hne0 as []; [reflexivity|apply isVoid_tEmpty|].
  split; apply HNe_tEmptyPropElim; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ now apply eqNf_tFst.
+ split; apply HNe_tFst; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ eapply sscoped_subst1; [tea|now split].
+ now apply eqNf_tSnd.
+ split; apply HNe_tSnd; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ now apply eqNfAt_tIdElim.
+ split; apply HNe_tIdElim; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ assert (eqNf x₀ x₀') by (etransitivity; [symmetry|]; tea).
  assert (eqNf y₀ y₀') by (etransitivity; [symmetry|]; tea).
  apply eqNfAt_tTransport; eauto using eqNf_dnf.
+ match goal with H : prop = prop -> isVoid (tId prop A x y) -> _ |- _ =>
    destruct H as []; [reflexivity|eapply (isVoid_tId A x x₀ y y₀); eauto using eqNf_refl_l|]
  end.
  split; apply HNe_tTransport; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ split; apply eqNf_tSquashElim; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ split; apply HNe_tSquashElim; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ now apply eqNfAt_tBoxElim.
+ split; apply HNe_tBoxElim; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ now apply eqNf_tQuote.
+ split; apply HNe_tQuote; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
+ now apply eqNf_tInject.
+ split; apply HNe_tInject; eauto using eqNf_refl_l, eqNf_refl_r, eqNfAt_refl_l, eqNfAt_refl_r.
Qed.

#[export, refine] Instance RedTypeRzblProperties : RedTypeProperties (ta := rz) := {}.
Proof.
all: intros; case_rzbl; try split; case_rzbl; scoping.
+ apply credalg_wk; eauto using wk_inj.
+ reflexivity.
+ now etransitivity.
Qed.

#[export, refine] Instance RedTermRzblProperties : RedTermProperties (ta := rz) := {}.
Proof.
all: intros; case_rzbl; try (constructor; scoping; eauto using redalg_one_step, OneRedAlg).
+ apply credalg_wk; eauto using wk_inj.
+ tea.
+ eapply sscoped_subst1; [tea|now split].
+ now apply redalg_app.
+ now apply redalg_natElim.
+ now apply redalg_natEmpty.
+ now apply redalg_fst.
+ eapply sscoped_subst1; [tea|now repeat split].
+ eapply sscoped_subst1; [tea|now split].
+ now apply redalg_snd.
+ eapply well_scoped_subst2; [tea|now repeat split|tea].
+ now apply redalg_idElim.
+ now apply redalg_transport.
+ now eapply redalg_transport_eval.
+ eapply sscoped_subst1; [tea|now repeat split].
+ now apply redalg_squashElim.
+ eapply sscoped_subst1; [tea|now repeat split].
+ now apply redalg_boxElim.
+ now apply redalg_quote.
+ now apply redalg_inject.
+ reflexivity.
+ now case_rzbl.
+ now case_rzbl.
+ now case_rzbl.
+ now case_rzbl.
+ case_rzbl; now etransitivity.
Qed.

#[export] Instance RealizabilityTypingProperties : GenericTypingProperties rz _ _ _ _ _ _ _ _ := {}.

#[export, refine] Instance RealizabilitySNTypingProperties : SNTypingProperties rz _ _ _ _ _ := {}.
Proof.
+ intros * [???? (?&?&?&?&?)%eqNfAt_isNf Hne].
  do 2 eexists; prod_splitter; eauto.
  - split; tea; [now eapply isNf_well_scoped|now apply eqNf_eqNfAt, isNf_eqNf|].
    intros Hs HA; destruct (Hne Hs HA); split; eauto using HNe_isNf.
  - split; tea; [now eapply isNf_well_scoped|now apply eqNf_eqNfAt, isNf_eqNf|].
    intros Hs HA; destruct (Hne Hs HA); split; eauto using HNe_isNf.
+ now intros * [].
+ now intros * [].
Qed.

#[export, refine] Instance RealizabilitySNCompleteTypingProperties : SNCompleteTypingProperties rz _ _ _ _ _ _ := {}.
Proof.
+ intros * [????? Hl] [????? Hr] **; split; tea.
  - eapply isNf_eqNfAt; tea; eauto.
  - intros; split; [now apply Hl|now apply Hr].
+ intros * [??????? Hl] [??????? Hr] **; split; tea.
  - eapply isNf_eqNfAt; tea; eauto.
  - split; [apply Hl|apply Hr].
Qed.

End RealizabilityTypingProperties.
