(** * LogRel.Consequences: important meta-theoretic consequences of normalization: canonicity of natural numbers and consistency. *)
From Coq Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping RealizabilityTyping LogicalRelation Fundamental.

Import DeclarativeTypingData WeakDeclarativeTypingData.
Import RealizabilityTypingData RealizabilityTypingProperties.

Import Allfv.

#[local] Coercion is_true : bool >-> Sortclass.

Section TypingFv.

  Fixpoint mem_ctx (Γ : context) n {struct n} : Prop := match Γ with
  | nil => False
  | cons _ Γ =>
    match n with
    | 0 => True
    | S n => mem_ctx Γ n
    end
  end.

  Lemma in_ctx_mem_ctx : forall Γ n decl s, in_ctx Γ n decl s -> mem_ctx Γ n.
  Proof.
  induction 1; cbn; eauto.
  Qed.

  Lemma allfv_memctx {Γ A t} : allfv_term (mem_ctx (Γ,, A @ set)) t -> allfv_term (upAllfv_term_term (mem_ctx Γ)) t.
  Proof.
  intros.
  eapply allfvImpl_term; [|tea].
  intros []; cbn; eauto.
  Qed.

  Lemma allfvSubsR_term :
    forall (p_term : nat -> Prop) (xi_term : nat -> term) (s : term),
    allfv_term (fun n => allfv_term p_term (xi_term n)) s -> allfv_term p_term (subst_term xi_term s).
  Proof.
  intros p_term xi_term s; revert p_term xi_term; induction s; intros p_term xi_term **; cbn in *; prod_splitter; eauto.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end; eauto.
  + eapply IHs2; eapply allfvImpl_term; [|tea].
    intros []; cbn in *; [eauto|]; intros.
    eapply allfvRenR_term, allfvImpl_term; [|tea].
    intros; tea.
  + eapply IHs2; eapply allfvImpl_term; [|tea].
    intros []; cbn in *; [eauto|]; intros.
    eapply allfvRenR_term, allfvImpl_term; [|tea].
    intros; tea.
  + eapply IHs1; eapply allfvImpl_term; [|tea].
    intros []; cbn in *; [eauto|]; intros.
    eapply allfvRenR_term, allfvImpl_term; [|tea].
    intros; tea.
  + eapply IHs1; eapply allfvImpl_term; [|tea].
    intros []; cbn in *; [eauto|]; intros.
    eapply allfvRenR_term, allfvImpl_term; [|tea].
    intros; tea.
  + eapply IHs2; eapply allfvImpl_term; [|tea].
    intros []; cbn in *; [eauto|]; intros.
    eapply allfvRenR_term, allfvImpl_term; [|tea].
    intros; tea.
  + eapply IHs2; eapply allfvImpl_term; [|tea].
    intros []; cbn in *; [eauto|]; intros.
    eapply allfvRenR_term, allfvImpl_term; [|tea].
    intros; tea.
  + eapply IHs3; eapply allfvImpl_term; [|tea].
    intros [|[|]]; cbn in *; eauto; intros.
    eapply allfvRenR_term, allfvImpl_term; [|tea].
    - intros; tea.
    - eapply allfvRenR_term, allfvImpl_term; [|tea].
      intros; tea.
  Qed.

  Lemma allfv_qNat : forall P n, allfv_term P (qNat n).
  Proof.
  intros P n; revert P; induction n; cbn; eauto.
  Qed.

  Lemma allfv_qEvalTy : forall P n v, allfv_term P (qEvalTy n v).
  Proof.
  intros P n; revert P; induction n; cbn; intros; prod_splitter; eauto using allfv_qNat.
  apply allfvRenR_term; eauto.
  Qed.

  Lemma allfv_qEvalTm : forall P n v, allfv_term P (qEvalTm n v).
  Proof.
  intros P n; revert P; induction n; cbn; intros; prod_splitter; eauto using allfv_qNat, allfv_qEvalTy.
  Qed.

  Lemma allfv_subst1_term : forall Γ t u,
    allfv_term (upAllfv_term_term (mem_ctx Γ)) t ->
    allfv_term (mem_ctx Γ) u ->
    allfv_term (mem_ctx Γ) t[u..].
  Proof.
  intros * Ht Hu.
  eapply allfvSubsR_term.
  eapply allfvImpl_term; [|tea].
  intros []; cbn; eauto.
  Qed.

  Let PCon (Γ : context) := (forall n decl s, in_ctx Γ n decl s -> allfv_term (mem_ctx Γ) decl).
  Let PTy (Γ : context) (A : term) (s : sort) := allfv_term (mem_ctx Γ) A.
  Let PTm (Γ : context) (s : sort) (A t : term) := allfv_term (mem_ctx Γ) A × allfv_term (mem_ctx Γ) t.
  Let PTyEq (Γ : context) (s : sort) (A B : term) :=  allfv_term (mem_ctx Γ) A × allfv_term (mem_ctx Γ) B.
  Let PTmEq (Γ : context) (s : sort) (A t u : term) :=  allfv_term (mem_ctx Γ) A × allfv_term (mem_ctx Γ) t × allfv_term (mem_ctx Γ) u.

  Theorem typing_fv : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    subst PCon PTy PTm PTyEq PTmEq.
    apply WfDeclInduction; intros; cbn in *; prod_splitter;
    repeat match goal with H : _ × _ |- _ => destruct H end;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    eauto using allfv_memctx, allfvRenR_term, allfv_qNat, allfv_qEvalTm, in_ctx_mem_ctx, allfv_subst1_term.
    all: try now (eapply allfvImpl_term; [|tea]; cbn; intros [|[]]; eauto).
    all: try now (apply allfv_subst1_term; eauto; cbn; eauto).
    + inversion H.
    + inversion H3; subst; eauto; apply allfvRenR_term; eauto.
    + eapply allfvSubsR_term.
      eapply allfvImpl_term; [|tea].
      intros [|[|]]; cbn; eauto.
    + apply allfv_subst1_term; eauto; cbn; eauto.
      - eapply allfvImpl_term; [|tea]; cbn; intros [|[]]; eauto.
      - repeat constructor; eauto; eapply allfvImpl_term; [|tea]; cbn; intros [|[]]; eauto.
    + eapply allfvSubsR_term.
      eapply allfvImpl_term; [|tea].
      intros [|[|]]; cbn; eauto.
    + eapply allfvSubsR_term.
      eapply allfvImpl_term; [|tea].
      intros [|[|]]; cbn; eauto.
  Qed.

End TypingFv.

Lemma allfv_closed : forall Γ t,
  allfv_term (mem_ctx Γ) t -> Closed.is_closedn (length Γ) t = true.
Proof.
intros Γ t; revert Γ; induction t; intros; cbn in *;
repeat match goal with H : _ /\ _ |- _ => destruct H end;
try match goal with s : sort |- _ => destruct s end;
repeat (apply andb_true_intro; split); eauto.
+ change (PeanoNat.Nat.ltb n (length Γ) = true).
  apply <- PeanoNat.Nat.ltb_lt; revert Γ H.
  induction n; intros [] H; cbn in *; try contradiction; try Lia.lia.
  enough (n < #|l|) by Lia.lia; eauto.
+ eapply (IHt2 (Γ ,, U @ set)), allfvImpl_term; [|tea].
  intros [|]; cbn; eauto.
+ eapply (IHt2 (Γ ,, U @ set)), allfvImpl_term; [|tea].
  intros [|]; cbn; eauto.
+ eapply (IHt1 (Γ ,, U @ set)), allfvImpl_term; [|tea].
  intros [|]; cbn; eauto.
+ eapply (IHt1 (Γ ,, U @ set)), allfvImpl_term; [|tea].
  intros [|]; cbn; eauto.
+ eapply (IHt1 (Γ ,, U @ set)), allfvImpl_term; [|tea].
  intros [|]; cbn; eauto.
+ eapply (IHt2 (Γ ,, U @ set)), allfvImpl_term; [|tea].
  intros [|]; cbn; eauto.
+ eapply (IHt3 (Γ ,, U @ set ,, U @ set)), allfvImpl_term; [|tea].
  intros [|[|]]; cbn; eauto.
Qed.

Lemma well_scoped_allfv : forall Γ t, well_scoped Γ t -> allfv_term (mem_ctx Γ) t.
Proof.
intros * H; eapply allfvImpl_term, H; cbn; clear t H.
induction Γ; cbn; intros n Hn.
+ now eelim PeanoNat.Nat.nlt_0_r.
+ destruct n as [|n]; cbn; [constructor|].
  now apply IHΓ, PeanoNat.lt_S_n.
Qed.

(** ** Well-typed terms do not eliminate propositions *)

(** Since the argument of [tEmptyElim prop] is irrelevant, this eliminator is always neutral, even
  in the empty context. Hence, consistency and canonicity only hold for terms where it does not
  appear. This is the case of all well-typed terms, as there is currently no typing rule for it. *)

Section NoPropElim.

  #[local] Ltac split_andb :=
    repeat match goal with H : is_true (_ && _) |- _ => apply andb_prop in H; destruct H end;
    repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H end.

  #[local] Ltac solve_andb :=
    unfold is_true in *; cbn in *; split_andb; repeat (apply andb_true_intro; split); eauto.

  Lemma no_prop_elim_ren : forall t ρ, no_prop_elim t⟨ρ⟩ = no_prop_elim t.
  Proof.
  induction t; intros ρ; cbn in *; try destruct s; cbn; try reflexivity.
  all: repeat match goal with H : forall ρ : nat -> nat, _ = _ |- _ => rewrite H; clear H end; reflexivity.
  Qed.

  Lemma no_prop_elim_subst : forall t σ, no_prop_elim t -> (forall n, no_prop_elim (σ n)) -> no_prop_elim t[σ].
  Proof.
  assert (Hup : forall σ, (forall n, no_prop_elim (σ n)) -> forall n, no_prop_elim (up_term_term σ n)).
  { intros σ Hσ []; cbn; [reflexivity|].
    unfold funcomp; rewrite no_prop_elim_ren; apply Hσ. }
  induction t; intros σ Ht Hσ; try destruct s; try now eauto.
  all: solve_andb.
  all: first [apply IHt1|apply IHt2|apply IHt3]; eauto; intros; repeat (apply Hup; intros); apply Hσ.
  Qed.

  Lemma no_prop_elim_subst1 : forall t u, no_prop_elim t -> no_prop_elim u -> no_prop_elim t[u..].
  Proof.
  intros; apply no_prop_elim_subst; [tea|]; intros []; cbn; [tea|reflexivity].
  Qed.

  Lemma no_prop_elim_qNat : forall n, no_prop_elim (qNat n).
  Proof.
  induction n; cbn; eauto.
  Qed.

  Lemma no_prop_elim_ored : forall deep t u, @OneRedAlg deep t u -> no_prop_elim t -> no_prop_elim u.
  Proof.
  induction 1; intros; try now solve_andb.
  + cbn in *; unfold is_true in *; split_andb; now apply no_prop_elim_subst1.
  + apply no_prop_elim_qNat.
  Qed.

  Lemma no_prop_elim_red : forall deep t u, @RedClosureAlg deep t u -> no_prop_elim t -> no_prop_elim u.
  Proof.
  induction 1; eauto using no_prop_elim_ored.
  Qed.

  Let PCon (Γ : context) := (forall n decl s, in_ctx Γ n decl s -> no_prop_elim decl).
  Let PTy (Γ : context) (A : term) (s : sort) := no_prop_elim A.
  Let PTm (Γ : context) (s : sort) (A t : term) := no_prop_elim A × no_prop_elim t.
  Let PTyEq (Γ : context) (s : sort) (A B : term) := no_prop_elim A × no_prop_elim B.
  Let PTmEq (Γ : context) (s : sort) (A t u : term) := no_prop_elim A × no_prop_elim t × no_prop_elim u.

  Theorem typing_no_prop_elim : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    subst PCon PTy PTm PTyEq PTmEq.
    apply WfDeclInduction; intros; cbn in *; prod_splitter;
    repeat match goal with H : _ × _ |- _ => destruct H end.
    all: try now solve_andb.
    all: try apply no_prop_elim_qNat.
    all: try (apply no_prop_elim_subst; [now solve_andb|]; intros [|[]]; now solve_andb).
    + inversion H.
    + match goal with H : in_ctx _ _ _ _ |- _ => inversion H; subst end; rewrite no_prop_elim_ren; eauto.
    + solve_andb; now rewrite no_prop_elim_ren.
  Qed.

End NoPropElim.

Lemma no_neutral_empty_ctx {A t u} : [ε |-[rz] t ~ u : A @ set] -> no_prop_elim t -> False.
Proof.
  intros [? ? Hne Ht ? ? [t₀ ? [Hr Hnf]]] Hp.
  eapply (closed0_dne t₀).
  - now eapply no_prop_elim_red.
  - eapply dredalg_closed0; [tea|].
    now eapply (allfv_closed nil), well_scoped_allfv.
  - eapply dne_dnf_whne; [tea|].
    eapply dredalg_whne; eauto.
Qed.

(** *** Consistency: there are no closed proofs of false, i.e. no closed inhabitants of the empty type. *)

#[local] Lemma red_empty_empty : [ε ||-Empty tEmpty set ≅ tEmpty set].
Proof.
  repeat econstructor.
Qed.

(* Import DeclarativeProperties.WeakDeclarativeTypingProperties. *)

Lemma consistency {t} : [ε |-[de] t : tEmpty set @ set] -> False.
Proof.
  intros H.
  assert (Hp : no_prop_elim t) by now apply typing_no_prop_elim in H.
  assert (Ht : [LREmpty_ one red_empty_empty | ε ||- t : tEmpty set @ _]).
  {
    eapply Fundamental in H as [?? Vt].
    eapply Properties.redValidTm', Vt.
  }
  destruct Ht as [nfL nfR [_ Hred] _ []].
  eapply no_neutral_empty_ctx; [tea|].
  eapply no_prop_elim_red; [now eapply redtm_sound|tea].
Qed.

(** Strong normalization *)

Section SN.

Lemma strong_normalization : forall Γ A t s, [Γ |-[de] t : A @ s] -> ∑ v, [t ⇊ v].
Proof.
intros * H.
apply TermRefl in H.
apply Fundamental in H as [].
eapply Properties.escapeValidTm in Vtu as (?&?&Vtu).
apply snty_nf in Vtu as (t₀&?&[]&?&?&?&?).
exists t₀.
now eapply dredalg_bigstep.
Qed.

End SN.

(** *** Canonicity: every closed natural number is a numeral, i.e. an iteration of [tSucc] on [tZero]. *)

Section NatCanonicityInduction.

  Lemma nat_red_empty_ind :
    (forall t u, [ε ||-Nat t ≅ u:Nat] -> no_prop_elim t ->
    ∑ n : nat, [ε |- t ≅ qNat n : tNat @ set]) ×
    (forall t u, NatPropEq ε t u -> no_prop_elim t -> ∑ n : nat, [ε |- t ≅ qNat n : tNat @ set]).
  Proof.
    apply NatRedEqInduction.
    - intros * redL ? eq ? IH Hp.
      destruct IH as [n].
      { eapply no_prop_elim_red; [eapply redtm_sound, redL|tea]. }
      exists n.
      etransitivity; [|tea].
      eapply convtm_exp; [..|eapply lrefl, eq].
      all: eauto using tmr_wf_r, tmr_wf_red.
      + apply redtm_refl, redL.
      + apply wft_nat; constructor.
      + apply convty_term, convtm_nat; constructor.
    - intros _; exists 0 ; cbn.
      eapply convtm_zero.
      now repeat constructor.
    - intros ? ? _ IH Hp.
      destruct IH as [k]; [exact Hp|].
      exists (S k) ; simpl.
      now eapply convtm_succ.
    - intros ? ? [? ?] ?.
      exfalso.
      now eapply no_neutral_empty_ctx.
  Qed.

  Lemma _nat_canonicity {t} : [ε |-[de] t : tNat @ set] ->
  ∑ n : nat, [ε |- t ≅ qNat n : tNat @ set].
  Proof.
    intros Ht.
    assert (rε : [ |- ε]) by gen_typing.
    assert (Hp : no_prop_elim t) by now apply typing_no_prop_elim in Ht.
    assert [ Nat.natRed (l := one) rε | ε ||- t : tNat @ _] as ?%nat_red_empty_ind; [|now auto|].
    {
      apply Fundamental in Ht as [?? Vt].
      eapply Properties.redValidTm', Vt.
    }
    now assumption.
  Qed.

End NatCanonicityInduction.

Section NatCanonicityDeepRed.

(* Import DeepTyping.DeepTypingData. *)
(* Import DeepTyping.DeepTypingProperties. *)

(*
Lemma _nat_canonicity_dred {t} : [ε |-[de] t : tNat @ set] -> ∑ n : nat, [t ⇊ qNat n].
Proof.
  intros Ht.
  assert (rε : [ |- ε]) by gen_typing.

  assert (rt : [Nat.natRed (l := one) rε  | ε ||- t : tNat]).
  {
    apply Fundamental in Ht as [?? Vt].
    eapply Properties.redValidTm', Vt.
  }
  assert (Htt : [ε |-[nf] t ≅ t : tNat @ set]).
  { now eapply LogicalRelation.Escape.escapeEqTerm. }
  destruct Htt as [t₀ ?? [Hr Hnf Ht₀]].
  assert (Hn : ∑ n, t₀ = qNat n).
  { eapply Reflect.dnf_closed_qNat in Hr; tea.
    + destruct Hr as (n&?&?); subst; now exists n.
    + apply (allfv_closed ε).
      now apply typing_fv in Ht₀ as (?&?&?). }
  destruct Hn as [n]; subst; exists n; now eapply dredalg_bigstep.
Qed.*)

End NatCanonicityDeepRed.

Lemma nat_canonicity {t} : [ε |-[de] t : tNat @ set] ->
  ∑ n : nat, [ε |- t ≅ qNat n : tNat @ set].
Proof.
  now apply _nat_canonicity.
Qed.

(*
Lemma nat_canonicity_dred {t} : [ε |-[de] t : tNat @ set] -> ∑ n : nat, [t ⇊ qNat n].
Proof.
  now apply _nat_canonicity_dred.
Qed.
*)
