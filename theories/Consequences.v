(** * LogRel.Consequences: important meta-theoretic consequences of normalization: canonicity of natural numbers and consistency. *)
From Coq Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping RealizabilityTyping LogicalRelation Fundamental.

Import DeclarativeTypingData WeakDeclarativeTypingData.
Import RealizabilityTypingData RealizabilityTypingProperties.

Import Allfv.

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

  Lemma allfv_memctx {Γ A t s} : allfv_term (mem_ctx (Γ,, A @ s)) t -> allfv_term (upAllfv_term_term (mem_ctx Γ)) t.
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
  + eapply IHs3; eapply allfvImpl_term; [|tea].
    intros []; cbn in *; [eauto|]; intros.
    eapply allfvRenR_term, allfvImpl_term; [|tea].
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
+ eapply (IHt3 (Γ ,, U @ set)), allfvImpl_term; [|tea].
  intros [|]; cbn; eauto.
Qed.

Lemma well_scoped_allfv : forall Γ t, well_scoped Γ t -> allfv_term (mem_ctx Γ) t.
Proof.
intros * H; eapply allfvImpl_term, H; cbn; clear t H.
induction Γ; cbn; intros n Hn.
+ now eelim PeanoNat.Nat.nlt_0_r.
+ destruct n as [|n]; cbn; [constructor|].
  now apply IHΓ, PeanoNat.lt_S_n.
Qed.

(** ** There are no closed neutral terms *)

(** Since the argument of [tEmptyElim prop] is irrelevant, this eliminator is always neutral, even
  in the empty context. Hence, being a closed neutral is not contradictory by itself. But the
  eliminated proof is also closed and hereditarily neutral, so we can conclude by induction. *)

Lemma well_scoped_prop_head : forall Γ t u, prop_head t = Some u -> well_scoped Γ t -> well_scoped Γ u.
Proof.
unfold well_scoped; intros Γ t u; induction t; cbn; intros Hu Ht; try discriminate Hu.
all: repeat match goal with H : _ /\ _ |- _ => destruct H end; eauto.
+ destruct s; [eauto|].
  injection Hu; intros; now subst.
+ injection Hu; intros; now subst.
Qed.

Lemma closed_HNe : forall t, well_scoped ε t -> HNe t -> False.
Proof.
intros t Ht Hne; induction Hne as [t t₀ Hnf Hne _ IH].
assert (Ht₀ : well_scoped ε t₀) by now eapply isNf_well_scoped.
destruct (prop_head t₀) as [u|] eqn:Hu.
+ eapply IH; [reflexivity|].
  now eapply well_scoped_prop_head.
+ eapply closed0_dne; tea.
  now eapply (allfv_closed nil), well_scoped_allfv.
Qed.

Lemma no_neutral_empty_ctx {A t u} : [ε |-[rz] t ~ u : A @ set] -> False.
Proof.
  intros [??????? Hne]; destruct Hne as [Hne _]; [now left|].
  now eapply (closed_HNe t).
Qed.

(** This also rules out closed proofs of void propositions in the realizability instance. *)
Lemma no_void_empty_ctx {A t u} : isVoid A -> [ε |-[rz] t ≅ u : A @ prop] -> False.
Proof.
  intros ? [????? Hne]; destruct Hne as [Hne _]; [reflexivity|tea|].
  now eapply (closed_HNe t).
Qed.

Lemma no_empty_prop_empty_ctx {t u} : [ε |-[rz] t ≅ u : tEmpty prop @ prop] -> False.
Proof.
  apply no_void_empty_ctx, isVoid_tEmpty.
Qed.

(** *** Consistency: there are no closed proofs of false, i.e. no closed inhabitants of the empty type. *)

#[local] Lemma red_empty_empty : [ε ||-Empty tEmpty set ≅ tEmpty set @ set].
Proof.
  repeat econstructor.
Qed.

(* Import DeclarativeProperties.WeakDeclarativeTypingProperties. *)

Lemma consistency {t} : [ε |-[de] t : tEmpty set @ set] -> False.
Proof.
  intros H.
  assert (Ht : [LREmpty_ one red_empty_empty | ε ||- t : tEmpty set @ _]).
  {
    eapply Fundamental in H as [?? Vt].
    eapply Properties.redValidTm', Vt.
  }
  destruct Ht, eq.
  now eapply no_neutral_empty_ctx.
Qed.

(** The same holds for the empty proposition. Normal forms of proofs do not have to be neutral, but
  conversion at [tEmpty prop] in the realizability instance ensures they are hereditarily neutral. *)

Lemma consistency_prop {t} : [ε |-[de] t : tEmpty prop @ prop] -> False.
Proof.
  intros H.
  apply Fundamental in H as [?? Vt].
  eapply Properties.escapeValidTm in Vt as (?&?&Vt).
  now eapply no_empty_prop_empty_ctx.
Qed.

(** *** Canonicity of irrelevant equality: if there is a closed proof of [tId prop A x y], then its
  endpoints have the same normal form. In particular, transport computes on closed terms even though
  it never looks at the proof. *)

Lemma id_prop_canonicity {A x y e} : [ε |-[de] e : tId prop A x y @ prop] ->
  ∑ x₀ y₀, isNf x x₀ × isNf y y₀ × eqnf x₀ y₀.
Proof.
  intros He.
  apply Fundamental in He as [? VId Ve].
  eapply Properties.escapeValidTm in Ve as (?&?&Ve).
  apply Properties.redValidTy in VId.
  destruct (EqComplete.hasNf_redty VId) as [B HB].
  destruct (isNf_tId_shape _ _ _ _ _ HB) as (A₀&x₀&y₀&?&?&?&?); subst.
  exists x₀, y₀; prod_splitter; tea.
  destruct (eqnf_dec x₀ y₀) as [|Hne]; [tea|exfalso].
  eapply no_void_empty_ctx; [|exact Ve].
  now eapply isVoid_id.
Qed.

Lemma transport_canonicity {A x P hr y e} : [ε |-[de] e : tId prop A x y @ prop] ->
  [tTransport A x P hr y e ⤳* hr].
Proof.
  intros (x₀&y₀&[]&[]&?)%id_prop_canonicity.
  now eapply redalg_transport_eval.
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
    (forall t u, [ε ||-Nat t ≅ u:Nat] ->
    ∑ n : nat, [ε |- t ≅ qNat n : tNat @ set]) ×
    (forall t u, NatPropEq ε t u -> ∑ n : nat, [ε |- t ≅ qNat n : tNat @ set]).
  Proof.
    apply NatRedEqInduction.
    - intros *  ? ? ? ? [n].
      exists n.
      etransitivity; [|tea].
      eapply convtm_exp; [..|eapply lrefl, eq].
      all: eauto using tmr_wf_r, tmr_wf_red.
      + apply redtm_refl, redL.
      + apply wft_nat; constructor.
      + apply convty_term, convtm_nat; constructor.
    - exists 0 ; cbn.
      eapply convtm_zero.
      now repeat constructor.
    - intros ? ? _ [n].
      exists (S n) ; simpl.
      now eapply convtm_succ.
    - intros ? ? [? ?].
      exfalso.
      now eapply no_neutral_empty_ctx.
  Qed.

  Lemma _nat_canonicity {t} : [ε |-[de] t : tNat @ set] ->
  ∑ n : nat, [ε |- t ≅ qNat n : tNat @ set].
  Proof.
    intros Ht.
    assert (rε : [ |- ε]) by gen_typing.
    assert [ Nat.natRed (l := one) rε | ε ||- t : tNat @ _] as ?%nat_red_empty_ind.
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
