(** * LogRel.Consequences: important meta-theoretic consequences of normalization: canonicity of natural numbers and consistency. *)
From Coq Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping RealizabilityTyping LogicalRelation Fundamental.

Import DeclarativeTypingData WeakDeclarativeTypingData.
Import RealizabilityTypingData RealizabilityTypingProperties.

(** ** There are no closed neutral terms *)

(** Since the argument of [tEmptyElim prop] is irrelevant, this eliminator is always neutral, even
  in the empty context. Hence, being a closed neutral is not contradictory by itself. But the
  eliminated proof is also closed and hereditarily neutral, so we can conclude by induction. *)

Lemma well_scoped_prop_head : forall Γ s t u, prop_head t = Some u -> well_scoped Γ s t -> well_scoped Γ prop u.
Proof.
unfold well_scoped; intros Γ s t u; revert s; induction t; cbn; intros s₀ Hu Ht; try discriminate Hu.
all: repeat match goal with H : _ /\ _ |- _ => destruct H end; eauto.
+ destruct s; [eauto|].
  injection Hu; intros; now subst.
+ injection Hu; intros; now subst.
Qed.

Lemma closed_HNe : forall s t, well_scoped ε s t -> HNe t -> False.
Proof.
intros s t Ht Hne; revert s Ht; induction Hne as [t t₀ Hnf Hne _ IH]; intros s Ht.
assert (Ht₀ : well_scoped ε s t₀) by now eapply isNf_well_scoped.
destruct (prop_head t₀) as [u|] eqn:Hu.
+ eapply IH; [reflexivity|].
  now eapply well_scoped_prop_head.
+ eapply closed0_dne; tea.
  now eapply (sscoped_closedn _ nil).
Qed.

Lemma no_neutral_empty_ctx {A t u s} : [ε |-[rz] t ~ u : A @ s] -> False.
Proof.
  intros [??????? Hne]; destruct Hne as [Hne _].
  now eapply (closed_HNe s t).
Qed.

(** This also rules out closed proofs of void propositions in the realizability instance. *)
Lemma no_void_empty_ctx {A t u} : isVoid A -> [ε |-[rz] t ≅ u : A @ prop] -> False.
Proof.
  intros ? [????? Hne]; destruct Hne as [Hne _]; [reflexivity|tea|].
  now eapply (closed_HNe prop t).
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

(** Closed inhabitants of squash types evaluate to a constructor, even though they are irrelevant. *)

Lemma squash_canonicity {A t} : [ε |-[de] t : tSquash A @ prop] ->
  ∑ A' a, [t ⤳* tInhabits A' a].
Proof.
  intros Ht.
  apply (Fundamental (ta := rz)) in Ht as [? VS Vt].
  apply Properties.redValidTm in Vt.
  set (RS := Properties.redValidTy VS) in *; clearbody RS.
  assert (Rt : [LRSquash' (NormalRed.normRedSquash RS) | ε ||- t ≅ t : _ @ _]) by now eapply Transitivity.irrLREq.
  destruct Rt as [nf ? Hred ?? Hnf ?].
  destruct Hnf as [A' a|ne ? Hne].
  - exists A', a; eapply redtm_sound, tmr_wf_red, Hred.
  - now eapply no_neutral_empty_ctx in Hne.
Qed.

(** Closed inhabitants of box types evaluate to a constructor. *)

Lemma box_canonicity {A t} : [ε |-[de] t : tBox A @ set] ->
  ∑ A' a, [t ⤳* tReturn A' a].
Proof.
  intros Ht.
  apply (Fundamental (ta := rz)) in Ht as [? VB Vt].
  apply Properties.redValidTm in Vt.
  set (RB := Properties.redValidTy VB) in *; clearbody RB.
  assert (Rt : [LRBox' (NormalRed.normRedBox RB) | ε ||- t ≅ t : _ @ _]) by now eapply Transitivity.irrLREq.
  destruct Rt as [nf ? Hred ?? Hnf].
  destruct Hnf as [A' ? a ?|ne ? [?? Hne]].
  - exists A', a; eapply redtm_sound, tmr_wf_red, Hred.
  - now eapply no_neutral_empty_ctx in Hne.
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

  Lemma nat_dred_empty_ind :
    (forall t u, [ε ||-Nat t ≅ u:Nat] -> ∑ n : nat, [t ⇶* qNat n]) ×
    (forall t u, NatPropEq ε t u -> ∑ n : nat, [t ⇶* qNat n]).
  Proof.
    apply NatRedEqInduction.
    - intros * redL ? ? ? [n].
      exists n.
      etransitivity; [|tea].
      now eapply dred_red, redtm_sound, tmr_wf_red.
    - exists 0; reflexivity.
    - intros ? ? _ [n].
      exists (S n); now apply dredalg_succ.
    - intros ? ? [? ?].
      exfalso.
      now eapply no_neutral_empty_ctx.
  Qed.

  Lemma _nat_canonicity_dred {t} : [ε |-[de] t : tNat @ set] -> ∑ n : nat, [t ⇊ qNat n].
  Proof.
    intros Ht.
    assert (rε : [ |- ε]) by gen_typing.
    assert [ Nat.natRed (l := one) rε | ε ||- t : tNat @ _] as [n]%nat_dred_empty_ind.
    {
      apply Fundamental in Ht as [?? Vt].
      eapply Properties.redValidTm', Vt.
    }
    exists n; apply dredalg_bigstep; [tea|apply dnf_qNat].
  Qed.

End NatCanonicityDeepRed.

Lemma nat_canonicity {t} : [ε |-[de] t : tNat @ set] ->
  ∑ n : nat, [ε |- t ≅ qNat n : tNat @ set].
Proof.
  now apply _nat_canonicity.
Qed.

Lemma nat_canonicity_dred {t} : [ε |-[de] t : tNat @ set] -> ∑ n : nat, [t ⇊ qNat n].
Proof.
  now apply _nat_canonicity_dred.
Qed.
