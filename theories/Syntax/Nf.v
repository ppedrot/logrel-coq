From Coq Require Import ssreflect.
From smpl Require Import Smpl.
From LogRel Require Import Utils AutoSubst.Extra Notations.
From LogRel.Syntax Require Import BasicAst Computation Context Closed NormalForms NormalEq Weakening UntypedReduction.

Set Primitive Projections.

Record isNf (t t₀ : term) := {
  isnf_red : [t ⇶* t₀];
  isnf_dnf : dnf t₀;
}.

Lemma isNf_irr : forall t t₀ t'₀,
  isNf t t₀ -> isNf t t'₀ -> t₀ = t'₀.
Proof.
intros * [] []; now eapply dredalg_det.
Qed.

Record eqNf (t u : term) := {
  eqnf_lhs : term;
  eqnf_rhs : term;
  eqnf_lnf : isNf t eqnf_lhs;
  eqnf_rnf : isNf u eqnf_rhs;
  eqnf_eqn : eqnf eqnf_lhs eqnf_rhs;
}.

Instance PER_eqNf : CRelationClasses.PER eqNf.
Proof.
split.
+ intros t u []; econstructor; tea.
  now symmetry.
+ intros t u v [t₀ u₀] [w₀ v₀]; econstructor; tea.
  assert (u₀ = w₀); [|subst].
  { eapply dredalg_det; eauto using isnf_red, isnf_dnf. }
  etransitivity; tea.
Qed.

Lemma isNf_wk : forall {Γ Δ} t t₀ (ρ : Δ ≤ Γ), isNf t t₀ -> isNf t⟨ρ⟩ t₀⟨ρ⟩.
Proof.
intros * []; split.
+ eauto using gcredalg_wk, wk_inj.
+ now apply dnf_ren; [apply wk_inj|].
Qed.

Lemma isNf_wk_rev : forall {Γ Δ} t t₀ (ρ : Δ ≤ Γ), isNf t⟨ρ⟩ t₀⟨ρ⟩ -> isNf t t₀.
Proof.
intros * []; split.
+ eauto using redalg_ren_inv, wk_inj.
+ now eapply dnf_ren_rev.
Qed.

Lemma eqNf_wk : forall {Γ Δ} t u (ρ : Δ ≤ Γ), eqNf t u -> eqNf t⟨ρ⟩ u⟨ρ⟩.
Proof.
intros * []; econstructor; try now apply isNf_wk.
apply eqnf_ren; eauto using wk_inj.
Qed.

Lemma isNf_exp : forall t t' t₀, [t ⤳* t'] -> isNf t' t₀ -> isNf t t₀.
Proof.
intros * H []; split; tea.
etransitivity; tea.
now apply dred_red.
Qed.

Lemma isNf_red : forall t t' t₀, [t ⤳* t'] -> isNf t t₀ -> isNf t' t₀.
Proof.
intros * H []; split; tea.
eapply dred_red_det; eauto using dred_red.
Qed.

Lemma isNf_U : isNf U U.
Proof.
constructor; eauto using dnf; reflexivity.
Qed.

Lemma eqNf_exp : forall t t' u u', [t ⤳* t'] -> [u ⤳* u'] -> eqNf t' u' -> eqNf t u.
Proof.
intros * Ht Hu []; econstructor; try (now eapply isNf_exp); tea.
Qed.

Lemma eqNf_red : forall t t' u u', [t ⤳* t'] -> [u ⤳* u'] -> eqNf t u -> eqNf t' u'.
Proof.
intros * Ht Hu []; econstructor; try (now eapply isNf_red); tea.
Qed.

Lemma dnf_isNf : forall t, dnf t -> isNf t t.
Proof.
intros; econstructor; tea; reflexivity.
Qed.

Lemma isNf_dnf_det : forall t t₀, dnf t -> isNf t t₀ -> t = t₀.
Proof.
intros.
eapply isNf_irr; eauto using dnf_isNf.
Qed.

Lemma isNf_dred_exp : forall t t' t₀, [t ⇶* t'] -> isNf t t₀ -> isNf t' t₀.
Proof.
intros * ? []; split; tea.
now eapply dred_red_det.
Qed.

Lemma isNf_eqNf : forall t t₀, isNf t t₀ -> eqNf t t₀.
Proof.
intros * []; exists t₀ t₀; now econstructor.
Qed.

Lemma eqNf_dnf : forall t u, dnf t -> dnf u -> eqNf t u -> eqnf t u.
Proof.
intros t u ?? [t₀ u₀ Ht Hu Heq].
apply isNf_dnf_det in Ht; [|tea]; apply isNf_dnf_det in Hu; [|tea]; now subst.
Qed.

Lemma isNf_tProd : forall A A₀ B B₀, isNf A A₀ -> isNf B B₀ -> isNf (tProd A B) (tProd A₀ B₀).
Proof.
intros * [] []; split; eauto using dredalg_prod, dnf.
Qed.

Lemma isNf_tLambda : forall A t t₀, isNf t t₀ -> isNf (tLambda A t) (tLambda A t₀).
Proof.
intros * []; split; eauto using dredalg_lambda, dnf.
Qed.

Lemma isNf_tSig : forall A A₀ B B₀, isNf A A₀ -> isNf B B₀ -> isNf (tSig A B) (tSig A₀ B₀).
Proof.
intros * [] []; split; eauto using dredalg_sig, dnf.
Qed.

Lemma isNf_tPair : forall A B a a₀ b b₀, isNf a a₀ -> isNf b b₀ -> isNf (tPair A B a b) (tPair A B a₀ b₀).
Proof.
intros * [] []; split; eauto using dredalg_pair, dnf.
Qed.

Lemma isNf_tId : forall s A A₀ t t₀ u u₀, isNf A A₀ -> isNf t t₀ -> isNf u u₀ -> isNf (tId s A t u) (tId s A₀ t₀ u₀).
Proof.
intros * [] [] []; split; eauto using dredalg_id, dnf.
Qed.

Lemma isNf_tRefl : forall s A A₀ t t₀, isNf A A₀ -> isNf t t₀ -> isNf (tRefl s A t) (tRefl s A₀ t₀).
Proof.
intros * [] []; split; eauto using dredalg_refl, dnf.
Qed.

Lemma isNf_tSucc : forall t t₀, isNf t t₀ -> isNf (tSucc t) (tSucc t₀).
Proof.
intros * []; split; eauto using dredalg_succ, dnf.
Qed.

Lemma isNf_tApp : forall t t₀ u u₀, whne t -> isNf t t₀ -> isNf u u₀ -> isNf (tApp t u) (tApp t₀ u₀).
Proof.
intros * ? [] []; split; eauto using dredalg_app, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tFst : forall t t₀, whne t -> isNf t t₀ -> isNf (tFst t) (tFst t₀).
Proof.
intros * ? []; split; eauto using dredalg_fst, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tSnd : forall t t₀, whne t -> isNf t t₀ -> isNf (tSnd t) (tSnd t₀).
Proof.
intros * ? []; split; eauto using dredalg_snd, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tEmptyElim : forall P P₀ t t₀, whne t -> isNf P P₀ -> isNf t t₀ -> isNf (tEmptyElim set P t) (tEmptyElim set P₀ t₀).
Proof.
intros * ? [] []; split; eauto using dredalg_emptyElim, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tEmptyPropElim : forall P P₀ t, isNf P P₀ -> isNf (tEmptyElim prop P t) (tEmptyElim prop P₀ t).
Proof.
intros * []; split; eauto using dredalg_emptyPropElim, dnf, dne.
Qed.

Lemma isNf_tNatElim : forall P P₀ hz hz₀ hs hs₀ t t₀,
  whne t -> isNf P P₀ -> isNf hz hz₀ -> isNf hs hs₀ -> isNf t t₀ -> isNf (tNatElim P hs hz t) (tNatElim P₀ hs₀ hz₀ t₀).
Proof.
intros * ? [] [] [] []; split; eauto using dredalg_natElim, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tIdElim : forall A A₀ x x₀ P P₀ hr hr₀ y y₀ e e₀,
  whne e -> isNf A A₀ -> isNf x x₀ -> isNf P P₀ -> isNf hr hr₀ -> isNf y y₀ -> isNf e e₀ -> isNf (tIdElim A x P hr y e) (tIdElim A₀ x₀ P₀ hr₀ y₀ e₀).
Proof.
intros * ? [] [] [] [] [] []; split; eauto using dredalg_idElim, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tTransport : forall A A₀ x P P₀ hr hr₀ y e,
  dnf x -> dnf y -> ~ eqnf x y ->
  isNf A A₀ -> isNf P P₀ -> isNf hr hr₀ -> isNf (tTransport A x P hr y e) (tTransport A₀ x P₀ hr₀ y e).
Proof.
intros * ??? [] [] []; split; eauto using dredalg_transport, dnf, dne.
Qed.

Lemma isNf_tQuote : forall A A₀ t t₀,
  dnf t -> ~ closed0 t ->
  isNf A A₀ -> isNf t t₀ ->
  isNf (tQuote A t) (tQuote A₀ t₀).
Proof.
intros * ?? [] [].
assert (t = t₀) by (eapply dredalg_det; eauto; reflexivity); subst t₀.
split; eauto using dredalg_quote, dnf, dne.
Qed.

Lemma isNf_tInject : forall A A₀ t t₀ u u₀ e e₀,
  whne e ->
  isNf A A₀ -> isNf t t₀ -> isNf u u₀ -> isNf e e₀ ->
  isNf (tInject A t u e) (tInject A₀ t₀ u₀ e₀).
Proof.
intros * ? [] [] [] [].
split; eauto using dredalg_inject, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_eta_tLambda : forall t t₀,
  isNf (eta_expand t) t₀ -> ∑ r₀, isNf t r₀ × ((∑ A, r₀ = tLambda A t₀) + (eta_expand r₀ = t₀)).
Proof.
intros t t₀ [? Hnf].
assert (Hr : [eta_expand t ⇊ t₀]) by eauto using dredalg_bigstep.
inversion Hr; subst; clear Hr;
repeat match goal with [ H : bigstep _ _ _ |- _ ] => apply bigstep_dredalg in H end.
+ let H := match goal with [H : [ _ ⤳* _ ] |- _] => H end in
  destruct (dredalg_ren_adj _ _ _ _ shift_inj H) as [u₀ Hu];
  destruct u₀; cbn in *; try congruence; injection Hu; intros; subst; clear Hu.
  match goal with [H : [t⟨↑⟩ ⤳* tLambda ?A⟨↑⟩ ?v⟨_⟩] |- _] => rename A into A₀, v into v₀ end.
  assert [t ⤳* tLambda A₀ v₀].
  { eapply redalg_ren_inv; [apply shift_inj|tea]. }
  assert (Hrw : v₀⟨upRen_term_term ↑⟩[(tRel 0)..] = v₀) by now bsimpl.
  assert [v₀ ⇶* t₀] by now rewrite <- Hrw.
  exists (tLambda A₀ t₀); split; [split|]; [|eauto using dnf|].
  - etransitivity; [now eapply dred_red|].
    now apply dredalg_lambda.
  - left; eexists; reflexivity.
+ let H := match goal with [H : [ _ ⤳* _ ] |- _] => H end in
  destruct (dredalg_ren_adj _ _ _ _ shift_inj H) as [v₀ Hv]; subst.
  assert [t ⤳* v₀].
  { eapply redalg_ren_inv; [apply shift_inj|tea]. }
  let H := match goal with [H : [ _⟨_⟩ ⇶* _ ] |- _] => H end in
  destruct (dredalg_ren_adj _ _ _ _ shift_inj H) as [w₀ Hw]; subst.
  assert [v₀ ⇶* w₀].
  { eapply redalg_ren_inv; [apply shift_inj|tea]. }
  match goal with [H : [ tRel 0 ⇶* ?v ] |- _] =>
    assert (tRel 0 = v) by eauto using dred_dnf, dne, dnf; subst v
  end.
  inversion Hnf; subst; inversion H5; subst.
  assert (dne w₀) by eauto using dne_ren_rev.
  exists w₀; split; [split|]; [|tea|right; reflexivity].
  - etransitivity; [|tea].
    now eapply dred_red.
  - eauto using dnf.
Qed.

Lemma isNf_eta_tPair : forall t p₀ q₀,
  isNf (tFst t) p₀ -> isNf (tSnd t) q₀ -> ∑ r₀, isNf t r₀ × ((∑ A B, r₀ = tPair A B p₀ q₀) + (p₀ = tFst r₀ × q₀ = tSnd r₀)).
Proof.
intros * [? Hnf] [].
assert (Hr : [tFst t ⇊ p₀]) by eauto using dredalg_bigstep.
inversion Hr; subst; clear Hr;
repeat match goal with [ H : bigstep _ _ _ |- _ ] => apply bigstep_dredalg in H end.
+ assert [b ⇶* q₀].
  { assert (Hr : [tSnd t ⇊ q₀]) by eauto using dredalg_bigstep.
    inversion Hr; subst; clear Hr;
    repeat match goal with [ H : bigstep _ _ _ |- _ ] => apply bigstep_dredalg in H end.
    + match goal with [ H : [t ⤳* ?p], H' : [t ⤳* ?q] |- _ ] => assert (Heq : p = q) end.
      { eapply whred_det; eauto using whnf. }
      injection Heq; intros; subst; tea.
    + assert (tPair A B a b = n); [|subst].
      { eapply whred_det; eauto using whnf, whne. }
      inversion H3. }
  exists (tPair A B p₀ q₀); split; [split|].
  - etransitivity; [now apply dred_red|].
    now eapply dredalg_pair.
  - eauto using dnf.
  - left; now eexists.
+ assert [t ⇶* t₀].
  { etransitivity; [now eapply dred_red|tea]. }
  exists t₀; split; [split|].
  - tea.
  - inversion Hnf; subst; inversion H3; subst.
    eauto using dnf.
  - right; split; [reflexivity|].
    assert (Hr : [tSnd t ⇊ q₀]) by eauto using dredalg_bigstep.
    inversion Hr; subst; clear Hr;
    repeat match goal with [ H : bigstep _ _ _ |- _ ] => apply bigstep_dredalg in H end.
    * assert (tPair A B a b = n); [|subst].
      { eapply whred_det; eauto using whnf, whne. }
      inversion H1.
    * eapply dredalg_det; eauto using dredalg_snd, gred_trans, redalg_snd, dred_red.
      inversion Hnf; subst; inversion H3; subst; eauto using dnf, dne.
Qed.

Lemma eqNf_U : eqNf U U.
Proof.
econstructor; try eapply isNf_U.
reflexivity.
Qed.

Lemma eqNf_tProd : forall A A' B B', eqNf A A' -> eqNf B B' -> eqNf (tProd A B) (tProd A' B').
Proof.
intros * [A₀ A₁] [B₀ B₁]; exists (tProd A₀ B₀) (tProd A₁ B₁);
eauto using isNf_tProd, eqnf_tProd.
Qed.

Lemma eqNf_tLambda : forall A A' t t', eqNf t t' -> eqNf (tLambda A t) (tLambda A' t').
Proof.
intros * [t₀ t₁]; exists (tLambda A t₀) (tLambda A' t₁);
eauto using isNf_tLambda, eqnf_tLambda.
Qed.

Lemma eqNf_eta_tLambda : forall t t',
  eqNf (tApp t⟨↑⟩ (tRel 0)) (tApp t'⟨↑⟩ (tRel 0)) -> eqNf t t'.
Proof.
intros * [t₀ t₁ H₀ H₁ Heq].
destruct (isNf_eta_tLambda _ _ H₀) as (v₀&?&Heq₀).
destruct (isNf_eta_tLambda _ _ H₁) as (v₁&?&Heq₁).
exists v₀ v₁; tea.
destruct Heq₀ as [[A₀ ?]|]; destruct Heq₁ as [[A₁ ?]|]; subst.
+ now apply eqnf_tLambda.
+ now apply eqnf_tLambda_whne.
+ now apply eqnf_whne_tLambda.
+ unfold eqnf in Heq; cbn in Heq.
  injection Heq; intros Heq'.
  eapply eqnf_ren_rev; eauto using shift_inj.
Qed.

Lemma eqNf_tSig : forall A A' B B', eqNf A A' -> eqNf B B' -> eqNf (tSig A B) (tSig A' B').
Proof.
intros * [A₀ A₁] [B₀ B₁]; exists (tSig A₀ B₀) (tSig A₁ B₁);
eauto using isNf_tSig, eqnf_tSig.
Qed.

Lemma eqNf_eta_tPair : forall t t', eqNf (tFst t) (tFst t') -> eqNf (tSnd t) (tSnd t') -> eqNf t t'.
Proof.
intros * [p₀ p₁ Hp₀ Hp₁ Heqp] [q₀ q₁ Hq₀ Hq₁ Heqq].
destruct (isNf_eta_tPair _ _ _ Hp₀ Hq₀) as (v₀&?&Heq₀).
destruct (isNf_eta_tPair _ _ _ Hp₁ Hq₁) as (v₁&?&Heq₁).
exists v₀ v₁; tea.
destruct Heq₀ as [(A₀&B₀&?)|[]]; destruct Heq₁ as [(A₁&B₁&?)|[]]; subst.
+ now apply eqnf_tPair.
+ now apply eqnf_tPair_whne.
+ now apply eqnf_whne_tPair.
+ unfold eqnf in Heqp; cbn in Heqp; congruence.
Qed.

Lemma eqNf_tId : forall s A A' t t' u u', eqNf A A' -> eqNf t t' -> eqNf u u' -> eqNf (tId s A t u) (tId s A' t' u').
Proof.
intros * [A₀ A₁] [t₀ t₁] [u₀ u₁]; exists (tId s A₀ t₀ u₀) (tId s A₁ t₁ u₁);
eauto using isNf_tId, eqnf_tId.
Qed.

Lemma eqNf_tRefl : forall s A A' t t', eqNf A A' -> eqNf t t' -> eqNf (tRefl s A t) (tRefl s A' t').
Proof.
intros * [A₀ A₁] [t₀ t₁]; exists (tRefl s A₀ t₀) (tRefl s A₁ t₁);
eauto using isNf_tRefl, eqnf_tRefl.
Qed.

Lemma eqNf_tSucc : forall t t', eqNf t t' -> eqNf (tSucc t) (tSucc t').
Proof.
intros * [t₀ t₁]; exists (tSucc t₀) (tSucc t₁);
eauto using isNf_tSucc, eqnf_tSucc.
Qed.

Lemma eqNf_tApp : forall t t' u u', whne t -> whne t' -> eqNf t t' -> eqNf u u' -> eqNf (tApp t u) (tApp t' u').
Proof.
intros * ?? [t₀ t₁] [u₀ u₁]; exists (tApp t₀ u₀) (tApp t₁ u₁);
eauto using isNf_tApp, eqnf_tApp.
Qed.

Lemma eqNf_tFst : forall t t', whne t -> whne t' -> eqNf t t' -> eqNf (tFst t) (tFst t').
Proof.
intros * ?? [t₀ t₁]; exists (tFst t₀) (tFst t₁);
eauto using isNf_tFst, eqnf_tFst.
Qed.

Lemma eqNf_tSnd : forall t t', whne t -> whne t' -> eqNf t t' -> eqNf (tSnd t) (tSnd t').
Proof.
intros * ?? [t₀ t₁]; exists (tSnd t₀) (tSnd t₁);
eauto using isNf_tSnd, eqnf_tSnd.
Qed.

Lemma eqNf_tEmptyElim : forall P P' t t', whne t -> whne t' -> eqNf P P' -> eqNf t t' -> eqNf (tEmptyElim set P t) (tEmptyElim set P' t').
Proof.
intros * ?? [P₀ P₁] [t₀ t₁]; exists (tEmptyElim set P₀ t₀) (tEmptyElim set P₁ t₁);
eauto using isNf_tEmptyElim, eqnf_tEmptyElim.
Qed.

Lemma eqNf_tEmptyPropElim : forall P P' t t', eqNf P P' -> eqNf (tEmptyElim prop P t) (tEmptyElim prop P' t').
Proof.
intros * [P₀ P₁]; exists (tEmptyElim prop P₀ t) (tEmptyElim prop P₁ t');
eauto using isNf_tEmptyPropElim, eqnf_tEmptyPropElim.
Qed.

Lemma eqNf_tNatElim : forall P P' hz hz' hs hs' t t', whne t -> whne t' ->
  eqNf P P' -> eqNf hz hz' -> eqNf hs hs' -> eqNf t t' -> eqNf (tNatElim P hz hs t) (tNatElim P' hz' hs' t').
Proof.
intros * ?? [P₀ P₁] [hz₀ hz₁] [hs₀ hs₁] [t₀ t₁]; exists (tNatElim P₀ hz₀ hs₀ t₀) (tNatElim P₁ hz₁ hs₁ t₁);
eauto using isNf_tNatElim, eqnf_tNatElim.
Qed.

Lemma eqNf_tIdElim : forall A A' x x' P P' hr hr' y y' e e',
  whne e -> whne e' ->
  eqNf A A' -> eqNf x x' -> eqNf P P' -> eqNf hr hr' -> eqNf y y' -> eqNf e e' -> eqNf (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
Proof.
intros * ?? [A₀ A₁] [x₀ x₁] [P₀ P₁] [hr₀ hr₁] [y₀ y₁] [e₀ e₁]; exists (tIdElim A₀ x₀ P₀ hr₀ y₀ e₀) (tIdElim A₁ x₁ P₁ hr₁ y₁ e₁);
eauto using isNf_tIdElim, eqnf_tIdElim.
Qed.

Lemma eqNf_tTransport : forall A A' x x' P P' hr hr' y y' e e',
  dnf x -> dnf x' -> dnf y -> dnf y' -> ~ eqnf x y -> ~ eqnf x' y' -> eqnf x x' -> eqnf y y' ->
  eqNf A A' -> eqNf P P' -> eqNf hr hr' -> eqNf (tTransport A x P hr y e) (tTransport A' x' P' hr' y' e').
Proof.
intros * ???????? [A₀ A₁] [P₀ P₁] [hr₀ hr₁]; exists (tTransport A₀ x P₀ hr₀ y e) (tTransport A₁ x' P₁ hr₁ y' e');
eauto using isNf_tTransport, eqnf_tTransport.
Qed.

Lemma eqNf_tQuote : forall A A' t t',
  dnf t -> dnf t' -> ~ closed0 t -> ~ closed0 t' ->
  eqNf A A' -> eqNf t t' -> eqNf (tQuote A t) (tQuote A' t').
Proof.
intros * ???? [A₀ A₁] [t₀ t₁]; exists (tQuote A₀ t₀) (tQuote A₁ t₁);
eauto using isNf_tQuote, eqnf_tQuote.
Qed.

Lemma eqNf_tInject : forall A A' t t' u u' e e',
  whne e -> whne e' ->
  eqNf A A' -> eqNf t t' -> eqNf u u' -> eqNf e e' -> eqNf (tInject A t u e) (tInject A' t' u' e').
Proof.
intros * ?? [A₀ A₁] [t₀ t₁] [u₀ u₁] [e₀ e₁]; exists (tInject A₀ t₀ u₀ e₀) (tInject A₁ t₁ u₁ e₁);
eauto using isNf_tInject, eqnf_tInject.
Qed.

(** Sorted variant: irrelevant terms only need to be normalizing, but their normal forms are ignored. *)

Definition eqNfAt (s : sort) (t u : term) :=
  match s with
  | set => eqNf t u
  | prop => eqNf t t × eqNf u u
  end.

#[export] Instance PER_eqNfAt {s} : CRelationClasses.PER (eqNfAt s).
Proof.
destruct s; cbn; [apply PER_eqNf|].
split.
+ intros ?? []; now split.
+ intros ??? [] []; now split.
Qed.

Lemma eqNf_eqNfAt : forall s t u, eqNf t u -> eqNfAt s t u.
Proof.
intros [] t u H; cbn; [tea|split].
+ etransitivity; [tea|now symmetry].
+ etransitivity; [now symmetry|tea].
Qed.

Lemma eqNfAt_wk : forall {Γ Δ} s t u (ρ : Δ ≤ Γ), eqNfAt s t u -> eqNfAt s t⟨ρ⟩ u⟨ρ⟩.
Proof.
intros ?? []; cbn; intros; [now apply eqNf_wk|split; now apply eqNf_wk].
Qed.

Lemma eqNfAt_exp : forall s t t' u u', [t ⤳* t'] -> [u ⤳* u'] -> eqNfAt s t' u' -> eqNfAt s t u.
Proof.
intros [] **; cbn in *; [now eapply eqNf_exp|].
prod_splitter; now eapply eqNf_exp.
Qed.

Lemma isNf_eqNfAt : forall s t t₀ u u₀, isNf t t₀ -> isNf u u₀ -> (s = set -> eqnf t₀ u₀) -> eqNfAt s t u.
Proof.
intros [] t t₀ u u₀ ? ? Heq; cbn.
+ exists t₀ u₀; tea; now apply Heq.
+ split; [exists t₀ t₀|exists u₀ u₀]; tea; reflexivity.
Qed.

Lemma eqNfAt_isNf : forall s t u, eqNfAt s t u ->
  ∑ t₀ u₀, isNf t t₀ × isNf u u₀ × (s = set -> eqnf t₀ u₀).
Proof.
intros [] t u; cbn.
+ intros [t₀ u₀]; exists t₀, u₀; eauto.
+ intros [[t₀] [u₀]]; exists t₀, u₀; split; [|split]; tea; discriminate.
Qed.

Lemma eqNf_refl_l : forall t u, eqNf t u -> eqNf t t.
Proof.
intros; etransitivity; [tea|now symmetry].
Qed.

Lemma eqNf_refl_r : forall t u, eqNf t u -> eqNf u u.
Proof.
intros; etransitivity; [now symmetry|tea].
Qed.

Lemma eqNfAt_tIdElim : forall s A A' x x' P P' hr hr' y y' e e',
  whne e -> whne e' ->
  eqNf A A' -> eqNf x x' -> eqNf P P' -> eqNfAt s hr hr' -> eqNf y y' -> eqNf e e' -> eqNfAt s (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
Proof.
intros [] * ?? HA Hx HP Hhr Hy He; cbn in *; [now apply eqNf_tIdElim|destruct Hhr].
split; apply eqNf_tIdElim; eauto using eqNf_refl_l, eqNf_refl_r.
Qed.

Lemma eqNfAt_tTransport : forall s A A' x x' P P' hr hr' y y' e e',
  dnf x -> dnf x' -> dnf y -> dnf y' -> ~ eqnf x y -> ~ eqnf x' y' -> eqnf x x' -> eqnf y y' ->
  eqNf A A' -> eqNf P P' -> eqNfAt s hr hr' -> eqNfAt s (tTransport A x P hr y e) (tTransport A' x' P' hr' y' e').
Proof.
intros [] * ???????? HA HP Hhr; cbn in *; [now apply eqNf_tTransport|destruct Hhr].
split; apply eqNf_tTransport; eauto using eqNf_refl_l, eqNf_refl_r; reflexivity.
Qed.

(** ** Hereditarily neutral terms *)

(** A term is hereditarily neutral when its normal form is neutral and, if the latter is blocked
  on an elimination of the empty proposition or on a transport, then the eliminated proof is hereditarily neutral in
  turn. Reduction never looks at this proof as it is irrelevant, hence its normalization is not a
  consequence of that of the whole term and must be recorded separately. Being inductive, this
  predicate ensures that one cannot chase proofs of the empty proposition forever. *)

Inductive HNe (t : term) : Set :=
| HNe_intro t₀ : isNf t t₀ -> dne t₀ -> (forall u, prop_head t₀ = Some u -> HNe u) -> HNe t.

Lemma HNe_wk : forall {Γ Δ} t (ρ : Δ ≤ Γ), HNe t -> HNe t⟨ρ⟩.
Proof.
intros * Ht; induction Ht as [t t₀ ? ? _ IH]; exists t₀⟨ρ⟩.
+ now apply isNf_wk.
+ now apply dne_ren; [apply wk_inj|].
+ intros u Hu.
  change (t₀⟨ρ⟩) with (ren_term ρ t₀) in Hu.
  assert (Hr := prop_head_ren t₀ ρ); cbn in Hr.
  unfold ren1, Ren_term in Hr; rewrite Hr in Hu.
  destruct (prop_head t₀) as [v|]; cbn in Hu; [|discriminate Hu].
  injection Hu; intros; subst; now apply IH.
Qed.

Lemma HNe_exp : forall t t', [t ⤳* t'] -> HNe t' -> HNe t.
Proof.
intros t t' Hr [t₀]; exists t₀; tea.
now eapply isNf_exp.
Qed.

Lemma HNe_isNf : forall t t₀, isNf t t₀ -> HNe t -> HNe t₀.
Proof.
intros t t₀ ? [t'₀]; exists t'₀; tea.
assert (t₀ = t'₀) by (now eapply isNf_irr); subst.
eapply dnf_isNf, isnf_dnf; tea.
Qed.

Lemma HNe_tRel : forall n, HNe (tRel n).
Proof.
intros n; exists (tRel n); eauto using dnf_isNf, dnf, dne; discriminate.
Qed.

Lemma HNe_tApp : forall t u, whne t -> HNe t -> eqNf u u -> HNe (tApp t u).
Proof.
intros t u ? [t₀] [u₀]; exists (tApp t₀ u₀); eauto using isNf_tApp, dne, isnf_dnf.
Qed.

Lemma HNe_tNatElim : forall P hz hs t,
  whne t -> eqNf P P -> eqNf hz hz -> eqNf hs hs -> HNe t -> HNe (tNatElim P hz hs t).
Proof.
intros * ? [P₀] [hz₀] [hs₀] [t₀]; exists (tNatElim P₀ hz₀ hs₀ t₀); eauto using isNf_tNatElim, dne, isnf_dnf.
Qed.

Lemma HNe_tEmptyElim : forall P t, whne t -> eqNf P P -> HNe t -> HNe (tEmptyElim set P t).
Proof.
intros * ? [P₀] [t₀]; exists (tEmptyElim set P₀ t₀); eauto using isNf_tEmptyElim, dne, isnf_dnf.
Qed.

Lemma HNe_tEmptyPropElim : forall P t, eqNf P P -> HNe t -> HNe (tEmptyElim prop P t).
Proof.
intros * [P₀] Ht; exists (tEmptyElim prop P₀ t); eauto using isNf_tEmptyPropElim, dne, isnf_dnf.
cbn; intros u Hu; injection Hu; intros; now subst.
Qed.

Lemma HNe_tFst : forall t, whne t -> HNe t -> HNe (tFst t).
Proof.
intros * ? [t₀]; exists (tFst t₀); eauto using isNf_tFst, dne.
Qed.

Lemma HNe_tSnd : forall t, whne t -> HNe t -> HNe (tSnd t).
Proof.
intros * ? [t₀]; exists (tSnd t₀); eauto using isNf_tSnd, dne.
Qed.

Lemma HNe_tIdElim : forall A x P hr y e,
  whne e -> eqNf A A -> eqNf x x -> eqNf P P -> eqNf hr hr -> eqNf y y -> HNe e -> HNe (tIdElim A x P hr y e).
Proof.
intros * ? [A₀] [x₀] [P₀] [hr₀] [y₀] [e₀]; exists (tIdElim A₀ x₀ P₀ hr₀ y₀ e₀);
eauto 10 using isNf_tIdElim, dne, isnf_dnf.
Qed.

Lemma HNe_tTransport : forall A x P hr y e,
  dnf x -> dnf y -> ~ eqnf x y -> eqNf A A -> eqNf P P -> eqNf hr hr -> HNe e -> HNe (tTransport A x P hr y e).
Proof.
intros * ??? [A₀] [P₀] [hr₀] He; exists (tTransport A₀ x P₀ hr₀ y e); eauto 10 using isNf_tTransport, dne, isnf_dnf.
cbn; intros u Hu; injection Hu; intros; now subst.
Qed.

Lemma HNe_tQuote : forall A t, dnf t -> ~ closed0 t -> eqNf A A -> HNe (tQuote A t).
Proof.
intros * ?? [A₀]; exists (tQuote A₀ t); eauto using isNf_tQuote, dnf_isNf, dne, isnf_dnf.
discriminate.
Qed.

Lemma HNe_tInject : forall A t u e,
  whne e -> eqNf A A -> eqNf t t -> eqNf u u -> HNe e -> HNe (tInject A t u e).
Proof.
intros * ? [A₀] [t₀] [u₀] [e₀]; exists (tInject A₀ t₀ u₀ e₀); eauto 10 using isNf_tInject, dne, isnf_dnf.
Qed.

(** Normal forms convertible to the empty type *)

Lemma eqnf_tEmpty_inv : forall t s, dnf t -> eqnf t (tEmpty s) -> t = tEmpty s.
Proof.
intros t s Ht Heq; unfold eqnf in Heq; cbn in Heq.
destruct Ht as [| | A t Ht | | | | | | A B a b Ha Hb | | | n Hn]; cbn in Heq; try discriminate Heq.
+ remember (erase t) as t₀ eqn:Ht₀.
  destruct (eta_fun_intro t₀); [discriminate Heq|subst].
  apply dnf_erase in Ht; rewrite <- Ht₀ in Ht; cbn in Ht.
  inversion Ht; subst.
  match goal with H : dne (tApp _ _) |- _ => inversion H; subst end.
  match goal with H : dne _ |- _ => now inversion H end.
+ congruence.
+ remember (erase a) as a₀ eqn:Ha₀; remember (erase b) as b₀ eqn:Hb₀.
  destruct (eta_pair_intro a₀ b₀); [discriminate Heq|subst].
  apply dnf_erase in Ha; rewrite <- Ha₀ in Ha.
  inversion Ha; subst.
  match goal with H : dne (tFst _) |- _ => inversion H; subst end.
  match goal with H : dne _ |- _ => now inversion H end.
+ exfalso; destruct Hn; cbn in Heq; discriminate Heq.
Qed.

Lemma eqNf_isNf_tEmpty : forall A A' s, eqNf A A' -> isNf A' (tEmpty s) -> isNf A (tEmpty s).
Proof.
intros * [A₀ A'₀ ? ? Heq] ?.
assert (A'₀ = tEmpty s) by (now eapply isNf_irr); subst.
apply eqnf_tEmpty_inv in Heq; [now subst|now eapply isnf_dnf].
Qed.

Lemma isNf_tEmpty_wk_rev : forall {Γ Δ} A s (ρ : Δ ≤ Γ), isNf A⟨ρ⟩ (tEmpty s) -> isNf A (tEmpty s).
Proof.
intros * H; now eapply (isNf_wk_rev A (tEmpty s) ρ).
Qed.

(** Normal forms convertible to an identity type *)

Lemma eqnf_tId_inv : forall t s A x y, dnf t -> eqnf t (tId s A x y) ->
  ∑ A' x' y', t = tId s A' x' y' × eqnf A' A × eqnf x' x × eqnf y' y.
Proof.
intros t s A x y Ht Heq; unfold eqnf in Heq; cbn in Heq.
destruct Ht as [| | B t Ht | | | | | | B C a b Ha Hb | | | n Hn]; cbn in Heq; try discriminate Heq.
+ exfalso; remember (erase t) as t₀ eqn:Ht₀.
  destruct (eta_fun_intro t₀); [discriminate Heq|subst].
  apply dnf_erase in Ht; rewrite <- Ht₀ in Ht; cbn in Ht.
  inversion Ht; subst.
  match goal with H : dne (tApp _ _) |- _ => inversion H; subst end.
  match goal with H : dne _ |- _ => now inversion H end.
+ exfalso; remember (erase a) as a₀ eqn:Ha₀; remember (erase b) as b₀ eqn:Hb₀.
  destruct (eta_pair_intro a₀ b₀); [discriminate Heq|subst].
  apply dnf_erase in Ha; rewrite <- Ha₀ in Ha.
  inversion Ha; subst.
  match goal with H : dne (tFst _) |- _ => inversion H; subst end.
  match goal with H : dne _ |- _ => now inversion H end.
+ injection Heq; intros; subst; do 3 eexists; now prod_splitter.
+ exfalso; destruct Hn; cbn in Heq; discriminate Heq.
Qed.

Lemma isNf_tId_shape : forall s A x y B, isNf (tId s A x y) B ->
  ∑ A₀ x₀ y₀, B = tId s A₀ x₀ y₀ × isNf A A₀ × isNf x x₀ × isNf y y₀.
Proof.
intros * [Hred Hnf].
assert (Hr : [tId s A x y ⇊ B]) by now apply dredalg_bigstep.
inversion Hr; subst.
do 3 eexists; prod_splitter; [reflexivity|..]; split; eauto using bigstep_dredalg, bigstep_dnf.
Qed.

(** ** Void propositions *)

(** Some irrelevant types cannot have closed inhabitants: the empty proposition, and the equality of
  two terms with distinct normal forms. The elimination of a proof of such a type never computes. *)

Inductive isVoid (A : term) : Set :=
| isVoid_empty : isNf A (tEmpty prop) -> isVoid A
| isVoid_id A₀ x₀ y₀ : isNf A (tId prop A₀ x₀ y₀) -> ~ eqnf x₀ y₀ -> isVoid A.

Lemma isVoid_tEmpty : isVoid (tEmpty prop).
Proof.
left; apply dnf_isNf; constructor.
Qed.

Lemma isVoid_tId : forall A x x₀ y y₀, eqNf A A -> eqNf x x₀ -> eqNf y y₀ ->
  dnf x₀ -> dnf y₀ -> ~ eqnf x₀ y₀ -> isVoid (tId prop A x y).
Proof.
intros * [A₀] [x₁ x₂ ? Hx₀ Hx] [y₁ y₂ ? Hy₀ Hy] ?? Hne.
apply isNf_dnf_det in Hx₀; [|tea]; apply isNf_dnf_det in Hy₀; [|tea]; subst.
apply (isVoid_id _ A₀ x₁ y₁); [now apply isNf_tId|].
intros Heq; apply Hne; unfold eqnf in *; congruence.
Qed.

Lemma isVoid_tId_refl : forall s A x y, eqNf x y -> isVoid (tId s A x y) -> False.
Proof.
intros * [x₀ y₀] [H|A₁ x₁ y₁ H Hne]; destruct (isNf_tId_shape _ _ _ _ _ H) as (A₂&x₂&y₂&Heq&?&?&?); [discriminate Heq|].
injection Heq; intros Hy Hx _ _; apply Hne; rewrite Hx Hy.
assert (Hx₂ : x₂ = x₀) by (now eapply isNf_irr); assert (Hy₂ : y₂ = y₀) by (now eapply isNf_irr).
now rewrite Hx₂ Hy₂.
Qed.

Lemma isVoid_wk_rev : forall {Γ Δ} A (ρ : Δ ≤ Γ), isVoid A⟨ρ⟩ -> isVoid A.
Proof.
intros * [H|A₀ x₀ y₀ H Hne]; [left; now eapply isNf_tEmpty_wk_rev|].
assert (Hr := isnf_red _ _ H).
apply dredalg_ren_adj in Hr as [B HB]; [|apply wk_inj].
destruct B; cbn in HB; try discriminate HB; injection HB; intros; subst.
eapply isVoid_id.
+ eapply (isNf_wk_rev A _ ρ); exact H.
+ now eapply neqnf_ren_rev.
Qed.

Lemma eqNf_isVoid : forall A A', eqNf A A' -> isVoid A' -> isVoid A.
Proof.
intros A A' HA [H|B₀ x₀ y₀ H Hne]; [left; now eapply eqNf_isNf_tEmpty|].
destruct HA as [A₀ A'₀ ? ? Heq].
assert (A'₀ = tId prop B₀ x₀ y₀) by (now eapply isNf_irr); subst.
apply eqnf_tId_inv in Heq as (B₁&x₁&y₁&?&?&?&?); [subst|now eapply isnf_dnf].
apply (isVoid_id _ B₁ x₁ y₁); [tea|].
intros Heq; apply Hne; unfold eqnf in *; congruence.
Qed.

Lemma isVoid_red : forall A A', [A ⤳* A'] -> isVoid A -> isVoid A'.
Proof.
intros A A' HA [H|B₀ x₀ y₀ H Hne]; [left; now eapply isNf_red|].
eapply isVoid_id; [now eapply isNf_red|tea].
Qed.
