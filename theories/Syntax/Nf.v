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

Lemma isNf_tProd : forall s A A₀ B B₀, isNf A A₀ -> isNf B B₀ -> isNf (tProd A s B) (tProd A₀ s B₀).
Proof.
intros * [] []; split; eauto using dredalg_prod, dnf.
Qed.

Lemma isNf_tLambda : forall s A t t₀, isNf t t₀ -> isNf (tLambda A s t) (tLambda A s t₀).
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

Lemma isNf_tApp : forall t t₀ u u₀, whne t -> isNf t t₀ -> isNf u u₀ -> isNf (tApp t u set) (tApp t₀ u₀ set).
Proof.
intros * ? [] []; split; eauto using dredalg_app, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tAppProp : forall t t₀ u, whne t -> isNf t t₀ -> isNf (tApp t u prop) (tApp t₀ u prop).
Proof.
intros * ? []; split; eauto using dredalg_app_head, dnf, dne, dne_dnf_whne, dredalg_whne.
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

Lemma isNf_tNatElim : forall s P P₀ hz hz₀ hs hs₀ t t₀,
  whne t -> isNf P P₀ -> isNf hz hz₀ -> isNf hs hs₀ -> isNf t t₀ -> isNf (tNatElim s P hs hz t) (tNatElim s P₀ hs₀ hz₀ t₀).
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

Lemma isNf_tSquash : forall A A₀, isNf A A₀ -> isNf (tSquash A) (tSquash A₀).
Proof.
intros * []; split; eauto using dredalg_squash, dnf.
Qed.

Lemma isNf_tInhabits : forall A A₀ t t₀, isNf A A₀ -> isNf t t₀ -> isNf (tInhabits A t) (tInhabits A₀ t₀).
Proof.
intros * [] []; split; eauto using dredalg_inhabits, dnf.
Qed.

Lemma isNf_tSquashElim : forall A A₀ P P₀ h h₀ t t₀,
  whne t -> isNf A A₀ -> isNf P P₀ -> isNf h h₀ -> isNf t t₀ ->
  isNf (tSquashElim A P h t) (tSquashElim A₀ P₀ h₀ t₀).
Proof.
intros * ? [] [] [] []; split; eauto using dredalg_squashElim, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tBox : forall A A₀, isNf A A₀ -> isNf (tBox A) (tBox A₀).
Proof.
intros * []; split; eauto using dredalg_box, dnf.
Qed.

Lemma isNf_tReturn : forall A A₀ t, isNf A A₀ -> isNf (tReturn A t) (tReturn A₀ t).
Proof.
intros * []; split; eauto using dredalg_return, dnf.
Qed.

Lemma isNf_tBoxElim : forall A A₀ P P₀ h h₀ t t₀,
  whne t -> isNf A A₀ -> isNf P P₀ -> isNf h h₀ -> isNf t t₀ ->
  isNf (tBoxElim A P h t) (tBoxElim A₀ P₀ h₀ t₀).
Proof.
intros * ? [] [] [] []; split; eauto using dredalg_boxElim, dnf, dne, dne_dnf_whne, dredalg_whne.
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

(** We generalize over the argument, as the only occurrences of the bound variable may be irrelevant *)
Lemma isNf_eta_tLambda_gen : forall s t u t₀,
  (forall A v, [t ⤳* tLambda A s v] -> v⟨upRen_term_term ↑⟩[u..] = v) ->
  (s = set -> dnf u) ->
  isNf (tApp t⟨↑⟩ u s) t₀ -> ∑ r₀, isNf t r₀ × ((∑ A, r₀ = tLambda A s t₀) + (tApp r₀⟨↑⟩ u s = t₀)).
Proof.
intros s t u t₀ Hβ Hu [? Hnf].
assert (Hr : [tApp t⟨↑⟩ u s ⇊ t₀]) by eauto using dredalg_bigstep.
inversion Hr; subst; clear Hr;
repeat match goal with [ H : bigstep _ _ _ |- _ ] => apply bigstep_dredalg in H end.
+ let H := match goal with [H : [ _ ⤳* _ ] |- _] => H end in
  destruct (dredalg_ren_adj _ _ _ _ shift_inj H) as [u₀ Hu₀];
  destruct u₀; cbn in *; try congruence; injection Hu₀; intros; subst; clear Hu₀.
  match goal with [H : [t⟨↑⟩ ⤳* tLambda ?A⟨↑⟩ _ ?v⟨_⟩] |- _] => rename A into A₀, v into v₀ end.
  match goal with s' : sort |- _ => rename s' into s end.
  assert [t ⤳* tLambda A₀ s v₀].
  { eapply redalg_ren_inv; [apply shift_inj|tea]. }
  assert (Hrw : v₀⟨upRen_term_term ↑⟩[u..] = v₀) by now eapply Hβ.
  assert [v₀ ⇶* t₀] by now rewrite <- Hrw.
  exists (tLambda A₀ s t₀); split; [split|]; [|eauto using dnf|].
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
  match goal with [H : [ u ⇶* ?v ] |- _] =>
    assert (u = v) by eauto using dred_dnf; subst v
  end.
  inversion Hnf as [| | | | | | | | | | | | | | |? Hne]; subst; inversion Hne; subst.
  assert (dne w₀) by eauto using dne_ren_rev.
  exists w₀; split; [split|]; [|eauto using dnf|right; reflexivity].
  etransitivity; [|tea].
  now eapply dred_red.
+ let H := match goal with [H : [ _ ⤳* _ ] |- _] => H end in
  destruct (dredalg_ren_adj _ _ _ _ shift_inj H) as [v₀ Hv]; subst.
  assert [t ⤳* v₀].
  { eapply redalg_ren_inv; [apply shift_inj|tea]. }
  let H := match goal with [H : [ _⟨_⟩ ⇶* _ ] |- _] => H end in
  destruct (dredalg_ren_adj _ _ _ _ shift_inj H) as [w₀ Hw]; subst.
  assert [v₀ ⇶* w₀].
  { eapply redalg_ren_inv; [apply shift_inj|tea]. }
  inversion Hnf as [| | | | | | | | | | | | | | |? Hne]; subst; inversion Hne; subst.
  assert (dne w₀) by eauto using dne_ren_rev.
  exists w₀; split; [split|]; [|eauto using dnf|right; reflexivity].
  etransitivity; [|tea].
  now eapply dred_red.
Qed.

Lemma isNf_eta_tLambda : forall s t t₀,
  isNf (eta_expand s t) t₀ -> ∑ r₀, isNf t r₀ × ((∑ A, r₀ = tLambda A s t₀) + (eta_expand s r₀ = t₀)).
Proof.
intros; apply isNf_eta_tLambda_gen; tea.
+ intros; now bsimpl.
+ eauto using dnf, dne.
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

Lemma eqNf_tProd : forall s A A' B B', eqNf A A' -> eqNf B B' -> eqNf (tProd A s B) (tProd A' s B').
Proof.
intros * [A₀ A₁] [B₀ B₁]; exists (tProd A₀ s B₀) (tProd A₁ s B₁);
eauto using isNf_tProd, eqnf_tProd.
Qed.

Lemma eqNf_tLambda : forall s A A' t t', eqNf t t' -> eqNf (tLambda A s t) (tLambda A' s t').
Proof.
intros * [t₀ t₁]; exists (tLambda A s t₀) (tLambda A' s t₁);
eauto using isNf_tLambda, eqnf_tLambda.
Qed.

Lemma eqNf_eta_tLambda : forall s t t',
  eqNf (tApp t⟨↑⟩ (tRel 0) s) (tApp t'⟨↑⟩ (tRel 0) s) -> eqNf t t'.
Proof.
intros * [t₀ t₁ H₀ H₁ Heq].
destruct (isNf_eta_tLambda _ _ _ H₀) as (v₀&?&Heq₀).
destruct (isNf_eta_tLambda _ _ _ H₁) as (v₁&?&Heq₁).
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

Lemma eqNf_tApp : forall t t' u u', whne t -> whne t' -> eqNf t t' -> eqNf u u' -> eqNf (tApp t u set) (tApp t' u' set).
Proof.
intros * ?? [t₀ t₁] [u₀ u₁]; exists (tApp t₀ u₀ set) (tApp t₁ u₁ set);
eauto using isNf_tApp, eqnf_tApp.
Qed.

Lemma eqNf_tAppProp : forall t t' u u', whne t -> whne t' -> eqNf t t' -> eqNf (tApp t u prop) (tApp t' u' prop).
Proof.
intros * ?? [t₀ t₁]; exists (tApp t₀ u prop) (tApp t₁ u' prop);
eauto using isNf_tAppProp, eqnf_tAppProp.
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

Lemma eqNf_tNatElim : forall s P P' hz hz' hs hs' t t', whne t -> whne t' ->
  eqNf P P' -> eqNf hz hz' -> eqNf hs hs' -> eqNf t t' -> eqNf (tNatElim s P hz hs t) (tNatElim s P' hz' hs' t').
Proof.
intros * ?? [P₀ P₁] [hz₀ hz₁] [hs₀ hs₁] [t₀ t₁]; exists (tNatElim s P₀ hz₀ hs₀ t₀) (tNatElim s P₁ hz₁ hs₁ t₁);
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

Lemma eqNf_tSquash : forall A A', eqNf A A' -> eqNf (tSquash A) (tSquash A').
Proof.
intros * [A₀ A₁]; exists (tSquash A₀) (tSquash A₁);
eauto using isNf_tSquash, eqnf_tSquash.
Qed.

Lemma eqNf_tInhabits : forall A A' t t', eqNf A A' -> eqNf t t' -> eqNf (tInhabits A t) (tInhabits A' t').
Proof.
intros * [A₀ A₁] [t₀ t₁]; exists (tInhabits A₀ t₀) (tInhabits A₁ t₁);
eauto using isNf_tInhabits, eqnf_tInhabits.
Qed.

Lemma eqNf_tSquashElim : forall A A' P P' h h' t t', whne t -> whne t' ->
  eqNf A A' -> eqNf P P' -> eqNf h h' -> eqNf t t' -> eqNf (tSquashElim A P h t) (tSquashElim A' P' h' t').
Proof.
intros * ?? [A₀ A₁] [P₀ P₁] [h₀ h₁] [t₀ t₁]; exists (tSquashElim A₀ P₀ h₀ t₀) (tSquashElim A₁ P₁ h₁ t₁);
eauto using isNf_tSquashElim, eqnf_tSquashElim.
Qed.

Lemma eqNf_tBox : forall A A', eqNf A A' -> eqNf (tBox A) (tBox A').
Proof.
intros * [A₀ A₁]; exists (tBox A₀) (tBox A₁);
eauto using isNf_tBox, eqnf_tBox.
Qed.

Lemma eqNf_tReturn : forall A A' t t', eqNf A A' -> eqNf (tReturn A t) (tReturn A' t').
Proof.
intros * [A₀ A₁]; exists (tReturn A₀ t) (tReturn A₁ t');
eauto using isNf_tReturn, eqnf_tReturn.
Qed.

Lemma eqNf_tBoxElim : forall A A' P P' h h' t t', whne t -> whne t' ->
  eqNf A A' -> eqNf P P' -> eqNf h h' -> eqNf t t' -> eqNf (tBoxElim A P h t) (tBoxElim A' P' h' t').
Proof.
intros * ?? [A₀ A₁] [P₀ P₁] [h₀ h₁] [t₀ t₁]; exists (tBoxElim A₀ P₀ h₀ t₀) (tBoxElim A₁ P₁ h₁ t₁);
eauto using isNf_tBoxElim, eqnf_tBoxElim.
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

Lemma eqNfAt_tNatElim : forall s s' P P' hz hz' hs hs' t t', whne t -> whne t' ->
  eqNf P P' -> eqNfAt s hz hz' -> eqNfAt s hs hs' -> eqNf t t' -> eqNfAt s (tNatElim s' P hz hs t) (tNatElim s' P' hz' hs' t').
Proof.
intros [] * ?? HP Hhz Hhs Ht; cbn in *; [now apply eqNf_tNatElim|destruct Hhz, Hhs].
split; apply eqNf_tNatElim; eauto using eqNf_refl_l, eqNf_refl_r.
Qed.

Lemma eqNfAt_tBoxElim : forall s A A' P P' h h' t t', whne t -> whne t' ->
  eqNf A A' -> eqNf P P' -> eqNfAt s h h' -> eqNf t t' -> eqNfAt s (tBoxElim A P h t) (tBoxElim A' P' h' t').
Proof.
intros [] * ?? HA HP Hh Ht; cbn in *; [now apply eqNf_tBoxElim|destruct Hh].
split; apply eqNf_tBoxElim; eauto using eqNf_refl_l, eqNf_refl_r.
Qed.

Lemma eqNfAt_tTransport : forall s A A' x x' P P' hr hr' y y' e e',
  dnf x -> dnf x' -> dnf y -> dnf y' -> ~ eqnf x y -> ~ eqnf x' y' -> eqnf x x' -> eqnf y y' ->
  eqNf A A' -> eqNf P P' -> eqNfAt s hr hr' -> eqNfAt s (tTransport A x P hr y e) (tTransport A' x' P' hr' y' e').
Proof.
intros [] * ???????? HA HP Hhr; cbn in *; [now apply eqNf_tTransport|destruct Hhr].
split; apply eqNf_tTransport; eauto using eqNf_refl_l, eqNf_refl_r; reflexivity.
Qed.

Lemma eqNfAt_tApp : forall s s' t t' u u', whne t -> whne t' ->
  eqNfAt s t t' -> eqNfAt s' u u' -> eqNfAt s (tApp t u s') (tApp t' u' s').
Proof.
assert (H : forall s' t t' u u', whne t -> whne t' -> eqNf t t' -> eqNfAt s' u u' -> eqNf (tApp t u s') (tApp t' u' s')).
{ intros [] **; [now apply eqNf_tApp|now apply eqNf_tAppProp]. }
intros [] s' * ?? Ht Hu; cbn in *; [now apply H|destruct Ht; split; apply H; tea].
+ etransitivity; [tea|now symmetry].
+ etransitivity; [now symmetry|tea].
Qed.

Lemma eqNfAt_tLambda : forall s s' A A' t t', eqNfAt s t t' -> eqNfAt s (tLambda A s' t) (tLambda A' s' t').
Proof.
intros [] **; cbn in *; [now apply eqNf_tLambda|].
split; now apply eqNf_tLambda.
Qed.

Lemma eqNfAt_eta_tLambda : forall s s' t t', eqNfAt s (eta_expand s' t) (eta_expand s' t') -> eqNfAt s t t'.
Proof.
intros [] **; cbn in *; [now eapply eqNf_eta_tLambda|].
split; now eapply eqNf_eta_tLambda.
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

Lemma HNe_tApp : forall t u s, whne t -> HNe t -> (s = set -> eqNf u u) -> HNe (tApp t u s).
Proof.
intros t u [] ? [t₀] Hu.
+ destruct Hu as [u₀]; [reflexivity|].
  exists (tApp t₀ u₀ set); eauto using isNf_tApp, dne, isnf_dnf.
+ exists (tApp t₀ u prop); eauto using isNf_tAppProp, dne.
Qed.

Lemma HNe_tNatElim : forall s P hz hs t,
  whne t -> eqNf P P -> eqNf hz hz -> eqNf hs hs -> HNe t -> HNe (tNatElim s P hz hs t).
Proof.
intros * ? [P₀] [hz₀] [hs₀] [t₀]; exists (tNatElim s P₀ hz₀ hs₀ t₀); eauto using isNf_tNatElim, dne, isnf_dnf.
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

Lemma HNe_tSquashElim : forall A P h t,
  whne t -> eqNf A A -> eqNf P P -> eqNf h h -> HNe t -> HNe (tSquashElim A P h t).
Proof.
intros * ? [A₀] [P₀] [h₀] [t₀]; exists (tSquashElim A₀ P₀ h₀ t₀);
eauto using isNf_tSquashElim, dne, isnf_dnf.
Qed.

Lemma HNe_tBoxElim : forall A P h t,
  whne t -> eqNf A A -> eqNf P P -> eqNf h h -> HNe t -> HNe (tBoxElim A P h t).
Proof.
intros * ? [A₀] [P₀] [h₀] [t₀]; exists (tBoxElim A₀ P₀ h₀ t₀);
eauto using isNf_tBoxElim, dne, isnf_dnf.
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
destruct Ht as [| | s0 A t Ht | | | | | | A B a b Ha Hb | | | | | | | n Hn]; cbn in Heq; try discriminate Heq.
+ remember (erase t) as t₀ eqn:Ht₀.
  destruct (eta_fun_intro s0 t₀); [discriminate Heq|subst].
  apply dnf_erase in Ht; rewrite <- Ht₀ in Ht; cbn in Ht.
  inversion Ht; subst.
  match goal with H : dne (tApp _ _ _) |- _ => inversion H; subst end.
  all: match goal with H : dne _ |- _ => now inversion H end.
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
destruct Ht as [| | s0 B t Ht | | | | | | B C a b Ha Hb | | | | | | | n Hn]; cbn in Heq; try discriminate Heq.
+ exfalso; remember (erase t) as t₀ eqn:Ht₀.
  destruct (eta_fun_intro s0 t₀); [discriminate Heq|subst].
  apply dnf_erase in Ht; rewrite <- Ht₀ in Ht; cbn in Ht.
  inversion Ht; subst.
  match goal with H : dne (tApp _ _ _) |- _ => inversion H; subst end.
  all: match goal with H : dne _ |- _ => now inversion H end.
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

Lemma isVoid_tProd : forall s A B, isVoid (tProd A s B) -> False.
Proof.
intros * [[Hr]|? ? ? [Hr]].
all: apply dredalg_bigstep in Hr; [inversion Hr; subst; now inv_whne|eauto using dnf].
Qed.

Lemma isVoid_tSquash : forall A, isVoid (tSquash A) -> False.
Proof.
intros * [[Hr]|? ? ? [Hr]].
all: apply dredalg_bigstep in Hr; [inversion Hr; subst; now inv_whne|eauto using dnf].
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
