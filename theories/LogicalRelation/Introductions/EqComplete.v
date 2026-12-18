From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.Syntax Require Import Simulation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe Nat Sigma SimpleArr Id Squash Box.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section EquationalCompleteness.

Context `{GenericTypingProperties}.
Context {SN : SNTypingProperties ta _ _ _ _ _}.
Context {SNC : SNCompleteTypingProperties ta _ _ _ _ _ _}.

Lemma TermRedWf_dnf_det : forall Γ A t u s,
  [Γ |- t :⤳*: u : A @ s] -> dnf t -> t = u.
Proof.
intros.
eapply dred_dnf; tea.
now eapply dred_red, redtm_sound, tmr_wf_red.
Qed.

Definition hasNf_red {Γ l s A A' t u} {rA : [Γ ||-<l> A ≅ A' @ s]} (p : [rA | Γ ||- t ≅ u : _ ≅ _ @ _]) :
  ∑ t₀ : term, isNf t t₀.
Proof.
apply escapeTm in p.
destruct p as (?&?&p).
apply SN.(snty_nf) in p.
destruct p as (?&?&?&?).
now eexists.
Qed.

Lemma isNf_TypeRedWf_red : forall Γ A A₀ B s,
  [Γ |- A :⤳*: B @ s] -> isNf A A₀ -> isNf B A₀.
Proof.
intros.
eapply isNf_red; [|tea].
eapply redty_sound, tyr_wf_red; tea.
Qed.

Lemma isNf_TermRedWf_red : forall Γ A t u u₀ s,
  [Γ |- u :⤳*: t : A @ s] -> isNf u u₀ -> isNf t u₀.
Proof.
intros.
eapply isNf_red; [|tea].
now eapply redtm_sound, tmr_wf_red; tea.
Qed.

Lemma isNf_TypeRedWf_exp : forall Γ A A₀ B s,
  [Γ |- A :⤳*: B @ s] -> isNf B A₀ -> isNf A A₀.
Proof.
intros.
eapply isNf_exp; [|tea].
eapply redty_sound, tyr_wf_red; tea.
Qed.

Lemma isNf_TermRedWf_exp : forall Γ A t u u₀ s,
  [Γ |- u :⤳*: t : A @ s] -> isNf t u₀ -> isNf u u₀.
Proof.
intros.
eapply isNf_exp; [|tea].
now eapply redtm_sound, tmr_wf_red; tea.
Qed.

Definition hasNf_redty {Γ l s A A'} (rA : [Γ ||-<l> A ≅ A' @ s]) : ∑ A₀ : term, isNf A A₀.
Proof.
indLR rA; cbn.
+ intros []; exists U; split; eauto using dnf.
  now eapply dred_red, redtywf_red.
+ intros []; exists PROP; split; eauto using dnf.
  now eapply dred_red, redtywf_red.
+ intros s [???? Heq].
  apply convtm_convneu in Heq; [|constructor].
  apply SN.(snty_nf) in Heq.
  destruct Heq as (t₀&?&?&?&?&?&?).
  exists t₀; now eapply isNf_TypeRedWf_exp.
+ intros sdom scod [dom ? cod ? []]; cbn; intros IHdom IHcod.
  enough (∑ A₀, isNf (tProd dom sdom cod) A₀) as [A₀].
  { exists A₀; now eapply isNf_TypeRedWf_exp. }
  assert (rΓ : [|- Γ]) by gtyping.
  specialize (IHdom Γ wk_id rΓ).
  rewrite wk_id_ren_on in IHdom.
  destruct IHdom as [dom₀ ?].
  assert (rΓd : [|- Γ,, dom @ sdom]) by gtyping.
  specialize (IHcod _ (tRel 0) (tRel 0) (wk1 sdom dom) rΓd).
  destruct IHcod as [cod₀ Hcod].
  - apply var0; tea; now bsimpl.
  - exists (tProd dom₀ sdom cod₀); apply isNf_tProd; tea.
    now rewrite var0_wk1_id in Hcod.
+ intros []; exists tNat; split; eauto using dnf.
  now eapply dred_red, redtywf_red.
+ intros s []; exists (tEmpty s); split; eauto using dnf.
  now eapply dred_red, redtywf_red.
+ intros [dom ? cod ? []]; cbn; intros IHdom IHcod.
  enough (∑ A₀, isNf (tSig dom cod) A₀) as [A₀].
  { exists A₀; now eapply isNf_TypeRedWf_exp. }
  assert (rΓ : [|- Γ]) by gtyping.
  specialize (IHdom Γ wk_id rΓ).
  rewrite wk_id_ren_on in IHdom.
  destruct IHdom as [dom₀ ?].
  assert (rΓd : [|- Γ,, dom @ set]) by gtyping.
  specialize (IHcod _ (tRel 0) (tRel 0) (wk1 set dom) rΓd).
  destruct IHcod as [cod₀ Hcod].
  - apply var0; tea; now bsimpl.
  - exists (tSig dom₀ cod₀); apply isNf_tSig; tea.
    now rewrite var0_wk1_id in Hcod.
+ intros s [T ? lhs ? rhs ? ?? ?? rL rR]; cbn; intros [T₀].
  enough (∑ A₀, isNf (tId s T lhs rhs) A₀) as [A₀].
  { exists A₀; now eapply isNf_TypeRedWf_exp. }
  apply hasNf_red in rL as [lhs₀].
  apply hasNf_red in rR as [rhs₀].
  exists (tId s T₀ lhs₀ rhs₀); now apply isNf_tId.
+ intros [T]; cbn; intros [T₀].
  exists (tSquash T₀); now eapply isNf_TypeRedWf_exp, isNf_tSquash.
+ intros [T]; cbn; intros [T₀].
  exists (tBox T₀); now eapply isNf_TypeRedWf_exp, isNf_tBox.
Qed.

Lemma isNf_tSucc_inv : forall t t₀, isNf (tSucc t) (tSucc t₀) -> isNf t t₀.
Proof.
intros; constructor.
+ now eapply redalg_succ_inv, isnf_red.
+ enough (Hnf : dnf (tSucc t₀)).
  { apply dnf_is_dnf in Hnf; apply is_dnf_dnf; exact Hnf. }
  now eapply isnf_dnf.
Qed.

Lemma isNf_tProd_inv : forall s A A₀ B B₀, isNf (tProd A s B) (tProd A₀ s B₀) -> isNf A A₀ × isNf B B₀.
Proof.
intros * [Hred Hnf].
assert (Hr : [tProd A s B ⇊ tProd A₀ s B₀]) by now apply dredalg_bigstep.
inversion Hr; subst.
split; split; eauto using bigstep_dredalg, bigstep_dnf.
Qed.

Lemma isNf_tSig_inv : forall A A₀ B B₀, isNf (tSig A B) (tSig A₀ B₀) -> isNf A A₀ × isNf B B₀.
Proof.
intros * [Hred Hnf].
assert (Hr : [tSig A B ⇊ tSig A₀ B₀]) by now apply dredalg_bigstep.
inversion Hr; subst.
split; split; eauto using bigstep_dredalg, bigstep_dnf.
Qed.

Lemma isNf_tPair_inv : forall A A₀ B B₀ a a₀ b b₀, isNf (tPair A B a b) (tPair A₀ B₀ a₀ b₀) -> isNf a a₀ × isNf b b₀.
Proof.
intros * [Hred Hnf].
assert (Hr : [tPair A B a b ⇊ tPair A₀ B₀ a₀ b₀]) by now apply dredalg_bigstep.
inversion Hr; subst.
prod_splitter; split; eauto using bigstep_dredalg, bigstep_dnf.
Qed.

Lemma isNf_tId_inv : forall s A A₀ t t₀ u u₀, isNf (tId s A t u) (tId s A₀ t₀ u₀) -> isNf A A₀ × isNf t t₀ × isNf u u₀.
Proof.
intros * [Hred Hnf].
assert (Hr : [tId s A t u ⇊ tId s A₀ t₀ u₀]) by now apply dredalg_bigstep.
inversion Hr; subst.
split; [|split]; split; eauto using bigstep_dredalg, bigstep_dnf.
Qed.

Lemma isNf_tSquash_inv : forall A A₀, isNf (tSquash A) (tSquash A₀) -> isNf A A₀.
Proof.
intros * [Hred Hnf].
assert (Hr : [tSquash A ⇊ tSquash A₀]) by now apply dredalg_bigstep.
inversion Hr; subst.
split; eauto using bigstep_dredalg, bigstep_dnf.
Qed.

Lemma isNf_tBox_inv : forall A A₀, isNf (tBox A) (tBox A₀) -> isNf A A₀.
Proof.
intros * [Hred Hnf].
assert (Hr : [tBox A ⇊ tBox A₀]) by now apply dredalg_bigstep.
inversion Hr; subst.
split; eauto using bigstep_dredalg, bigstep_dnf.
Qed.

Lemma eqnf_nfeval_subst_compat : forall γ s f f₀ g g₀ a b v₀ w₀,
  sscoped (s :: γ) set f -> sscoped (s :: γ) set g -> sscoped γ s a -> sscoped γ s b ->
  isNf f f₀ -> isNf g g₀ -> (s = set -> eqNf a b) ->
  isNf (f[a..]) v₀ -> isNf (g[b..]) w₀ ->
  eqnf f₀ g₀ ->
  eqnf v₀ w₀.
Proof.
intros.
apply (eqnf_isNf_app γ s (tLambda U s f) (tLambda U s g) a b v₀ w₀); cbn; eauto.
+ exists (tLambda U s f₀) (tLambda U s g₀); eauto using isNf_tLambda, eqnf_tLambda.
+ eapply isNf_exp; [|tea].
  eapply redalg_one_step; constructor.
+ eapply isNf_exp; [|tea].
  eapply redalg_one_step; constructor.
Qed.

#[local]
Lemma redtm_beta_ren : forall Γ Δ A sA B sB t a (ρ : Δ ≤ Γ),
  [|- Δ] ->
  [Γ |- A @ sA] ->
  [Δ |- a : A⟨ρ⟩ @ sA] ->
  [Γ,, A @ sA |- t : B @ sB] ->
  [Δ |- tApp (tLambda A⟨ρ⟩ sA t⟨upRen_term_term ρ⟩) a sA ⤳* t[a .: ρ >> tRel] : B[a .: ρ >> tRel] @ sB].
Proof.
intros.
rewrite !(subst1_ren_wk_up (s := sA) (A := A)).
assert [Δ |- A⟨ρ⟩ @ sA] by now eapply wft_wk.
eapply redtm_beta; tea.
+ rewrite <- wk_up_ren_on with (s := sA) (F := A).
  apply ty_wk; [gen_typing|tea].
Qed.

Inductive same_head : term -> term -> Set :=
| same_head_Sort : forall s1 s2, same_head (tSort s1) (tSort s2)
| same_head_Prod : forall s A1 A2 B1 B2, same_head (tProd A1 s B1) (tProd A2 s B2)
| same_head_Lambda : forall s A1 A2 t1 t2, same_head (tLambda A1 s t1) (tLambda A2 s t2)
| same_head_Nat : same_head tNat tNat
| same_head_Zero : same_head tZero tZero
| same_head_Succ : forall t1 t2, same_head (tSucc t1) (tSucc t2)
| same_head_Empty : forall s, same_head (tEmpty s) (tEmpty s)
| same_head_Sig : forall A1 A2 B1 B2, same_head (tSig A1 B1) (tSig A2 B2)
| same_head_Pair : forall A1 A2 B1 B2 a1 a2 b1 b2, same_head (tPair A1 B1 a1 b1) (tPair A2 B2 a2 b2)
| same_head_Id : forall s A1 A2 t1 t2 u1 u2, same_head (tId s A1 t1 u1) (tId s A2 t2 u2)
| same_head_Refl : forall s A1 A2 t1 t2, same_head (tRefl s A1 t1) (tRefl s A2 t2)
| same_head_Squash : forall A1 A2, same_head (tSquash A1) (tSquash A2)
| same_head_Inhabits : forall A1 A2 t1 t2, same_head (tInhabits A1 t1) (tInhabits A2 t2)
| same_head_Box : forall A1 A2, same_head (tBox A1) (tBox A2)
| same_head_Return : forall A1 A2 t1 t2, same_head (tReturn A1 t1) (tReturn A2 t2)
| same_head_whne : forall w1 w2, whne w1 -> whne w2 -> same_head w1 w2.

Lemma whne_same_head_refl : forall t, whne t -> same_head t t.
Proof.
now constructor.
Qed.

Lemma whnf_same_head_refl : forall t, whnf t -> same_head t t.
Proof.
inversion 1; subst; now constructor.
Qed.

Lemma same_head_sym : forall t u, same_head t u -> same_head u t.
Proof.
induction 1; eauto using same_head.
Qed.

Lemma same_head_whnf : forall t u, same_head t u -> whnf t.
Proof.
induction 1; eauto using whnf.
Qed.

Lemma same_head_trans : forall t u r, same_head t u -> same_head u r -> same_head t r.
Proof.
intros t u r Hl Hr; revert r Hr; induction Hl; intros r Hr; inversion Hr; subst; eauto using same_head.
all: try match goal with [ H : whne _ |- _ ] => now inversion H end.
Qed.

#[local] Instance PER_same_head : CRelationClasses.PER same_head.
Proof.
split.
+ repeat intro; now apply same_head_sym.
+ repeat intro; now eapply same_head_trans.
Qed.

Lemma dred_whnf_same_head : forall t u,
  [t ⇶ u] -> whnf t -> same_head t u.
Proof.
intros t u Hr Ht; revert u Hr.
induction Ht; intros ? Hr; inversion Hr; subst; first [now constructor|idtac].
all: let H := match goal with [ H : whne _ |- _ ] => H end in
  try (apply whne_is_whne in H; cbn in H; first [discriminate H| apply is_whne_whne in H]).
all: try (constructor; eauto 2 using whne).
all: try now (exfalso; eapply whne_nored; eauto 2 using whne).
all: eauto 2 using whne, dred_whne.
Qed.

Lemma dredalg_whnf_same_head : forall t u,
  [t ⇶* u] -> whnf t -> same_head t u.
Proof.
intros t u Hr Ht; induction Hr.
+ now apply whnf_same_head_refl.
+ assert (same_head t t') by now apply dred_whnf_same_head.
  assert (whnf t') by eauto using same_head_sym, same_head_whnf.
  now eapply same_head_trans.
Qed.

Lemma isNf_whnf_same_head : forall t t₀, isNf t t₀ -> whnf t -> same_head t t₀.
Proof.
intros * Hnf Ht; apply dredalg_whnf_same_head, Ht; apply Hnf.
Qed.

Lemma whne_same_head_whne : forall t u, same_head t u -> whne t -> whne u.
Proof.
induction 1; intros; inv_whne; tea.
Qed.

Lemma eqnf_tPair_dnf_fst_inv : forall A1 A2 B1 B2 a1 a2 b1 b2,
  dnf a1 -> dnf a2 ->
  eqnf (tPair A1 B1 a1 b1) (tPair A2 B2 a2 b2) -> eqnf a1 a2.
Proof.
intros * ?? Heq; unfold eqnf in *; cbn in Heq.
assert (Hf1 : dnf (erase a1)) by now apply dnf_erase.
assert (Hf2 : dnf (erase a2)) by now apply dnf_erase.
destruct (eta_pair_intro (erase a1) (erase b1)) as [x1 y1|p1];
destruct (eta_pair_intro (erase a2) (erase b2)) as [x2 y2|p2].
- congruence.
- inversion Hf2; subst.
  repeat match goal with [ H : dne _ |- _ ] => inversion H; clear H end.
- inversion Hf1; subst.
  repeat match goal with [ H : dne _ |- _ ] => inversion H; clear H end.
- congruence.
Qed.

Lemma eqnf_tPair_dne_fst_inv : forall A B a b n,
  dne n -> eqnf (tPair A B a b) n -> eqnf a (tFst n).
Proof.
intros * ? Heq; unfold eqnf in *; cbn in Heq.
assert (Hf2 : dne (erase n)) by now apply dne_erase.
destruct (eta_pair_intro (erase a) (erase b)) as [x y|p]; cbn.
+ inversion Hf2; try congruence.
+ now f_equal.
Qed.

Lemma eqnf_nfeval_fst_compat : forall p p₀ q q₀ v₀ w₀,
  isNf p p₀ -> isNf q q₀ -> isNf (tFst p) v₀ -> isNf (tFst q) w₀ -> eqnf p₀ q₀ -> eqnf v₀ w₀.
Proof.
assert (Hinv : forall p v₀, isNf (tFst p) v₀ -> ∑ wf, ([p ⤳* wf] × whnf wf × ((∑ A, ∑ B, ∑ a, ∑ b, (wf = tPair A B a b) × [a ⇶* v₀]) + (whne wf)))).
{ intros * [].
  assert (Hr : [tFst p ⇊ v₀]) by now apply dredalg_bigstep.
  inversion Hr; subst; eexists; (split; [|split]); eauto 8 using whnf, bigstep_dredalg. }
intros * ?? Hnp Hnq Heq.
assert (Hrp := Hinv _ _ Hnp); assert (Hrq := Hinv _ _ Hnq).
destruct Hrp as (wp&?&?&Hrp), Hrq as (wq&?&?&Hrq).
assert (Hnfp : isNf wp p₀) by now eapply isNf_red.
assert (Hnfq : isNf wq q₀) by now eapply isNf_red.
assert (Hhp : same_head wp p₀) by eauto using isNf_whnf_same_head.
assert (Hhq : same_head wq q₀) by eauto using isNf_whnf_same_head.
destruct Hrp as [(A&B&a&b&?&?)|], Hrq as [(A'&B'&a'&b'&?&?)|]; subst.
+ inversion Hhp; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
  inversion Hhq; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
  assert (Hrp := isNf_tPair_inv _ _ _ _ _ _ _ _ Hnfp); destruct Hrp.
  assert (Hrq := isNf_tPair_inv _ _ _ _ _ _ _ _ Hnfq); destruct Hrq.
  match goal with [ H : isNf a ?r |- _ ] => assert (r = v₀); [|subst r] end.
  { eauto using dredalg_det, isnf_red, isnf_dnf. }
  match goal with [ H : isNf a' ?r |- _ ] => assert (r = w₀); [|subst r] end.
  { eauto using dredalg_det, isnf_red, isnf_dnf. }
  eauto using eqnf_tPair_dnf_fst_inv, isnf_dnf.
+ inversion Hhp; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
  assert (whne q₀) by now eapply whne_same_head_whne.
  assert (dne q₀) by eauto using dne_dnf_whne, isnf_dnf.
  assert (Hrp := isNf_tPair_inv _ _ _ _ _ _ _ _ Hnfp); destruct Hrp.
  match goal with [ H : isNf a ?r |- _ ] => assert (r = v₀); [|subst r] end.
  { eauto using dredalg_det, isnf_red, isnf_dnf. }
  assert (isNf (tFst wq) (tFst q₀)) by now eapply isNf_tFst.
  assert (isNf (tFst q) (tFst q₀)) by eauto using isNf_exp, redalg_fst.
  assert (w₀ = tFst q₀) by (now eapply isNf_irr); subst.
  eauto using eqnf_tPair_dne_fst_inv, isnf_dnf.
+ assert (whne p₀) by now eapply whne_same_head_whne.
  assert (dne p₀) by eauto using dne_dnf_whne, isnf_dnf.
  inversion Hhq; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
  assert (Hrq := isNf_tPair_inv _ _ _ _ _ _ _ _ Hnfq); destruct Hrq.
  assert (isNf (tFst wp) (tFst p₀)) by now eapply isNf_tFst.
  assert (isNf (tFst p) (tFst p₀)) by eauto using isNf_exp, redalg_fst.
  assert (v₀ = tFst p₀) by (now eapply isNf_irr); subst.
  match goal with [ H : isNf a' ?r |- _ ] => assert (r = w₀); [|subst r] end.
  { eauto using dredalg_det, isnf_red, isnf_dnf. }
  eauto using eqnf_tPair_dne_fst_inv, isnf_dnf, Symmetric_eqnf.
+ assert (whne p₀) by now eapply whne_same_head_whne.
  assert (dne p₀) by eauto using dne_dnf_whne, isnf_dnf.
  assert (whne q₀) by now eapply whne_same_head_whne.
  assert (dne q₀) by eauto using dne_dnf_whne, isnf_dnf.
  assert (isNf (tFst wp) (tFst p₀)) by now eapply isNf_tFst.
  assert (isNf (tFst p) (tFst p₀)) by eauto using isNf_exp, redalg_fst.
  assert (v₀ = tFst p₀) by (now eapply isNf_irr); subst.
  assert (isNf (tFst wq) (tFst q₀)) by now eapply isNf_tFst.
  assert (isNf (tFst q) (tFst q₀)) by eauto using isNf_exp, redalg_fst.
  assert (w₀ = tFst q₀) by (now eapply isNf_irr); subst.
  now eapply eqnf_tFst.
Qed.

Lemma eqnf_tPair_dnf_snd_inv : forall A1 A2 B1 B2 a1 a2 b1 b2,
  dnf b1 -> dnf b2 ->
  eqnf (tPair A1 B1 a1 b1) (tPair A2 B2 a2 b2) -> eqnf b1 b2.
Proof.
intros * ?? Heq; unfold eqnf in *; cbn in Heq.
assert (Hf1 : dnf (erase b1)) by now apply dnf_erase.
assert (Hf2 : dnf (erase b2)) by now apply dnf_erase.
destruct (eta_pair_intro (erase a1) (erase b1)) as [x1 y1|p1];
destruct (eta_pair_intro (erase a2) (erase b2)) as [x2 y2|p2].
- congruence.
- inversion Hf2; subst.
  repeat match goal with [ H : dne _ |- _ ] => inversion H; clear H end.
- inversion Hf1; subst.
  repeat match goal with [ H : dne _ |- _ ] => inversion H; clear H end.
- congruence.
Qed.

Lemma eqnf_tPair_dne_snd_inv : forall A B a b n,
  dne n -> eqnf (tPair A B a b) n -> eqnf b (tSnd n).
Proof.
intros * ? Heq; unfold eqnf in *; cbn in Heq.
assert (Hf2 : dne (erase n)) by now apply dne_erase.
destruct (eta_pair_intro (erase a) (erase b)) as [x y|p]; cbn.
+ inversion Hf2; try congruence.
+ now f_equal.
Qed.

Lemma eqnf_nfeval_snd_compat : forall p p₀ q q₀ v₀ w₀,
  isNf p p₀ -> isNf q q₀ -> isNf (tSnd p) v₀ -> isNf (tSnd q) w₀ -> eqnf p₀ q₀ -> eqnf v₀ w₀.
Proof.
assert (Hinv : forall p v₀, isNf (tSnd p) v₀ -> ∑ wf, ([p ⤳* wf] × whnf wf × ((∑ A, ∑ B, ∑ a, ∑ b, (wf = tPair A B a b) × [b ⇶* v₀]) + (whne wf)))).
{ intros * [].
  assert (Hr : [tSnd p ⇊ v₀]) by now apply dredalg_bigstep.
  inversion Hr; subst; eexists; (split; [|split]); eauto 8 using whnf, bigstep_dredalg. }
intros * ?? Hnp Hnq Heq.
assert (Hrp := Hinv _ _ Hnp); assert (Hrq := Hinv _ _ Hnq).
destruct Hrp as (wp&?&?&Hrp), Hrq as (wq&?&?&Hrq).
assert (Hnfp : isNf wp p₀) by now eapply isNf_red.
assert (Hnfq : isNf wq q₀) by now eapply isNf_red.
assert (Hhp : same_head wp p₀) by eauto using isNf_whnf_same_head.
assert (Hhq : same_head wq q₀) by eauto using isNf_whnf_same_head.
destruct Hrp as [(A&B&a&b&?&?)|], Hrq as [(A'&B'&a'&b'&?&?)|]; subst.
+ inversion Hhp; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
  inversion Hhq; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
  assert (Hrp := isNf_tPair_inv _ _ _ _ _ _ _ _ Hnfp); destruct Hrp.
  assert (Hrq := isNf_tPair_inv _ _ _ _ _ _ _ _ Hnfq); destruct Hrq.
  match goal with [ H : isNf b ?r |- _ ] => assert (r = v₀); [|subst r] end.
  { eauto using dredalg_det, isnf_red, isnf_dnf. }
  match goal with [ H : isNf b' ?r |- _ ] => assert (r = w₀); [|subst r] end.
  { eauto using dredalg_det, isnf_red, isnf_dnf. }
  eauto using eqnf_tPair_dnf_snd_inv, isnf_dnf.
+ inversion Hhp; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
  assert (whne q₀) by now eapply whne_same_head_whne.
  assert (dne q₀) by eauto using dne_dnf_whne, isnf_dnf.
  assert (Hrp := isNf_tPair_inv _ _ _ _ _ _ _ _ Hnfp); destruct Hrp.
  match goal with [ H : isNf b ?r |- _ ] => assert (r = v₀); [|subst r] end.
  { eauto using dredalg_det, isnf_red, isnf_dnf. }
  assert (isNf (tSnd wq) (tSnd q₀)) by now eapply isNf_tSnd.
  assert (isNf (tSnd q) (tSnd q₀)) by eauto using isNf_exp, redalg_snd.
  assert (w₀ = tSnd q₀) by (now eapply isNf_irr); subst.
  eauto using eqnf_tPair_dne_snd_inv, isnf_dnf.
+ assert (whne p₀) by now eapply whne_same_head_whne.
  assert (dne p₀) by eauto using dne_dnf_whne, isnf_dnf.
  inversion Hhq; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
  assert (Hrq := isNf_tPair_inv _ _ _ _ _ _ _ _ Hnfq); destruct Hrq.
  assert (isNf (tSnd wp) (tSnd p₀)) by now eapply isNf_tSnd.
  assert (isNf (tSnd p) (tSnd p₀)) by eauto using isNf_exp, redalg_snd.
  assert (v₀ = tSnd p₀) by (now eapply isNf_irr); subst.
  match goal with [ H : isNf b' ?r |- _ ] => assert (r = w₀); [|subst r] end.
  { eauto using dredalg_det, isnf_red, isnf_dnf. }
  eauto using eqnf_tPair_dne_snd_inv, isnf_dnf, Symmetric_eqnf.
+ assert (whne p₀) by now eapply whne_same_head_whne.
  assert (dne p₀) by eauto using dne_dnf_whne, isnf_dnf.
  assert (whne q₀) by now eapply whne_same_head_whne.
  assert (dne q₀) by eauto using dne_dnf_whne, isnf_dnf.
  assert (isNf (tSnd wp) (tSnd p₀)) by now eapply isNf_tSnd.
  assert (isNf (tSnd p) (tSnd p₀)) by eauto using isNf_exp, redalg_snd.
  assert (v₀ = tSnd p₀) by (now eapply isNf_irr); subst.
  assert (isNf (tSnd wq) (tSnd q₀)) by now eapply isNf_tSnd.
  assert (isNf (tSnd q) (tSnd q₀)) by eauto using isNf_exp, redalg_snd.
  assert (w₀ = tSnd q₀) by (now eapply isNf_irr); subst.
  now eapply eqnf_tSnd.
Qed.

Lemma NeNf_whne : forall Γ A t u, [Γ ||-NeNf t ≅ u : A @ set] -> whne t.
Proof.
intros * []; now eapply convneu_whne.
Qed.

#[local]
Definition without_eta t := match t with
| tLambda _ _ _ | tPair _ _ _ _ => False
| _ => True
end.

Lemma whne_without_eta : forall t, whne t -> without_eta t.
Proof.
induction 1; constructor.
Qed.

Lemma isType_without_eta : forall t, isType t -> without_eta t.
Proof.
inversion 1; subst; try constructor.
now apply whne_without_eta.
Qed.

Lemma IdPropEq_without_eta : forall Γ A B (r : IdRedTyPack Γ set A B) t u, IdRedTmEq.IdPropEq r t u -> without_eta t.
Proof.
intros * Heq.
inversion Heq; subst; eauto using whnf.
+ constructor.
+ now eapply whne_without_eta, NeNf_whne.
Qed.

Lemma BoxPropEq_without_eta : forall Γ A B (r : BoxRedTyPack Γ A B) t u, BoxRedTmEq.BoxPropEq r t u -> without_eta t.
Proof.
intros * Heq.
inversion Heq; subst; eauto using whnf.
+ constructor.
+ now eapply whne_without_eta, NeNf_whne.
Qed.

Lemma eqnf_without_eta_same_head : forall t u,
  whnf t -> whnf u -> eqnf t u -> without_eta t -> without_eta u -> same_head t u.
Proof.
intros t u Ht Hu Heq Hwt Hwu.
induction Ht; try (now elim Hwt); induction Hu; try (now elim Hwu); try discriminate Heq; try now constructor.
all: try (match goal with [ H : whne _ |- _ ] => inversion H; subst end; discriminate Heq).
all: injection Heq; intros; subst; constructor.
Qed.

Lemma isNf_without_eta : forall t t₀, isNf t t₀ -> whnf t -> without_eta t -> without_eta t₀.
Proof.
intros * ?? Hwt.
assert (Ht : same_head t t₀) by now apply isNf_whnf_same_head.
induction Ht; first [constructor|elim Hwt|idtac].
now apply whne_without_eta.
Qed.

Lemma isNf_eqnf_same_head : forall t t₀ u u₀,
  isNf t t₀ -> isNf u u₀ -> whnf t -> whnf u -> without_eta t -> without_eta u -> eqnf t₀ u₀ -> same_head t u.
Proof.
intros.
assert (whnf t₀) by now eapply dnf_whnf, isnf_dnf.
assert (whnf u₀) by now eapply dnf_whnf, isnf_dnf.
assert (without_eta t₀) by now eapply isNf_without_eta.
assert (without_eta u₀) by now eapply isNf_without_eta.
enough (same_head t₀ u₀).
+ transitivity t₀; [|transitivity u₀; [|symmetry]]; tea.
  - now apply isNf_whnf_same_head.
  - now apply isNf_whnf_same_head.
+ apply eqnf_without_eta_same_head; tea.
Qed.

Definition eqnf_complete {Γ l s A A'} (rA : [Γ ||-<l> A ≅ A' @ s]) :=
  forall t t₀ u u₀
  (rt : [rA | Γ ||- t ≅ t : A ≅ _ @ _])
  (ru : [rA | Γ ||- u ≅ u : A ≅ _ @ _]),
  isNf t t₀ -> isNf u u₀ -> eqnf t₀ u₀ -> [rA | Γ ||- t ≅ u : _ @ _].

Lemma eqnf_complete_Ne : forall Γ l s A A' (neA : [Γ ||-ne A ≅ A' @ s]), eqnf_complete (LRne_ l neA).
Proof.
intros * e e₀ e' e'₀ re re' ?? Heq; destruct s.
2:{ eapply (irrelRedTmProp (LRne_ l neA)); tea. }
cbn in *; destruct re as [v], re' as [w]; cbn in *.
exists v w; tea.
eapply sncmp_convneu; tea.
+ now eapply isNf_TermRedWf_red.
+ now eapply isNf_TermRedWf_red.
Qed.

Lemma redtmwf_convtm_exp : forall Γ A t u s,
  [Γ |- A @ s] -> [Γ |- A ≅ A @ s] -> [Γ |- u : A @ s] -> [Γ |- u ≅ u : A @ s] ->
  [Γ |- t :⤳*: u : A @ s] -> [Γ |- t ≅ u : A @ s].
Proof.
intros.
eapply convtm_wfexp; tea.
+ now apply redtywf_refl.
+ now apply redtmwf_refl.
Qed.

Lemma NatPropEq_whnf : forall Γ t u, NatPropEq Γ t u -> whnf t.
Proof.
intros * Heq.
inversion Heq; subst; eauto using whnf.
constructor; now eapply NeNf_whne.
Qed.

Lemma IdPropEq_whnf : forall Γ A B (r : IdRedTyPack Γ set A B) t u, IdRedTmEq.IdPropEq r t u -> whnf t.
Proof.
intros * Heq.
inversion Heq; subst; eauto using whnf.
constructor; now eapply NeNf_whne.
Qed.

Lemma BoxPropEq_whnf : forall Γ A B (r : BoxRedTyPack Γ A B) t u, BoxRedTmEq.BoxPropEq r t u -> whnf t.
Proof.
intros * Heq.
inversion Heq; subst; eauto using whnf.
constructor; now eapply NeNf_whne.
Qed.

Lemma eqnf_complete_Nat_aux : forall Γ,
  (forall n n', [Γ ||-Nat n ≅ n':Nat] ->
    forall t₀ u u₀, [Γ ||-Nat u ≅ u:Nat] -> isNf n t₀ -> isNf u u₀ -> eqnf t₀ u₀ -> [Γ ||-Nat n ≅ u:Nat]) ×
  (forall n n' (Rnn' : NatPropEq Γ n n'),
    forall t₀ u u₀, [Γ ||-Nat u ≅ u:Nat] -> isNf n t₀ -> isNf u u₀ -> eqnf t₀ u₀ -> [Γ ||-Nat n ≅ u:Nat]).
Proof.
intros; apply NatRedEqInduction.
+ intros t t' nf nf' ??? Heq IH t₀ u u₀ **.
  assert (Hu : [Γ ||-Nat nf ≅ u:Nat]) by eauto using isNf_TermRedWf_red.
  inversion Hu; subst.
  assert (Hr : nf = nfL); [|subst nfL].
  { apply NatPropEq_isNat in Heq as [].
    eapply redtmwf_whnf; [tea|].
    now eapply isNat_whnf. }
  econstructor; tea.
+ intros t₀ u u₀ Hu ?? Heq.
  inversion Hu; subst.
  assert (rΓ : [ |- Γ ]) by gtyping.
  assert (Hru : [natRed (l := zero) rΓ | Γ ||- u ≅ u : tNat @ _]) by apply Hu.
  assert [Γ |- u ≅ u : tNat @ set] by now eapply escapeEqTerm.
  assert [Γ |- tZero : tNat @ set] by gtyping.
  assert [Γ |- tZero ≅ tZero : tNat @ set] by gtyping.
  assert [Γ |- tZero ≅ u : tNat @ set] by now eapply sncmp_convtm.
  assert (isNf nfL u₀) by eauto using isNf_TermRedWf_red.
  assert (whnf nfL) by now eapply NatPropEq_whnf.
  assert (without_eta tZero) by constructor.
  assert (without_eta nfL).
  { inversion prop; subst; try constructor.
    eauto using whne_without_eta, NeNf_whne. }
  assert (Hh : same_head nfL tZero).
  { eapply isNf_eqnf_same_head; eauto using whnf, Symmetric_eqnf. }
  assert (nfL = tZero); [|subst nfL].
  { inversion Hh; subst; [reflexivity|inv_whne]. }
  exists tZero tZero; tea.
  - now apply redtmwf_refl.
  - constructor.
+ intros n n' Hn IH t₀ u u₀ Hu ?? Heq.
  inversion Hu; subst.
  assert (rΓ : [ |- Γ ]) by gtyping.
  assert (Hrn : [natRed (l := zero) rΓ | Γ ||- n ≅ n' : tNat @ _]) by apply Hn.
  assert (Hru : [natRed (l := zero) rΓ | Γ ||- u ≅ u : tNat @ _]) by apply Hu.
  assert [Γ |- n : tNat @ set] by now eapply escapeTerm.
  assert [Γ |- tSucc n : tNat @ set] by gtyping.
  assert (whnf nfL) by now eapply NatPropEq_whnf.
  assert (∑ n₀, t₀ = tSucc n₀) as [n₀ ?]; subst.
  { now eapply redalg_succ_adj, isnf_red. }
  assert (isNf n n₀) by now apply isNf_tSucc_inv.
  assert (isNf nfL u₀) by eauto using isNf_TermRedWf_red.
  assert (Hhu : same_head nfL u₀) by eauto using isNf_whnf_same_head, whnf.
  assert (Hm : ∑ m, nfL = tSucc m × [Γ ||-Nat m ≅ m:Nat]).
  { inversion prop; subst.
    - exfalso; inversion Hhu; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
      discriminate Heq.
    - eexists; split; [reflexivity|].
      eapply transNatRedTmEq; [tea|].
      now apply symNatRedTmEq.
    - assert (whne nfL) by now eapply NeNf_whne.
      assert (Hne : whne u₀) by now eapply whne_same_head_whne.
      inversion Hne; subst; discriminate Heq. }
  destruct Hm as (m&?&?); subst.
  assert (∑ m₀, u₀ = tSucc m₀) as [m₀ ?]; subst.
  { now eapply redalg_succ_adj, isnf_red. }
  assert (isNf m m₀) by now apply isNf_tSucc_inv.
  assert (eqnf n₀ m₀).
  { unfold eqnf in Heq; cbn in Heq; injection Heq; intros; assumption. }
  assert (Hnm : [Γ ||-Nat n ≅ m:Nat]) by now eapply IH.
  assert (Hrnm : [natRed (l := zero) rΓ | Γ ||- n ≅ m : tNat @ _]) by apply Hnm.
  exists (tSucc n) (tSucc m); tea.
  - now apply redtmwf_refl.
  - apply convtm_succ.
    now eapply escapeEqTerm.
  - now constructor.
+ intros ??? t₀ u u₀ Hu ?? Heq.
  inversion Hu; subst.
  assert (rΓ : [ |- Γ ]) by gtyping.
  assert (Hru : [natRed (l := zero) rΓ | Γ ||- u ≅ u : tNat @ _]) by apply Hu.
  assert [Γ |- u ≅ u : tNat @ set] by now eapply escapeEqTerm.
  assert (whne ne) by now eapply NeNf_whne.
  destruct r.
  assert (isNf nfL u₀) by eauto using isNf_TermRedWf_red.
  assert (whnf nfL) by now eapply NatPropEq_whnf.
  assert (Hht : same_head ne t₀) by eauto using isNf_whnf_same_head, whnf.
  assert (Hhu : same_head nfL u₀) by eauto using isNf_whnf_same_head, whnf.
  assert (Hnf : [Γ ||-NeNf nfL ≅ nfR : tNat @ set]).
  { assert (Hne : whne t₀) by now eapply whne_same_head_whne.
    inversion prop; subst; tea; exfalso.
    - inversion Hhu; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
      inversion Hne; subst; discriminate Heq.
    - inversion Hhu; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
      inversion Hne; subst; discriminate Heq. }
  assert (Hne : [Γ ||-NeNf ne ≅ nfL : tNat @ set]).
  { constructor; tea; [apply redL|].
    eapply sncmp_convneu; tea; apply Hnf. }
  exists ne nfL.
  - now apply redtmwf_refl.
  - tea.
  - apply convtm_convneu; [constructor|].
    apply Hne.
  - now constructor.
Qed.

Lemma eqnf_complete_Nat : forall Γ l A A' (NA : [Γ ||-Nat A ≅ A']), eqnf_complete (LRNat_ l NA).
Proof.
intros * t t₀ u u₀ rt ru ?? Heq; cbn in *; clear NA.
now eapply (fst (eqnf_complete_Nat_aux Γ)).
Qed.

Lemma eqnf_complete_Empty : forall Γ l s A A' (NA : [Γ ||-Empty A ≅ A' @ s]), eqnf_complete (LREmpty_ l NA).
Proof.
intros * t t₀ u u₀ rt ru ?? Heq; destruct s.
2:{ eapply (irrelRedTmProp (LREmpty_ l NA)); tea. }
destruct rt as [lhs ? [] [] []], ru as [rhs ? [] [] []].
enough [Γ ||-NeNf lhs ≅ rhs : tEmpty set @ set].
{ econstructor; [..|tea]; constructor; tea. }
constructor; tea.
eapply sncmp_convneu; eauto; try now eapply convneu_whne.
+ eapply isNf_red; [|tea].
  eapply redtm_sound; tea.
+ eapply isNf_red; [|tea].
  eapply redtm_sound; tea.
Qed.

Lemma eqnf_complete_Π : forall Γ l A A' sdom scod,
  forall ΠA : [Γ ||-Π<l> A ≅ A' @ sdom, scod],
  (forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
    (ha : [PolyRed.shpRed ΠA ρ h | Δ ||- a ≅ b : (ParamRedTy.domL ΠA)⟨ρ⟩ ≅ (ParamRedTy.domR ΠA)⟨ρ⟩ @ _]),
  eqnf_complete (PolyRed.posRed ΠA ρ h ha)) ->
  eqnf_complete (LRPi' ΠA).
Proof.
intros * Hcod t t₀ u u₀ rt ru ?? Heq; destruct scod.
2:{ eapply (irrelRedTmProp (LRPi' ΠA)); tea. }
unshelve econstructor.
+ now eapply PiRedTmEq.redL.
+ now eapply PiRedTmEq.redL.
+ destruct rt as [[] []]; cbn in *.
  destruct ru as [[] []]; cbn in *.
  eapply SNC; [..|apply Heq]; eauto using isNf_TermRedWf_red, tmr_wf_r.
+ cbn; intros ? a b **.
  destruct rt as [[wft ? funt] [] ? redl]; cbn in *.
  destruct ru as [[wfu ? funu] [] ? redr]; cbn in *.
  assert (Hl : [PolyRed.posRed ΠA ρ h hab | Δ ||- tApp wft⟨ρ⟩ a sdom ≅ tApp wft⟨ρ⟩ a sdom : (ParamRedTy.codL ΠA)[a .: ρ >> tRel] ≅ (ParamRedTy.codR ΠA)[b .: ρ >> tRel] @ _]).
  { now eapply lreflRedTm. }
  assert (hba : [PolyRed.shpRed ΠA ρ h | Δ ||- b ≅ a : (ParamRedTy.domL ΠA)⟨ρ⟩ ≅ (ParamRedTy.domR ΠA)⟨ρ⟩ @ _]) by now symmetry.
  assert (redr0 := redr _ _ _ _ _ hba).
  assert (Hr : [PolyRed.posRed ΠA ρ h hab | Δ ||- tApp wfu⟨ρ⟩ b sdom ≅ tApp wfu⟨ρ⟩ b sdom : (ParamRedTy.codL ΠA)[a .: ρ >> tRel] ≅ (ParamRedTy.codR ΠA)[b .: ρ >> tRel] @ _]).
  { unshelve eapply irrLRConv; [..|eapply ureflRedTm; now symmetry].
    etransitivity; [apply (PolyRed.posRed ΠA ρ h hba)|].
    symmetry; now eapply (PolyRed.posRed ΠA), lreflRedTm. }
  assert (∑ v₀, isNf (tApp wft⟨ρ⟩ a sdom) v₀) as [v₀ Hv] by now eapply hasNf_red.
  assert (∑ w₀, isNf (tApp wfu⟨ρ⟩ b sdom) w₀) as [w₀ Hw] by now eapply hasNf_red.
  unshelve eapply Hcod; [..|tea|tea|]; tea.
  unshelve eapply (eqnf_isNf_app (ctx_sorts Δ) sdom wft⟨ρ⟩ wfu⟨ρ⟩ a b v₀ w₀); tea.
  - now apply escapeTm in Hl as (?&?&?%(SN.(snty_scoped_l))).
  - now apply escapeTm in Hr as (?&?&?%(SN.(snty_scoped_l))).
  - exists t₀⟨ρ⟩ u₀⟨ρ⟩.
    * now eapply isNf_wk, isNf_TermRedWf_red.
    * now eapply isNf_wk, isNf_TermRedWf_red.
    * apply eqnf_ren; [apply wk_inj|tea].
  - intros ->.
    assert (Htab : [Δ |- a ≅ b : (ParamRedTy.domL ΠA)⟨ρ⟩ @ set]) by now escape.
    apply snty_nf in Htab as (r₀&s₀&?&?&?&?&?).
    exists r₀ s₀; eauto.
Qed.

Lemma eqnf_complete_Σ : forall Γ l A A',
  forall ΣA : [Γ ||-Σ< l > A ≅ A'],
  (forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]), eqnf_complete (PolyRed.shpRed ΣA ρ h)) ->
  (forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
     (ha : [PolyRed.shpRed ΣA ρ h | Δ ||- a ≅ b : (ParamRedTy.domL ΣA)⟨ρ⟩ ≅ (ParamRedTy.domR ΣA)⟨ρ⟩ @ _]),
   eqnf_complete (PolyRed.posRed ΣA ρ h ha)) ->
  eqnf_complete (LRSig' ΣA).
Proof.
intros * Hdom Hcod t t₀ u u₀ rt ru ?? Heq; cbn in *.
destruct rt as [[p] pr ? rpfst rpsnd]; cbn in *.
destruct ru as [[q] qr ? rqfst rqsnd]; cbn in *.
assert [|- Γ] by gtyping.
assert (isNf p t₀) by now eapply isNf_TermRedWf_red.
assert (isNf q u₀) by now eapply isNf_TermRedWf_red.
assert (∑ p1₀, isNf (tFst p) p1₀) as [p1₀].
{ replace p with p⟨@wk_id Γ⟩ by now bsimpl.
  now unshelve eapply hasNf_red, rpfst. }
assert (∑ q1₀, isNf (tFst q) q1₀) as [q1₀].
{ replace q with q⟨@wk_id Γ⟩ by now bsimpl.
  now unshelve eapply hasNf_red, rqfst. }
assert (∑ p2₀, isNf (tSnd p) p2₀) as [p2₀].
{ replace p with p⟨@wk_id Γ⟩ by now bsimpl.
  now unshelve eapply hasNf_red, rpsnd. }
assert (∑ q2₀, isNf (tSnd q) q2₀) as [q2₀].
{ replace q with q⟨@wk_id Γ⟩ by now bsimpl.
  now unshelve eapply hasNf_red, rqsnd. }
assert (rpqfst : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]),
  [PolyRed.shpRed ΣA ρ h | Δ ||- tFst p⟨ρ⟩ ≅ tFst q⟨ρ⟩ : (ParamRedTy.domL ΣA)⟨ρ⟩ ≅ (ParamRedTy.domR ΣA)⟨ρ⟩ @ _]).
{ intros; cbn in *.
  eapply Hdom.
  - eapply lrefl, rpfst.
  - eapply lrefl, rqfst.
  - now eapply (isNf_wk (tFst p)).
  - now eapply (isNf_wk (tFst q)).
  - eapply eqnf_ren; [eapply wk_inj|].
    eauto using eqnf_nfeval_fst_compat. }
unshelve econstructor.
+ now exists p.
+ now exists q.
+ exact rpqfst.
+ cbn in *.
  eapply sncmp_convtm; tea.
+ intros; cbn in *.
  eapply Hcod.
  - unshelve (eapply lrefl, irrLREq, rpsnd; reflexivity); tea.
  - unshelve (eapply irrLRConv, lrefl, rqsnd); [tea|].
    pose proof (rB := ΣA.(PolyRed.posRed)).
    transitivity (ParamRedTy.codR ΣA)[tFst q⟨ρ⟩ .: ρ >> tRel].
    * now unshelve (eapply rB, urefl, rpqfst).
    * symmetry. now unshelve (eapply rB, rpqfst).
  - now eapply (isNf_wk (tSnd p)).
  - now eapply (isNf_wk (tSnd q)).
  - eapply eqnf_ren; [eapply wk_inj|].
    eauto using eqnf_nfeval_snd_compat.
Qed.

Lemma eqnf_complete_Id : forall Γ l s A A',
  forall IA : [Γ ||-Id< l > A ≅ A' @ s],
  eqnf_complete (IdRedTy.tyRed IA) -> eqnf_complete (LRId' IA).
Proof.
intros * HA t t₀ u u₀ rt ru ?? Heq; destruct s; cbn in *.
2:{ (* All the inhabitants are related *)
  eapply (irrelRedTmProp (LRId' IA)); tea. }
destruct rt as [nft nft' ??? Hrt], ru as [nfu nfu' ??? Hru]; cbn in *.
assert (isNf nft t₀) by eauto using isNf_TermRedWf_red.
assert (isNf nfu u₀) by eauto using isNf_TermRedWf_red.
assert (whnf nft) by eauto using IdPropEq_whnf.
assert (whnf nfu) by eauto using IdPropEq_whnf.
assert (without_eta nft) by now eapply IdPropEq_without_eta.
assert (without_eta nfu) by now eapply IdPropEq_without_eta.
assert (Hh : same_head nft nfu) by now eapply isNf_eqnf_same_head.
assert [Γ |- nft ≅ nfu : tId set (IdRedTy.tyL IA) (IdRedTy.lhsL IA) (IdRedTy.rhsL IA) @ set].
{ now eapply sncmp_convtm. }
exists nft nfu; tea; cbn in *.
induction Hrt as [A_ ? t_ ?|ne]; cbn in *.
+ assert (Hinv : ∑ B_, ∑ u_, nfu = tRefl set B_ u_).
  { inversion Hh; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
    do 2 eexists; reflexivity. }
  destruct Hinv as (B_&u_&?); subst.
  inversion Hru; subst.
  * constructor; tea.
  * assert (Hne : whne (tRefl set B_ u_)) by eauto using NeNf_whne.
    inversion Hne.
+ assert (whne ne) by now eapply NeNf_whne.
  assert (Hne : whne nfu) by now eapply whne_same_head_whne.
  assert [Γ ||-NeNf nfu ≅ nfu' : IdRedTyPack.outTy (IdRedTy.toPack IA) @ set].
  { inversion Hru; subst; [inversion Hne|tea]. }
  do 2 constructor; cbn in *.
  - eauto using NeNf.tyL.
  - eauto using NeNf.tyL.
  - eapply sncmp_convneu; [eapply (NeNf.conv (s := set))|eapply (NeNf.conv (s := set))|..]; eauto.
Qed.

Lemma eqnf_complete_Squash : forall Γ l A A' (SA : [Γ ||-Squash<l> A ≅ A']), eqnf_complete (LRSquash' SA).
Proof.
intros * t t₀ u u₀ rt ru ?? Heq.
now eapply (irrelRedTmProp (LRSquash' SA)).
Qed.

Lemma eqnf_complete_Box : forall Γ l A A' (BA : [Γ ||-Box<l> A ≅ A']), eqnf_complete (LRBox' BA).
Proof.
intros * t t₀ u u₀ rt ru ?? Heq; cbn in *.
destruct rt as [nft nft' ??? Hrt], ru as [nfu nfu' ??? Hru]; cbn in *.
assert (isNf nft t₀) by eauto using isNf_TermRedWf_red.
assert (isNf nfu u₀) by eauto using isNf_TermRedWf_red.
assert (whnf nft) by eauto using BoxPropEq_whnf.
assert (whnf nfu) by eauto using BoxPropEq_whnf.
assert (without_eta nft) by now eapply BoxPropEq_without_eta.
assert (without_eta nfu) by now eapply BoxPropEq_without_eta.
assert (Hh : same_head nft nfu) by now eapply isNf_eqnf_same_head.
assert [Γ |- nft ≅ nfu : tBox (BoxRedTy.tyL BA) @ set].
{ now eapply sncmp_convtm. }
exists nft nfu; tea; cbn in *.
destruct Hrt as [A_ ? t_ ?|ne]; cbn in *.
+ assert (Hinv : ∑ B_, ∑ u_, nfu = tReturn B_ u_).
  { inversion Hh; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
    do 2 eexists; reflexivity. }
  destruct Hinv as (B_&u_&?); subst.
  inversion Hru; subst.
  * constructor; tea.
    (* The contents are irrelevant, hence always related *)
    now eapply (irrelRedTmProp (BoxRedTy.tyRed BA)).
  * assert (Hne : whne (tReturn B_ u_)) by eauto using NeNf_whne.
    inversion Hne.
+ assert (whne ne) by now eapply NeNf_whne.
  assert (Hne : whne nfu) by now eapply whne_same_head_whne.
  assert [Γ ||-NeNf nfu ≅ nfu' : BoxRedTyPack.outTy (BoxRedTy.toPack BA) @ set].
  { inversion Hru; subst; [inversion Hne|tea]. }
  do 2 constructor; cbn in *.
  - eauto using NeNf.tyL.
  - eauto using NeNf.tyL.
  - eapply sncmp_convneu; [eapply (NeNf.conv (s := set))|eapply (NeNf.conv (s := set))|..]; eauto.
Qed.

Lemma red_eqnf_complete_zero : forall Γ A A' s (rA : [Γ ||-<zero> A ≅ A' @ s]), eqnf_complete rA.
Proof.
intros *.
remember zero as l eqn:Hl; revert Hl.
indLR rA; cbn.
+ intros rA Hl.
  destruct rA; subst l.
  inversion lt.
+ intros rA Hl.
  destruct rA; subst l.
  inversion lt.
+ intros; apply eqnf_complete_Ne.
+ intros; apply eqnf_complete_Π; eauto.
+ intros; apply eqnf_complete_Nat.
+ intros; apply eqnf_complete_Empty.
+ intros; apply eqnf_complete_Σ; auto.
+ intros; apply eqnf_complete_Id; auto.
+ intros; now apply eqnf_complete_Squash.
+ intros; now apply eqnf_complete_Box.
Qed.

Lemma redTy_param_eqn_complete : forall T sdom scod, ((T = fun dom cod => tProd dom sdom cod) + [× T = tSig, sdom = set & scod = set]) ->
  forall Γ A A' (l := zero) (PA : ParamRedTy T Γ l A A' sdom scod),
  (forall (Δ : context) (ρ : Δ ≤ Γ),
   [ |- Δ] ->
   forall A₀ B B₀ : term,
   [Δ ||-< l > B @ sdom] ->
   isNf (ParamRedTy.domL PA)⟨ρ⟩ A₀ -> isNf B B₀ -> eqnf A₀ B₀ -> [Δ ||-< l > (ParamRedTy.domL PA)⟨ρ⟩ ≅ B @ sdom]) ->
  (forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |- Δ]),
   [PolyRed.shpRed PA ρ h | Δ ||- a ≅ b : (ParamRedTy.domL PA)⟨ρ⟩ ≅ (ParamRedTy.domR PA)⟨ρ⟩ @ _] ->
   forall A₀ B B₀ : term,
   [Δ ||-< l > B @ scod] ->
   isNf (ParamRedTy.codL PA)[a .: ρ >> tRel] A₀ ->
   isNf B B₀ -> eqnf A₀ B₀ -> [Δ ||-< l > (ParamRedTy.codL PA)[a .: ρ >> tRel] ≅ B @ scod]) ->
  forall A₀ B B₀ : term,
  [Γ ||-< l > B @ scod] -> isNf A A₀ -> isNf B B₀ -> eqnf A₀ B₀ -> [Γ ||-< l > A ≅ B @ scod].
Proof.
intros T sdom scod HT Γ A A' l ΠA Hdom Hcod A₀ B B₀ rB ?? Heq.
destruct ΠA as [domL domR codL codR]; cbn in *.
assert [Γ |- A :⤳*: T domL codL @ scod] by now destruct redL.
eapply redwfSubst; [|tea].
destruct (redFwd' rB) as [rB' _]; symmetry in rB'.
etransitivity; [|eapply rB'].
destruct (whredtyL rB) as [B' HB]; cbn [tyred_whnf] in *.
assert [|- Γ] by gtyping.
assert (isNf (T domL codL) A₀) by eauto using isNf_TypeRedWf_red.
assert (isNf B' B₀) by eauto using isNf_TypeRedWf_red.
assert (whnf B') by now apply isType_whnf.
assert (without_eta B') by now apply isType_without_eta.
assert (Hh : same_head (T domL codL) B').
{ eapply isNf_eqnf_same_head; destruct HT as [?|[]]; subst; cbn in *; eauto using whnf; constructor. }
assert (Hinv : ∑ domB, ∑ codB, B' = T domB codB); [|clear Hh].
{ destruct HT as [?|[]]; subst; cbn in *; (inversion Hh; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end]).
  all: do 2 eexists; reflexivity. }
destruct Hinv as (domB&codB&?); subst B'.
assert (rT : ParamRedTy T Γ l (T domB codB) B sdom scod).
{ destruct HT as [?|[]]; subst; cbn in *.
  + apply invLRΠ in rB'; apply rB'.
  + apply invLRΣ in rB'; apply rB'. }
enough (HP : PolyRed Γ l domL domB codL codB sdom scod).
{ destruct HT as [?|[]]; subst; cbn in *.
  + now apply Pi.LRPiPoly.
  + apply LRSig', Poly.mkParamRedTy; tea.
    - intros; gtyping.
    - intros; gtyping. }
clear rB rB'; destruct rT as [dom' ? cod' ? [] ??? rPi]; cbn in *.
assert (He : T domB codB = T dom' cod').
{ eapply redtywf_whnf; eauto using whnf. }
assert (domB = dom' × codB = cod') as [].
{ destruct HT as [?|[]]; subst; cbn in *; now injection He. }
subst cod' dom'; clear He.
assert (whnf (T domL codL)).
{ destruct HT as [?|[]]; subst; cbn in *; eauto using whnf. }
assert (Hnf : ∑ domL₀, ∑ codL₀, A₀ = T domL₀ codL₀).
{ assert (Hh : same_head (T domL codL) A₀) by eauto using isNf_whnf_same_head, whnf.
  destruct HT as [?|[]]; subst; cbn in *; (inversion Hh; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end]).
  all: do 2 eexists; reflexivity. }
destruct Hnf as (domL₀&?codL₀&?); subst.
assert (Hnf : ∑ domB₀, ∑ codB₀, B₀ = T domB₀ codB₀).
{ assert (Hh : same_head (T domB codB) B₀) by eauto using isNf_whnf_same_head, whnf.
  destruct HT as [?|[]]; subst; cbn in *; (inversion Hh; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end]).
  all: do 2 eexists; reflexivity. }
destruct Hnf as (domB₀&?codB₀&?); subst.
assert (isNf domL domL₀ × isNf codL codL₀) as [].
{ destruct HT as [?|[]]; subst; cbn in *.
  + now eapply isNf_tProd_inv.
  + now apply isNf_tSig_inv. }
assert (isNf domB domB₀ × isNf codB codB₀) as [].
{ destruct HT as [?|[]]; subst; cbn in *.
  + now eapply isNf_tProd_inv.
  + now apply isNf_tSig_inv. }
assert (rdom : forall (Δ : context) (ρ : Δ ≤ Γ), [ |-[ ta ] Δ] -> [Δ ||-< l > domL⟨ρ⟩ ≅ domB⟨ρ⟩ @ sdom]).
{ intros; eapply Hdom; trivial.
  - now eapply lrefl, rPi.
  - now apply isNf_wk.
  - now apply isNf_wk.
  - apply eqnf_ren; [apply wk0_inj|].
    unfold eqnf in Heq; simpl in Heq; destruct HT as [?|[]]; subst; cbn in *; now injection Heq. }
unshelve econstructor.
+ exact rdom.
+ intros ? a b ?? rab.
  destruct rPi as [rdomB rcodB].
  assert (rba : [rdom _ _ _ | Δ ||- b ≅ a : (domL)⟨ρ⟩ ≅ (domB)⟨ρ⟩ @ _]) by now symmetry.
  assert (rB : [Δ ||-< l > codB[b .: ρ >> tRel] @ scod]).
  { eapply symLR in rab.
    unshelve eapply lrefl, rcodB, irrLREq, rab; trivial. }
  assert (∑ v₀, isNf codL[a .: ρ >> tRel] v₀) as [v₀ Hnfv].
  { destruct polyRed as [rdomL rcodL].
    unshelve eapply hasNf_redty, rcodL, irrLREq, rab; trivial. }

  assert (∑ w₀, isNf codB[b .: ρ >> tRel] w₀) as [w₀ Hnfw].
  { eapply hasNf_redty, rB. }

  assert (Heqcod : eqnf codL₀ codB₀).
  { unfold eqnf in Heq; cbn in Heq; destruct HT as [?|[]]; subst; cbn in *; now injection Heq. }

  assert (Htab : [Δ |- a ≅ b : domL⟨ρ⟩ @ sdom]) by now escape.
  assert (Heqarg : sdom = set -> eqNf a b).
  { intros ->; apply snty_nf in Htab as (r₀&s₀&?&?&?&?&?).
    exists r₀ s₀; eauto. }
  assert (sscoped (sdom :: ctx_sorts Γ) set codL).
  { eapply (SN.(snty_scoped_ty_l) (Γ,, domL @ sdom)), escapeEq, (instKripkeFam _ (PolyRed.posRed polyRed)). }
  assert (sscoped (sdom :: ctx_sorts Γ) set codB).
  { eapply (SN.(snty_scoped_ty_l) (Γ,, domB @ sdom)), escapeEq, (instKripkeFam _ rcodB). }
  eapply Hcod.
  - eapply irrLREq; [|tea]; reflexivity.
  - eapply rB.
  - tea.
  - tea.
  - pose (ρ' := wk_up sdom domL ρ).
    assert (Hsc : forall t, sscoped (sdom :: ctx_sorts Γ) set t -> sscoped (sdom :: ctx_sorts Δ) set t⟨ρ'⟩).
    { intros; now apply (sscoped_wk (Γ := Γ,, domL @ sdom) (Δ := Δ,, domL⟨ρ⟩ @ sdom)). }
    eapply (eqnf_nfeval_subst_compat (ctx_sorts Δ) sdom codL⟨ρ'⟩ codL₀⟨ρ'⟩ codB⟨ρ'⟩ codB₀⟨ρ'⟩ a b); eauto using isNf_wk, eqnf_ren, wk0_inj.
    * now eapply SN.(snty_scoped_l).
    * symmetry in Htab; now eapply SN.(snty_scoped_l).
    * unfold ρ'; rewrite <- (subst1_ren_wk_up (s := sdom) (A := domL)) with ρ; tea.
    * unfold ρ'; rewrite <- (subst1_ren_wk_up (s := sdom) (A := domL)) with ρ; tea.
Unshelve.
all: tea.
Qed.

Lemma redTy_prod_eqn_complete : forall Γ A A' (l := zero) sdom scod (ΠA : [Γ ||-Π< l > A ≅ A' @ sdom, scod]),
  (forall (Δ : context) (ρ : Δ ≤ Γ),
   [ |- Δ] ->
   forall A₀ B B₀ : term,
   [Δ ||-< l > B @ sdom] ->
   isNf (ParamRedTy.domL ΠA)⟨ρ⟩ A₀ -> isNf B B₀ -> eqnf A₀ B₀ -> [Δ ||-< l > (ParamRedTy.domL ΠA)⟨ρ⟩ ≅ B @ sdom]) ->
  (forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |- Δ]),
   [PolyRed.shpRed ΠA ρ h | Δ ||- a ≅ b : (ParamRedTy.domL ΠA)⟨ρ⟩ ≅ (ParamRedTy.domR ΠA)⟨ρ⟩ @ _] ->
   forall A₀ B B₀ : term,
   [Δ ||-< l > B @ scod] ->
   isNf (ParamRedTy.codL ΠA)[a .: ρ >> tRel] A₀ ->
   isNf B B₀ -> eqnf A₀ B₀ -> [Δ ||-< l > (ParamRedTy.codL ΠA)[a .: ρ >> tRel] ≅ B @ scod]) ->
  forall A₀ B B₀ : term,
  [Γ ||-< l > B @ scod] -> isNf A A₀ -> isNf B B₀ -> eqnf A₀ B₀ -> [Γ ||-< l > A ≅ B @ scod].
Proof.
intros Γ A A' l sdom scod ΠA; apply (redTy_param_eqn_complete (fun dom cod => tProd dom sdom cod)); eauto.
Qed.

Lemma redTy_sig_eqn_complete : forall Γ A A' (l := zero) (ΠA : [Γ ||-Σ< l > A ≅ A']),
  (forall (Δ : context) (ρ : Δ ≤ Γ),
   [ |- Δ] ->
   forall A₀ B B₀ : term,
   [Δ ||-< l > B @ set] ->
   isNf (ParamRedTy.domL ΠA)⟨ρ⟩ A₀ -> isNf B B₀ -> eqnf A₀ B₀ -> [Δ ||-< l > (ParamRedTy.domL ΠA)⟨ρ⟩ ≅ B @ set]) ->
  (forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |- Δ]),
   [PolyRed.shpRed ΠA ρ h | Δ ||- a ≅ b : (ParamRedTy.domL ΠA)⟨ρ⟩ ≅ (ParamRedTy.domR ΠA)⟨ρ⟩ @ _] ->
   forall A₀ B B₀ : term,
   [Δ ||-< l > B @ set] ->
   isNf (ParamRedTy.codL ΠA)[a .: ρ >> tRel] A₀ ->
   isNf B B₀ -> eqnf A₀ B₀ -> [Δ ||-< l > (ParamRedTy.codL ΠA)[a .: ρ >> tRel] ≅ B @ set]) ->
  forall A₀ B B₀ : term,
  [Γ ||-< l > B @ set] -> isNf A A₀ -> isNf B B₀ -> eqnf A₀ B₀ -> [Γ ||-< l > A ≅ B @ set].
Proof.
apply redTy_param_eqn_complete; right; now split.
Qed.

Lemma redTy_eqn_complete_zero : forall Γ A A' A₀ B B₀ s
  (rA : [Γ ||-<zero> A ≅ A' @ s]) (rB : [Γ ||-<zero> B ≅ B @ s]),
  isNf A A₀ -> isNf B B₀ ->
  eqnf A₀ B₀ -> [Γ ||-<zero> A ≅ B @ s].
Proof.
intros Γ A A' A₀ B B₀ s rA.
remember zero as l eqn:Hl; revert A₀ B B₀ Hl.
indLR rA; cbn in *.
+ intros [? Hlt] A₀ B B₀ Hl; subst l.
  inversion Hlt.
+ intros [? Hlt] A₀ B B₀ Hl; subst l.
  inversion Hlt.
+ intros s rA A₀ B B₀ Hl rB ?? Heq; destruct rA as [whA].
  apply LRne_.
  assert (Hr := whredty_conv rB).
  destruct (whredtyL rB) as [B' HB Hty]; cbn [tyred_whnf] in *.
  exists whA B'; tea.
  assert (isNf whA A₀) by eauto using isNf_TypeRedWf_red.
  assert (isNf B' B₀) by eauto using isNf_TypeRedWf_red.
  assert (whne whA) by now eapply convneu_whne.
  assert (whnf B') by now apply isType_whnf.
  assert (without_eta B') by now apply isType_without_eta.
  assert (same_head whA B').
  { eapply isNf_eqnf_same_head; eauto using whnf, whne_without_eta. }
  assert (Hne : whne B') by now eapply whne_same_head_whne.
  assert (Hinv : invLRTyEqL rB (@NeType _ Hne)) by now eapply invLREqL, redtywf_red.
  destruct s; cbn in Hinv; destruct Hinv as (rne&?&?); subst.
  all: eapply sncmp_convneu; [| apply neRedTy.eq | tea | tea | exact Heq]; eassumption.
+ intros sdom scod ΠA Hdom Hcod A₀ B B₀ Hl rB ?? Heq; subst l.
  eapply redTy_prod_eqn_complete; tea.
  - intros; eapply Hdom; tea; reflexivity.
  - intros; eapply Hcod; tea; reflexivity.
+ intros [] **.
  destruct (redFwd' rB) as [rB' _]; symmetry in rB'.
  destruct (whredtyL rB) as [B' HB]; cbn [tyred_whnf] in *.
  symmetry; eapply redwfSubst; [|tea].
  apply LRNat_; constructor; tea.
  assert (isNf tNat A₀) by eauto using isNf_TypeRedWf_red.
  assert (isNf B' B₀) by eauto using isNf_TypeRedWf_red.
  assert (whnf B') by now apply isType_whnf.
  assert (without_eta B') by now apply isType_without_eta.
  assert (Hh : same_head tNat B').
  { eapply isNf_eqnf_same_head; eauto using whnf; constructor. }
  assert (B' = tNat); [|subst].
  { inversion Hh; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end]; reflexivity. }
  apply redtywf_refl; gtyping.
+ intros s [] **.
  destruct (redFwd' rB) as [rB' _]; symmetry in rB'.
  destruct (whredtyL rB) as [B' HB]; cbn [tyred_whnf] in *.
  symmetry; eapply redwfSubst; [|tea].
  apply LREmpty_; constructor; tea.
  assert (isNf (tEmpty s) A₀) by eauto using isNf_TypeRedWf_red.
  assert (isNf B' B₀) by eauto using isNf_TypeRedWf_red.
  assert (whnf B') by now apply isType_whnf.
  assert (without_eta B') by now apply isType_without_eta.
  assert (Hh : same_head (tEmpty s) B').
  { eapply isNf_eqnf_same_head; eauto using whnf; constructor. }
  assert (B' = tEmpty s); [|subst].
  { inversion Hh; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end]; reflexivity. }
  apply redtywf_refl; gtyping.
+ intros ΣA Hdom Hcod A₀ B B₀ Hl rB ?? Heq; subst l.
  eapply redTy_sig_eqn_complete; tea.
  - intros; eapply Hdom; tea; reflexivity.
  - intros; eapply Hcod; tea; reflexivity.
+ intros s [tyL ? lhsL ? rhsL ?]; cbn; intros IHA ???? rB ?? Heq; subst l.
  destruct (redFwd' rB) as [rB' _]; symmetry in rB'.
  destruct (whredtyL rB) as [B' HB]; cbn [tyred_whnf] in *.
  assert (isNf (tId s tyL lhsL rhsL) A₀) by eauto using isNf_TypeRedWf_red.
  assert (isNf B' B₀) by eauto using isNf_TypeRedWf_red.
  assert (whnf B') by now apply isType_whnf.
  assert (without_eta B') by now apply isType_without_eta.
  assert (Hh : same_head (tId s tyL lhsL rhsL) B').
  { eapply isNf_eqnf_same_head; eauto using whnf, whne_without_eta; constructor. }
  assert (∑ tyB, ∑ lhsB, ∑ rhsB, B' = tId s tyB lhsB rhsB) as (tyB&lhsB&rhsB&?); [|subst].
  { inversion Hh; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
    do 3 eexists; reflexivity. }
  eapply redSubst, tyr_wf_red; [|tea].
  symmetry; eapply redSubst, tyr_wf_red; [|tea]; symmetry.
  apply invLRId in rB'; destruct rB' as [tyB' ? lhsB' ? rhsB' ?].
  assert (Hinv : tId s tyB lhsB rhsB = tId s tyB' lhsB' rhsB').
  { eapply redtywf_whnf; eauto using whnf. }
  injection Hinv; intros; subst tyB' lhsB' rhsB'; clear Hinv.

  assert (Hnf : ∑ tyL₀, ∑ lhsL₀, ∑ rhsL₀, A₀ = tId s tyL₀ lhsL₀ rhsL₀).
  { assert (Hh' : same_head (tId s tyL lhsL rhsL) A₀) by eauto using isNf_whnf_same_head, whnf.
    inversion Hh'; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
    all: do 3 eexists; reflexivity. }
  destruct Hnf as (tyL₀&lhsL₀&rhsL₀&?); subst.

  assert (Hnf : ∑ tyB₀, ∑ lhsB₀, ∑ rhsB₀, B₀ = tId s tyB₀ lhsB₀ rhsB₀).
  { assert (Hh' : same_head (tId s tyB lhsB rhsB) B₀) by eauto using isNf_whnf_same_head, whnf.
    inversion Hh'; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
    all: do 3 eexists; reflexivity. }
  destruct Hnf as (tyB₀&lhsB₀&rhsB₀&?); subst.

  repeat match goal with [ H : isNf _ _ |- _ ] => apply isNf_tId_inv in H; destruct H as (?&?&?) end.

  assert (rtyB : [Γ ||-<zero> tyL ≅ tyB @ set]).
  { eapply IHA; tea; try reflexivity.
    - now eapply lrefl.
    - unfold eqnf in Heq; cbn in Heq; now injection Heq. }
  unshelve eapply IdRed.
  - exact rtyB.
  - eapply red_eqnf_complete_zero; tea.
    * eapply lrefl, irrLREq; [|tea]; reflexivity.
    * eapply symLR, lrefl, irrLREq; [|tea]; reflexivity.
    * unfold eqnf in Heq; cbn in Heq; now injection Heq.
  - eapply red_eqnf_complete_zero; tea.
    * eapply lrefl, irrLREq; [|tea]; reflexivity.
    * eapply symLR, lrefl, irrLREq; [|tea]; reflexivity.
    * unfold eqnf in Heq; cbn in Heq; now injection Heq.
+ intros [tyL]; cbn; intros IHA ???? rB ?? Heq; subst l.
  destruct (redFwd' rB) as [rB' _]; symmetry in rB'.
  destruct (whredtyL rB) as [B' HB]; cbn [tyred_whnf] in *.
  assert (isNf (tSquash tyL) A₀) by eauto using isNf_TypeRedWf_red.
  assert (isNf B' B₀) by eauto using isNf_TypeRedWf_red.
  assert (whnf B') by now apply isType_whnf.
  assert (without_eta B') by now apply isType_without_eta.
  assert (Hh : same_head (tSquash tyL) B').
  { eapply isNf_eqnf_same_head; eauto using whnf, whne_without_eta; constructor. }
  assert (∑ tyB, B' = tSquash tyB) as (tyB&?); [|subst].
  { inversion Hh; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
    eexists; reflexivity. }
  eapply redSubst, tyr_wf_red; [|tea].
  symmetry; eapply redSubst, tyr_wf_red; [|tea]; symmetry.
  apply invLRSquash in rB'; destruct rB' as [tyB'].
  assert (Hinv : tSquash tyB = tSquash tyB').
  { eapply redtywf_whnf; eauto using whnf. }
  injection Hinv; intros; subst tyB'; clear Hinv.

  assert (Hnf : ∑ tyL₀, A₀ = tSquash tyL₀).
  { assert (Hh' : same_head (tSquash tyL) A₀) by eauto using isNf_whnf_same_head, whnf.
    inversion Hh'; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
    eexists; reflexivity. }
  destruct Hnf as (tyL₀&?); subst.

  assert (Hnf : ∑ tyB₀, B₀ = tSquash tyB₀).
  { assert (Hh' : same_head (tSquash tyB) B₀) by eauto using isNf_whnf_same_head, whnf.
    inversion Hh'; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
    eexists; reflexivity. }
  destruct Hnf as (tyB₀&?); subst.

  repeat match goal with [ H : isNf (tSquash _) _ |- _ ] => apply isNf_tSquash_inv in H end.

  apply SquashRed.
  eapply IHA; tea; try reflexivity.
  - now eapply lrefl.
  - unfold eqnf in Heq; cbn in Heq; now injection Heq.
+ intros [tyL]; cbn; intros IHA ???? rB ?? Heq; subst l.
  destruct (redFwd' rB) as [rB' _]; symmetry in rB'.
  destruct (whredtyL rB) as [B' HB]; cbn [tyred_whnf] in *.
  assert (isNf (tBox tyL) A₀) by eauto using isNf_TypeRedWf_red.
  assert (isNf B' B₀) by eauto using isNf_TypeRedWf_red.
  assert (whnf B') by now apply isType_whnf.
  assert (without_eta B') by now apply isType_without_eta.
  assert (Hh : same_head (tBox tyL) B').
  { eapply isNf_eqnf_same_head; eauto using whnf, whne_without_eta; constructor. }
  assert (∑ tyB, B' = tBox tyB) as (tyB&?); [|subst].
  { inversion Hh; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
    eexists; reflexivity. }
  eapply redSubst, tyr_wf_red; [|tea].
  symmetry; eapply redSubst, tyr_wf_red; [|tea]; symmetry.
  apply invLRBox in rB'; destruct rB' as [tyB'].
  assert (Hinv : tBox tyB = tBox tyB').
  { eapply redtywf_whnf; eauto using whnf. }
  injection Hinv; intros; subst tyB'; clear Hinv.

  assert (Hnf : ∑ tyL₀, A₀ = tBox tyL₀).
  { assert (Hh' : same_head (tBox tyL) A₀) by eauto using isNf_whnf_same_head, whnf.
    inversion Hh'; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
    eexists; reflexivity. }
  destruct Hnf as (tyL₀&?); subst.

  assert (Hnf : ∑ tyB₀, B₀ = tBox tyB₀).
  { assert (Hh' : same_head (tBox tyB) B₀) by eauto using isNf_whnf_same_head, whnf.
    inversion Hh'; subst; [|match goal with [ H : whne _ |- _ ] => now inversion H end].
    eexists; reflexivity. }
  destruct Hnf as (tyB₀&?); subst.

  repeat match goal with [ H : isNf (tBox _) _ |- _ ] => apply isNf_tBox_inv in H end.

  apply BoxRed.
  eapply IHA; tea; try reflexivity.
  - now eapply lrefl.
  - unfold eqnf in Heq; cbn in Heq; now injection Heq.
Qed.

Lemma red_eqnf_complete_one : forall Γ A A' s (rA : [Γ ||-<one> A ≅ A' @ s]), eqnf_complete rA.
Proof.
intros *.
remember one as l eqn:Hl; revert Hl.
indLR rA; cbn.
+ intros * ? X X₀ Y Y₀ HX HY ?? Heq; subst l.
  destruct HX as [HX], HY as [HY]; cbn in *.
  exists HX HY.
  - destruct HX as [], HY as []; cbn in *.
    eapply sncmp_convtm; eauto using isNf_TermRedWf_red, tmr_wf_r.
  - destruct h as [l Hlt]; cbn in *; inversion Hlt; subst.
    eapply redTy_eqn_complete_zero; tea.
+ intros * ? X X₀ Y Y₀ HX HY ?? Heq; subst l.
  destruct HX as [HX], HY as [HY]; cbn in *.
  exists HX HY.
  - destruct HX as [], HY as []; cbn in *.
    eapply sncmp_convtm; eauto using isNf_TermRedWf_red, tmr_wf_r.
  - destruct h as [l Hlt]; cbn in *; inversion Hlt; subst.
    eapply redTy_eqn_complete_zero; tea.
+ intros; apply eqnf_complete_Ne.
+ intros; apply eqnf_complete_Π; eauto.
+ intros; apply eqnf_complete_Nat.
+ intros; apply eqnf_complete_Empty.
+ intros; apply eqnf_complete_Σ; auto.
+ intros; apply eqnf_complete_Id; auto.
+ intros; now apply eqnf_complete_Squash.
+ intros; now apply eqnf_complete_Box.
Qed.

Lemma red_eqnf_complete : forall Γ l A A' s (rA : [Γ ||-<l> A ≅ A' @ s]), eqnf_complete rA.
Proof.
intros; destruct l.
+ apply red_eqnf_complete_zero.
+ apply red_eqnf_complete_one.
Qed.

End EquationalCompleteness.
