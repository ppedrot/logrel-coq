(** * LogRel.Syntax.Erasure: erasure of annotations, irrelevant arguments and η-expansions. *)
From Coq Require Import ssrbool.
From LogRel.AutoSubst Require Import core unscoped Ast Extra.
From LogRel Require Import AutoSubst.Extra Utils.
From LogRel.Syntax Require Import BasicAst Closed Computation.

(** Lossy equality on normal forms *)

Scheme Equality for term.

Lemma term_beq_spec : forall t u, reflect (t = u) (term_beq t u).
Proof.
intros; remember (term_beq t u) as b eqn:Hb; symmetry in Hb; destruct b; constructor.
+ now apply internal_term_dec_bl.
+ intros ?%internal_term_dec_lb; congruence.
Qed.

Lemma term_beq_eq : forall t u, term_beq t u -> t = u.
Proof.
intros; destruct (term_beq_spec t u); tea; discriminate.
Qed.

Lemma term_eq_beq : forall t u, t = u -> term_beq t u.
Proof.
intros; destruct (term_beq_spec t u); tea; congruence.
Qed.

Lemma term_beq_ren : forall t u ρ, term_beq t u -> term_beq t⟨ρ⟩ u⟨ρ⟩.
Proof.
intros; apply term_eq_beq; apply term_beq_eq in H; congruence.
Qed.

Fixpoint noccurn (n : nat) (t : term) : bool :=
match t with
| tRel m => negb (Nat.eqb m n)
| tSort _ | tNat | tZero | tEmpty _ => true
| tProd A B => (noccurn n A) && (noccurn (S n) B)
| tLambda A t => (noccurn n A) && (noccurn (S n) t)
| tApp t u => noccurn n t && noccurn n u
| tSucc t => noccurn n t
| tNatElim P hz hs t => noccurn (S n) P && noccurn n hz && noccurn n hs && noccurn n t
| tEmptyElim _ P t => noccurn (S n) P && noccurn n t
| tSig A B => (noccurn n A) && (noccurn (S n) B)
| tPair A B a b => noccurn n A && noccurn (S n) B && noccurn n a && noccurn n b
| tFst t => noccurn n t
| tSnd t => noccurn n t
| tId _ A t u => noccurn n A && noccurn n t && noccurn n u
| tRefl _ A t => noccurn n A && noccurn n t
| tIdElim A x P hr y t => noccurn n A && noccurn n x && noccurn (S (S n)) P && noccurn n hr && noccurn n y && noccurn n t
| tTransport A x P hr y t => noccurn n A && noccurn n x && noccurn (S n) P && noccurn n hr && noccurn n y && noccurn n t
| tQuote A t => noccurn n A && noccurn n t
| tInject A t u e => noccurn n A && noccurn n t && noccurn n u && noccurn n e
end.

Lemma noccurn_ren_id : forall n t ρ, (forall m, m <> n -> ρ m = m) -> noccurn n t -> t⟨ρ⟩ = t.
Proof.
assert (Hup : forall n ρ, (forall m, m <> n -> ρ m = m) -> (forall m : nat, m <> S n -> upRen_term_term ρ m = m)).
{ intros n ρ Hρ m Hm.
  destruct m as [|m]; compute; [reflexivity|f_equal; apply Hρ; Lia.lia]. }
intros n t; revert n; induction t; cbn in *; intros.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: repeat match goal with H : _ |- _ => erewrite H end; eauto.
intros ?%PeanoNat.Nat.eqb_eq; rewrite H1 in H0; cbn in *; eauto.
Qed.

Lemma noccurn_subst_id : forall n t σ, (forall m, m <> n -> σ m = tRel m) -> noccurn n t -> t[σ] = t.
Proof.
assert (Hup : forall n σ, (forall m, m <> n -> σ m = tRel m) -> (forall m : nat, m <> S n -> up_term_term σ m = tRel m)).
{ intros n σ Hσ m Hm.
  destruct m as [|m]; [reflexivity|].
  cbn; unfold funcomp; rewrite Hσ by Lia.lia.
  reflexivity. }
intros n t; revert n; induction t; cbn in *; intros.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: repeat match goal with H : _ |- _ => erewrite H end; eauto.
intros ?%PeanoNat.Nat.eqb_eq; rewrite H1 in H0; cbn in *; eauto.
Qed.

Lemma noccur_ren : forall n t ρ, ren_inj ρ -> noccurn n t = noccurn (ρ n) t⟨ρ⟩.
Proof.
intros n t; revert n; induction t; cbn in *; intros k ρ Hρ.
all: repeat match goal with |- _ && _ = _ && _ => f_equal end.
all: try replace (S (S (ρ k))) with (upRen_term_term (upRen_term_term ρ) (S (S k))) by reflexivity.
all: try replace (S (ρ k)) with (upRen_term_term ρ (S k)) by reflexivity.
all: eauto using upRen_term_term_inj.
+ f_equal; apply Bool.eq_true_iff_eq; split.
  - intros ?%PeanoNat.Nat.eqb_eq; subst; apply PeanoNat.Nat.eqb_eq; eauto.
  - intros ?%PeanoNat.Nat.eqb_eq%Hρ%PeanoNat.Nat.eqb_eq; eauto.
Qed.

Lemma noccurn_ren_rev : forall n t ρ, ρ n = n -> noccurn (ρ n) t⟨ρ⟩ -> noccurn n t.
Proof.
intros n t; revert n; induction t; cbn in *; intros k ρ Hρ Ht.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: repeat (apply andb_true_intro; split); unfold is_true in *.
all: try match goal with
| |- true = true => reflexivity
| H : forall (n : nat) (ρ : nat -> nat), _ |- noccurn (S (S ?k)) _ = true => eapply (H (S (S k)) (upRen_term_term (upRen_term_term ρ))); [|tea]; compute; congruence
| H : forall (n : nat) (ρ : nat -> nat), _ |- noccurn (S ?k) _ = true => eapply (H (S k) (upRen_term_term ρ)); [|tea]; compute; congruence
| H : forall (n : nat) (ρ : nat -> nat), _ |- noccurn ?k _ = true => eapply (H k ρ); [|tea]; compute; congruence
end.
+ eapply contraNN; [|tea].
  intros ?%PeanoNat.Nat.eqb_eq; subst; now apply PeanoNat.Nat.eqb_eq.
Qed.

Lemma noccurn_ren_ignore : forall n t ρ,
  (forall m, ρ m <> n) -> noccurn n t⟨ρ⟩ = true.
Proof.
assert (Hup : forall n ρ, (forall m, ρ m <> n) -> (forall m : nat, upRen_term_term ρ m <> S n)).
{ intros n ρ Hρ []; compute; [Lia.lia|].
  intros [=]; now eelim Hρ. }
intros n t; revert n; induction t; cbn in *; intros k ρ Hρ.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: repeat (apply andb_true_intro; split); f_equal; eauto.
apply negbT; apply PeanoNat.Nat.eqb_neq, Hρ.
Qed.

Lemma noccurn_shift_ignore : forall t, noccurn 0 t⟨↑⟩ = true.
Proof.
intros; apply noccurn_ren_ignore.
intros; compute; Lia.lia.
Qed.

Definition get_eta_fun t := match t with
| tApp t (tRel 0) =>
  if noccurn 0 t then Some t[U..] else None
| _ => None
end.

Definition get_eta_pair a b := match a with
| tFst a =>
  match b with
  | tSnd b => if term_beq a b then Some a else None
  | _ => None
  end
| _ => None
end.

Fixpoint erase (t : term) := match t with
| tRel _ | tSort _ | tNat | tZero | tEmpty _ => t
| tProd A B => tProd (erase A) (erase B)
| tSig A B => tSig (erase A) (erase B)
| tLambda A t =>
  let t := erase t in
  match get_eta_fun t with
  | None => tLambda U t
  | Some n => n
  end
| tApp t u => tApp (erase t) (erase u)
| tSucc t => tSucc (erase t)
| tNatElim P hz hs t => tNatElim (erase P) (erase hz) (erase hs) (erase t)
| tEmptyElim s P t =>
  match s with
  | set => tEmptyElim set (erase P) (erase t)
  | prop => tEmptyElim prop (erase P) U
  end
| tPair A B a b =>
  let a := erase a in
  let b := erase b in
  match get_eta_pair a b with
  | None => tPair U U a b
  | Some n => n
  end
| tFst t => tFst (erase t)
| tSnd t => tSnd (erase t)
| tId s A t u => tId s (erase A) (erase t) (erase u)
| tRefl s A t => tRefl s (erase A) (erase t)
| tIdElim A x P hr y t => tIdElim (erase A) (erase x) (erase P) (erase hr) (erase y) (erase t)
| tTransport A x P hr y _ => tTransport (erase A) (erase x) (erase P) (erase hr) (erase y) U
| tQuote A t => tQuote (erase A) (erase t)
| tInject A t u e => tInject (erase A) (erase t) (erase u) (erase e)
end.

Definition eqnf t u := erase t = erase u.

Inductive eta_fun_spec : term -> option term -> Set :=
| eta_fun_none : forall t, get_eta_fun t = None -> eta_fun_spec t None
| eta_fun_some : forall t, eta_fun_spec (tApp t⟨↑⟩ (tRel 0)) (Some t).

Inductive eta_pair_spec : term -> term -> option term -> Set :=
| eta_pair_none : forall t u, get_eta_pair t u = None -> eta_pair_spec t u None
| eta_pair_some : forall t, eta_pair_spec (tFst t) (tSnd t) (Some t).

Lemma eta_fun_intro : forall t, eta_fun_spec t (get_eta_fun t).
Proof.
intros t.
remember (get_eta_fun t) as o eqn:Ho; symmetry in Ho; rewrite <- Ho.
destruct t; cbn; try now apply eta_fun_none.
destruct t2; cbn; try now apply eta_fun_none.
destruct n; cbn; try now apply eta_fun_none.
remember (noccurn 0 t1) as b eqn:Hb; destruct b.
+ assert (Hrw : t1 = (t1[U..])⟨↑⟩).
  { asimpl; symmetry; eapply noccurn_subst_id; [|now symmetry].
    intros [|] ?; [Lia.lia|reflexivity]. }
  set (t' := t1[U..]); rewrite Hrw; constructor.
+ apply eta_fun_none; cbn.
  now rewrite <- Hb.
Qed.

Lemma eta_pair_intro : forall t u, eta_pair_spec t u (get_eta_pair t u).
Proof.
intros t u.
remember (get_eta_pair t u) as o eqn:Ho; symmetry in Ho; rewrite <- Ho.
destruct t; cbn; try now apply eta_pair_none.
destruct u; cbn; try now apply eta_pair_none.
edestruct (term_beq_spec t u).
+ subst; now constructor.
+ constructor; cbn in *.
  edestruct (term_beq_spec t u); congruence.
Qed.

#[local]
Lemma closedn_shift : forall m t, is_closedn (S m) t⟨↑⟩ = is_closedn m t.
Proof.
intros; remember (is_closedn m t) as b eqn:Ht; symmetry in Ht; destruct b.
+ eapply closedn_ren; [|tea].
  intros []; compute; Lia.lia.
+ eapply contraFF; [|tea]; clear.
  intros H; eapply closedn_ren_rev; [|tea].
  intros []; compute; Lia.lia.
Qed.

Lemma get_eta_fun_ren_None : forall t ρ,
   get_eta_fun t = None -> get_eta_fun t⟨upRen_term_term ρ⟩ = None.
Proof.
intros [] ρ **; cbn in *; try reflexivity.
destruct t0; cbn in *; try reflexivity.
destruct n; cbn; [|reflexivity].
remember (noccurn 0 t) as b eqn:Hb; symmetry in Hb; destruct b.
+ exfalso; congruence.
+ change 0 with (upRen_term_term ρ 0).
  replace (noccurn (upRen_term_term ρ 0) t⟨upRen_term_term ρ⟩) with false; [trivial|].
  symmetry; eapply contraFF; [|tea].
  apply noccurn_ren_rev; reflexivity.
Qed.

Lemma get_eta_pair_ren_None : forall t u ρ, ren_inj ρ ->
   get_eta_pair t u = None -> get_eta_pair t⟨ρ⟩ u⟨ρ⟩ = None.
Proof.
intros [] [] ρ **; cbn in *; try reflexivity.
remember (term_beq t t0) as b eqn:Hb; symmetry in Hb; destruct b.
+ exfalso; congruence.
+ enough (Hrw : term_beq t⟨ρ⟩ t0⟨ρ⟩ = false) by now rewrite Hrw.
  revert Hb; apply contraFF.
  intros ?%term_beq_eq%ren_inj_inv; tea.
  now apply term_eq_beq.
Qed.

Lemma erase_ren : forall t ρ, ren_inj ρ -> (erase t)⟨ρ⟩ = erase t⟨ρ⟩.
Proof.
induction t; intros ρ Hρ; cbn.
all: try match goal with s : sort |- _ => destruct s; cbn in * end.
all: repeat match goal with H : forall (ρ : nat -> nat), _ |- _ => rewrite H end; eauto using  upRen_term_term_inj.
+ remember (erase t2) as u.
  destruct (eta_fun_intro u); cbn.
  - eapply get_eta_fun_ren_None in e.
    rewrite <- IHt2; [|now apply upRen_term_term_inj].
    now rewrite e.
  - rewrite <- IHt2; [|now apply upRen_term_term_inj]; cbn.
    replace t⟨↑⟩⟨upRen_term_term ρ⟩ with t⟨ρ⟩⟨↑⟩ by now asimpl.
    rewrite noccurn_shift_ignore.
    asimpl; now apply rinstInst'_term.
+ remember (erase t3) as u; remember (erase t4) as v.
  destruct (eta_pair_intro u v); cbn.
  - eapply get_eta_pair_ren_None in e; [|tea].
    rewrite <- IHt3, <- IHt4, e; now tea.
  - rewrite <- IHt3, <- IHt4; tea; cbn.
    now rewrite term_eq_beq.
Qed.

Lemma erase_idempotent : forall t, erase (erase t) = erase t.
Proof.
induction t; cbn in *.
all: try match goal with s : sort |- _ => destruct s; cbn in * end.
all: cbn in *; f_equal; eauto.
+ remember (erase t2) as t₀; destruct (eta_fun_intro t₀).
  - cbn; rewrite IHt2, e; reflexivity.
  - cbn in *; injection IHt2; intros Hrw.
    rewrite <- erase_ren in Hrw; [|apply shift_inj].
    eapply ren_inj_inv; [apply shift_inj|tea].
+ remember (erase t3) as a₀; remember (erase t4) as b₀.
  destruct (eta_pair_intro a₀ b₀).
  - cbn; rewrite IHt3, IHt4, e; reflexivity.
  - cbn in *; injection IHt3; auto.
Qed.

Lemma erase_subst : forall t σ, erase (t[σ]) = erase ((erase t)[fun n => erase (σ n)]).
Proof.
assert (Hup : forall σ (n : nat), erase (up_term_term σ n) = up_term_term (fun n : nat => erase (σ n)) n).
{ intros σ []; cbn; eauto.
  symmetry; apply erase_ren, shift_inj. }
induction t; intros; cbn in *; try now (f_equal; eauto).
all: try match goal with s : sort |- _ => destruct s; cbn in * end.
+ destruct n; cbn; now rewrite erase_idempotent.
+ f_equal; eauto.
  etransitivity; [eauto|].
  f_equal; now apply ext_term.
+ remember (erase t2) as t₀.
  destruct (eta_fun_intro t₀).
  - cbn; rewrite IHt2.
    replace (t[fun n : nat => erase (up_term_term σ n)]) with (t[up_term_term (fun n : nat => erase (σ n))]); [reflexivity|].
    apply ext_term.
    intros []; eauto.
  - cbn in *; rewrite IHt2; cbn.
    assert (Hrw : t⟨↑⟩[fun n : nat => erase (up_term_term σ n)] = t[fun n : nat => erase (σ n)]⟨↑⟩).
    { asimpl; apply ext_term.
      intros []; cbn; unfold funcomp.
      - rewrite erase_ren; [eauto|apply shift_inj].
      - rewrite erase_ren; [eauto|apply shift_inj]. }
    rewrite Hrw, <- erase_ren, noccurn_shift_ignore; [|apply shift_inj].
    now asimpl.
+ f_equal; eauto.
  etransitivity; [eapply IHt1|].
  f_equal; now apply ext_term.
+ f_equal; eauto.
  etransitivity; [eapply IHt1|].
  f_equal; now apply ext_term.
+ f_equal; eauto.
  etransitivity; [eapply IHt1|].
  f_equal; now apply ext_term.
+ f_equal; eauto.
  etransitivity; [eapply IHt2|].
  f_equal; now apply ext_term.
+ remember (erase t3) as a₀.
  remember (erase t4) as b₀.
  destruct (eta_pair_intro a₀ b₀); cbn.
  - rewrite IHt3, IHt4; reflexivity.
  - rewrite IHt3, IHt4; cbn; rewrite term_eq_beq; reflexivity.
+ f_equal; eauto.
  etransitivity; [eapply IHt3|].
  f_equal; apply ext_term.
  intros [|[]]; cbn; eauto.
  rewrite erase_ren, erase_ren; eauto using shift_inj.
+ f_equal; eauto.
  etransitivity; [eapply IHt3|].
  f_equal; now apply ext_term.
Qed.

Lemma erase_is_closedn : forall n t, is_closedn n (erase t) = is_closedn n t.
Proof.
intros n t; revert n; unfold eqnf; induction t; intros k; cbn in *.
all: try match goal with s : sort |- _ => destruct s; cbn in * end.
all: repeat match goal with |- _ && _ = _ && _ => f_equal end.
all: try now eauto.
+ destruct (eta_fun_intro (erase t2)).
  - cbn; eauto.
  - specialize (IHt2 (S k)); cbn in *.
    rewrite Bool.andb_true_r in IHt2.
    now rewrite <- IHt2, closedn_shift.
+ rewrite <- IHt3, <- IHt4.
  destruct (eta_pair_intro (erase t3) (erase t4)); cbn.
  - f_equal; eauto.
  - symmetry; apply Bool.andb_diag.
Qed.

Lemma erase_is_closedn_ren_id : forall n t ρ, (forall m, m < n -> ρ m = m) -> is_closedn n t -> erase t⟨ρ⟩ = erase t.
Proof.
assert (Hup : forall n ρ, (forall m, m < n -> ρ m = m) -> (forall m, m < S n -> upRen_term_term ρ m = m)).
{ intros n ρ Hρ [] ?; [reflexivity|].
  compute; f_equal; apply Hρ; Lia.lia. }
intros n t; revert n; induction t; intros k ρ Hρ Ht; cbn in *.
all: try match goal with s : sort |- _ => destruct s; cbn in * end.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: f_equal; eauto.
+ destruct k; [discriminate|].
  apply Hρ; apply PeanoNat.Nat.leb_le in Ht; Lia.lia.
+ remember (erase t2) as u eqn:Hu.
  destruct (eta_fun_intro u); cbn.
  - erewrite IHt2, e; eauto.
  - erewrite IHt2; eauto.
    cbn; rewrite noccurn_shift_ignore.
    now asimpl.
+ destruct (eta_pair_intro (erase t3) (erase t4)).
  - erewrite IHt3, IHt4, e; eauto.
  - erewrite IHt3, IHt4; tea.
    cbn; destruct (term_beq_spec t t); congruence.
Qed.

Lemma erase_is_closedn_subst_id : forall n t σ, (forall m, m < n -> σ m = tRel m) -> is_closedn n t -> erase t[σ] = erase t.
Proof.
assert (Hup : forall n σ, (forall m, m < n -> σ m = tRel m) -> (forall m, m < S n -> up_term_term σ m = tRel m)).
{ intros n ρ Hρ [] ?; [reflexivity|].
  cbn; unfold funcomp; rewrite Hρ; [reflexivity|Lia.lia]. }
intros n t; revert n; induction t; intros k σ Hσ Ht; cbn in *.
all: try match goal with s : sort |- _ => destruct s; cbn in * end.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: f_equal; eauto.
+ destruct k; [discriminate|].
  rewrite Hσ; [reflexivity|]; apply PeanoNat.Nat.leb_le in Ht; Lia.lia.
+ remember (erase t2) as u eqn:Hu.
  destruct (eta_fun_intro u); cbn.
  - erewrite IHt2, e; eauto.
  - erewrite IHt2; eauto.
    cbn; rewrite noccurn_shift_ignore.
    now asimpl.
+ destruct (eta_pair_intro (erase t3) (erase t4)).
  - erewrite IHt3, IHt4, e; eauto.
  - erewrite IHt3, IHt4; tea.
    cbn; destruct (term_beq_spec t t); congruence.
Qed.

Lemma erase_is_closed0_ren_id : forall t ρ, closed0 t -> erase t⟨ρ⟩ = erase t.
Proof.
intros; apply (erase_is_closedn_ren_id 0); tea.
intros; Lia.lia.
Qed.

Lemma erase_is_closed0_subst_id : forall t σ, closed0 t -> erase t[σ] = erase t.
Proof.
intros; apply (erase_is_closedn_subst_id 0); tea.
intros; Lia.lia.
Qed.

(** Equality of erased terms is stable by substitution and decidable *)

Lemma eqnf_subst : forall t u σ, eqnf t u -> eqnf t[σ] u[σ].
Proof.
unfold eqnf; intros t u σ H.
now rewrite (erase_subst t), (erase_subst u), H.
Qed.

Lemma eqnf_ren_gen : forall t u ρ, eqnf t u -> eqnf t⟨ρ⟩ u⟨ρ⟩.
Proof.
intros t u ρ H; assert (Hr := eqnf_subst t u (ρ >> tRel) H).
now rewrite !rinstInst'_term.
Qed.

Lemma eqnf_ren : forall t u ρ, ren_inj ρ -> eqnf t u -> eqnf t⟨ρ⟩ u⟨ρ⟩.
Proof.
intros; now apply eqnf_ren_gen.
Qed.

Lemma eqnf_ren_rev : forall t u ρ, ren_inj ρ -> eqnf t⟨ρ⟩ u⟨ρ⟩ -> eqnf t u.
Proof.
intros t u ρ H He; unfold eqnf in *.
eapply ren_inj_inv; [tea|].
repeat rewrite erase_ren; tea.
Qed.

Lemma neqnf_ren : forall t u ρ, ren_inj ρ -> ~ eqnf t u -> ~ eqnf t⟨ρ⟩ u⟨ρ⟩.
Proof.
intros t u ρ Hρ H Heq; now eapply H, eqnf_ren_rev.
Qed.

Lemma neqnf_ren_rev : forall t u ρ, ~ eqnf t⟨ρ⟩ u⟨ρ⟩ -> ~ eqnf t u.
Proof.
intros t u ρ H Heq; now apply H, eqnf_ren_gen.
Qed.

Lemma eqnf_erase : forall t u, eqnf (erase t) (erase u) -> eqnf t u.
Proof.
intros t u; unfold eqnf; now rewrite !erase_idempotent.
Qed.

Definition is_eqnf t u := term_beq (erase t) (erase u).

Lemma is_eqnf_spec : forall t u, reflect (eqnf t u) (is_eqnf t u).
Proof.
intros; apply term_beq_spec.
Qed.

Lemma is_eqnf_false : forall t u, ~ eqnf t u -> is_eqnf t u = false.
Proof.
intros t u; destruct (is_eqnf_spec t u); now intuition.
Qed.

Lemma is_eqnf_true : forall t u, eqnf t u -> is_eqnf t u = true.
Proof.
intros t u; destruct (is_eqnf_spec t u); now intuition.
Qed.

Lemma is_eqnf_false_rev : forall t u, is_eqnf t u = false -> ~ eqnf t u.
Proof.
intros t u H; destruct (is_eqnf_spec t u); congruence.
Qed.

Lemma is_eqnf_negb_rev : forall t u, negb (is_eqnf t u) = true -> ~ eqnf t u.
Proof.
intros t u H; apply is_eqnf_false_rev; now destruct is_eqnf.
Qed.

Lemma eqnf_dec : forall t u, (eqnf t u) + (~ eqnf t u).
Proof.
intros t u; destruct (is_eqnf_spec t u); [now left|now right].
Qed.
