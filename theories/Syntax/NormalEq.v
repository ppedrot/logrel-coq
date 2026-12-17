From Coq Require Import ssrbool.
From LogRel.AutoSubst Require Import core unscoped Ast Extra.
From LogRel Require Import AutoSubst.Extra Utils.
From LogRel.Syntax Require Import BasicAst Closed Computation Context NormalForms.
From LogRel.Syntax Require Export Erasure.

Lemma dnf_dne_erase : (forall t, dnf t -> dnf (erase t)) × (forall t, dne t -> dne (erase t)).
Proof.
apply dnf_dne_rect; intros; cbn in *.
all: try now (constructor; eauto).
+ destruct (eta_fun_intro (erase t)).
  - constructor; tea; constructor.
  - inversion H; subst; inversion H0; subst.
    constructor; now eapply dne_ren_rev.
+ destruct (eta_pair_intro (erase a) (erase b)).
  - constructor; tea; constructor.
  - inversion H; subst; inversion H1; subst.
    now constructor.
+ constructor; eauto.
  now intros ?%eqnf_erase.
+ constructor; tea.
  unfold closed0; now rewrite erase_is_closedn.
Qed.

Lemma dnf_erase : forall t, dnf t -> dnf (erase t).
Proof.
apply dnf_dne_erase.
Qed.

Lemma dne_erase : forall t, dne t -> dne (erase t).
Proof.
apply dnf_dne_erase.
Qed.

Lemma quote_ren : forall t (ρ : nat -> nat), closed0 t ->
  (qNat (quote (erase t)))⟨ρ⟩ = qNat (quote (erase t⟨ρ⟩)).
Proof.
intros.
rewrite qNat_ren; do 2 f_equal.
now rewrite erase_is_closed0_ren_id.
Qed.

Lemma quote_subst : forall t (σ : nat -> term), closed0 t ->
  (qNat (quote (erase t)))[σ] = qNat (quote (erase t[σ])).
Proof.
intros.
rewrite qNat_subst; do 2 f_equal.
now rewrite erase_is_closed0_subst_id.
Qed.

(** Equality of normal forms *)

Lemma eqnf_is_closedn : forall t u n,
  eqnf t u -> is_closedn n t = is_closedn n u.
Proof.
intros * He.
rewrite <- (erase_is_closedn _ t), <- (erase_is_closedn _ u).
now rewrite He.
Qed.

Lemma eqnf_tSort {s} : eqnf (tSort s) (tSort s).
Proof.
reflexivity.
Qed.

Lemma eqnf_tProd {A A' B B'} : eqnf A A' -> eqnf B B' -> eqnf (tProd A B) (tProd A' B').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

Lemma eqnf_tLambda {A A' t t'} : eqnf t t' -> eqnf (tLambda A t) (tLambda A' t').
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tLambda_whne {A t n} :
  eqnf t (tApp n⟨↑⟩ (tRel 0)) -> eqnf (tLambda A t) n.
Proof.
unfold eqnf; cbn; intros ->; cbn.
rewrite <- erase_ren; [|apply shift_inj].
change 0 with (upRen_term_term ↑ 0).
rewrite noccurn_ren_ignore.
+ now asimpl.
+ compute; intros; Lia.lia.
Qed.

Lemma eqnf_whne_tLambda {A t n} :
  eqnf (tApp n⟨↑⟩ (tRel 0)) t -> eqnf n (tLambda A t).
Proof.
intros; symmetry; apply eqnf_tLambda_whne; now symmetry.
Qed.

Lemma eqnf_tNat : eqnf tNat tNat.
Proof.
reflexivity.
Qed.

Lemma eqnf_tZero : eqnf tZero tZero.
Proof.
reflexivity.
Qed.

Lemma eqnf_tSucc {t u} : eqnf t u -> eqnf (tSucc t) (tSucc u).
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tEmpty {s} : eqnf (tEmpty s) (tEmpty s).
Proof.
reflexivity.
Qed.

Lemma eqnf_tSig {A A' B B'} : eqnf A A' -> eqnf B B' -> eqnf (tSig A B) (tSig A' B').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

Lemma eqnf_tPair {A A' B B' a a' b b'} :
  eqnf a a' -> eqnf b b' -> eqnf (tPair A B a b) (tPair A' B' a' b').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

Lemma eqnf_tPair_whne {A B a b n} :
 eqnf a (tFst n) -> eqnf b (tSnd n) -> eqnf (tPair A B a b) n.
Proof.
unfold eqnf; cbn; intros -> ->; cbn.
now rewrite term_eq_beq.
Qed.

Lemma eqnf_whne_tPair {A B a b n} :
 eqnf (tFst n) a -> eqnf (tSnd n) b -> eqnf n (tPair A B a b).
Proof.
unfold eqnf; cbn; intros <- <-; cbn.
now rewrite term_eq_beq.
Qed.

Lemma eqnf_tId {s A A' x x' y y'} : eqnf A A' -> eqnf x x' -> eqnf y y' -> eqnf (tId s A x y) (tId s A' x' y').
Proof.
unfold eqnf; cbn; now intros -> -> ->.
Qed.

Lemma eqnf_tRefl {s A A' x x'} : eqnf A A' -> eqnf x x' -> eqnf (tRefl s A x) (tRefl s A' x').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

Lemma eqnf_tRel {v} : eqnf (tRel v) (tRel v).
Proof.
reflexivity.
Qed.

Lemma eqnf_tApp {n n' t t'} : eqnf n n' -> eqnf t t' -> eqnf (tApp n t) (tApp n' t').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

Lemma eqnf_tNatElim {P P' hz hz' hs hs' n n'} :
  eqnf P P' -> eqnf hz hz' -> eqnf hs hs' -> eqnf n n' -> eqnf (tNatElim P hz hs n) (tNatElim P' hz' hs' n').
Proof.
unfold eqnf; cbn; now intros -> -> -> ->.
Qed.

Lemma eqnf_tEmptyElim {s P P' n n'} :
  eqnf P P' -> eqnf n n' -> eqnf (tEmptyElim s P n) (tEmptyElim s P' n').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

(** The argument of [tEmptyElim prop] is irrelevant *)
Lemma eqnf_tEmptyPropElim {P P' n n'} :
  eqnf P P' -> eqnf (tEmptyElim prop P n) (tEmptyElim prop P' n').
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tFst {n n'} :
  eqnf n n' -> eqnf (tFst n) (tFst n').
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tSnd {n n'} :
  eqnf n n' -> eqnf (tSnd n) (tSnd n').
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tIdElim {A A' x x' P P' hr hr' y y' n n'} :
  eqnf A A' -> eqnf x x' -> eqnf P P' -> eqnf hr hr' -> eqnf y y' -> eqnf n n' ->
  eqnf (tIdElim A x P hr y n) (tIdElim A' x' P' hr' y' n').
Proof.
unfold eqnf; cbn; now intros -> -> -> -> -> ->.
Qed.

(** The proof argument of [tTransport] is irrelevant *)
Lemma eqnf_tTransport {A A' x x' P P' hr hr' y y' e e'} :
  eqnf A A' -> eqnf x x' -> eqnf P P' -> eqnf hr hr' -> eqnf y y' ->
  eqnf (tTransport A x P hr y e) (tTransport A' x' P' hr' y' e').
Proof.
unfold eqnf; cbn; now intros -> -> -> -> ->.
Qed.

Lemma eqnf_tQuote {A A' t t'} :
  eqnf A A' -> eqnf t t' -> eqnf (tQuote A t) (tQuote A' t').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

Lemma eqnf_tInject {A A' t t' u u' e e'} :
  eqnf A A' -> eqnf t t' -> eqnf u u' -> eqnf e e' -> eqnf (tInject A t u e) (tInject A' t' u' e').
Proof.
unfold eqnf; cbn; now intros -> -> -> ->.
Qed.

(*
Ltac unren t := lazymatch t with
| ?t⟨?ρ⟩ => open_constr:(_ : term)
| tRel ?n => constr:(tRel n)
| tSort ?s => constr:(tSort s)
| tProd ?t ?u =>
  let t := unren t in
  let u := unren u in
  constr:(tProd t u)
| tLambda ?t ?u =>
  let t := unren t in
  let u := unren u in
  constr:(tLambda t u)
| tApp ?t ?u =>
  let t := unren t in
  let u := unren u in
  constr:(tApp t u)
| tNat => constr:(tNat)
| tZero => constr:(tZero)
| tSucc ?t =>
  let t := unren t in
  constr:(tSucc t)
| tNatElim ?P ?hz ?hs ?t =>
  let P := unren P in
  let hz := unren hz in
  let hs := unren hs in
  let t := unren t in
  constr:(tNatElim P hz hs t)
| tEmpty ?s => constr:(tEmpty s)
| tEmptyElim ?s ?P ?t =>
  let P := unren P in
  let t := unren t in
  constr:(tEmptyElim s P t)
| tSig ?t ?u =>
  let t := unren t in
  let u := unren u in
  constr:(tSig t u)
| tPair ?A ?B ?a ?b =>
  let A := unren A in
  let B := unren B in
  let a := unren a in
  let b := unren b in
  constr:(tPair A B a b)
| tFst ?t =>
  let t := unren t in
  constr:(tFst t)
| tSnd ?t =>
  let t := unren t in
  constr:(tSnd t)
| tId ?s ?A ?x ?y =>
  let A := unren A in
  let x := unren x in
  let y := unren y in
  constr:(tId s A x y)
| tRefl ?s ?t ?u =>
  let t := unren t in
  let u := unren u in
  constr:(tRefl s t u)
| tIdElim ?A ?x ?P ?hr ?y ?t =>
  let A := unren A in
  let x := unren x in
  let P := unren P in
  let hr := unren hr in
  let y := unren y in
  let t := unren t in
  constr:(tIdElim A x P hr y t)
| t => open_constr:(_ : term)
end.
*)

Lemma Symmetric_eqnf : forall t u, eqnf t u -> eqnf u t.
Proof.
intros; now symmetry.
Qed.

Lemma Transitive_eqnf : forall t u r, eqnf t u -> eqnf u r -> eqnf t r.
Proof.
intros; now transitivity (erase u).
Qed.

#[export] Instance PER_eqnf : CRelationClasses.PER eqnf.
Proof.
split.
+ repeat intro; now apply Symmetric_eqnf.
+ repeat intro; now eapply Transitive_eqnf.
Qed.

(** Stuff *)

Lemma dnf_dne_closed0_subst :
  (forall t, dnf t -> forall n σ, (forall m, m < n -> σ m = tRel m) -> is_closedn n t -> dnf t[σ]) ×
  (forall t, dne t -> forall n σ, (forall m, m < n -> σ m = tRel m) -> is_closedn n t -> dne t[σ]).
Proof.
assert (Hup : forall n σ, (forall m, m < n -> σ m = tRel m) -> (forall m, m < S n -> up_term_term σ m = tRel m)).
{ intros n σ Hσ [] ?; [reflexivity|].
  cbn; unfold funcomp; rewrite Hσ; [reflexivity|Lia.lia]. }
assert (Hc : forall n σ t, (forall m : nat, m < n -> σ m = tRel m) -> is_closedn n t -> ~ closed0 t -> ~ closed0 t[σ]).
{ intros; unfold closed0.
  erewrite <- erase_is_closedn, erase_is_closedn_subst_id; tea.
  now rewrite erase_is_closedn. }
apply dnf_dne_rect; intros; cbn in *.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: eauto using dnf, dne.
+ destruct n; [congruence|].
  rewrite H; [constructor|].
  apply Compare_dec.leb_complete in H0; Lia.lia.
+ eauto 7 using dnf, dne.
+ eauto 10 using dnf, dne.
+ constructor; eauto.
  intros Heq; unfold eqnf in Heq.
  erewrite 2!erase_is_closedn_subst_id in Heq; tea; contradiction.
+ eauto 7 using dnf, dne.
Qed.

Lemma dnf_closed0_subst : forall t σ, dnf t -> closed0 t -> dnf t[σ].
Proof.
intros t σ Hnf Hc.
eapply dnf_dne_closed0_subst; tea.
intros; Lia.lia.
Qed.
