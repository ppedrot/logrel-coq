(** * LogRel.Syntax.Scoping: sort-aware scoping, and irrelevance of the variables living in propositions. *)
From Coq Require Import ssrbool List.
From LogRel.AutoSubst Require Import core unscoped Ast.
From LogRel Require Import Utils AutoSubst.Extra Notations.
From LogRel.Syntax Require Import BasicAst Computation Context Closed NormalForms NormalEq Weakening UntypedReduction.

(** ** Sort-scoping *)

(** A term is sort-scoped when its variables are bound and used at the right sort. This is a very weak
  form of typing which only remembers the sort of the type of a term. Contrarily to mere scoping, it
  ensures that variables living in a proposition only occur in irrelevant subterms of relevant terms. *)

Fixpoint sscoped (γ : list sort) (s : sort) (t : term) {struct t} : Prop := match t with
| tRel n => nth_error γ n = Some s
| tSort _ | tNat | tZero | tEmpty _ => s = set
| tProd A s' B => s = set /\ sscoped γ set A /\ sscoped (s' :: γ) set B
| tLambda A s' t => sscoped γ set A /\ sscoped (s' :: γ) s t
| tApp t u s' => sscoped γ s t /\ sscoped γ s' u
| tSucc t => s = set /\ sscoped γ set t
| tNatElim s' P hz hs t =>
  s = s' /\ sscoped (set :: γ) set P /\ sscoped γ s' hz /\ sscoped γ s' hs /\ sscoped γ set t
| tEmptyElim s' P t => sscoped (s' :: γ) set P /\ sscoped γ s' t
| tSig A B => s = set /\ sscoped γ set A /\ sscoped (set :: γ) set B
| tPair A B a b => s = set /\ sscoped γ set A /\ sscoped (set :: γ) set B /\ sscoped γ set a /\ sscoped γ set b
| tFst t | tSnd t => s = set /\ sscoped γ set t
| tId _ A t u => s = set /\ sscoped γ set A /\ sscoped γ set t /\ sscoped γ set u
| tRefl s' A t => s = s' /\ sscoped γ set A /\ sscoped γ set t
| tIdElim A x P hr y e =>
  sscoped γ set A /\ sscoped γ set x /\ sscoped (set :: set :: γ) set P /\
  sscoped γ s hr /\ sscoped γ set y /\ sscoped γ set e
| tTransport A x P hr y e =>
  sscoped γ set A /\ sscoped γ set x /\ sscoped (set :: γ) set P /\
  sscoped γ s hr /\ sscoped γ set y /\ sscoped γ prop e
| tSquash A => s = set /\ sscoped γ set A
| tInhabits A t => s = prop /\ sscoped γ set A /\ sscoped γ set t
| tSquashElim A P h t =>
  s = prop /\ sscoped γ set A /\ sscoped (prop :: γ) set P /\ sscoped γ prop h /\ sscoped γ prop t
| tBox A => s = set /\ sscoped γ set A
| tReturn A t => s = set /\ sscoped γ set A /\ sscoped γ prop t
| tBoxElim A P h t =>
  sscoped γ set A /\ sscoped (set :: γ) set P /\ sscoped γ s h /\ sscoped γ set t
| tQuote A t => s = set /\ sscoped γ set A /\ sscoped γ set t
| tInject A t u e =>
  s = set /\ sscoped γ set A /\ sscoped γ set t /\ sscoped γ set u /\ sscoped γ set e
end.

#[local] Ltac splits := repeat match goal with
| H : _ /\ _ |- _ => destruct H
| |- _ /\ _ => split
end.

Lemma sscoped_ren : forall t γ δ s ρ,
  (forall n s, nth_error γ n = Some s -> nth_error δ (ρ n) = Some s) ->
  sscoped γ s t -> sscoped δ s t⟨ρ⟩.
Proof.
assert (Hup : forall (γ δ : list sort) ρ s₀, (forall n s, nth_error γ n = Some s -> nth_error δ (ρ n) = Some s) ->
  (forall n s, nth_error (s₀ :: γ) n = Some s -> nth_error (s₀ :: δ) (upRen_term_term ρ n) = Some s)).
{ intros * Hρ [] ?; cbn; eauto. }
induction t; intros γ δ s₀ ρ Hρ Ht; cbn in *; splits; eauto 10.
Qed.

Lemma sscoped_shift : forall t γ s s', sscoped γ s t -> sscoped (s' :: γ) s t⟨↑⟩.
Proof.
intros; eapply sscoped_ren; [|tea]; eauto.
Qed.

Lemma sscoped_subst : forall t γ δ s σ,
  (forall n s, nth_error γ n = Some s -> sscoped δ s (σ n)) ->
  sscoped γ s t -> sscoped δ s t[σ].
Proof.
assert (Hup : forall (γ δ : list sort) σ s₀, (forall n s, nth_error γ n = Some s -> sscoped δ s (σ n)) ->
  (forall n s, nth_error (s₀ :: γ) n = Some s -> sscoped (s₀ :: δ) s (up_term_term σ n))).
{ intros * Hσ [] ?; cbn; [eauto|]; intros; now apply sscoped_shift, Hσ. }
induction t; intros γ δ s₀ σ Hσ Ht; cbn in *; splits; eauto 10.
Qed.

Lemma sscoped_subst1 : forall t u γ s s',
  sscoped (s' :: γ) s t -> sscoped γ s' u -> sscoped γ s t[u..].
Proof.
intros * Ht Hu; eapply sscoped_subst; [|exact Ht].
intros [] ?; cbn; [intros [= <-]; tea|eauto].
Qed.

Lemma sscoped_qNat : forall γ n, sscoped γ set (qNat n).
Proof.
intros γ n; induction n; cbn; eauto.
Qed.

Lemma sscoped_red1 : forall deep t u, @OneRedAlg deep t u -> forall γ s, sscoped γ s t -> sscoped γ s u.
Proof.
intros deep t u Hr; induction Hr; intros γ s₀ Ht; cbn in *; splits; subst; eauto using sscoped_subst1, sscoped_qNat.
Qed.

Lemma sscoped_red : forall deep t u, @RedClosureAlg deep t u -> forall γ s, sscoped γ s t -> sscoped γ s u.
Proof.
intros deep t u Hr; induction Hr; eauto using sscoped_red1.
Qed.

Lemma sscoped_closedn : forall t γ s, sscoped γ s t -> is_closedn #|γ| t = true.
Proof.
induction t; intros γ s₀ Ht; cbn in *; case_sorts; splits.
all: repeat (apply andb_true_intro; split); eauto.
all: try match goal with
| IH : forall γ s, sscoped γ s ?P -> _, H : sscoped ?δ _ ?P |- _ => exact (IH _ _ H)
end.
apply PeanoNat.Nat.ltb_lt, nth_error_Some; congruence.
Qed.

(** ** Removal of irrelevant data *)

(** Replace annotations and irrelevant arguments by a dummy term. This commutes with the reduction of
  relevant sort-scoped terms. Contrarily to [erase], we do not perform η-contraction. *)

Fixpoint strip (t : term) := match t with
| tRel _ | tSort _ | tNat | tZero | tEmpty _ => t
| tProd A s B => tProd (strip A) s (strip B)
| tSig A B => tSig (strip A) (strip B)
| tLambda A s t => tLambda U s (strip t)
| tApp t u s => tApp (strip t) (erase_arg s (strip u)) s
| tSucc t => tSucc (strip t)
| tNatElim s P hz hs t => tNatElim s (strip P) (strip hz) (strip hs) (strip t)
| tEmptyElim s P t => tEmptyElim s (strip P) (erase_arg s (strip t))
| tPair A B a b => tPair U U (strip a) (strip b)
| tFst t => tFst (strip t)
| tSnd t => tSnd (strip t)
| tId s A t u => tId s (strip A) (strip t) (strip u)
| tRefl s A t => tRefl s (strip A) (strip t)
| tIdElim A x P hr y t => tIdElim (strip A) (strip x) (strip P) (strip hr) (strip y) (strip t)
| tTransport A x P hr y _ => tTransport (strip A) (strip x) (strip P) (strip hr) (strip y) U
| tSquash A => tSquash (strip A)
| tInhabits A t => tInhabits (strip A) (strip t)
| tSquashElim A P h t => tSquashElim (strip A) (strip P) (strip h) (strip t)
| tBox A => tBox (strip A)
| tReturn A _ => tReturn (strip A) U
| tBoxElim A P h t => tBoxElim (strip A) (strip P) (strip h) (strip t)
| tQuote A t => tQuote (strip A) (strip t)
| tInject A t u e => tInject (strip A) (strip t) (strip u) (strip e)
end.

Lemma erase_strip : forall t, erase (strip t) = erase t.
Proof.
induction t; cbn in *; try congruence.
+ now rewrite IHt2.
+ destruct s; cbn; congruence.
+ destruct s; cbn; congruence.
+ now rewrite IHt3, IHt4.
Qed.

Lemma eqnf_strip : forall t u, eqnf t u -> eqnf (strip t) (strip u).
Proof.
intros t u; unfold eqnf; now rewrite !erase_strip.
Qed.

Lemma eqnf_strip_rev : forall t u, eqnf (strip t) (strip u) -> eqnf t u.
Proof.
intros t u; unfold eqnf; now rewrite !erase_strip.
Qed.

Lemma closedn_strip : forall t n, is_closedn n (strip t) = is_closedn n t.
Proof.
intros; now rewrite <- erase_is_closedn, erase_strip, erase_is_closedn.
Qed.

Lemma closed0_strip : forall t, closed0 t -> closed0 (strip t).
Proof.
intros t; unfold closed0; now rewrite closedn_strip.
Qed.

Lemma closed0_strip_rev : forall t, closed0 (strip t) -> closed0 t.
Proof.
intros t; unfold closed0; now rewrite closedn_strip.
Qed.

Lemma strip_qNat : forall n, strip (qNat n) = qNat n.
Proof.
induction n; cbn in *; congruence.
Qed.

Lemma strip_ren : forall t ρ, strip t⟨ρ⟩ = (strip t)⟨ρ⟩.
Proof.
induction t; intros ρ; cbn in *; try destruct s; cbn; f_equal; eauto.
Qed.

Lemma strip_subst : forall t σ, strip t[σ] = (strip t)[fun n => strip (σ n)].
Proof.
assert (Hup : forall t σ, t[fun n => strip (up_term_term σ n)] = t[up_term_term (fun n => strip (σ n))]).
{ intros; apply ext_term; intros []; cbn; [reflexivity|]; apply strip_ren. }
induction t; intros σ; cbn in *; try destruct s; cbn; f_equal; eauto.
all: etransitivity; eauto.
etransitivity; [apply Hup|].
apply ext_term; intros [|[]]; cbn; [reflexivity..|].
unfold funcomp; now rewrite !strip_ren.
Qed.

Lemma strip_subst1 : forall t u, strip t[u..] = (strip t)[(strip u)..].
Proof.
intros; etransitivity; [apply strip_subst|].
apply ext_term; intros []; reflexivity.
Qed.

Lemma dnf_dne_strip : (forall t, dnf t -> dnf (strip t)) × (forall t, dne t -> dne (strip t)).
Proof.
apply dnf_dne_rect; cbn in *; intros; try now constructor.
+ constructor; eauto; now intros ?%eqnf_strip_rev.
+ constructor; eauto; now intros ?%closed0_strip_rev.
Qed.

Lemma dnf_strip : forall t, dnf t -> dnf (strip t).
Proof.
apply dnf_dne_strip.
Qed.

Lemma dne_strip : forall t, dne t -> dne (strip t).
Proof.
apply dnf_dne_strip.
Qed.

Lemma whne_strip : forall t, whne t -> whne (strip t).
Proof.
induction 1; cbn; constructor; eauto using dnf_strip.
+ now intros ?%eqnf_strip_rev.
+ now intros ?%closed0_strip_rev.
Qed.

(** ** Stripped relevant terms *)

(** These do not mention irrelevant variables at all. We could define them as the stripping of relevant
  terms, but it is simpler to define them directly. The introduction and elimination of [tSquash] only
  produce proofs, so they never occur in there. *)

Fixpoint relevant (γ : list sort) (t : term) {struct t} : Prop := match t with
| tRel n => nth_error γ n = Some set
| tSort _ | tNat | tZero | tEmpty _ => True
| tProd A s B => relevant γ A /\ relevant (s :: γ) B
| tLambda A s t => A = U /\ relevant (s :: γ) t
| tApp t u s => relevant γ t /\ match s with set => relevant γ u | prop => u = U end
| tSucc t => relevant γ t
| tNatElim s P hz hs t => s = set /\ relevant (set :: γ) P /\ relevant γ hz /\ relevant γ hs /\ relevant γ t
| tEmptyElim s P t => relevant (s :: γ) P /\ match s with set => relevant γ t | prop => t = U end
| tSig A B => relevant γ A /\ relevant (set :: γ) B
| tPair A B a b => A = U /\ B = U /\ relevant γ a /\ relevant γ b
| tFst t | tSnd t => relevant γ t
| tId _ A t u => relevant γ A /\ relevant γ t /\ relevant γ u
| tRefl _ A t => relevant γ A /\ relevant γ t
| tIdElim A x P hr y e =>
  relevant γ A /\ relevant γ x /\ relevant (set :: set :: γ) P /\ relevant γ hr /\ relevant γ y /\ relevant γ e
| tTransport A x P hr y e =>
  relevant γ A /\ relevant γ x /\ relevant (set :: γ) P /\ relevant γ hr /\ relevant γ y /\ e = U
| tSquash A => relevant γ A
| tInhabits _ _ | tSquashElim _ _ _ _ => False
| tBox A => relevant γ A
| tReturn A t => relevant γ A /\ t = U
| tBoxElim A P h t => relevant γ A /\ relevant (set :: γ) P /\ relevant γ h /\ relevant γ t
| tQuote A t => relevant γ A /\ relevant γ t
| tInject A t u e => relevant γ A /\ relevant γ t /\ relevant γ u /\ relevant γ e
end.

Lemma relevant_strip : forall t γ, sscoped γ set t -> relevant γ (strip t).
Proof.
induction t; intros γ Ht; cbn in *; try destruct s; cbn; splits; try discriminate; eauto.
Qed.

Lemma strip_relevant : forall t γ, relevant γ t -> strip t = t.
Proof.
induction t; intros γ Ht; cbn in *; try destruct s; cbn in *; splits; try contradiction; subst; f_equal; eauto.
Qed.

Lemma relevant_ren : forall t γ δ ρ,
  (forall n, nth_error γ n = Some set -> nth_error δ (ρ n) = Some set) ->
  relevant γ t -> relevant δ t⟨ρ⟩.
Proof.
assert (Hup : forall (γ δ : list sort) ρ s₀, (forall n, nth_error γ n = Some set -> nth_error δ (ρ n) = Some set) ->
  (forall n, nth_error (s₀ :: γ) n = Some set -> nth_error (s₀ :: δ) (upRen_term_term ρ n) = Some set)).
{ intros * Hρ []; cbn; eauto. }
induction t; intros γ δ ρ Hρ Ht; cbn in *; try destruct s; splits; subst; eauto 10.
Qed.

Lemma relevant_ren_rev : forall t γ δ ρ,
  (forall n, nth_error δ (ρ n) = Some set -> nth_error γ n = Some set) ->
  relevant δ t⟨ρ⟩ -> relevant γ t.
Proof.
assert (Hup : forall (γ δ : list sort) ρ s₀, (forall n, nth_error δ (ρ n) = Some set -> nth_error γ n = Some set) ->
  (forall n, nth_error (s₀ :: δ) (upRen_term_term ρ n) = Some set -> nth_error (s₀ :: γ) n = Some set)).
{ intros * Hρ []; cbn; eauto. }
assert (HU : forall t ρ, t⟨ρ⟩ = U -> t = U).
{ intros [] ρ; cbn; congruence. }
induction t; intros γ δ ρ Hρ Ht; cbn in *; try destruct s; splits; eauto 10.
Qed.

Lemma relevant_shift : forall t γ s, relevant (s :: γ) t⟨↑⟩ <-> relevant γ t.
Proof.
intros; split; [eapply relevant_ren_rev|eapply relevant_ren]; eauto.
Qed.

Lemma relevant_subst : forall t γ δ σ,
  (forall n, nth_error γ n = Some set -> relevant δ (σ n)) ->
  relevant γ t -> relevant δ t[σ].
Proof.
assert (Hup : forall (γ δ : list sort) σ s₀, (forall n, nth_error γ n = Some set -> relevant δ (σ n)) ->
  (forall n, nth_error (s₀ :: γ) n = Some set -> relevant (s₀ :: δ) (up_term_term σ n))).
{ intros * Hσ []; cbn; [eauto|]; intros; now apply relevant_shift, Hσ. }
induction t; intros γ δ σ Hσ Ht; cbn in *; try destruct s; splits; subst; eauto 10.
Qed.

Lemma relevant_subst1 : forall t u γ s,
  relevant (s :: γ) t -> (s = set -> relevant γ u) -> relevant γ t[u..].
Proof.
intros * Ht Hu; eapply relevant_subst; [|exact Ht].
intros []; cbn; [intros [= ->]|]; eauto.
Qed.

Lemma relevant_qNat : forall γ n, relevant γ (qNat n).
Proof.
intros γ n; induction n; cbn; eauto.
Qed.

(** Substitutions need only agree on relevant variables *)
Lemma relevant_ext : forall t γ σ τ,
  relevant γ t -> (forall n, nth_error γ n = Some set -> σ n = τ n) -> t[σ] = t[τ].
Proof.
assert (Hup : forall (γ : list sort) σ τ s₀, (forall n, nth_error γ n = Some set -> σ n = τ n) ->
  (forall n, nth_error (s₀ :: γ) n = Some set -> up_term_term σ n = up_term_term τ n)).
{ intros * Hσ []; cbn; [eauto|]; intros; unfold funcomp; f_equal; eauto. }
induction t; intros γ σ τ Ht Hσ; cbn in *; try destruct s; splits; try contradiction; subst; f_equal; eauto 10.
Qed.

Lemma relevant_subst1_irr : forall t u u' γ, relevant (prop :: γ) t -> t[u..] = t[u'..].
Proof.
intros; eapply relevant_ext; [tea|].
intros []; cbn; [discriminate|reflexivity].
Qed.

(** This is the crucial property: the contents of irrelevant arguments do not matter. *)
Lemma strip_beta : forall t u s γ, sscoped (s :: γ) set t ->
  strip t[u..] = (strip t)[(erase_arg s (strip u))..].
Proof.
intros t u [] γ Ht; rewrite strip_subst1; [reflexivity|].
eapply relevant_subst1_irr; now eapply relevant_strip.
Qed.

(** ** Stripping commutes with reduction *)

Lemma strip_red1 : forall deep t u, @OneRedAlg deep t u ->
  forall γ, sscoped γ set t -> @OneRedAlg deep (strip t) (strip u).
Proof.
intros deep t u Hr; induction Hr; intros γ Ht; cbn in *; splits; try discriminate; subst; cbn.
all: try now (constructor; eauto using dnf_strip, dne_strip, whne_strip).
all: try now (constructor; eauto using dnf_strip, dne_strip, whne_strip; now intros ?%eqnf_strip_rev).
+ erewrite strip_beta; [constructor|tea].
+ constructor; eauto using dnf_strip; now apply eqnf_strip.
+ rewrite strip_qNat, <- erase_strip.
  constructor; [now apply dnf_strip|now apply closed0_strip].
+ constructor; eauto using dnf_strip; now intros ?%closed0_strip_rev.
Qed.

Lemma strip_red : forall deep t u, @RedClosureAlg deep t u ->
  forall γ, sscoped γ set t -> @RedClosureAlg deep (strip t) (strip u).
Proof.
intros deep t u Hr; induction Hr; intros; [reflexivity|].
econstructor; eauto using strip_red1, sscoped_red1.
Qed.

(** ** Relevant terms are stable by reduction *)

Lemma relevant_red1 : forall deep t u, @OneRedAlg deep t u -> forall γ, relevant γ t -> relevant γ u.
Proof.
intros deep t u Hr; induction Hr; intros γ Ht; cbn in *; splits; try contradiction; subst; eauto using relevant_qNat.
eapply relevant_subst1; [tea|]; intros; subst; tea.
Qed.

Lemma relevant_red : forall deep t u, @RedClosureAlg deep t u -> forall γ, relevant γ t -> relevant γ u.
Proof.
intros deep t u Hr; induction Hr; eauto using relevant_red1.
Qed.

(** ** Scoping in a context *)

Definition ctx_sorts (Γ : context) : list sort := List.map decl_sort Γ.

Lemma length_ctx_sorts : forall Γ, #|ctx_sorts Γ| = #|Γ|.
Proof.
intros; apply List.length_map.
Qed.

Lemma in_ctx_sorts : forall Γ n decl s, in_ctx Γ n decl s -> nth_error (ctx_sorts Γ) n = Some s.
Proof.
induction 1; cbn; [reflexivity|tea].
Qed.

Lemma sscoped_wk {Γ Δ} s t (ρ : Δ ≤ Γ) : sscoped (ctx_sorts Γ) s t -> sscoped (ctx_sorts Δ) s t⟨ρ⟩.
Proof.
apply sscoped_ren.
destruct ρ as [ρ Hρ]; cbn; clear s t.
induction Hρ; cbn; intros n s' Hn; [tea|now apply IHHρ|].
destruct n; cbn in *; [tea|now apply IHHρ].
Qed.
