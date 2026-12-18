(** * LogRel.GenericTyping: the generic interface of typing used to build the logical relation. *)
From Stdlib Require Import CRelationClasses ssrbool.
From LogRel Require Import Utils Syntax.All.

(** In order to factor the work, the logical relation is defined over a generic
notion of typing (and conversion),
and its properties are established given abstract properties
of this generic notion. This way, we can instantiate the logical relation multiple
times with different instances of this abstract notion of typing, gathering more
and more properties. *)

(**
More precisely, an instance consists of giving notions of
- context well-formation [|- Γ]
- type well-formation at sort s [Γ |- A @ s]
- term well-formation [Γ |- t : A @ s]
- convertibility of types at sort s [Γ |- A ≅ B @ s]
- convertibility of terms [Γ |- t ≅ u : A @ s]
- neutral convertibility of terms [Γ |- m ~ n : A @ s]
- (multi-step, weak-head) reduction of types at sort s [Γ |- A ⤳* B @ s]
- (multi-step, weak-head) reduction of terms [Γ |- t ⤳* u : A @ s]
*)

(** ** Generic definitions *)

(** These can be defined over typing and conversion in a generic way. *)

Section RedDefinitions.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** *** Bundling of a predicate with side-conditions *)

  Record TypeConvWf (Γ : context) (s : sort) (A B : term) : Type :=
    {
      tyc_wf_l : [Γ |- A @ s] ;
      tyc_wf_r : [Γ |- B @ s] ;
      tyc_wf_conv :> [Γ |- A ≅ B @ s]
    }.

  Record TermConvWf (Γ : context) (s : sort) (A t u : term) : Type :=
    {
      tmc_wf_l : [Γ |- t : A @ s] ;
      tmc_wf_r : [Γ |- u : A @ s] ;
      tmc_wf_conv :> [Γ |- t ≅ u : A @ s]
    }.

  Record TypeRedWf {Γ : context} {s : sort} {A B : term} : Type := {
    tyr_wf_r : [Γ |- B @ s];
    tyr_wf_red :> [Γ |- A ⤳* B @ s]
  }.

  Record TermRedWf {Γ : context} {s : sort} {A t u : term} : Type := {
    tmr_wf_r : [Γ |- u : A @ s];
    tmr_wf_red :> [Γ |- t ⤳* u : A @ s]
  }.

  Record TypeRedWhnf {Γ : context} {s : sort} {A : term} : Type :=
    {
      tyred_whnf : term ;
      tyred_whnf_red :> @TypeRedWf Γ s A tyred_whnf ;
      tyred_whnf_isType :> isType tyred_whnf
    }.


  Record TermRedWhnf {Γ : context} {s : sort} {A t : term} : Type :=
    {
      tmred_whnf : term ;
      tmred_whnf_red :> @TermRedWf Γ s A t tmred_whnf ;
      (* Irrelevant terms are always considered to be in normal form. *)
      tmred_whnf_whnf :> s = set -> whnf tmred_whnf
    }.

  (** *** Lifting of typing and conversion to contexts and substitutions *)

  Inductive WellSubst (Γ : context) : context -> (nat -> term) -> Type :=
    | well_sempty (σ : nat -> term) : [Γ |-s σ : ε ]
    | well_scons (σ : nat -> term) (Δ : context) A s :
      [Γ |-s ↑ >> σ : Δ] -> [Γ |- σ var_zero : A[↑ >> σ] @ s] ->
      [Γ |-s σ : Δ,, A @ s]
  where "[ Γ '|-s' σ : Δ ]" := (WellSubst Γ Δ σ).

  Inductive ConvSubst (Γ : context) : context -> (nat -> term) -> (nat -> term) -> Type :=
  | conv_sempty (σ τ : nat -> term) : [Γ |-s σ ≅ τ : ε ]
  | conv_scons (σ τ : nat -> term) (Δ : context) A s :
    [Γ |-s ↑ >> σ ≅ ↑ >> τ : Δ] -> [Γ |- σ var_zero ≅ τ var_zero: A[↑ >> σ] @ s] ->
    [Γ |-s σ ≅ τ : Δ,, A @ s]
  where "[ Γ '|-s' σ ≅ τ : Δ ]" := (ConvSubst Γ Δ σ τ).

  Inductive ConvCtx : context -> context -> Type :=
  | conv_cempty : [ |- ε ≅ ε]
  | conv_ccons Γ A Δ B {s} : [ |- Γ ≅ Δ ] -> [Γ |- A ≅ B @ s] -> [ |- Γ,, A @ s ≅ Δ,, B @ s]
  where "[ |- Γ ≅ Δ ]" := (ConvCtx Γ Δ).


  Lemma well_subst_ext Γ Δ (σ σ' : nat -> term) :
    σ =1 σ' ->
    [Γ |-s σ : Δ] ->
    [Γ |-s σ' : Δ].
  Proof.
    intros Heq.
    induction 1 in σ', Heq |- *.
    all: constructor.
    - eapply IHWellSubst.
      now rewrite Heq.
    - rewrite <- Heq.
      now replace A[↑ >> σ'] with A[↑ >> σ]
        by (now rewrite Heq).
  Qed.

  Definition WellClass (Γ : context) (A : class) (t : term) :=
    match A with
      | istype s => [Γ |- t @ s]
      | isterm A s => [Γ |- t : A @ s]
    end.

  Definition term_class_ty Γ A s t :
    [Γ |- t : A @ s] -> WellClass Γ (isterm A s) t :=
    fun H => H.

  Definition type_class_ty Γ A s :
    [Γ |- A @ s] -> WellClass Γ (istype s) A :=
    fun H => H.

  Record well_typed Γ t :=
  {
    well_typed_type : term ;
    well_typed_sort : sort ;
    well_typed_typed : [Γ |- t : well_typed_type @ well_typed_sort]
  }.

  Record well_formed Γ t :=
  {
    well_formed_class : class ;
    well_formed_typed : WellClass Γ well_formed_class t
  }.

  Definition ConvClass (Γ : context) (A : class) (t u : term) :=
    match A with
      | istype s => [Γ |- t ≅ u @ s]
      | isterm A s => [Γ |- t ≅ u : A @ s]
    end.

  Record RedClosureClass (Γ : context) (A : class) (t u : term) := {
    reddecl_typ : match A with istype s => [Γ |- t @ s] | isterm A s => [Γ |- t : A @ s] end;
    reddecl_red : RedClosureAlg (deep := false) t u;
    reddecl_conv : ConvClass Γ A t u ;
  }.

  Inductive isWfFun (Γ : context) (A : term) (sA : sort) (B : term) (sB : sort) : term -> Set :=
    LamWfFun : forall (A' t : term),
      [Γ |- A' @ sA] -> [Γ |- A ≅ A' @ sA] -> [Γ,, A @ sA |- t : B @ sB] -> [Γ,, A' @ sA |- t : B @ sB] ->
      isWfFun Γ A sA B sB (tLambda A' sA t)
  | NeWfFun : forall f : term, [Γ |- f ~ f : tProd A sA B @ sB] -> isWfFun Γ A sA B sB f.

  Inductive isWfPair (Γ : context) (A B : term) : term -> Set :=
    PairWfPair : forall (A' B' a b : term),
      [Γ |- A' @ set] ->
      [Γ |- A ≅ A' @ set] ->
      [Γ,, A @ set |- B ≅ B' @ set] ->
      [Γ |- a : A @ set] ->
      [Γ |- a ≅ a : A @ set] ->
      [Γ |- B[a..] @ set] ->
      [Γ |- B'[a..] @ set] ->
      [Γ |- B[a..] ≅ B'[a..] @ set] ->
      [Γ |- b : B[a..] @ set] ->
      [Γ |- b ≅ b : B[a..] @ set] ->
      isWfPair Γ A B (tPair A' B' a b)
  | NeWfPair : forall n : term, [Γ |- n ~ n : tSig A B @ set] -> isWfPair Γ A B n.

(*   Record EvalStep Γ t u k v := { *)
(*     evstep_eval : ∑ k', murec (eval true (tApp (erase t) (qNat u))) k' = Some (k, qNat v); *)
(*     evstep_nil : (forall k', k' < k -> [ Γ |- qRun t u k' ≅ tZero : tNat @ set ]); *)
(*     evstep_val : [ Γ |- qRun t u k ≅ tSucc (qNat v) : tNat @ set ]; *)
(*   }. *)

End RedDefinitions.

Arguments TypeRedWf : clear implicits.
Arguments TypeRedWf {_ _ _}.
Arguments TermRedWf : clear implicits.
Arguments TermRedWf {_ _ _}.
Arguments TypeRedWhnf : clear implicits.
Arguments TypeRedWhnf {_ _ _}.
Arguments TermRedWhnf : clear implicits.
Arguments TermRedWhnf {_ _ _}.


Notation "[ Γ |- A ↘ @ s ]" := (TypeRedWhnf Γ s A) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A ↘ @ s ]" := (TypeRedWhnf (ta := ta) Γ s A) : typing_scope.
Notation "[ Γ |- t ↘ A @ s ]" := (TermRedWhnf Γ s A t) (only parsing ): typing_scope.
Notation "[ Γ |-[ ta  ] t ↘ A @ s ]" := (TermRedWhnf (ta := ta) Γ s A t) : typing_scope.
Notation "[ Γ |- A :≅: B @ s ]" := (TypeConvWf Γ s A B) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A :≅: B @ s ]" := (TypeConvWf (ta := ta) Γ s A B) : typing_scope.
Notation "[ Γ |- t :≅: u : A @ s ]" := (TermConvWf Γ s A t u) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t :≅: u : A @ s ]" := (TermConvWf (ta := ta) Γ s A t u) : typing_scope.
Notation "[ Γ |- A :⤳*: B @ s ]" := (TypeRedWf Γ s A B) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A :⤳*: B @ s ]" := (TypeRedWf (ta := ta) Γ s A B) : typing_scope.
Notation "[ Γ |- t :⤳*: u : A @ s ]" := (TermRedWf Γ s A t u) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t :⤳*: u : A @ s ]" := (TermRedWf (ta := ta) Γ s A t u) : typing_scope.
Notation "[ Γ '|-s' σ : A ]" := (WellSubst Γ A σ) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta ']s' σ : A ]" := (WellSubst (ta := ta) Γ A σ) : typing_scope.
Notation "[ Γ '|-s' σ ≅ τ : A ]" := (ConvSubst Γ A σ τ) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta ']s' σ ≅ τ : A ]" := (ConvSubst (ta := ta) Γ A σ τ) : typing_scope.
Notation "[ |- Γ ≅ Δ ]" := (ConvCtx Γ Δ) (only parsing) : typing_scope.
Notation "[ |-[ ta  ] Γ ≅ Δ ]" := (ConvCtx (ta := ta) Γ Δ) : typing_scope.
Notation "[ Γ |- t ∈ A ]" := (WellClass Γ A t) : typing_scope.
Notation "[ Γ |-[ ta  ] t ∈ A ]" := (WellClass (ta := ta) Γ A t) : typing_scope.
Notation "[ Γ |- t ≅ t' ∈ A ]" := (ConvClass Γ A t t') : typing_scope.
Notation "[ Γ |-[ ta  ] t ≅ t' ∈ A ]" := (ConvClass (ta := ta) Γ A t t') : typing_scope.

#[export] Hint Resolve
  Build_TypeRedWhnf Build_TermRedWhnf Build_TypeConvWf
  Build_TermConvWf Build_TypeRedWf Build_TermRedWf
  well_sempty well_scons conv_sempty conv_scons
  tyr_wf_r tyr_wf_red tmr_wf_r tmr_wf_red
  : gen_typing.

#[export] Hint Extern 1 =>
  now unshelve first [ eapply tyred_whnf_red|eapply tmred_whnf_red
    | eapply tyred_whnf_isType| eapply tmred_whnf_whnf] : gen_typing.

(** ** Properties of the abstract interface *)

Section GenericTyping.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta} `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Class WfContextProperties :=
  {
    wfc_nil : [|- ε ] ;
    wfc_cons {Γ} {A s} : [|- Γ] -> [Γ |- A @ s] -> [|- Γ,, A @ s];
    wfc_wft {Γ A s} : [Γ |- A @ s] -> [|- Γ];
    wfc_ty {Γ A t s} : [Γ |- t : A @ s] -> [|- Γ];
    wfc_convty {Γ A B s} : [Γ |- A ≅ B @ s] -> [|- Γ];
    wfc_convtm {Γ A t u s} : [Γ |- t ≅ u : A @ s] -> [|- Γ];
    wfc_redty {Γ A B s} : [Γ |- A ⤳* B @ s] -> [|- Γ];
    wfc_redtm {Γ A t u s} : [Γ |- t ⤳* u : A @ s] -> [|- Γ];
  }.

  Class WfTypeProperties :=
  {
    wft_wk {Γ Δ A s} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A @ s] -> [Δ |- A⟨ρ⟩ @ s] ;
    wft_U {Γ} :
      [ |- Γ ] ->
      [ Γ |- U @ set ] ;
    wft_PROP {Γ} :
      [ |- Γ ] ->
      [ Γ |- PROP @ set ] ;
    wft_prod {Γ} {A sA B sB} :
      [ Γ |- A @ sA ] ->
      [Γ ,, A @ sA |- B @ sB ] ->
      [ Γ |- tProd A sA B @ sB ] ;
    wft_sig {Γ} {A B} :
      [ Γ |- A @ set ] ->
      [Γ ,, A @ set |- B @ set ] ->
      [ Γ |- tSig A B @ set ] ;
    wft_Id {Γ} {s A x y} :
      [Γ |- A @ set] ->
      [Γ |- x : A @ set] ->
      [Γ |- y : A @ set] ->
      [Γ |- tId s A x y @ s] ;
    wft_squash {Γ} {A} :
      [Γ |- A @ set] ->
      [Γ |- tSquash A @ prop] ;
    wft_box {Γ} {A} :
      [Γ |- A @ prop] ->
      [Γ |- tBox A @ set] ;
    wft_term {Γ} {A s} :
      [ Γ |- A : tSort s @ set ] ->
      [ Γ |- A @ s ] ;
  }.

  Class TypingProperties :=
  {
    ty_wk {Γ Δ t A s} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t : A @ s] -> [Δ |- t⟨ρ⟩ : A⟨ρ⟩ @ s] ;
    ty_var {Γ} {n decl s} :
      [   |- Γ ] ->
      in_ctx Γ n decl s ->
      [ Γ |- tRel n : decl @ s ] ;
    ty_prod {Γ} {A sA B sB} :
        [ Γ |- A : tSort sA @ set] ->
        [Γ ,, A @ sA |- B : tSort sB @ set ] ->
        [ Γ |- tProd A sA B : tSort sB @ set ] ;
    ty_lam {Γ}  {A sA B sB t} :
        [ Γ |- A @ sA ] ->
        [ Γ ,, A @ sA |- t : B @ sB ] ->
        [ Γ |- tLambda A sA t : tProd A sA B @ sB] ;
    ty_app {Γ}  {f a A sA B sB} :
        [ Γ |- f : tProd A sA B @ sB ] ->
        [ Γ |- a : A @ sA ] ->
        [ Γ |- tApp f a sA : B[a ..] @ sB ] ;
    ty_nat {Γ} :
        [|-Γ] ->
        [Γ |- tNat : U @ set] ;
    ty_zero {Γ} :
        [|-Γ] ->
        [Γ |- tZero : tNat @ set] ;
    ty_succ {Γ n} :
        [Γ |- n : tNat @ set] ->
        [Γ |- tSucc n : tNat @ set] ;
    ty_natElim {Γ P hz hs n} :
      [Γ ,, tNat @ set |- P @ set ] ->
      [Γ |- hz : P[tZero..] @ set] ->
      [Γ |- hs : elimSuccHypTy P @ set] ->
      [Γ |- n : tNat @ set] ->
      [Γ |- tNatElim P hz hs n : P[n..] @ set] ;
    ty_empty {Γ s} :
        [|-Γ] ->
        [Γ |- tEmpty s : tSort s @ set] ;
    ty_emptyElim {Γ s P e s'} :
      [Γ ,,  tEmpty s @ s |- P @ s' ] ->
      [Γ |- e : tEmpty s @ s] ->
      [Γ |- tEmptyElim s P e : P[e..] @ s'] ;
    ty_sig {Γ} {A B} :
        [ Γ |- A : U @ set] ->
        [Γ ,, A @ set |- B : U @ set ] ->
        [ Γ |- tSig A B : U @ set ] ;
    ty_pair {Γ} {A B a b} :
        [ Γ |- A @ set ] ->
        [Γ ,, A @ set |- B @ set ] ->
        [Γ |- a : A @ set] ->
        [Γ |- b : B[a..] @ set] ->
        [Γ |- tPair A B a b : tSig A B @ set] ;
    ty_fst {Γ A B p} :
        [Γ |- p : tSig A B @ set] ->
        [Γ |- tFst p : A @ set] ;
    ty_snd {Γ A B p} :
        [Γ |- p : tSig A B @ set] ->
        [Γ |- tSnd p : B[(tFst p)..] @ set] ;
    ty_Id {Γ} {s A x y} :
      [Γ |- A : U @ set] ->
      [Γ |- x : A @ set] ->
      [Γ |- y : A @ set] ->
      [Γ |- tId s A x y : tSort s @ set] ;
    ty_refl {Γ s A x} :
      [Γ |- A @ set] ->
      [Γ |- x : A @ set] ->
      [Γ |- tRefl s A x : tId s A x x @ s] ;
    ty_IdElim {Γ A x P hr y e s} :
      [Γ |- A @ set] ->
      [Γ |- x : A @ set] ->
      [Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P @ s] ->
      [Γ |- hr : P[tRefl set A x .: x..] @ s] ->
      [Γ |- y : A @ set] ->
      [Γ |- e : tId set A x y @ set] ->
      [Γ |- tIdElim A x P hr y e : P[e .: y..] @ s];
    (* The endpoints of transport are reduced, hence the rule is stated up to conversion of those. *)
    ty_transport {Γ A x x₀ P hr y y₀ e s} :
      [Γ |- A @ set] ->
      [Γ |- x ≅ x₀ : A @ set] ->
      [Γ ,, A @ set |- P @ s] ->
      [Γ |- hr : P[x..] @ s] ->
      [Γ |- y ≅ y₀ : A @ set] ->
      [Γ |- e : tId prop A x y @ prop] ->
      [Γ |- tTransport A x₀ P hr y₀ e : P[y..] @ s];
    ty_squash {Γ A} :
      [Γ |- A : U @ set] ->
      [Γ |- tSquash A : PROP @ set];
    ty_inhabits {Γ A t} :
      [Γ |- A @ set] ->
      [Γ |- t : A @ set] ->
      [Γ |- tInhabits A t : tSquash A @ prop];
    ty_squashElim {Γ A P h t} :
      [Γ |- A @ set] ->
      [Γ ,, tSquash A @ prop |- P @ prop] ->
      [Γ |- h : elimInhabitsHypTy A P @ prop] ->
      [Γ |- t : tSquash A @ prop] ->
      [Γ |- tSquashElim A P h t : P[t..] @ prop];
    ty_box {Γ A} :
      [Γ |- A : PROP @ set] ->
      [Γ |- tBox A : U @ set];
    ty_return {Γ A t} :
      [Γ |- A @ prop] ->
      [Γ |- t : A @ prop] ->
      [Γ |- tReturn A t : tBox A @ set];
    ty_boxElim {Γ A P h t s} :
      [Γ |- A @ prop] ->
      [Γ ,, tBox A @ set |- P @ s] ->
      [Γ |- h : elimBoxHypTy A P @ s] ->
      [Γ |- t : tBox A @ set] ->
      [Γ |- tBoxElim A P h t : P[t..] @ s];
    ty_quote {Γ A t} :
      [ Γ |- A @ set ] ->
      [ Γ |- t ≅ t : A @ set ] ->
      [ Γ |- tQuote A t : tNat @ set ];
    ty_inject {Γ A t u e} :
      [ Γ |- A @ set ] ->
      [ Γ |- t : A @ set ] ->
      [ Γ |- u : A @ set ] ->
      [ Γ |- e : tId set tNat (tQuote A t) (tQuote A u) @ set ] ->
      [ Γ |- tInject A t u e : tId set A t u @ set ];
(*     ty_step {Γ} {t u} : *)
(*       [ Γ |- t ≅ t : arr tNat tNat @ set ] -> *)
(*       [ Γ |- u ≅ u : tNat @ set ] -> *)
(*       [ Γ |- run : arr tNat (arr tNat tPNat) @ set ] -> *)
(*       [ Γ |- tStep t u : tNat @ set ]; *)
(*     ty_reflect {Γ} {t t' u u'} : *)
(*       [ Γ |- t ≅ t' : arr tNat tNat @ set ] -> *)
(*       [ Γ |- u ≅ u' : tNat @ set ] -> *)
(*       [ Γ |- run : arr tNat (arr tNat tPNat) @ set ] -> *)
(*       [ Γ |- tReflect t u : tTotal t' u' @ set ]; *)
    ty_exp {Γ t A A' s} : [Γ |- t : A' @ s] -> [Γ |- A ⤳* A' @ s] -> [Γ |- t : A @ s] ;
    ty_conv {Γ t A A' s} : [Γ |- t : A' @ s] -> [Γ |- A' ≅ A @ s] -> [Γ |- t : A @ s] ;
  }.

  Class ConvTypeProperties :=
  {
    convty_term {Γ A B s} : [Γ |- A ≅ B : tSort s @ set] -> [Γ |- A ≅ B @ s] ;
    convty_equiv {Γ s} :: PER (conv_type Γ s) ;
    convty_wk {Γ Δ A B s} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A ≅ B @ s] -> [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩ @ s] ;
    convty_exp {Γ A A' B B' s} :
      [Γ |- A ⤳* A' @ s] -> [Γ |- B ⤳* B' @ s] ->
      [Γ |- A' ≅ B' @ s] -> [Γ |- A ≅ B @ s] ;
    convty_uni {Γ} :
      [|- Γ] -> [Γ |- U ≅ U @ set] ;
    convty_PROP {Γ} :
      [|- Γ] -> [Γ |- PROP ≅ PROP @ set] ;
    convty_prod {Γ A A' sA B B' sB} :
      [Γ |- A @ sA] ->
      [Γ |- A ≅ A' @ sA] -> [Γ,, A @ sA |- B ≅ B' @ sB] ->
      [Γ |- tProd A sA B ≅ tProd A' sA B' @ sB] ;
    convty_sig {Γ A A' B B'} :
      [Γ |- A @ set] ->
      [Γ |- A ≅ A' @ set] -> [Γ,, A @ set |- B ≅ B' @ set] ->
      [Γ |- tSig A B ≅ tSig A' B' @ set] ;
    convty_Id {Γ s A A' x x' y y'} :
      (* [Γ |- A] -> ?  *)
      [Γ |- A ≅ A' @ set] ->
      [Γ |- x ≅ x' : A @ set] ->
      [Γ |- y ≅ y' : A @ set] ->
      [Γ |- tId s A x y ≅ tId s A' x' y' @ s ] ;
    convty_squash {Γ A A'} :
      [Γ |- A ≅ A' @ set] ->
      [Γ |- tSquash A ≅ tSquash A' @ prop] ;
    convty_box {Γ A A'} :
      [Γ |- A ≅ A' @ prop] ->
      [Γ |- tBox A ≅ tBox A' @ set] ;
  }.

  Class ConvTermProperties :=
  {
    convtm_equiv {Γ s A} :: PER (conv_term Γ s A) ;
    convtm_conv {Γ t u A A' s} : [Γ |- t ≅ u : A @ s] -> [Γ |- A ≅ A' @ s] -> [Γ |- t ≅ u : A' @ s] ;
    convtm_wk {Γ Δ t u A s} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t ≅ u : A @ s] -> [Δ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩ @ s] ;
    convtm_exp {Γ A t t' u u' s} :
      [Γ |- t ⤳* t' : A @ s] -> [Γ |- u ⤳* u' : A @ s] ->
      [Γ |- A @ s] -> [Γ |- t' : A @ s] -> [Γ |- u' : A @ s] ->
      [Γ |- A ≅ A @ s] -> [Γ |- t' ≅ u' : A @ s] -> [Γ |- t ≅ u : A @ s] ;
    convtm_convneu {Γ n n' A s} :
      isPosType A ->
      [Γ |- n ~ n' : A @ s] -> [Γ |- n ≅ n' : A @ s] ;
    convtm_prod {Γ A A' sA B B' sB} :
      [Γ |- A : tSort sA @ set] ->
      [Γ |- A ≅ A' : tSort sA @ set] -> [Γ,, A @ sA |- B ≅ B' : tSort sB @ set] ->
      [Γ |- tProd A sA B ≅ tProd A' sA B' : tSort sB @ set] ;
    convtm_sig {Γ A A' B B'} :
      [Γ |- A : U @ set] ->
      [Γ |- A ≅ A' : U @ set] -> [Γ,, A @ set |- B ≅ B' : U @ set] ->
      [Γ |- tSig A B ≅ tSig A' B' : U @ set] ;
    convtm_lam {Γ A sA B sB t t'} :
      [Γ |- A @ sA] ->
      [Γ |- A ≅ A @ sA] ->
      [Γ,, A @ sA |- t ≅ t' : B @ sB] ->
      [Γ |- tLambda A sA t ≅ tLambda A sA t' : tProd A sA B @ sB];
    convtm_eta {Γ f g A sA B sB} :
      [ Γ |- A @ sA ] ->
      [ Γ,, A @ sA |- B @ sB ] ->
      [ Γ |- f : tProd A sA B @ sB ] ->
      isWfFun Γ A sA B sB f ->
      [ Γ |- g : tProd A sA B @ sB ] ->
      isWfFun Γ A sA B sB g ->
      [ Γ ,, A @ sA |- eta_expand sA f ≅ eta_expand sA g : B @ sB ] ->
      [ Γ |- f ≅ g : tProd A sA B @ sB ] ;
    convtm_nat {Γ} :
      [|-Γ] -> [Γ |- tNat ≅ tNat : U @ set] ;
    convtm_zero {Γ} :
      [|-Γ] -> [Γ |- tZero ≅ tZero : tNat @ set] ;
    convtm_succ {Γ} {n n'} :
        [Γ |- n ≅ n' : tNat @ set] ->
        [Γ |- tSucc n ≅ tSucc n' : tNat @ set] ;
    convtm_eta_sig {Γ p p' A B} :
      [Γ |- A @ set] ->
      [Γ ,, A @ set |- B @ set] ->
      [Γ |- p : tSig A B @ set] ->
      isWfPair Γ A B p ->
      [Γ |- p' : tSig A B @ set] ->
      isWfPair Γ A B p' ->
      [Γ |- tFst p ≅ tFst p' : A @ set] ->
      [Γ |- tSnd p ≅ tSnd p' : B[(tFst p)..] @ set] ->
      [Γ |- p ≅ p' : tSig A B @ set] ;
    convtm_empty {Γ s} :
      [|-Γ] -> [Γ |- tEmpty s ≅ tEmpty s : tSort s @ set] ;
    convtm_Id {Γ s A A' x x' y y'} :
      (* [Γ |- A] -> ?  *)
      [Γ |- A ≅ A' : U @ set] ->
      [Γ |- x ≅ x' : A @ set] ->
      [Γ |- y ≅ y' : A @ set] ->
      [Γ |- tId s A x y ≅ tId s A' x' y' : tSort s @ set ] ;
    convtm_refl {Γ s A A' x x'} :
      [Γ |- A ≅ A' @ set] ->
      [Γ |- x ≅ x' : A @ set] ->
      [Γ |- tRefl s A x ≅ tRefl s A' x' : tId s A x x @ s] ;
    convtm_squash {Γ A A'} :
      [Γ |- A ≅ A' : U @ set] ->
      [Γ |- tSquash A ≅ tSquash A' : PROP @ set] ;
    convtm_inhabits {Γ A A' t t'} :
      [Γ |- A ≅ A' @ set] ->
      [Γ |- t ≅ t' : A @ set] ->
      [Γ |- tInhabits A t ≅ tInhabits A' t' : tSquash A @ prop] ;
    convtm_box {Γ A A'} :
      [Γ |- A ≅ A' : PROP @ set] ->
      [Γ |- tBox A ≅ tBox A' : U @ set] ;
    convtm_return {Γ A A' t t'} :
      [Γ |- A ≅ A' @ prop] ->
      [Γ |- t ≅ t' : A @ prop] ->
      [Γ |- tReturn A t ≅ tReturn A' t' : tBox A @ set] ;
    (* Any two well-formed irrelevant terms are convertible. *)
    convtm_irrel {Γ A t t'} :
      [Γ |- A @ prop] ->
      (* Typing: required by declarative instance *)
      [Γ |- t : A @ prop] ->
      [Γ |- t' : A @ prop] ->
      (* Reflexive conversion: required by realizability instance, for normalization *)
      [Γ |- t ≅ t : A @ prop] ->
      [Γ |- t' ≅ t' : A @ prop] ->
      [Γ |- t ≅ t' : A @ prop]
  }.

  Class ConvNeuProperties :=
  {
    convneu_equiv {Γ s A} :: PER (conv_neu_ty Γ s A) ;
    convneu_conv {Γ t u A A' s} : [Γ |- t ~ u : A @ s] -> [Γ |- A ≅ A' @ s] -> [Γ |- t ~ u : A' @ s] ;
    convneu_wk {Γ Δ t u A s} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t ~ u : A @ s] -> [Δ |- t⟨ρ⟩ ~ u⟨ρ⟩ : A⟨ρ⟩ @ s] ;
    convneu_whne {Γ A t u s} : [Γ |- t ~ u : A @ s] -> whne t;
    convneu_var {Γ n A s} :
      [Γ |- tRel n : A @ s] -> [Γ |- tRel n ~ tRel n : A @ s] ;
    convneu_app {Γ f g t u A sA B sB} :
      [ Γ |- f ~ g : tProd A sA B @ sB ] ->
      [ Γ |- t ≅ u : A @ sA ] ->
      [ Γ |- tApp f t sA ~ tApp g u sA : B[t..] @ sB ] ;
    convneu_natElim {Γ P P' hz hz' hs hs' n n'} :
        [Γ ,, tNat @ set |- P ≅ P' @ set] ->
        [Γ |- hz ≅ hz' : P[tZero..] @ set] ->
        [Γ |- hs ≅ hs' : elimSuccHypTy P @ set] ->
        [Γ |- n ~ n' : tNat @ set] ->
        [Γ |- tNatElim P hz hs n ~ tNatElim P' hz' hs' n' : P[n..] @ set] ;
    convneu_emptyElim {Γ P P' e e' s} :
        [Γ ,, tEmpty set @ set |- P ≅ P' @ s] ->
        [Γ |- e ~ e' : tEmpty set @ set] ->
        [Γ |- tEmptyElim set P e ~ tEmptyElim set P' e' : P[e..] @ s] ;
    (* The argument is irrelevant, so this eliminator is always neutral. *)
    convneu_emptyPropElim {Γ P P' e e' s} :
        [Γ ,, tEmpty prop @ prop |- P ≅ P' @ s] ->
        [Γ |- e ≅ e' : tEmpty prop @ prop] ->
        [Γ |- tEmptyElim prop P e ~ tEmptyElim prop P' e' : P[e..] @ s] ;
    convneu_fst {Γ A B p p'} :
      [Γ |- p ~ p' : tSig A B @ set] ->
      [Γ |- tFst p ~ tFst p' : A @ set] ;
    convneu_snd {Γ A B p p'} :
      [Γ |- p ~ p' : tSig A B @ set] ->
      [Γ |- tSnd p ~ tSnd p' : B[(tFst p)..] @ set] ;
    convneu_IdElim {Γ A A' x x' P P' hr hr' y y' e e' s} :
      (* Parameters well formed: required by declarative instance *)
      [Γ |- A @ set] ->
      [Γ |- x : A @ set] ->
      [Γ |- A ≅ A' @ set] ->
      [Γ |- x ≅ x' : A @ set] ->
      [Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P ≅ P' @ s] ->
      [Γ |- hr ≅ hr' : P[tRefl set A x .: x..] @ s] ->
      [Γ |- y ≅ y' : A @ set] ->
      [Γ |- e ~ e' : tId set A x y @ set] ->
      [Γ |- tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..] @ s];
    (* The proof is irrelevant, so transport is neutral as soon as the endpoints are distinct. *)
    convneu_transport {Γ A A' x x₀ x₀' P P' hr hr' y y₀ y₀' e e' s} :
      [Γ |- A @ set] ->
      [Γ |- A ≅ A' @ set] ->
      [Γ |- x ≅ x₀ : A @ set] ->
      [Γ |- x ≅ x₀' : A @ set] ->
      [Γ ,, A @ set |- P ≅ P' @ s] ->
      [Γ |- hr ≅ hr' : P[x..] @ s] ->
      [Γ |- y ≅ y₀ : A @ set] ->
      [Γ |- y ≅ y₀' : A @ set] ->
      [Γ |- e ≅ e' : tId prop A x y @ prop] ->
      dnf x₀ -> dnf x₀' -> dnf y₀ -> dnf y₀' ->
      ~ eqnf x₀ y₀ -> ~ eqnf x₀' y₀' ->
      [Γ |- tTransport A x₀ P hr y₀ e ~ tTransport A' x₀' P' hr' y₀' e' : P[y..] @ s];
    convneu_squashElim {Γ A A' P P' h h' e e'} :
      [Γ |- A @ set] ->
      [Γ |- A ≅ A' @ set] ->
      [Γ ,, tSquash A @ prop |- P ≅ P' @ prop] ->
      [Γ |- h ≅ h' : elimInhabitsHypTy A P @ prop] ->
      [Γ |- e ~ e' : tSquash A @ prop] ->
      [Γ |- tSquashElim A P h e ~ tSquashElim A' P' h' e' : P[e..] @ prop];
    convneu_boxElim {Γ A A' P P' h h' e e' s} :
      [Γ |- A @ prop] ->
      [Γ |- A ≅ A' @ prop] ->
      [Γ ,, tBox A @ set |- P ≅ P' @ s] ->
      [Γ |- h ≅ h' : elimBoxHypTy A P @ s] ->
      [Γ |- e ~ e' : tBox A @ set] ->
      [Γ |- tBoxElim A P h e ~ tBoxElim A' P' h' e' : P[e..] @ s];
    convneu_quote {Γ A A' n n'} :
      [Γ |- A @ set] ->
      [Γ |- A ≅ A' @ set] ->
      [Γ |- n ≅ n' : A @ set] ->
      dnf n -> dnf n' ->
      ~ closed0 n -> ~ closed0 n' ->
      [Γ |- tQuote A n ~ tQuote A' n' : tNat @ set];
    convneu_inject {Γ A A' t t' u u' e e'} :
      [Γ |- A @ set] ->
      [Γ |- A ≅ A' @ set] ->
      [Γ |- t ≅ t' : A @ set] ->
      [Γ |- u ≅ u' : A @ set] ->
      [Γ |- e ~ e' : tId set tNat (tQuote A t) (tQuote A u) @ set ] ->
      [Γ |- tInject A t u e ~ tInject A' t' u' e' : tId set A t u @ set]
(*     convneu_step {Γ t t' t₀ u u' u₀} : *)
(*       [Γ |- t ≅ t' : arr tNat tNat @ set] -> *)
(*       [Γ |- u ≅ u' : tNat @ set] -> *)
(*       [Γ |- t ≅ t₀ : arr tNat tNat @ set] -> *)
(*       [Γ |- u ≅ u₀ : tNat @ set] -> *)
(*       [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*       dnf t -> dnf t' -> dnf u -> dnf u' -> *)
(*       (~ is_closedn 0 t) + (~ is_closedn 0 u) -> (~ is_closedn 0 t') + (~ is_closedn 0 u') -> *)
(*       [Γ |- tStep t u ~ tStep t' u' : tNat @ set]; *)
(*     convneu_reflect {Γ t t' t₀ u u' u₀} : *)
(*       [Γ |- t ≅ t' : arr tNat tNat @ set] -> *)
(*       [Γ |- u ≅ u' : tNat @ set] -> *)
(*       [Γ |- t ≅ t₀ : arr tNat tNat @ set] -> *)
(*       [Γ |- u ≅ u₀ : tNat @ set] -> *)
(*       [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*       dnf t -> dnf t' -> dnf u -> dnf u' -> *)
(*       (~ is_closedn 0 t) + (~ is_closedn 0 u) -> (~ is_closedn 0 t') + (~ is_closedn 0 u') -> *)
(*       [Γ |- tReflect t u ~ tReflect t' u' : tTotal t₀ u₀ @ set]; *)
  }.

  Class RedTypeProperties :=
  {
    redty_wk {Γ Δ A B s} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A ⤳* B @ s] -> [Δ |- A⟨ρ⟩ ⤳* B⟨ρ⟩ @ s] ;
    redty_sound {Γ A B s} : [Γ |- A ⤳* B @ s] -> [A ⤳* B] ;
    redty_ty_src {Γ A B s} : [Γ |- A ⤳* B @ s] -> [Γ |- A @ s] ;
    redty_term {Γ A B s} :
      [ Γ |- A ⤳* B : tSort s @ set] -> [Γ |- A ⤳* B @ s ] ;
    redty_refl {Γ A s} :
      [ Γ |- A @ s] ->
      [Γ |- A ⤳* A @ s] ;
    redty_trans {Γ s} ::
      Transitive (red_ty Γ s) ;
  }.

  Class RedTermProperties :=
  {
    redtm_wk {Γ Δ t u A s} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t ⤳* u : A @ s] -> [Δ |- t⟨ρ⟩ ⤳* u⟨ρ⟩ : A⟨ρ⟩ @ s] ;
    redtm_sound {Γ A t u s} : [Γ |- t ⤳* u : A @ s] -> [t ⤳* u] ;
    redtm_ty_src {Γ A t u s} : [Γ |- t ⤳* u : A @ s] -> [Γ |- t : A @ s] ;
    redtm_beta {Γ A sA B sB t u} :
      [ Γ |- A @ sA ] ->
      [ Γ ,, A @ sA |- t : B @ sB ] ->
      [ Γ |- u : A @ sA ] ->
      [ Γ |- tApp (tLambda A sA t) u sA ⤳* t[u..] : B[u..] @ sB ] ;
    redtm_natElimZero {Γ P hz hs} :
        [Γ ,, tNat @ set |- P @ set ] ->
        [Γ |- hz : P[tZero..] @ set] ->
        [Γ |- hs : elimSuccHypTy P @ set] ->
        [Γ |- tNatElim P hz hs tZero ⤳* hz : P[tZero..] @ set] ;
    redtm_natElimSucc {Γ P hz hs n} :
        [Γ ,, tNat @ set |- P @ set ] ->
        [Γ |- hz : P[tZero..] @ set] ->
        [Γ |- hs : elimSuccHypTy P @ set] ->
        [Γ |- n : tNat @ set] ->
        [Γ |- tNatElim P hz hs (tSucc n) ⤳* tApp (tApp hs n set) (tNatElim P hz hs n) set : P[(tSucc n)..] @ set] ;
    redtm_app {Γ A sA B sB f f' t} :
      [ Γ |- f ⤳* f' : tProd A sA B @ sB ] ->
      [ Γ |- t : A @ sA ] ->
      [ Γ |- tApp f t sA ⤳* tApp f' t sA : B[t..] @ sB ];
    redtm_natelim {Γ P hz hs n n'} :
      [ Γ,, tNat @ set |- P @ set ] ->
      [ Γ |- hz : P[tZero..] @ set ] ->
      [ Γ |- hs : elimSuccHypTy P @ set ] ->
      [ Γ |- n ⤳* n' : tNat @ set ] ->
      [ Γ |- tNatElim P hz hs n ⤳* tNatElim P hz hs n' : P[n..] @ set ];
    redtm_emptyelim {Γ P n n' s} :
      [ Γ,, tEmpty set @ set |- P @ s ] ->
      [ Γ |- n ⤳* n' : tEmpty set @ set ] ->
      [ Γ |- tEmptyElim set P n ⤳* tEmptyElim set P n' : P[n..] @ s ];
    redtm_fst_beta {Γ A B a b} :
      [Γ |- A @ set] ->
      [Γ ,, A @ set |- B @ set] ->
      [Γ |- a : A @ set] ->
      [Γ |- b : B[a..] @ set] ->
      [Γ |- tFst (tPair A B a b) ⤳* a : A @ set] ;
    redtm_fst {Γ A B p p'} :
      [Γ |- p ⤳* p' : tSig A B @ set] ->
      [Γ |- tFst p ⤳* tFst p' : A @ set] ;
    redtm_snd_beta {Γ A B a b} :
      [Γ |- A @ set] ->
      [Γ ,, A @ set |- B @ set] ->
      [Γ |- a : A @ set] ->
      [Γ |- b : B[a..] @ set] ->
      [Γ |- tSnd (tPair A B a b) ⤳* b : B[(tFst (tPair A B a b))..] @ set] ;
    redtm_snd {Γ A B p p'} :
      [Γ |- p ⤳* p' : tSig A B @ set] ->
      [Γ |- tSnd p ⤳* tSnd p' : B[(tFst p)..] @ set] ;
    redtm_idElimRefl {Γ A x P hr y A' z s} :
      [Γ |- A @ set] ->
      [Γ |- x : A @ set] ->
      [Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P @ s] ->
      [Γ |- hr : P[tRefl set A x .: x..] @ s] ->
      [Γ |- y : A @ set] ->
      [Γ |- A' @ set] ->
      [Γ |- z : A @ set] ->
      [Γ |- A ≅ A' @ set] ->
      [Γ |- x ≅ y : A @ set] ->
      [Γ |- x ≅ z : A @ set] ->
      [Γ |- tIdElim A x P hr y (tRefl set A' z) ⤳* hr : P[tRefl set A' z .: y..] @ s];
    redtm_idElim {Γ A x P hr y e e' s} :
      [Γ |- A @ set] ->
      [Γ |- x : A @ set] ->
      [Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P @ s] ->
      [Γ |- hr : P[tRefl set A x .: x..] @ s] ->
      [Γ |- y : A @ set] ->
      [Γ |- e ⤳* e' : tId set A x y @ set] ->
      [Γ |- tIdElim A x P hr y e ⤳* tIdElim A x P hr y e' : P[e .: y..] @ s];
    redtm_transport {Γ A x x' P hr y y' e s} :
      [Γ |- A @ set] ->
      [Γ |- x ≅ x' : A @ set] ->
      [x ⇶* x'] -> dnf x' ->
      [Γ ,, A @ set |- P @ s] ->
      [Γ |- hr : P[x..] @ s] ->
      [Γ |- y ≅ y' : A @ set] ->
      [y ⇶* y'] ->
      [Γ |- e : tId prop A x y @ prop] ->
      [Γ |- tTransport A x P hr y e ⤳* tTransport A x' P hr y' e : P[y..] @ s];
    redtm_evaltransport {Γ A x x' P hr y y' e s} :
      [Γ |- A @ set] ->
      [x ⇶* x'] -> dnf x' ->
      [Γ ,, A @ set |- P @ s] ->
      [Γ |- hr : P[x..] @ s] ->
      [y ⇶* y'] -> dnf y' ->
      eqnf x' y' ->
      [Γ |- x ≅ y : A @ set] ->
      [Γ |- e : tId prop A x y @ prop] ->
      [Γ |- tTransport A x P hr y e ⤳* hr : P[y..] @ s];
    redtm_squashElimInhabits {Γ A A' P h a} :
      [Γ |- A @ set] ->
      [Γ ,, tSquash A @ prop |- P @ prop] ->
      [Γ |- h : elimInhabitsHypTy A P @ prop] ->
      [Γ |- A' @ set] ->
      [Γ |- A ≅ A' @ set] ->
      [Γ |- a : A @ set] ->
      [Γ |- tSquashElim A P h (tInhabits A' a) ⤳* tApp h a set : P[(tInhabits A' a)..] @ prop];
    redtm_squashElim {Γ A P h t t'} :
      [Γ |- A @ set] ->
      [Γ ,, tSquash A @ prop |- P @ prop] ->
      [Γ |- h : elimInhabitsHypTy A P @ prop] ->
      [Γ |- t ⤳* t' : tSquash A @ prop] ->
      [Γ |- tSquashElim A P h t ⤳* tSquashElim A P h t' : P[t..] @ prop];
    redtm_boxElimReturn {Γ A A' P h a s} :
      [Γ |- A @ prop] ->
      [Γ ,, tBox A @ set |- P @ s] ->
      [Γ |- h : elimBoxHypTy A P @ s] ->
      [Γ |- A' @ prop] ->
      [Γ |- A ≅ A' @ prop] ->
      [Γ |- a : A @ prop] ->
      [Γ |- tBoxElim A P h (tReturn A' a) ⤳* tApp h a prop : P[(tReturn A' a)..] @ s];
    redtm_boxElim {Γ A P h t t' s} :
      [Γ |- A @ prop] ->
      [Γ ,, tBox A @ set |- P @ s] ->
      [Γ |- h : elimBoxHypTy A P @ s] ->
      [Γ |- t ⤳* t' : tBox A @ set] ->
      [Γ |- tBoxElim A P h t ⤳* tBoxElim A P h t' : P[t..] @ s];
    redtm_quote {Γ A t t'} :
      [Γ |- A @ set] ->
      [Γ |- t ≅ t' : A @ set] ->
      [t ⇶* t'] ->
      [Γ |- tQuote A t ⤳* tQuote A t' : tNat @ set ];
    redtm_inject_eval {Γ A X t u x} :
      [Γ |- A @ set] ->
      [Γ |- X @ set] ->
      [Γ |- t : A @ set] ->
      [Γ |- u : A @ set] ->
      [Γ |- x : X @ set] ->
      [Γ |- X ≅ tNat @ set] ->
      [Γ |- x ≅ tQuote A t : tNat @ set] ->
      [Γ |- x ≅ tQuote A u : tNat @ set] ->
      [Γ |- tInject A t u (tRefl set X x) ⤳* tRefl set A t : tId set A t u @ set ];
    redtm_inject {Γ A t u e e'} :
      [Γ |- A @ set] ->
      [Γ |- t : A @ set] ->
      [Γ |- u : A @ set] ->
      [Γ |- e ⤳* e' : tId set tNat (tQuote A t) (tQuote A u) @ set] ->
      [Γ |- tInject A t u e ⤳* tInject A t u e' : tId set A t u @ set];
    redtm_evalquote {Γ A t} :
      [Γ |- A @ set] ->
      [Γ |- t ≅ t : A @ set] -> dnf t -> closed0 t ->
      [Γ |- tQuote A t ⤳* qNat (quote (erase t)) : tNat @ set];
(*     redtm_evalstep {Γ t u k n} : *)
(*       [Γ |- t ≅ t : arr tNat tNat @ set] -> *)
(*       [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*       dnf t -> closed0 t -> *)
(*       EvalStep Γ t u k n -> *)
(*       [Γ |- tStep t (qNat u) ⤳* qNat k : tNat @ set ]; *)
(*     redtm_step {Γ t t' u u'} : *)
(*       [Γ |- t ≅ t' : arr tNat tNat @ set] -> *)
(*       [Γ |- u ≅ u' : tNat @ set] -> *)
(*       [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*       [ t ⇶* t' ] -> *)
(*       [ u ⇶* u' ] -> *)
(*       dnf t' -> dnf u' -> *)
(*       [Γ |- tStep t u ⤳* tStep t' u' : tNat @ set ]; *)
(*     redtm_evalreflect {Γ t t₀ u k n} : *)
(*       [Γ |- t ≅ t₀ : arr tNat tNat @ set] -> *)
(*       [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*       dnf t₀ -> closed0 t₀ -> *)
(*       EvalStep Γ t₀ u k n -> *)
(*       [Γ |- tReflect t₀ (qNat u) ⤳* qEvalTm k n : tTotal t (qNat u) @ set ]; *)
(*     redtm_reflect {Γ t t' u u'} : *)
(*       [Γ |- t ≅ t' : arr tNat tNat @ set] -> *)
(*       [Γ |- u ≅ u' : tNat @ set] -> *)
(*       [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*       [ t ⇶* t' ] -> *)
(*       [ u ⇶* u' ] -> *)
(*       dnf t' -> dnf u' -> *)
(*       [Γ |- tReflect t u ⤳* tReflect t' u' : tTotal t u @ set ]; *)
    redtm_conv {Γ t u A A' s} :
      [Γ |- t ⤳* u : A @ s] ->
      [Γ |- A ≅ A' @ s] ->
      [Γ |- t ⤳* u : A' @ s] ;
    redtm_refl {Γ A t s} :
      [ Γ |- t : A @ s] ->
      [Γ |- t ⤳* t : A @ s] ;
    redtm_trans {Γ s A} ::
      Transitive (red_tm Γ s A) ;
  }.

End GenericTyping.

(** This class bundles together the various predicate and relations, and their
properties all together. Most of the logical relation is constructed over an
abstract instance of this class. *)

Class GenericTypingProperties `(ta : tag)
  `(WfContext ta) `(WfType ta) `(Typing ta)
  `(ConvType ta) `(ConvTerm ta) `(ConvNeuConv ta)
  `(RedType ta) `(RedTerm ta)
:=
{
  wfc_prop :: WfContextProperties ;
  wfty_prop :: WfTypeProperties ;
  typ_prop :: TypingProperties ;
  convty_prop :: ConvTypeProperties ;
  convtm_prop :: ConvTermProperties ;
  convne_prop :: ConvNeuProperties ;
  redty_prop :: RedTypeProperties ;
  redtm_prop :: RedTermProperties ;
}.

Class SNTypingProperties `(ta : tag) `(WfContext ta) `(WfType ta) `(Typing ta) `(ConvType ta) `(ConvTerm ta)
:= {
  snty_nf : forall Γ A t u s, [ Γ |- t ≅ u : A @ s ] ->
    ∑ (t₀ : term), ∑ (u₀ : term), isNf t t₀ × isNf u u₀ × [Γ |- t ≅ t₀ : A @ s] × [Γ |- u ≅ u₀ : A @ s] ×
    (* Convertible irrelevant terms are normalizing but have unrelated normal forms. *)
    (s = set -> eqnf t₀ u₀);
  (* Terms are scoped in a way that is compatible with sorts, so that variables living in
    propositions are indeed irrelevant. *)
  snty_scoped_l : forall Γ A t u s, [ Γ |- t ≅ u : A @ s ] -> sscoped (ctx_sorts Γ) s t;
  snty_scoped_ty_l : forall Γ A B s, [ Γ |- A ≅ B @ s ] -> sscoped (ctx_sorts Γ) set A;
}.

Class SNCompleteTypingProperties `(ta : tag) `(WfContext ta) `(WfType ta) `(Typing ta) `(ConvType ta) `(ConvTerm ta) `(ConvNeuConv ta)
:= {
  sncmp_convtm : forall Γ A t t' t₀ u u' u₀ s, [Γ |- t ≅ t' : A @ s] -> [Γ |- u ≅ u' : A @ s] -> isNf t t₀ -> isNf u u₀ -> eqnf t₀ u₀ ->
    (* we could also ask: *)
    (* [Γ |- t ≅ t₀ : A @ s] -> [Γ |- u ≅ u₀ : A @ s] -> *)
    [Γ |- t ≅ u : A @ s];
  sncmp_convneu : forall Γ A t t' t₀ u u' u₀ s, [Γ |- t ~ t' : A @ s] -> [Γ |- u ~ u' : A @ s] -> isNf t t₀ -> isNf u u₀ -> eqnf t₀ u₀ ->
    (* we could also ask: *)
    (* [Γ |- t ≅ t₀ : A @ s] -> [Γ |- u ≅ u₀ : A @ s] -> *)
    [Γ |- t ~ u : A @ s];
}.

(** Hints for gen_typing *)
(* Priority 0 *)
#[export] Hint Resolve wfc_wft wfc_ty wfc_convty wfc_convtm wfc_redty wfc_redtm : gen_typing.
(* Priority 2 *)
#[export] Hint Resolve wfc_nil wfc_cons | 2 : gen_typing.
#[export] Hint Resolve wft_wk wft_U wft_PROP wft_prod wft_sig wft_Id wft_squash wft_box | 2 : gen_typing.
#[export] Hint Resolve ty_wk ty_var ty_prod ty_lam ty_app ty_nat ty_empty ty_zero ty_succ ty_natElim ty_emptyElim ty_sig ty_pair ty_fst ty_snd ty_Id ty_refl ty_IdElim ty_squash ty_inhabits ty_squashElim ty_box ty_return ty_boxElim | 2 : gen_typing.
#[export] Hint Resolve convty_wk convty_uni convty_PROP convty_prod convty_sig convty_Id convty_squash convty_box | 2 : gen_typing.
#[export] Hint Resolve convtm_wk convtm_prod convtm_sig convtm_eta convtm_nat convtm_empty convtm_zero convtm_succ convtm_eta_sig convtm_Id convtm_refl convtm_squash convtm_inhabits convtm_box convtm_return | 2 : gen_typing.
#[export] Hint Resolve convneu_wk convneu_var convneu_app convneu_natElim convneu_emptyElim convneu_emptyPropElim convneu_fst convneu_snd convneu_IdElim convneu_squashElim convneu_boxElim | 2 : gen_typing.
#[export] Hint Resolve redty_ty_src redtm_ty_src | 2 : gen_typing.
(* Priority 4 *)
#[export] Hint Resolve wft_term convty_term convtm_convneu | 4 : gen_typing.
(* Priority 6 *)
#[export] Hint Resolve ty_conv ty_exp convty_exp convtm_exp convtm_conv convneu_conv redtm_conv | 6 : gen_typing.

(** A tactic to transform applications of (untyped) renamings back to (well-typed) weakenings,
so that we can use stability by weakening. *)

Ltac renToWk0 judg :=
  lazymatch judg with
  (** Type judgement, weakening *)
  | [?X ,, ?Y @ ?sY |- ?T⟨↑⟩ @ _ ] =>
    replace T⟨↑⟩ with T⟨@wk1 X sY Y⟩ by apply (wk1_ren_on X sY Y T)
  (** Type judgement, lifting of weakening *)
  | [?X ,, ?Y @ ?sY ,, ?Z⟨↑⟩ @ ?sZ |- _ @ _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 X sY Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y @ ?sY ,, ?Z⟨_⟩ @ ?sZ |- ?T⟨upRen_term_term ↑⟩ @ _ ] =>
    replace T⟨upRen_term_term ↑⟩ with T⟨wk_up sZ Z (@wk1 X sY Y)⟩ by apply wk_up_wk1_ren_on
  (* Type judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ @ ?sY  |- ?T⟨upRen_term_term _⟩ @ _ ] =>
    replace T⟨upRen_term_term r⟩ with T⟨wk_up sY Y r⟩ by apply wk_up_wk1_ren_on

  (** Type conversion judgement, weakening *)
  | [?X ,, ?Y @ ?sY |- ?T⟨↑⟩ ≅ _ @ _ ] =>
    replace T⟨↑⟩ with T⟨@wk1 X sY Y⟩ by apply (wk1_ren_on X sY Y T)
  | [?X ,, ?Y @ ?sY |- _ ≅ ?T⟨↑⟩ @ _ ] =>
    replace T⟨↑⟩ with T⟨@wk1 X sY Y⟩ by apply (wk1_ren_on X sY Y T)
  (** Type conversion judgement, lifting of weakening *)
  | [?X ,, ?Y @ ?sY ,, ?Z⟨↑⟩ @ ?sZ |- _ ≅ _ @ _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 X sY Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y @ ?sY ,, ?Z⟨_⟩ @ ?sZ |- ?T⟨upRen_term_term ↑⟩ ≅ _ @ _ ] =>
    replace T⟨upRen_term_term ↑⟩ with T⟨wk_up sZ Z (@wk1 X sY Y)⟩ by apply wk_up_wk1_ren_on
  | [?X ,, ?Y @ ?sY ,, ?Z⟨_⟩ @ ?sZ |- _ ≅ ?T⟨upRen_term_term ↑⟩ @ _ ] =>
    replace T⟨upRen_term_term ↑⟩ with T⟨wk_up sZ Z (@wk1 X sY Y)⟩ by apply wk_up_wk1_ren_on
  (* Type conversion judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ @ ?sY  |- ?T⟨upRen_term_term _⟩ ≅ _ @ _ ] =>
    replace T⟨upRen_term_term r⟩ with T⟨wk_up sY Y r⟩ by apply wk_up_wk1_ren_on
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ @ ?sY  |- _ ≅ ?T⟨upRen_term_term _⟩ @ _ ] =>
    replace T⟨upRen_term_term r⟩ with T⟨wk_up sY Y r⟩ by apply wk_up_wk1_ren_on

  (** Term judgement, weakening *)
  | [?X ,, ?Y @ ?sY |- _ : ?T⟨↑⟩ @ _ ] =>
    replace T⟨↑⟩ with T⟨@wk1 X sY Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y @ ?sY |- ?t⟨↑⟩ : _ @ _ ] =>
    replace t⟨↑⟩ with t⟨@wk1 X sY Y⟩ by apply wk1_ren_on
  (** Term judgement, lifting of weakening *)
  | [?X ,, ?Y @ ?sY ,, ?Z⟨↑⟩ @ ?sZ |- _ : _ @ _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 X sY Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y @ ?sY ,, ?Z⟨_⟩ @ ?sZ |- _ : ?T⟨upRen_term_term ↑⟩ @ _ ] =>
    replace T⟨upRen_term_term ↑⟩ with T⟨wk_up sZ Z (@wk1 X sY Y)⟩ by apply wk_up_wk1_ren_on
  | [?X ,, ?Y @ ?sY ,, ?Z⟨_⟩ @ ?sZ |- ?t⟨upRen_term_term ↑⟩ : _ @ _ ] =>
    replace t⟨upRen_term_term ↑⟩ with t⟨wk_up sZ Z (@wk1 X sY Y)⟩ by apply wk_up_wk1_ren_on
  (** Term judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ @ ?sY |- _ : ?T⟨upRen_term_term _⟩ @ _ ] =>
    replace T⟨upRen_term_term r⟩ with T⟨wk_up sY Y r⟩ by apply wk_up_ren_on
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ @ ?sY |- ?t⟨upRen_term_term _⟩ : _ @ _ ] =>
    replace t⟨upRen_term_term r⟩ with t⟨wk_up sY Y r⟩ by apply wk_up_ren_on

  (** Term conversion judgement, weakening *)
  | [?X ,, ?Y @ ?sY |- _ ≅ _ : ?T⟨↑⟩ @ _ ] =>
    replace T⟨↑⟩ with T⟨@wk1 X sY Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y @ ?sY |- ?t⟨↑⟩ ≅ _ : _ @ _ ] =>
    replace t⟨↑⟩ with t⟨@wk1 X sY Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y @ ?sY |- _ ≅ ?t⟨↑⟩ : _ @ _ ] =>
    replace t⟨↑⟩ with t⟨@wk1 X sY Y⟩ by apply wk1_ren_on
  (** Term conversion judgement, lifting of weakening *)
  | [?X ,, ?Y @ ?sY ,, ?Z⟨↑⟩ @ ?sZ |- _ ≅ _ : _ @ _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 X sY Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y @ ?sY ,, ?Z⟨_⟩ @ ?sZ |- _ ≅ _ : ?T⟨upRen_term_term ↑⟩ @ _ ] =>
    replace T⟨upRen_term_term ↑⟩ with T⟨wk_up sZ Z (@wk1 X sY Y)⟩ by apply wk_up_wk1_ren_on
  | [?X ,, ?Y @ ?sY ,, ?Z⟨_⟩ @ ?sZ |- ?t⟨upRen_term_term ↑⟩ ≅ _ : _ @ _ ] =>
    replace t⟨upRen_term_term ↑⟩ with t⟨wk_up sZ Z (@wk1 X sY Y)⟩ by apply wk_up_wk1_ren_on
  | [?X ,, ?Y @ ?sY ,, ?Z⟨_⟩ @ ?sZ |- _ ≅ ?t⟨upRen_term_term ↑⟩ : _ @ _ ] =>
    replace t⟨upRen_term_term ↑⟩ with t⟨wk_up sZ Z (@wk1 X sY Y)⟩ by apply wk_up_wk1_ren_on
  (** Term conversion judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ @ ?sY |- _ ≅ _ : ?T⟨upRen_term_term _⟩ @ _ ] =>
    replace T⟨upRen_term_term r⟩ with T⟨wk_up sY Y r⟩ by apply wk_up_ren_on
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ @ ?sY |- ?t⟨upRen_term_term _⟩ ≅ _ : _ @ _ ] =>
    replace t⟨upRen_term_term r⟩ with t⟨wk_up sY Y r⟩ by apply wk_up_ren_on
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ @ ?sY |- _ ≅ ?t⟨upRen_term_term _⟩ : _ @ _ ] =>
    replace t⟨upRen_term_term r⟩ with t⟨wk_up sY Y r⟩ by apply wk_up_ren_on


  end.

Ltac renToWk :=
  fold ren_term;
  repeat change (ren_term ?x ?y) with y⟨x⟩;
  repeat change S with ↑;
  repeat lazymatch goal with
  | [ _ : _ |- ?G] => renToWk0 G
  end.


(** ** Easy consequences of the previous properties. *)

Section GenericConsequences.
  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeProperties}
  `{!TypingProperties} `{!ConvTypeProperties}
  `{!ConvTermProperties} `{!ConvNeuProperties}
  `{!RedTypeProperties} `{!RedTermProperties}.

  (** *** Meta-conversion *)
  (** Similar to conversion, but using a meta-level equality rather
  than a conversion *)

  Lemma typing_meta_conv (Γ : context) (t A A' : term) (s : sort) :
    [Γ |- t : A @ s] ->
    A' = A ->
    [Γ |- t : A' @ s].
  Proof.
    now intros ? ->.
  Qed.

  Lemma convtm_meta_conv (Γ : context) (t u u' A A' : term) (s : sort) :
    [Γ |- t ≅ u : A @ s] ->
    A' = A ->
    u' = u ->
    [Γ |- t ≅ u' : A' @ s].
  Proof.
    now intros ? -> ->.
  Qed.

  Lemma convne_meta_conv (Γ : context) (t u u' A A' : term) (s : sort) :
    [Γ |- t ~ u : A @ s] ->
    A' = A ->
    u' = u ->
    [Γ |- t ~ u' : A' @ s].
  Proof.
    now intros ? -> ->.
  Qed.

  Lemma redtm_meta_conv (Γ : context) (t u u' A A' : term) (s : sort) :
    [Γ |- t ⤳* u : A @ s] ->
    A' = A ->
    u' = u ->
    [Γ |- t ⤳* u' : A' @ s].
  Proof.
    now intros ? -> ->.
  Qed.

  Lemma redtmwf_meta_conv_ty (Γ : context) (t u A A' : term) (s : sort) :
    [Γ |- t :⤳*: u : A @ s] ->
    A' = A ->
    [Γ |- t :⤳*: u : A' @ s].
  Proof.
    now intros ? ->.
  Qed.

  (** *** Properties of well-typed reduction *)

  Lemma tyr_wf_l {Γ A B s} : [Γ |- A :⤳*: B @ s] -> [Γ |- A @ s].
  Proof.
    intros []; now eapply redty_ty_src.
  Qed.

  Lemma tmr_wf_l {Γ t u A s} : [Γ |- t :⤳*: u : A @ s] -> [Γ |- t : A @ s].
  Proof.
    intros []; now eapply redtm_ty_src.
  Qed.

  #[local] Hint Resolve tyr_wf_l tmr_wf_l : gen_typing.
  #[local] Hint Resolve redty_wk redty_term redty_refl redtm_wk redtm_app redtm_refl | 2 : gen_typing.
  #[local] Hint Resolve redtm_beta redtm_natElimZero redtm_natElimSucc | 2 : gen_typing.
  #[local] Hint Resolve  redtm_conv | 6 : gen_typing.

  Lemma redty_red {Γ A B s} :
      [Γ |- A ⤳* B @ s] -> [ A ⤳* B ].
  Proof.
    intros ?%redty_sound.
    assumption.
  Qed.

  Lemma redtm_red {Γ t u A s} :
      [Γ |- t ⤳* u : A @ s] ->
      [t ⤳* u].
  Proof.
    intros ?%redtm_sound.
    assumption.
  Qed.

  #[local] Hint Resolve redty_red  redtm_red | 2 : gen_typing.

  Lemma redtywf_wk {Γ Δ A B s} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A :⤳*: B @ s] -> [Δ |- A⟨ρ⟩ :⤳*: B⟨ρ⟩ @ s].
  Proof.
    intros ? []; constructor; gen_typing.
  Qed.

  Lemma redtywf_red {Γ A B s} : [Γ |- A :⤳*: B @ s] -> [A ⤳* B].
  Proof.
    intros []; now eapply redty_red.
  Qed.

  Lemma redtywf_term {Γ A B s} :
      [ Γ |- A :⤳*: B : tSort s @ set] -> [Γ |- A :⤳*: B @ s ].
  Proof.
    intros []; constructor; gen_typing.
  Qed.

  Lemma redtywf_refl {Γ A s} : [Γ |- A @ s] -> [Γ |- A :⤳*: A @ s].
  Proof.  constructor; gen_typing.  Qed.

  #[global]
  Instance redtywf_trans {Γ s} : Transitive (TypeRedWf Γ s). (* fun A B => [Γ |- A :⤳*: B @ s] *)
  Proof.
    intros ??? [] []; unshelve econstructor; try etransitivity; tea.
  Qed.

  (** Almost all of the RedTermProperties can be derived
    for the well-formed reduction [Γ |- t :⤳*: u : A @ s]
    but for application (which requires stability of typing under substitution). *)

  Definition redtmwf_wk {Γ Δ t u A s} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t :⤳*: u : A @ s] -> [Δ |- t⟨ρ⟩ :⤳*: u⟨ρ⟩ : A⟨ρ⟩ @ s].
  Proof.  intros ? []; constructor; gen_typing. Qed.

  Definition redtmwf_red {Γ t u A s} :
    [Γ |- t :⤳*: u : A @ s] -> [t ⤳* u].
  Proof. intros []; now eapply redtm_red. Qed.

  Definition redtmwf_conv {Γ} {t u A B s} :
      [Γ |- t :⤳*: u : A @ s] ->
      [Γ |- A ≅ B @ s ] ->
      [Γ |- t :⤳*: u : B @ s].
  Proof.
    intros [wfl red] ?.
    constructor.
    all: gen_typing.
  Qed.

  Lemma redtmwf_refl {Γ a A s} : [Γ |- a : A @ s] -> [Γ |- a :⤳*: a : A @ s].
  Proof.
    constructor; tea.
    now apply redtm_refl.
  Qed.

  #[global]
  Instance redtmwf_trans {Γ s A} : Transitive (TermRedWf Γ s A). (*fun t u => [Γ |- t :⤳*: u : A @ s]*)
  Proof.
    intros ??? [] []; unshelve econstructor; try etransitivity; tea.
  Qed.

  Definition convty_wfexp {Γ A A' B B' s} :
    [Γ |- A :⤳*: A' @ s] ->
    [Γ |- B :⤳*: B' @ s] ->
    [Γ |- A' ≅ B' @ s] ->
    [Γ |- A ≅ B @ s].
  Proof.
    intros; eapply convty_exp; gtyping.
  Qed.

  Definition convtm_wfexp {Γ A A' t t' u u' s} :
    [Γ |- A :⤳*: A' @ s] ->
    [Γ |- t :⤳*: t' : A' @ s] ->
    [Γ |- u :⤳*: u' : A' @ s] ->
    [Γ |- t' ≅ u' : A' @ s] ->
    [Γ |- A' ≅ A' @ s] ->
    [Γ |- t ≅ u : A @ s].
  Proof.
    intros.
    assert [Γ |- A' ≅ A @ s] by (eapply convty_wfexp; tea; gtyping).
    eapply convtm_conv; tea.
    eapply convtm_exp; tea; gtyping.
  Qed.


  Lemma redtmwf_app {Γ A sA B sB f f' t} :
    [ Γ |- f :⤳*: f' : tProd A sA B @ sB ] ->
    [ Γ |- t : A @ sA ] ->
    [ Γ |- tApp f t sA :⤳*: tApp f' t sA : B[t..] @ sB ].
  Proof.
    intros [] ?; constructor; gen_typing.
  Qed.

  Lemma redtmwf_appwk {Γ Δ A sA B B' sB t u a} (ρ : Δ ≤ Γ) :
    [Γ |- t :⤳*: u : tProd A sA B @ sB] ->
    [Δ |- a : A⟨ρ⟩ @ sA] ->
    B' = B⟨upRen_term_term ρ⟩[a..] ->
    [Δ |- tApp t⟨ρ⟩ a sA :⤳*: tApp u⟨ρ⟩ a sA : B' @ sB].
  Proof.
    intros redtu **.
    eapply redtmwf_meta_conv_ty; tea.
    eapply redtmwf_app; tea.
    unshelve eapply (redtmwf_wk ρ _ redtu).
    gen_typing.
  Qed.

  Lemma redtmwf_natElimZero {Γ P hz hs} :
    [Γ ,, tNat @ set |- P @ set ] ->
    [Γ |- hz : P[tZero..] @ set] ->
    [Γ |- hs : elimSuccHypTy P @ set] ->
    [Γ |- tNatElim P hz hs tZero :⤳*: hz : P[tZero..] @ set].
  Proof.
    intros ???; constructor; tea; gen_typing.
  Qed.

  (** *** Properties of well-typing *)

  Definition well_typed_well_formed Γ t : well_typed Γ t -> well_formed Γ t :=
  fun w =>
  {|
    well_formed_class := isterm (well_typed_type Γ t w) (well_typed_sort Γ t w) ;
    well_formed_typed := well_typed_typed Γ t w
  |}.

  #[warning="-uniform-inheritance"]Coercion well_typed_well_formed : well_typed >-> well_formed.

  Definition well_formed_well_typed Γ t (w : well_formed Γ t) : (well_typed Γ t + ∑ s, [Γ |- t @ s]) :=
  (match (well_formed_class _ _ w) as c return
      (match c with
      | istype s => [Γ |-[ ta ] t @ s]
      | isterm A s => [Γ |-[ ta ] t : A @ s]
      end -> well_typed Γ t + ∑ s, [Γ |-[ ta ] t @ s])
  with
  | istype s => fun w' => inr (s; w')
  | isterm A s => fun w' => inl {| well_typed_type := A ; well_typed_sort := s ; well_typed_typed := w' |}
    end) (well_formed_typed _ _ w).

  (** *** Derived typing, reduction and conversion judgements *)

  Lemma ty_var0 {Γ A s} :
    [Γ |- A @ s] ->
    [Γ ,, A @ s |- tRel 0 : A⟨↑⟩ @ s].
  Proof.
    intros; refine (ty_var _ (in_here _ _ _)); gen_typing.
  Qed.

  Lemma wft_simple_arr {Γ A B} :
    [Γ |- A @ set] ->
    [Γ |- B @ set] ->
    [Γ |- arr A B @ set].
  Proof.
    intros. eapply wft_prod; renToWk; tea.
    eapply wft_wk; gen_typing.
  Qed.

  Lemma convty_simple_arr {Γ A A' B B'} :
    [Γ |- A @ set] ->
    [Γ |- A ≅ A' @ set] ->
    [Γ |- B ≅ B' @ set] ->
    [Γ |- arr A B ≅ arr A' B' @ set].
  Proof.
    intros; eapply convty_prod; tea.
    renToWk; eapply convty_wk; gen_typing.
  Qed.

  Lemma ty_simple_app {Γ A B f a} :
    [Γ |- A @ set] ->
    [Γ |- B @ set] ->
    [Γ |- f : arr A B @ set] ->
    [Γ |- a : A @ set] ->
    [Γ |- tApp f a set : B @ set].
  Proof.
    intros. replace B with B⟨shift⟩[a..] by now asimpl.
    eapply ty_app; tea.
  Qed.

  Lemma convneu_simple_app {Γ f g t u A B} :
      [ Γ |- f ~ g : arr A B @ set ] ->
      [ Γ |- t ≅ u : A @ set ] ->
      [ Γ |- tApp f t set ~ tApp g u set : B @ set ].
  Proof.
    intros.
    replace B with B⟨↑⟩[t..] by now asimpl.
    now eapply convneu_app.
  Qed.

  #[local]
  Hint Resolve ty_simple_app : gen_typing.

  Lemma wft_wk1 {Γ A B sA sB} : [Γ |- A @ sA] -> [Γ |- B @ sB] -> [Γ ,, A @ sA |- B⟨↑⟩ @ sB].
  Proof.
    intros; renToWk; eapply wft_wk; gen_typing.
  Qed.

  Lemma ty_id {Γ A B C} :
    [Γ |- A @ set] ->
    [Γ |- A ≅ B @ set] ->
    [Γ |- A ≅ C @ set] ->
    [Γ |- idterm A : arr B C @ set].
  Proof.
    intros.
    eapply ty_conv.
    2: eapply convty_simple_arr; cycle 1; tea.
    eapply ty_lam; tea.
    now eapply ty_var0.
  Qed.

  Lemma ty_id' {Γ A} :
    [Γ |- A @ set] ->
    [Γ |- idterm A : arr A A @ set].
  Proof.
    intros.
    (* eapply ty_conv. *)
    (* 2: eapply convty_simple_arr; cycle 1; tea. *)
    eapply ty_lam; tea.
    now eapply ty_var0.
  Qed.

  Lemma redtm_id_beta {Γ a A} :
    [Γ |- A @ set] ->
    [Γ |- A ≅ A @ set] ->
    [Γ |- a : A @ set] ->
    [Γ |- tApp (idterm A) a set ⤳* a : A @ set].
  Proof.
    intros.
    eapply redtm_meta_conv.
    1: eapply redtm_beta; tea.
    + now eapply ty_var0.
    + cbn; now bsimpl.
    + now asimpl.
  Qed.

  Lemma convtm_id {Γ A A' B C} :
    [|- Γ] ->
    [Γ |- A @ set] ->
    [Γ |- A' @ set] ->
    [Γ |- A ≅ A' @ set] ->
    [Γ |- A ≅ B @ set] ->
    [Γ |- A ≅ C @ set] ->
    [Γ,, A @ set |- tRel 0 ≅ tRel 0 : A⟨↑⟩ @ set] ->
    [Γ |- idterm A ≅ idterm A' : arr B C @ set].
  Proof.
    intros.
    assert [Γ |- A ≅ A @ set] by (etransitivity; tea; now symmetry).
    eapply convtm_conv.
    2: eapply convty_simple_arr; cycle 1; tea.
    eapply convtm_eta; tea.
    { renToWk; apply wft_wk; [eapply wfc_cons|]; tea. }
    2:{ econstructor; first [now eapply lrefl|now eapply ty_var0|tea]. }
    3:{ econstructor; first [now eapply lrefl|now eapply ty_var0|tea].
        eapply ty_conv; [eapply ty_var0|]; tea.
        rewrite <- !wk1_ren_on with (Γ := Γ) (s := set) (F := A').
        eapply convty_wk; [|now symmetry].
        now eapply wfc_cons.
    }
    1,2: eapply ty_id; tea; now symmetry.
    assert [|- Γ,, A @ set] by gen_typing.
    assert [Γ,, A @ set |-[ ta ] A⟨@wk1 Γ set A⟩ @ set] by now eapply wft_wk.
    eapply convtm_exp.
    - cbn. eapply redtm_id_beta.
      3: now eapply ty_var0.
      1,2: renToWk; tea; now eapply convty_wk.
    - cbn.
      assert [Γ,, A @ set |- A'⟨↑⟩ ≅ A⟨↑⟩ @ set]
        by (renToWk; symmetry; now eapply convty_wk).
      eapply redtm_conv; tea.
      eapply redtm_id_beta.
      1: renToWk; now eapply wft_wk.
      1: now eapply lrefl.
      eapply ty_conv. 2: now symmetry.
      now eapply ty_var0.
    - renToWk; tea; now eapply convty_wk.
    - now eapply ty_var0.
    - now eapply ty_var0.
    - renToWk; tea; now eapply convty_wk.
    - eassumption.
  Qed.

  Lemma ty_comp {Γ A B C f g} :
    [Γ |- A @ set] ->
    [Γ |- B @ set] ->
    [Γ |- C @ set] ->
    [Γ |- g : arr A B @ set] ->
    [Γ |- f : arr B C @ set] ->
    [Γ |- comp A f g : arr A C @ set].
  Proof.
    intros tyA tyB **.
    eapply ty_lam; tea.
    assert [|- Γ,, A @ set] by gen_typing.
    pose (r := @wk1 Γ set A).
    eapply ty_simple_app; renToWk.
    - unshelve eapply (wft_wk _ _ tyB) ; tea.
    - now eapply wft_wk.
    - replace (arr _ _) with (arr B C)⟨r⟩ by (unfold r; now bsimpl).
      now eapply ty_wk.
    - eapply ty_simple_app; renToWk.
      + unshelve eapply (wft_wk _ _ tyA) ; tea.
      + now eapply wft_wk.
      + replace (arr _ _) with (arr A B)⟨r⟩ by (unfold r; now bsimpl).
        now eapply ty_wk.
      + unfold r; rewrite wk1_ren_on; now refine (ty_var _ (in_here _ _ _)).
  Qed.

  Lemma redtm_comp_beta {Γ A B C f g a} :
    [Γ |- A @ set] ->
    [Γ |- B @ set] ->
    [Γ |- C @ set] ->
    [Γ |- f : arr A B @ set] ->
    [Γ |- g : arr B C @ set] ->
    [Γ |- a : A @ set] ->
    [Γ |- tApp (comp A g f) a set ⤳* tApp g (tApp f a set) set : C @ set].
  Proof.
    intros hA hB hC hf hg ha.
    eapply redtm_meta_conv.
    1: eapply redtm_beta; tea.
    + eapply ty_simple_app.
      4: eapply ty_simple_app.
      1,2,4,5: eapply wft_wk1; [gen_typing|].
      1: exact hB. 1: exact hC. 1: exact hA. 1: tea.
      1,2: rewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      now eapply ty_var0.
    + cbn; now bsimpl.
    + now asimpl.
  Qed.

  Lemma convtm_comp_app {Γ A B C f f' g g'} :
    [|- Γ] ->
    [Γ |- A @ set] ->
    [Γ |- B @ set] ->
    [Γ |- C @ set] ->
    [Γ |- C ≅ C @ set] ->
    [Γ |- f : arr A B @ set] ->
    [Γ |- f' : arr A B @ set] ->
    [Γ |- g : arr B C @ set] ->
    [Γ |- g' : arr B C @ set] ->
    [Γ,, A @ set |- tApp g⟨↑⟩ (tApp f⟨↑⟩ (tRel 0) set) set ≅ tApp g'⟨↑⟩ (tApp f'⟨↑⟩ (tRel 0) set) set : C⟨↑⟩ @ set] ->
    [Γ ,, A @ set |- tApp (comp A g f)⟨↑⟩ (tRel 0) set ≅ tApp (comp A g' f')⟨↑⟩ (tRel 0) set : C⟨↑⟩ @ set].
  Proof.
    intros.
    eapply convtm_exp.
    - cbn.
      do 2 rewrite <- shift_upRen.
      eapply redtm_comp_beta.
      5: erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      4: erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      1-3: now eapply wft_wk1.
      now eapply ty_var0.
    - cbn. do 2 rewrite <- shift_upRen.
      eapply redtm_comp_beta.
      5: erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      4: erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      1-3: now eapply wft_wk1.
      now eapply ty_var0.
    - now eapply wft_wk1.
    - eapply @ty_simple_app with (A := B⟨↑⟩).
      + now eapply wft_wk1.
      + now eapply wft_wk1.
      + erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      + eapply @ty_simple_app with (A := A⟨↑⟩); [now eapply wft_wk1|now eapply wft_wk1| |now eapply ty_var0].
        erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
    - eapply @ty_simple_app with (A := B⟨↑⟩).
      + now eapply wft_wk1.
      + now eapply wft_wk1.
      + erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      + eapply @ty_simple_app with (A := A⟨↑⟩); [now eapply wft_wk1|now eapply wft_wk1| |now eapply ty_var0].
        erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
    - renToWk; apply convty_wk; gen_typing.
    - assumption.
  Qed.


  Lemma convtm_comp {Γ A B C f f' g g'} :
    [|- Γ] ->
    [Γ |- A @ set] ->
    [Γ |- A ≅ A @ set] ->
    [Γ |- B @ set] ->
    [Γ |- C @ set] ->
    [Γ |- C ≅ C @ set] ->
    [Γ |- f : arr A B @ set] ->
    [Γ |- f' : arr A B @ set] ->
    [Γ |- g : arr B C @ set] ->
    [Γ |- g' : arr B C @ set] ->
    [Γ,, A @ set |-[ ta ] tApp g⟨↑⟩ (tApp f⟨↑⟩ (tRel 0) set) set ≅ tApp g'⟨↑⟩ (tApp f'⟨↑⟩ (tRel 0) set) set : C⟨↑⟩ @ set] ->
    [Γ |- comp A g f ≅ comp A g' f' : arr A C @ set].
  Proof.
    intros.
    assert (Hup : forall X Y h, [Γ |- h : arr X Y @ set] -> [Γ,, A @ set |- h⟨↑⟩ : arr X⟨↑⟩ Y⟨↑⟩ @ set]).
    { intros; rewrite <- arr_ren1, <- !(wk1_ren_on Γ set A).
      apply (ty_wk (@wk1 Γ set A)); [|now rewrite wk1_ren_on].
      now eapply wfc_cons. }
    eapply convtm_eta; tea.
    { renToWk; apply wft_wk; [eapply wfc_cons|]; tea. }
    2:{ assert [Γ,, A @ set |-[ ta ] tApp g⟨↑⟩ (tApp f⟨↑⟩ (tRel 0) set) set : C⟨↑⟩ @ set].
        { eapply (ty_simple_app (A := B⟨↑⟩)); first [now eapply wft_wk1|now apply Hup|idtac].
          eapply (ty_simple_app (A := A⟨↑⟩)); first [now eapply wft_wk1|now apply Hup|idtac].
          now eapply ty_var0. }
        econstructor; tea. }
    3:{ assert [Γ,, A @ set |-[ ta ] tApp g'⟨↑⟩ (tApp f'⟨↑⟩ (tRel 0) set) set : C⟨↑⟩ @ set].
        { eapply (ty_simple_app (A := B⟨↑⟩)); first [now eapply wft_wk1|now apply Hup|idtac].
          eapply (ty_simple_app (A := A⟨↑⟩)); first [now eapply wft_wk1|now apply Hup|idtac].
          now eapply ty_var0. }
        econstructor; tea. }
    1,2: eapply ty_comp.
    4,5,9,10: tea.
    all: tea.
    eapply convtm_comp_app; cycle 4; tea.
  Qed.

  Lemma typing_eta (Γ : context) A sA B sB f :
    [Γ |- A @ sA] ->
    [Γ,, A @ sA |- B @ sB] ->
    [Γ |- f : tProd A sA B @ sB] ->
    [Γ,, A @ sA |- eta_expand sA f : B @ sB].
  Proof.
    intros ? ? Hf.
    eapply typing_meta_conv.
    eapply ty_app; tea.
    2: refine (ty_var _ (in_here _ _ _)); gen_typing.
    1: eapply typing_meta_conv; [renToWk; eapply ty_wk; tea;gen_typing|now rewrite wk1_ren_on].
    fold ren_term. now bsimpl.
  Qed.

  Lemma lambda_cong {Γ A A' sA B B' sB t t'} :
    [Γ |- A @ sA] ->
    [Γ |- A' @ sA] ->
    [Γ,, A @ sA |- B @ sB] ->
    [Γ,, A @ sA |- t : B @ sB] ->
    [Γ,, A @ sA |- t' : B @ sB] ->
    [Γ,, A' @ sA |- t' : B' @ sB] ->
    [Γ |- A ≅ A' @ sA] ->
    [Γ,, A @ sA |- B ≅ B' @ sB] ->
    [Γ,, A' @ sA |- B ≅ B' @ sB] ->
    [Γ,, A @ sA |- t ≅ t' : B @ sB] ->
    [Γ |- tLambda A sA t ≅ tLambda A' sA t' : tProd A sA B @ sB].
  Proof.
    intros.
    assert [|- Γ,, A @ sA] by gen_typing.
    eapply convtm_eta ; tea.
    - gen_typing.
    - econstructor; first[now eapply lrefl|tea].
    - eapply ty_conv.
      1: eapply ty_lam ; tea.
      symmetry.
      now eapply convty_prod.
    - econstructor; tea.
      eapply ty_conv; [tea|]; now symmetry.
    - eapply @convtm_exp with (t' := t) (u' := t'); tea.
      3: now eapply lrefl.
      2: eapply redtm_conv ; cbn ; [eapply redtm_meta_conv |..] ; [eapply redtm_beta |..].
      1: eapply redtm_meta_conv ; cbn ; [eapply redtm_beta |..].
      + renToWk.
        now eapply wft_wk.
      + renToWk.
        eapply ty_wk ; tea.
        eapply wfc_cons ; tea.
        now eapply wft_wk.
      + eapply ty_var ; tea.
        now econstructor.
      + now bsimpl.
      + now bsimpl.
      + renToWk.
        now eapply wft_wk.
      + renToWk.
        eapply ty_wk ; tea.
        eapply wfc_cons ; tea.
        now eapply wft_wk.
      + eapply ty_conv.
        1: eapply ty_var0 ; tea.
        renToWk.
        now eapply convty_wk.
      + shelve.
      + now bsimpl.
      + symmetry. eassumption.
      Unshelve.
      now bsimpl.
  Qed.

  Lemma simple_lambda_cong {Γ A B t t'} :
    [Γ |- A @ set] ->
    [Γ |- A ≅ A @ set] ->
    [Γ,, A @ set |- t ≅ t' : B⟨↑⟩ @ set] ->
    [Γ |- tLambda A set t ≅ tLambda A set t' : arr A B @ set].
  Proof.
  intros.
  eapply convtm_lam; tea.
  Qed.

  (** Typing rules for the computation built-ins *)

  Lemma ty_qNat {Γ n} : [|- Γ] -> [Γ |- qNat n : tNat @ set].
  Proof.
    intros.
    induction n; cbn.
    + now apply ty_zero.
    + now apply ty_succ.
  Qed.

  Lemma convtm_qNat {Γ n} : [|- Γ] -> [Γ |- qNat n ≅ qNat n : tNat @ set].
  Proof.
    intros.
    induction n; cbn.
    + now apply convtm_zero.
    + now apply convtm_succ.
  Qed.

  Lemma ty_app_ren {Γ Δ A f a dom sdom cod scod} (ρ : Δ ≤ Γ) :
    [Γ |- f : A @ scod] -> [Γ |- A ≅ tProd dom sdom cod @ scod] -> [Δ |- a : dom⟨ρ⟩ @ sdom] -> [Δ |- tApp f⟨ρ⟩ a sdom : cod[a .: ρ >> tRel] @ scod].
  Proof.
    intros; erewrite (subst1_ren_wk_up (s := sdom)).
    unshelve eapply ty_app. 3: eassumption.
    rewrite wk_prod; gtyping.
  Qed.

  Lemma convneu_app_ren {Γ Δ A f g a b dom sdom cod scod} (ρ : Δ ≤ Γ) :
    [Γ |- f ~ g : A @ scod] ->
    [Γ |- A ≅ tProd dom sdom cod @ scod] ->
    [Δ |- a ≅ b : dom⟨ρ⟩ @ sdom] ->
    [Δ |- tApp f⟨ρ⟩ a sdom ~ tApp g⟨ρ⟩ b sdom : cod[a .: ρ >> tRel] @ scod].
  Proof.
    intros; erewrite (subst1_ren_wk_up (s := sdom)).
    unshelve eapply convneu_app. 3: eassumption.
    rewrite wk_prod; gtyping.
  Qed.

  (** *** Lifting determinism properties from untyped reduction to typed reduction. *)

  Lemma redtm_whnf {Γ t u A s} : [Γ |- t ⤳* u : A @ s] -> whnf t -> t = u.
  Proof.
    intros.
    apply red_whnf; [|assumption].
    now eapply redtm_sound.
  Qed.

  Lemma redtmwf_whnf {Γ t u A s} : [Γ |- t :⤳*: u : A @ s] -> whnf t -> t = u.
  Proof.
    intros []; now eapply redtm_whnf.
  Qed.

  Lemma redtmwf_whne {Γ t u A s} : [Γ |- t :⤳*: u : A @ s] -> whne t -> t = u.
  Proof.
    intros ? ?%whnf_whne; now eapply redtmwf_whnf.
  Qed.

  Lemma redty_whnf {Γ A B s} : [Γ |- A ⤳* B @ s] -> whnf A -> A = B.
  Proof.
    intros.
    apply red_whnf; [|eassumption].
    now eapply redty_sound.
  Qed.

  Lemma redtywf_whnf {Γ A B s} : [Γ |- A :⤳*: B @ s] -> whnf A -> A = B.
  Proof.
    intros []; now eapply redty_whnf.
  Qed.

  Lemma redtywf_whne {Γ A B s} : [Γ |- A :⤳*: B @ s] -> whne A -> A = B.
  Proof.
    intros ? ?%whnf_whne; now eapply redtywf_whnf.
  Qed.

  Lemma redtmwf_det {Γ t u u' A A' s s'} :
    whnf u -> whnf u' ->
    [Γ |- t :⤳*: u : A @ s] -> [Γ |- t :⤳*: u' : A' @ s'] ->
    u = u'.
  Proof.
    intros ?? [] [].
    eapply whred_det; tea.
    all: now eapply redtm_sound.
  Qed.

  Lemma redtywf_det {Γ A B B' s} :
    whnf B -> whnf B' ->
    [Γ |- A :⤳*: B @ s] -> [Γ |- A :⤳*: B' @ s] ->
    B = B'.
  Proof.
    intros ?? [] [].
    eapply whred_det; tea.
    all: now eapply redty_sound.
  Qed.

  Lemma whredtm_det {Γ t A A'} (red1 : [Γ |- t ↘ A @ set]) (red2 : [Γ |- t ↘ A' @ set]) :
    red1.(tmred_whnf) = red2.(tmred_whnf).
  Proof.
    destruct red1 as [? []], red2 as [? []]; cbn.
    eapply whred_det; eauto.
    all: now eapply redtm_sound.
  Qed.

  Lemma whredty_det {Γ A s} (red1 : [Γ |- A ↘ @ s]) (red2 : [Γ |- A ↘ @ s]) :
   red1.(tyred_whnf) = red2.(tyred_whnf).
  Proof.
    destruct red1 as [? []], red2 as [? []]; cbn.
    eapply whred_det; try eapply isType_whnf; tea.
    all: now eapply redty_sound.
  Qed.

  Lemma whredtm_ty_det {Γ t A s} (whrty : [Γ |- t ↘ @ s ]) (whrtm : [Γ |- t ↘  A @ set]) : whrty.(tyred_whnf) = whrtm.(tmred_whnf).
  Proof. eapply whred_det; gtyping. Qed.

  Lemma whredty_whnf {Γ A s} (whA : [Γ |- A ↘ @ s ]) : whnf A -> A = whA.(tyred_whnf).
  Proof.
    destruct whA; cbn; now eapply redtywf_whnf.
  Qed.

  Lemma whredtm_whnf {Γ A t s} (wht : [Γ |- t ↘ A @ s ]) : whnf t -> t = wht.(tmred_whnf).
  Proof.
    destruct wht; cbn; now eapply redtmwf_whnf.
  Qed.

  Lemma isWfFun_isFun : forall Γ A sA B sB t, isWfFun Γ A sA B sB t -> isFun t.
  Proof.
  intros * []; constructor; now eapply convneu_whne.
  Qed.

  Lemma isWfPair_isPair : forall Γ A B t, isWfPair Γ A B t -> isPair t.
  Proof.
  intros * []; constructor; now eapply convneu_whne.
  Qed.

End GenericConsequences.

#[export] Hint Resolve tyr_wf_l tmr_wf_l well_typed_well_formed : gen_typing.
#[export] Hint Resolve redtywf_wk redtywf_term redtywf_red redtywf_refl redtmwf_wk redtmwf_app redtmwf_refl redtm_beta redtmwf_red redtmwf_natElimZero | 2 : gen_typing.
#[export] Hint Resolve  redtmwf_conv | 6 : gen_typing.

Section EvalConsequences.

Context `{GenericTypingProperties}.

Lemma ty_isVal : forall Γ t u, [Γ |- t : tNat @ set] -> [Γ |- u : tNat @ set] -> [Γ |- tIsVal t u : U @ set].
Proof.
intros.
assert [|- Γ] by gen_typing.
eapply ty_Id; [now apply ty_nat|tea|now apply ty_succ].
Qed.

Lemma ty_isNil : forall Γ t, [Γ |- t : tNat @ set] -> [Γ |- tIsNil t : U @ set].
Proof.
intros.
assert [|- Γ] by gen_typing.
eapply ty_Id; [now apply ty_nat|tea|now apply ty_zero].
Qed.

Lemma wft_nat {Γ} : [|- Γ] -> [Γ |- tNat @ set].
Proof.
intros; gen_typing.
Qed.

Lemma wft_pNat {Γ} : [|- Γ] -> [Γ |- tPNat @ set].
Proof.
intros.
assert [Γ |- tNat @ set] by gen_typing.
now eapply wft_simple_arr.
Qed.

Lemma convty_pNat {Γ} : [|- Γ] -> [Γ |- tPNat ≅ tPNat @ set].
Proof.
intros.
assert [Γ |- tNat ≅ tNat @ set].
{ now apply convty_term, convtm_nat. }
eapply convty_simple_arr; tea.
now apply wft_nat.
Qed.

Lemma ty_and : forall Γ A B,
  [Γ |- A : U @ set] -> [Γ |- B : U @ set] -> [Γ |- tAnd A B : U @ set].
Proof.
intros.
apply ty_sig; [tea|].
rewrite <- (@wk1_ren_on Γ set A).
change U with U⟨@wk1 Γ set A⟩.
apply ty_wk; gen_typing.
Qed.

Lemma ty_shift : forall Γ t, [Γ |- t : tPNat @ set] -> [Γ |- tShift t : tPNat @ set].
Proof.
intros.
assert [|- Γ] by gen_typing.
assert [Γ |- tNat @ set] by gen_typing.
assert [|- Γ,, tNat @ set] by gen_typing.
assert [Γ,, tNat @ set |- tNat @ set] by now eapply wft_term, ty_nat.
eapply ty_lam; [tea|].
cbn; eapply (ty_simple_app (A := tNat)); tea.
+ rewrite <- (@wk1_ren_on Γ set tNat t).
  change (arr tNat tNat) with tPNat⟨@wk1 Γ set tNat⟩.
  now apply ty_wk.
+ apply ty_succ.
  change tNat with tNat⟨↑⟩ at 2.
  now eapply ty_var0.
Qed.

Definition tEvalBranchZero v := tLambda tPNat set (tIsVal (tApp (tRel 0) tZero set) v⟨↑⟩).

Definition tEvalBranchSucc :=
  tLambda tNat set
    (tLambda (arr tPNat U) set
       (tLambda tPNat set
          (tAnd (tIsNil (tApp (tRel 0) tZero set)) (tApp (tRel 1) (tShift (tRel 0)) set)))).

Lemma ty_evalBranchZeroBody : forall Γ v,
  [Γ |- v : tNat @ set] ->
  [Γ,, tPNat @ set |- tIsVal (tApp (tRel 0) tZero set) v⟨↑⟩ : U @ set].
Proof.
intros.
assert [|- Γ] by gen_typing.
assert [Γ |- tPNat @ set] by now apply wft_pNat.
assert [|- Γ,, tPNat @ set] by now eapply wfc_cons.
assert [Γ,, tPNat @ set |- tNat @ set] by now apply wft_nat.
assert [Γ,, tPNat @ set |- v⟨↑⟩ : tNat @ set].
{ rewrite <- (@wk1_ren_on Γ set tPNat).
  change tNat with tNat⟨@wk1 Γ set tPNat⟩.
  now apply ty_wk. }
apply ty_isVal; tea.
eapply (ty_simple_app (A := tNat)); tea; [|now apply ty_zero].
change (arr tNat tNat) with tPNat⟨↑⟩.
now eapply ty_var0.
Qed.

Lemma ty_evalBranchZero : forall Γ v,
  [Γ |- v : tNat @ set] ->
  [Γ |- tEvalBranchZero v : arr tPNat U @ set].
Proof.
intros.
assert [|- Γ] by gen_typing.
assert [Γ |- tPNat @ set] by now eapply wft_pNat.
eapply ty_lam; [tea|].
now apply ty_evalBranchZeroBody.
Qed.

Lemma ty_evalBranchSuccBody : forall Γ t r k,
  [Γ |- t : tPNat @ set] -> [Γ |- k : tNat @ set] -> [Γ |- r : arr tPNat U @ set] ->
  [Γ |- tAnd (tIsNil (tApp t k set)) (tApp r (tShift t) set) : U @ set].
Proof.
intros.
assert [|- Γ] by gen_typing.
assert [Γ |- tNat @ set] by gen_typing.
assert [|- Γ,, tNat @ set] by gen_typing.
assert [Γ,, tNat @ set |- tNat @ set] by now eapply wft_term, ty_nat.
assert [Γ |- tPNat @ set] by now eapply wft_simple_arr.
apply ty_and; [apply ty_isNil|].
+ eapply (ty_simple_app (A := tNat)); tea.
+ eapply (ty_simple_app (A := tPNat)); tea.
  - gen_typing.
  - now apply ty_shift.
Qed.

Lemma ty_evalBranchSucc : forall Γ,
  [|- Γ] -> [Γ |- tEvalBranchSucc : elimSuccHypTy (arr tPNat U) @ set].
Proof.
intros. unfold tEvalBranchSucc.
assert [Γ |- tNat @ set] by gen_typing.
assert [Γ |- tPNat @ set] by now eapply wft_simple_arr.
assert [|- Γ,, tNat @ set] by gen_typing.
assert [Γ,, tNat @ set |- tPNat @ set].
{ eapply wft_simple_arr; now eapply wft_term, ty_nat. }
assert [Γ,, tNat @ set |- U @ set] by now apply wft_U.
assert [Γ,, tNat @ set |- arr tPNat U @ set] by now eapply wft_simple_arr.
assert [|- Γ,, tNat @ set,, arr tPNat U @ set] by now eapply wfc_cons.
assert [Γ,, tNat @ set,, arr tPNat U @ set |- tNat @ set] by now eapply wft_term, ty_nat.
assert [Γ,, tNat @ set,, arr tPNat U @ set |- tPNat @ set] by now eapply wft_simple_arr.
assert [|- Γ,, tNat @ set,, arr tPNat U @ set,, tPNat @ set] by now eapply wfc_cons.
eapply ty_lam; [now tea|].
eapply ty_lam; [now tea|].
match goal with |- [_ |- _ : ?T @ _ ] => change T with (arr tPNat U) end.
eapply ty_lam; [now tea|].
assert [Γ,, tNat @ set,, arr tPNat U @ set,, tPNat @ set |- tRel 0 : tPNat @ set].
{ change tPNat with tPNat⟨↑⟩; now eapply ty_var0. }
apply ty_evalBranchSuccBody.
+ eapply ty_var; [tea|].
  change tPNat with tPNat⟨↑⟩; constructor.
+ eapply ty_zero; tea.
+ eapply ty_var; [tea|].
 change (arr tPNat U) with (arr tPNat U)⟨↑⟩⟨↑⟩ at 2.
 do 2 constructor.
Qed.

Lemma ty_eval {Γ t k v} :
  [Γ |- t : tPNat @ set] -> [Γ |- k : tNat @ set] -> [Γ |- v : tNat @ set] ->
  [Γ |- tEval t k v : U @ set].
Proof.
intros.
assert [|- Γ] by gen_typing.
assert [Γ |- U @ set] by gen_typing.
assert [Γ |- tNat @ set] by gen_typing.
assert [|- Γ,, tNat @ set] by gen_typing.
assert [Γ |- tPNat @ set] by now eapply wft_simple_arr.
assert [Γ,, tNat @ set |- tNat @ set] by now eapply wft_term, ty_nat.
assert [Γ,, tNat @ set |- tPNat @ set] by now eapply wft_simple_arr.
eapply (ty_simple_app (A := tPNat)); tea.
change (arr tPNat U) with (arr tPNat U)[k..].
eapply ty_natElim.
+ eapply wft_simple_arr; tea.
  now eapply wft_U.
+ now apply ty_evalBranchZero.
+ now apply ty_evalBranchSucc.
+ tea.
Qed.

Lemma redtm_simple_app : forall Γ A B f f' t,
  [Γ |- f ⤳* f' : arr A B @ set] ->
  [Γ |- t : A @ set] -> [Γ |- tApp f t set ⤳* tApp f' t set : B @ set].
Proof.
intros.
replace B with B⟨↑⟩[t..] by now bsimpl.
eapply redtm_app; tea.
Qed.

Lemma redtm_simple_beta : forall Γ A B t u,
  [Γ |- A @ set] ->
  [Γ,, A @ set |- t : B⟨↑⟩ @ set] ->
  [Γ |- u : A @ set] -> [Γ |- tApp (tLambda A set t) u set ⤳* t[u..] : B @ set].
Proof.
intros.
replace B with B⟨↑⟩[u..] by now bsimpl.
eapply redtm_beta; tea.
Qed.

Lemma redtm_evalBranchZero : forall Γ t v,
  [Γ |- t : tPNat @ set] ->
  [Γ |- v : tNat @ set] ->
  [Γ |- tEval t tZero v ⤳* tIsVal (tApp t tZero set) v : U @ set].
Proof.
intros.
assert [|- Γ] by gen_typing.
assert [Γ |- tNat @ set] by gen_typing.
assert [|- Γ,, tNat @ set] by gen_typing.
assert [Γ,, tNat @ set |- tNat @ set] by now eapply wft_term, ty_nat.
assert [Γ |- tPNat @ set] by now eapply wft_pNat.
assert [|- Γ,, tPNat @ set] by gen_typing.
assert [Γ,, tPNat @ set |- tNat @ set] by now eapply wft_term, ty_nat.
assert [Γ,, tNat @ set |- U @ set] by now eapply wft_U.
etransitivity.
+ eapply redtm_simple_app; [|tea].
  change (arr tPNat U) with (arr tPNat U)[tZero..] at 1.
  eapply redtm_natElimZero.
  - eapply wft_simple_arr; [eapply wft_simple_arr|]; tea.
  - now apply ty_evalBranchZero.
  - now apply ty_evalBranchSucc.
+ change U with U[t..].
  match goal with |- [ _ |- tApp (tLambda _ set ?t) ?u set ⤳* ?r : _ @ _ ] =>
    replace r with (t[u..])
  end.
  2:{ unfold tIsVal; cbn; now bsimpl. }
  eapply redtm_beta; tea.
  apply ty_isVal.
  - eapply (ty_simple_app (A := tNat)); tea.
    * change (arr tNat tNat) with tPNat⟨↑⟩.
      now eapply ty_var0.
    * now apply ty_zero.
  - rewrite <- (@wk1_ren_on Γ set tPNat).
    change tNat with tNat⟨@wk1 Γ set tPNat⟩.
    now apply ty_wk.
Qed.

Lemma redtm_evalBranchSucc : forall Γ t k v,
  [Γ |- t : tPNat @ set] ->
  [Γ |- k : tNat @ set] ->
  [Γ |- v : tNat @ set] ->
  [Γ |- tEval t (tSucc k) v ⤳* tAnd (tIsNil (tApp t tZero set)) (tEval (tShift t) k v) : U @ set].
Proof.
intros.
unfold tEval at 2.
assert [|- Γ] by gen_typing.
assert [Γ |- tNat @ set] by gen_typing.
assert [Γ |- U @ set] by gen_typing.
assert [|- Γ,, tNat @ set] by gen_typing.
assert [Γ,, tNat @ set |- tNat @ set] by now eapply wft_term, ty_nat.
assert [Γ |- tPNat @ set] by now eapply wft_pNat.
assert [|- Γ,, tPNat @ set] by now eapply wfc_cons.
assert [Γ,, tNat @ set |- tPNat @ set] by now eapply wft_pNat.
assert [Γ |- arr tPNat U @ set] by now eapply wft_simple_arr.
assert [|- Γ,, arr tPNat U @ set] by gen_typing.
assert [Γ,, tNat @ set |- U @ set] by now eapply wft_U.
assert [Γ,, tNat @ set |- arr tPNat U @ set] by now eapply wft_simple_arr.
assert [Γ,, tNat @ set |- arr tPNat U @ set] by now eapply wft_simple_arr.
assert [|- Γ,, tNat @ set,, arr tPNat U @ set] by now eapply wfc_cons.
assert [Γ,, tNat @ set,, arr tPNat U @ set |- tNat @ set] by now eapply wft_term, ty_nat.
assert [Γ,, tNat @ set,, arr tPNat U @ set |- tPNat @ set] by now eapply wft_simple_arr.
assert [|- Γ,, tNat @ set,, arr tPNat U @ set,, tPNat @ set] by now eapply wfc_cons.
assert [Γ,, tNat @ set,, arr tPNat U @ set,, tPNat @ set |- tNat @ set] by now eapply wft_term, ty_nat.
assert [Γ,, arr tPNat U @ set |- tNat @ set] by now eapply wft_term, ty_nat.
assert [Γ,, arr tPNat U @ set |- tPNat @ set] by now eapply wft_simple_arr.
assert [|- Γ,, arr tPNat U @ set,, tPNat @ set] by now eapply wfc_cons.
assert [Γ,, tPNat @ set |-  tNat @ set] by now eapply wft_term, ty_nat.
assert [|- Γ,, tPNat @ set,, tNat @ set] by now eapply wfc_cons.
assert [Γ,, tPNat @ set,, tNat @ set |- tNat @ set] by now eapply wft_term, ty_nat.
assert [Γ,, tPNat @ set,, tNat @ set |- tPNat @ set] by now eapply wft_simple_arr.
assert [Γ,, tPNat @ set,, tNat @ set |- U @ set] by now eapply wft_U.
assert [Γ,, tPNat @ set,, tNat @ set |- arr tPNat U @ set] by now eapply wft_simple_arr.
etransitivity; [|etransitivity; [etransitivity; [etransitivity|]|]].
+ eapply redtm_simple_app; [|tea].
  change (arr tPNat U) with (arr tPNat U)[(tSucc k)..] at 1.
  eapply redtm_natElimSucc; tea.
  - now apply ty_evalBranchZero.
  - now apply ty_evalBranchSucc.
+ eapply redtm_simple_app; [|tea].
  eapply redtm_simple_app; [|tea].
  eapply redtm_simple_beta; tea.
  2:{ eapply ty_natElim; tea; [now apply ty_evalBranchZero|now apply ty_evalBranchSucc]. }
  cbn - [tAnd tIsNil tIsVal tShift]; eapply ty_lam; [tea|].
  cbn - [tAnd tIsNil tIsVal tShift]; eapply ty_lam; [tea|].
  apply ty_evalBranchSuccBody.
  - eapply ty_var; tea.
    change tPNat with tPNat⟨↑⟩; constructor.
  - apply ty_zero; tea.
  - eapply ty_var; tea.
    change (arr tPNat U) with (arr tPNat U)⟨↑⟩⟨↑⟩; do 2 constructor.
+ eapply redtm_simple_app; [|tea].
  cbn - [tAnd tIsNil tIsVal tShift].
  eapply redtm_simple_beta; tea.
  cbn - [tAnd tIsNil tIsVal tShift].
  eapply ty_lam; [tea|].
  rewrite !tAnd_subst, !tIsNil_subst.
  apply ty_evalBranchSuccBody.
  - eapply ty_var; tea.
    change tPNat with tPNat⟨↑⟩.
    constructor.
  - apply ty_zero; tea.
  - eapply ty_var; tea.
    change (arr tPNat U) with (arr tPNat U)⟨↑⟩⟨↑⟩.
    do 2 constructor.
  - change (tProd (tProd tNat set tNat) set U) with (arr tPNat U)[k..].
    eapply ty_natElim; tea; [now apply ty_evalBranchZero|now apply ty_evalBranchSucc].
+ cbn - [tIsNil tIsVal tAnd].
  eapply redtm_simple_beta; tea.
  rewrite !tAnd_subst, !tIsNil_subst; cbn.
  apply ty_evalBranchSuccBody.
  - eapply ty_var; tea.
    change tPNat with tPNat⟨↑⟩; constructor.
  - apply ty_zero; tea.
  - change (arr tPNat U) with (arr tPNat U)[k⟨↑⟩..].
    assert [Γ,, tPNat @ set |- k⟨↑⟩ : tNat @ set].
    { rewrite <- (@wk1_ren_on Γ set tPNat).
      change tNat with tNat⟨@wk1 Γ set tPNat⟩.
      now apply ty_wk. }
    eapply ty_natElim; tea; [|now apply ty_evalBranchSucc].
    match goal with |- context[tSucc ?t0] => set (r := (tSucc t0)) end.
    replace r with (tSucc v⟨↑⟩)⟨↑⟩.
    2:{ unfold r; cbn; now bsimpl. }
    apply ty_evalBranchZero.
    rewrite <- (@wk1_ren_on Γ set tPNat).
    change tNat with tNat⟨@wk1 Γ set tPNat⟩.
    now apply ty_wk.
+ rewrite !tAnd_subst, !tIsNil_subst; cbn - [tAnd tIsNil tIsVal tShift].
  rewrite !tShift_subst; cbn - [tAnd tIsNil tIsVal tShift].
  match goal with |- [ _ |- ?t ⤳* ?u : _ @ _ ] => assert (Hrw : t = u) end.
  { f_equal; f_equal; f_equal.
    + cbn; unfold tEvalBranchZero, tIsVal.
      f_equal; f_equal; f_equal; bsimpl; symmetry; apply rinstInst'_term.
    + now bsimpl. }
  rewrite Hrw; clear Hrw; apply redtm_refl.
  assert [Γ |- tZero : tNat @ set] by now eapply ty_zero.
  apply ty_evalBranchSuccBody; tea.
  change (arr tPNat U) with (arr tPNat U)[k..].
  eapply ty_natElim; tea.
  - now apply ty_evalBranchZero.
  - now apply ty_evalBranchSucc.
Qed.

Lemma redtm_evalArg : forall Γ t k k' v,
  [Γ |- t : tPNat @ set] ->
  [Γ |- k ⤳* k' : tNat @ set] ->
  [Γ |- v : tNat @ set] ->
  [Γ |- tEval t k v ⤳* tEval t k' v : U @ set].
Proof.
intros; unfold tEval.
assert [|- Γ] by gen_typing.
eapply redtm_simple_app; [|tea].
change (arr tPNat U) with (arr tPNat U)[k..] at 1.
eapply redtm_natelim.
+ assert [Γ |- tNat @ set] by gen_typing.
  assert [|- Γ,, tNat @ set] by gen_typing.
  eapply wft_simple_arr.
  - eapply wft_simple_arr; now apply wft_term, ty_nat.
  - now apply wft_U.
+ now apply ty_evalBranchZero.
+ now apply ty_evalBranchSucc.
+ tea.
Qed.

Lemma tIsVal_cong {Γ t t' u u'} :
  [Γ |- t ≅ t' : tNat @ set] ->
  [Γ |- u ≅ u' : tNat @ set] ->
  [Γ |- tIsVal t u ≅ tIsVal t' u' : U @ set].
Proof.
  intros; unfold tIsVal.
  assert [|- Γ] by gen_typing.
  apply convtm_Id; tea.
  + now apply convtm_nat.
  + apply convtm_succ; tea.
Qed.

Lemma tIsNil_cong {Γ t t'} :
  [Γ |- t ≅ t' : tNat @ set] ->
  [Γ |- tIsNil t ≅ tIsNil t' : U @ set].
Proof.
intros; unfold tIsNil.
assert [|- Γ] by gen_typing.
apply convtm_Id; tea.
+ now apply convtm_nat.
+ now apply convtm_zero.
Qed.

Lemma convtm_and {Γ A A' B B'} :
  [Γ |- A : U @ set] ->
  [Γ |- A ≅ A' : U @ set] -> [Γ |- B ≅ B' : U @ set] -> [Γ |- tAnd A B ≅ tAnd A' B' : U @ set].
Proof.
intros.
apply convtm_sig; tea.
rewrite <- !(@wk1_ren_on Γ set A).
change U with U⟨@wk1 Γ set A⟩.
apply convtm_wk; gen_typing.
Qed.

Lemma convtm_shift {Γ t t'} :
  [|- Γ] ->
  [Γ |- t ~ t' : tPNat @ set] -> [Γ |- tShift t ≅ tShift t' : tPNat @ set].
Proof.
intros.
assert [Γ |- tNat @ set] by gen_typing.
assert [|- Γ,, tNat @ set] by gen_typing.
assert [Γ |- tNat ≅ tNat @ set] by gen_typing.
eapply convtm_lam; tea.
apply convtm_convneu, (convneu_simple_app (A := tNat)).
+ constructor.
+ rewrite <- !(@wk1_ren_on Γ set tNat).
  match goal with |- [_ |- _ ~ _ : ?A @ _] => change A with (arr tNat tNat)⟨@wk1 Γ set tNat⟩ end.
  now apply convneu_wk.
+ apply convtm_succ.
  eapply convtm_convneu, convneu_var, ty_var; tea.
  all: constructor.
Qed.

Lemma convtm_evalBranchZero : forall Γ v v',
  [Γ |- v ≅ v' : tNat @ set] ->
  [Γ |- tEvalBranchZero v ≅ tEvalBranchZero v' : arr tPNat U @ set].
Proof.
intros.
assert [|- Γ] by gen_typing.
assert [Γ |- tPNat @ set] by now apply wft_pNat.
assert [ |- Γ,, tPNat @ set] by now eapply wfc_cons.
assert [Γ,, tPNat @ set |- U @ set] by now eapply wft_U.
eapply simple_lambda_cong; tea.
+ now apply convty_pNat.
+ apply tIsVal_cong.
  - apply convtm_convneu, (convneu_simple_app (A := tNat)); [constructor| |now apply convtm_zero].
    eapply convneu_var, ty_var; tea.
    constructor.
  - rewrite <- !(@wk1_ren_on Γ set tPNat).
    change tNat with tNat⟨@wk1 Γ set tPNat⟩.
    now apply convtm_wk.
Qed.

Lemma convtm_evalBranchSucc : forall Γ,
  [|- Γ] ->
  [Γ |- tEvalBranchSucc ≅ tEvalBranchSucc : arr tNat (arr (arr tPNat U) (arr tPNat U)) @ set].
Proof.
intros.
assert [Γ |- tNat @ set] by gen_typing.
assert [|- Γ,, tNat @ set] by gen_typing.
assert [Γ |- tNat ≅ tNat @ set] by now apply convty_term, convtm_nat.
assert [Γ,, tNat @ set |- tNat @ set] by now eapply wft_term, ty_nat.
assert [Γ,, tNat @ set |- tPNat @ set] by now eapply wft_simple_arr.
assert [Γ,, tNat @ set |- tPNat ≅ tPNat @ set] by now eapply convty_pNat.
assert [Γ,, tNat @ set |- U @ set] by now eapply wft_U.
assert [Γ,, tNat @ set |- U ≅ U @ set] by now eapply convty_uni.
assert [Γ,, tNat @ set |- arr tPNat U @ set] by now eapply wft_simple_arr.
assert [Γ,, tNat @ set |- arr (arr tPNat U) (arr tPNat U) @ set] by now eapply wft_simple_arr.
assert [Γ,, tNat @ set |- arr tPNat U ≅ arr tPNat U @ set] by now eapply convty_simple_arr.
assert [|- Γ,, tNat @ set,, arr tPNat U @ set] by now eapply wfc_cons.
assert [Γ,, tNat @ set,, arr tPNat U @ set |- tPNat @ set] by now eapply wft_pNat.
assert [Γ,, tNat @ set,, arr tPNat U @ set |- tPNat ≅ tPNat @ set] by now eapply convty_pNat.
assert [|- Γ,, tNat @ set,, arr tPNat U @ set,, tPNat @ set] by now eapply wfc_cons.
assert [Γ,, tNat @ set,, arr tPNat U @ set,, tPNat @ set |- tNat @ set] by now eapply wft_nat.
eapply simple_lambda_cong; tea.
change (arr (arr tPNat U) (arr tPNat U))⟨↑⟩ with (arr (arr tPNat U) (arr tPNat U)).
eapply simple_lambda_cong; tea.
change (arr tPNat U)⟨↑⟩ with (arr tPNat U).
eapply simple_lambda_cong; tea.
apply convtm_and.
+ apply ty_isNil.
  eapply (ty_simple_app (A := tNat)); tea; first [apply ty_zero|eapply ty_var]; tea.
  constructor.
+ apply tIsNil_cong.
  apply convtm_convneu, (convneu_simple_app (A := tNat)).
  - constructor.
  - eapply convneu_var, ty_var; tea.
    constructor.
  - now apply convtm_zero.
+ apply convtm_convneu, (convneu_simple_app (A := tPNat)).
  - constructor.
  - eapply convneu_var, ty_var; tea.
    change (arr tPNat U) with (arr tPNat U)⟨↑⟩⟨↑⟩ at 2.
    do 2 constructor.
  - apply convtm_shift; [now gen_typing|].
    eapply convneu_var, ty_var; tea.
    constructor.
Qed.

Lemma tEval_cong {Γ t t' k k' r r'} :
  [Γ |- t ≅ t' : arr tNat tNat @ set] ->
  [Γ |- k ~ k' : tNat @ set] ->
  [Γ |- r ≅ r' : tNat @ set] ->
  [Γ |- tEval t k r ~ tEval t' k' r' : U @ set].
Proof.
  intros; unfold tEval, tPNat.
  change U with (U[t..]).
  eapply convneu_app; [|tea].
  change (tProd (arr tNat tNat) set U) with (tProd (arr tNat tNat) set U)[k..].
  assert [|- Γ] by gen_typing.
  assert [Γ |- tNat @ set] by gen_typing.
  assert [|- Γ,, tNat @ set] by gen_typing.
  assert [Γ,, tNat @ set |- tNat : U @ set].
  { eapply ty_nat; tea. }
  assert [Γ |- arr tNat tNat @ set] by (eapply wft_simple_arr; gen_typing).
  assert [|- Γ,, arr tNat tNat @ set] by gen_typing.
  assert [Γ |- arr tNat tNat ≅ arr tNat tNat @ set].
  { eapply convty_simple_arr; gen_typing. }
  assert ([Γ |-[ ta ] arr (arr tNat tNat) U ≅ arr (arr tNat tNat) U @ set]).
  { eapply convty_simple_arr; tea; gen_typing. }
  assert ([Γ,, tNat @ set |-[ ta ] arr (arr tNat tNat) U ≅ arr (arr tNat tNat) U @ set]).
  { change (([Γ,, tNat @ set |-[ ta ] (arr (arr tNat tNat) U)⟨@wk1 Γ set tNat⟩ ≅ (arr (arr tNat tNat) U)⟨@wk1 Γ set tNat⟩ @ set])).
    now apply convty_wk. }
  eapply convneu_natElim; tea.
  + apply convtm_evalBranchZero; tea.
  + now apply convtm_evalBranchSucc.
Qed.

(*
Lemma tTotal_cong {Γ t t' u u'} :
  [Γ |- tApp (tApp run (tQuote t) set) u set ≅ tApp (tApp run (tQuote t') set) u' set : arr tNat tNat @ set] ->
  [Γ |- tStep t u ~ tStep t' u' : tNat @ set] ->
  [Γ |- tApp t u set ≅ tApp t' u' set : tNat @ set] ->
  [Γ |- tTotal t u ≅ tTotal t' u' : U @ set].
Proof.
  intros * Hrun Hstep Hev; unfold tTotal.
  assert ([|- Γ,, tNat @ set]).
  { apply wfc_cons; gen_typing. }
  apply convtm_convneu, tEval_cong; tea.
  constructor.
Qed.

Lemma ty_qEvalTy {Γ} n v : [|- Γ] -> [Γ |- qEvalTy n v : U @ set].
Proof.
intros; induction n; cbn.
+ assert [Γ |- tSucc (qNat v) : tNat @ set].
  { now apply ty_succ, ty_qNat. }
  gen_typing.
+ apply ty_sig.
  - gen_typing.
  - change U with U⟨↑⟩.
    rewrite <- !(wk1_ren_on Γ set (tId set tNat tZero tZero)).
    apply ty_wk; [apply wfc_cons; gen_typing|tea].
Qed.
*)

End EvalConsequences.
