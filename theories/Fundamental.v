(** * LogRel.Fundamental: declarative typing implies the logical relation, for any generic instance. *)
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.Validity Require Import Validity Irrelevance Properties ValidityTactics.
From LogRel.Validity.Introductions Require Import Application Universe Pi Lambda Var Nat Empty SimpleArr Sigma Id.
From LogRel.Validity.Introductions Require Import Quote Inject.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Printing Primitive Projection Parameters.

(** ** Definitions *)

(** These records bundle together all the validity data: they do not only say that the
relevant relation holds, but also that all its boundaries hold as well. For instance,
FundTm tells that not only the term is valid at a given type, but also that this type is
itself valid, and that the context is as well. This is needed because the definition of
later validity relations depends on earlier ones, and makes using the fundamental lemma
easier, because we can simply invoke it to get all the validity properties we need. *)

Definition FundCon `{GenericTypingProperties}
  (Γ : context) : Type := [||-v Γ ].

Module FundTy.
  Record FundTy `{GenericTypingProperties} {Γ : context} {A : term} {s : sort}
  : Type := {
    VΓ : [||-v Γ ];
    VA : [ Γ ||-v< one > A @ s | VΓ ]
  }.

  Arguments FundTy {_ _ _ _ _ _ _ _ _ _}.
End FundTy.

Export FundTy(FundTy,Build_FundTy).

Module FundTyEq.
  Record FundTyEq `{GenericTypingProperties}
    {Γ : context} {s : sort} {A B : term}
  : Type := {
    VΓ : [||-v Γ ];
    VAB : [ Γ ||-v< one > A ≅ B @ s | VΓ ]
  }.
  Arguments FundTyEq {_ _ _ _ _ _ _ _ _ _}.
End FundTyEq.

Export FundTyEq(FundTyEq,Build_FundTyEq).

Module FundTm.
  Record FundTm `{GenericTypingProperties}
    {Γ : context} {A t : term}
  : Type := {
    s : sort;
    VΓ : [||-v Γ ];
    VA : [ Γ ||-v< one > A @ s | VΓ ];
    Vt : [ Γ ||-v< one > t : A | VΓ | VA ];
  }.
  Arguments FundTm {_ _ _ _ _ _ _ _ _ _}.
End FundTm.

Export FundTm(FundTm,Build_FundTm).

Module FundTmEq.
  Record FundTmEq `{GenericTypingProperties}
    {Γ : context} {A t u : term}
  : Type := {
    s : sort;
    VΓ : [||-v Γ ];
    VA : [ Γ ||-v< one > A @ s | VΓ ];
    Vtu : [ Γ ||-v< one > t ≅ u : A | VΓ | VA ];
  }.
  Arguments FundTmEq {_ _ _ _ _ _ _ _ _ _}.
End FundTmEq.

Export FundTmEq(FundTmEq,Build_FundTmEq).


Module FundSubst.
  Record FundSubst `{GenericTypingProperties}
    {Γ Δ : context} {wfΓ : [|- Γ]} {σ : nat -> term}
  : Type := {
    VΔ : [||-v Δ ] ;
    Vσ : [VΔ | Γ ||-v σ : Δ | wfΓ] ;
  }.
  Arguments FundSubst {_ _ _ _ _ _ _ _ _ _}.
End FundSubst.

Export FundSubst(FundSubst,Build_FundSubst).

Module FundSubstConv.
  Record FundSubstConv `{GenericTypingProperties}
    {Γ Δ : context} {wfΓ : [|- Γ]} {σ σ' : nat -> term}
  : Type := {
    VΔ : [||-v Δ ] ;
    Veq : [VΔ | Γ ||-v σ ≅ σ' : Δ | wfΓ ] ;
  }.
  Arguments FundSubstConv {_ _ _ _ _ _ _ _ _ _}.
End FundSubstConv.

Export FundSubstConv(FundSubstConv,Build_FundSubstConv).

(** ** The main proof *)

(** Each cases of the fundamental lemma is proven separately, and the final proof simply
brings them all together. *)

Section Fundamental.
  (** We need to have in scope both the declarative instance and a generic one, which we use
  for the logical relation. *)
  Context `{GenericTypingProperties}.
  Context {SN : SNTypingProperties ta _ _ _ _ _}.
  Context {SNC : SNCompleteTypingProperties ta _ _ _ _ _ _}.
  (** The validity of a term does not depend on the sort at which its type is valid,
  so that it can be transported to any validity derivation for this type. *)
  Lemma FundTm_at {Γ Γ' A A' t s} {VΓ : [||-v Γ ≅ Γ']}
    (VA : [Γ ||-v<one> A ≅ A' @ s | VΓ]) :
    FundTm Γ A t -> [Γ ||-v<one> t : A | VΓ | VA].
  Proof.
    intros [s0 VΓ0 VA0 Vt].
    now eapply (irrValidTmSort VΓ0 VA0 VA).
  Qed.

  Lemma FundTmEq_at {Γ Γ' A A' t u s} {VΓ : [||-v Γ ≅ Γ']}
    (VA : [Γ ||-v<one> A ≅ A' @ s | VΓ]) :
    FundTmEq Γ A t u -> [Γ ||-v<one> t ≅ u : A | VΓ | VA].
  Proof.
    intros [s0 VΓ0 VA0 Vt].
    now eapply (irrValidTmSort VΓ0 VA0 VA).
  Qed.

  Lemma mkFundTm {Γ A t s} (VΓ : [||-v Γ ]) (VA : [ Γ ||-v< one > A @ s | VΓ ]) :
    [ Γ ||-v< one > t : A | VΓ | VA ] -> FundTm Γ A t.
  Proof. intros; now econstructor. Qed.

  Lemma mkFundTmEq {Γ A t u s} (VΓ : [||-v Γ ]) (VA : [ Γ ||-v< one > A @ s | VΓ ]) :
    [ Γ ||-v< one > t ≅ u : A | VΓ | VA ] -> FundTmEq Γ A t u.
  Proof. intros; now econstructor. Qed.

  Lemma mkFundTmEq' {Γ Γ' A A' t u s} {VΓ : [||-v Γ ≅ Γ']}
    (VA : [ Γ ||-v< one > A ≅ A' @ s | VΓ ]) :
    [ Γ ||-v< one > t ≅ u : A | VΓ | VA ] -> FundTmEq Γ A t u.
  Proof.
    intros Vtu.
    pose (VΓ' := lrefl VΓ).
    assert (VA' : [ Γ ||-v<one> A @ s | VΓ' ]) by (eapply irrValidTy; [exact VΓ'|now eapply lrefl]).
    eapply (mkFundTmEq VΓ' VA'); now eapply (irrValidTmSort VΓ' VA VA').
  Qed.

  (** Validity of substituted types, for any validity derivation of the extended context. *)
  Lemma substTy_at {Γ Γ' Θ A A' B B' a a' sA s}
    {VΓ : [||-v Γ ≅ Γ']} {VΓA : [||-v Γ,, A @ sA ≅ Θ]}
    (VA : [Γ ||-v<one> A ≅ A' @ sA | VΓ])
    (VB : [Γ,, A @ sA ||-v<one> B ≅ B' @ s | VΓA]) :
    [Γ ||-v<one> a ≅ a' : A | VΓ | VA] ->
    [Γ ||-v<one> B[a..] ≅ B'[a'..] @ s | VΓ].
  Proof.
    intros Va; refine (substS (VF := VA) _ Va).
    eapply irrValidTy; [now eapply lrefl|exact VB].
  Qed.

  Import DeclarativeTypingData.

  (** Canonical types are only valid at [set] *)
  Ltac sort_to_set VA s :=
    let e := fresh "e" in
    let h := fresh "h" in
    assert (e : s = set) by
      (eapply validTy_sort_set; [| |exact VA];
        [solve [constructor] | intros h; solve [unfold elimSuccHypTy in h; inversion h]]);
    subst s.

  Ltac destruct_funds :=
    repeat match goal with
    | f : FundTy _ _ _ |- _ => destruct f
    | f : FundTyEq _ _ _ _ |- _ => destruct f
    | f : FundTm _ ?A _ |- _ =>
      let s := fresh "s" in let VA := fresh "VA" in destruct f as [s ? VA ?]; sort_to_set VA s
    | f : FundTmEq _ ?A _ _ |- _ =>
      let s := fresh "s" in let VA := fresh "VA" in destruct f as [s ? VA ?]; sort_to_set VA s
    end.

  Ltac align_funds :=
    repeat match goal with
    | VA : [?Γ ||-v<one> ?A ≅ _ @ _ | _], f : FundTm ?Γ ?A _ |- _ =>
      let V := fresh "Vt" in pose proof (V := FundTm_at VA f); clear f
    | VA : [?Γ ||-v<one> ?A ≅ _ @ _ | _], f : FundTmEq ?Γ ?A _ _ |- _ =>
      let V := fresh "Vtu" in pose proof (V := FundTmEq_at VA f); clear f
    end.

  Ltac funds := intros; destruct_funds; align_funds.

  Lemma FundConNil : FundCon ε.
  Proof. eapply validEmpty. Qed.

  Lemma FundConCons (Γ : context) (A : term) (s : sort)
  (fΓ : FundCon Γ) (fA : FundTy Γ A s) : FundCon (Γ,, A @ s).
  Proof.
    destruct fA as [ VΓ VA ].
    eapply validSnoc. exact VA.
  Qed.

  Lemma FundTyU (Γ : context) (fΓ : FundCon Γ) : FundTy Γ U set.
  Proof.
    now unshelve (econstructor; eapply UValid).
  Qed.

  Lemma FundTyPROP (Γ : context) (fΓ : FundCon Γ) : FundTy Γ PROP set.
  Proof.
    now unshelve (econstructor; eapply PROPValid).
  Qed.

  Lemma FundTyPi (Γ : context) (F G : term)
    (fF : FundTy Γ F set) (fG : FundTy (Γ,, F @ set) G set)
    : FundTy Γ (tProd F G) set.
  Proof.
    destruct fF as [ VΓ VF ]. destruct fG as [ VΓF VG ].
    econstructor.
    unshelve eapply (PiValid VΓ); irrValid.
  Qed.

  Lemma FundTyUniv (Γ : context) (A : term) (s : sort)
    (fA : FundTm Γ (tSort s) A)
    : FundTy Γ A s.
  Proof.
    funds. econstructor.
    now eapply univValid.
  Qed.

  Lemma FundTmVar : forall (Γ : context) (n : nat) decl s,
    FundCon Γ ->
    in_ctx Γ n decl s -> FundTm Γ decl (tRel n).
  Proof.
    intros Γ n d s FΓ hin.
    destruct (in_ctx_valid hin FΓ) as (?&?&VA).
    unshelve eapply mkFundTm; tea.
    + now eapply lrefl, embValidTyOne.
    + now eapply varnValid.
  Qed.

  Lemma FundTmProd : forall (Γ : context) (A B : term),
    FundTm Γ U A ->
    FundTm (Γ,, A @ set) U B -> FundTm Γ U (tProd A B).
  Proof.
    funds; eapply mkFundTm.
    unshelve eapply PiValidU;
    first [now eapply UValid| now eapply univValid| irrValid | tea].
  Qed.

  Lemma FundTmLambda : forall (Γ : context) (A B t : term),
    FundTy Γ A set ->
    FundTy (Γ,, A @ set) B set ->
    FundTm (Γ,, A @ set) B t -> FundTm Γ (tProd A B) (tLambda A t).
  Proof.
    funds; eapply mkFundTm.
    unshelve (eapply lamValid; irrValid); irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmApp : forall (Γ : context) (f a A B : term),
    FundTm Γ (tProd A B) f ->
    FundTm Γ A a -> FundTm Γ B[a..] (tApp f a).
  Proof.
    intros; destruct_funds.
    pose proof (validΠdom VA); align_funds.
    eapply mkFundTm.
    now eapply appValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmQuote : forall (Γ : context) (A t : term),
    FundTy Γ A set ->
    FundTmEq Γ A t t -> FundTm Γ tNat (tQuote A t).
  Proof.
    funds; unshelve eapply (mkFundTm (s := set)).
    + assumption.
    + apply natValid.
    + unshelve eapply QuoteCongValid; irrValid.
  Qed.

  Lemma FundTmInject : forall (Γ : context) (A t u e : term),
    FundTy Γ A set ->
    FundTm Γ A t -> FundTm Γ A u -> FundTm Γ (tId tNat (tQuote A t) (tQuote A u)) e -> FundTm Γ (tId A t u) (tInject A t u e).
  Proof.
  funds.
  unshelve eapply (mkFundTm (s := set)).
  - assumption.
  - unshelve eapply IdValid; irrValid.
  - unshelve eapply InjectValid.
    + unshelve (eapply IdValid; eapply QuoteCongValid; irrValid); first [apply natValid|irrValid].
    + irrValid.
    + apply natValid.
    + irrValid.
    + irrValid.
    + irrValid.
  Qed.

(*
  Lemma FundTmStep : forall (Γ : context) (t u : term),
    FundTmEq Γ (arr tNat tNat) t t -> FundTmEq Γ tNat u u ->
    FundTm Γ (arr tNat (arr tNat tPNat)) run ->
    FundTm Γ tNat (tStep t u).
  Proof.
    funds; unshelve eapply (mkFundTm (s := set)).
    + assumption.
    + apply natValid.
    + apply StepValid; irrValid.
  Qed.

  Lemma FundTmReflect : forall (Γ : context) (t u : term),
    FundTmEq Γ (arr tNat tNat) t t -> FundTmEq Γ tNat u u ->
    FundTm Γ (arr tNat (arr tNat tPNat)) run ->
    FundTm Γ (tTotal t u) (tReflect t u).
  Proof.
    funds; unshelve eapply (mkFundTm (s := set)).
    + assumption.
    + eapply totalValid; irrValid; exact one.
    + eapply ReflectValid; irrValid.
  Qed.
*)

  Lemma FundTmConv : forall (Γ : context) (t A B : term) (s : sort),
    FundTm Γ A t ->
    FundTyEq Γ s A B -> FundTm Γ B t.
  Proof.
    intros * ? []; align_funds; eapply mkFundTm.
    irrValid.
    Unshelve. tea. irrValid.
  Qed.

  Lemma FundTyEqPiCong : forall (Γ : context) (A B C D : term),
    FundTy Γ A set ->
    FundTyEq Γ set A B ->
    FundTyEq (Γ,, A @ set) set C D -> FundTyEq Γ set (tProd A C) (tProd B D).
  Proof.
    intros * [] [] []; econstructor.
    eapply PiValid. irrValid.
    Unshelve. all: tea; irrValid.
  Qed.

  Lemma FundTyEqRefl : forall (Γ : context) (A : term) (s : sort),
    FundTy Γ A s -> FundTyEq Γ s A A.
  Proof.
    intros * []; unshelve econstructor; tea; now eapply reflValidTy.
  Qed.

  Lemma FundTyEqSym : forall (Γ : context) (A B : term) (s : sort),
    FundTyEq Γ s A B -> FundTyEq Γ s B A.
  Proof.
    intros * [];  unshelve econstructor; tea.
    irrValid.
  Qed.

  Lemma FundTyEqTrans : forall (Γ : context) (A B C : term) (s : sort),
    FundTyEq Γ s A B ->
    FundTyEq Γ s B C ->
    FundTyEq Γ s A C.
  Proof.
    intros * [] []; unshelve econstructor; tea; irrValid.
  Qed.

  Lemma FundTyEqUniv : forall (Γ : context) (A B : term) (s : sort),
    FundTmEq Γ (tSort s) A B -> FundTyEq Γ s A B.
  Proof.
    funds.
    unshelve econstructor; tea; now eapply univValid.
  Qed.

  Lemma FundTmEqBRed : forall (Γ : context) (a t A B : term),
    FundTy Γ A set ->
    FundTy (Γ,, A @ set) B set ->
    FundTm (Γ,, A @ set) B t ->
    FundTm Γ A a -> FundTmEq Γ B[a..] (tApp (tLambda A t) a) t[a..].
  Proof.
    funds; eapply mkFundTmEq.
    eapply betaValid; irrValid.
    Unshelve. all: cycle 2; irrValid.
  Qed.

  Lemma FundTmEqQuoteEval : forall (Γ : context) (A t : term),
    FundTy Γ A set ->
    FundTmEq Γ A t t -> dnf t -> Closed.closed0 t ->
    FundTmEq Γ tNat (tQuote A t) (qNat (quote (erase t))).
  Proof.
  funds; unshelve eapply (mkFundTmEq (s := set)).
  - assumption.
  - apply natValid.
  - unshelve eapply QuoteEvalValid; tea; irrValid.
  Qed.

  Lemma FundTmEqQuoteCong : forall (Γ : context) (A A' t t' : term),
    FundTyEq Γ set A A' ->
    FundTmEq Γ A t t' -> FundTmEq Γ tNat (tQuote A t) (tQuote A' t').
  Proof.
  funds; unshelve eapply (mkFundTmEq (s := set)).
  - assumption.
  - apply natValid.
  - unshelve eapply QuoteCongValid; irrValid.
  Qed.

  Lemma FundTmEqInjectEval : forall (Γ : context) (A X t u x : term),
    FundTy Γ A set ->
    FundTyEq Γ set X tNat ->
    FundTm Γ A t -> FundTm Γ A u -> FundTmEq Γ tNat x (tQuote A t) -> FundTmEq Γ tNat x (tQuote A u) ->
    FundTmEq Γ (tId A t u) (tInject A t u (tRefl X x)) (tRefl A t).
  Proof.
  funds; unshelve eapply (mkFundTmEq (s := set)).
  - assumption.
  - unshelve eapply IdValid; irrValid.
  - unshelve eapply InjectEvalValid.
    + apply natValid.
    + irrValid.
    + irrValid.
    + irrValid.
    + irrValid.
    + irrValid.
    + irrValid.
  Qed.

  Lemma FundTmEqInjectCong : forall (Γ : context) (A A' t t' u u' e e' : term),
    FundTyEq Γ set A A' ->
    FundTmEq Γ A t t' -> FundTmEq Γ A u u' -> FundTmEq Γ (tId tNat (tQuote A t) (tQuote A u)) e e' ->
    FundTmEq Γ (tId A t u) (tInject A t u e) (tInject A' t' u' e').
  Proof.
  funds.
  unshelve eapply (mkFundTmEq (s := set)).
  - assumption.
  - unshelve eapply IdValid; irrValid.
  - unshelve eapply InjectValid.
    + unshelve (eapply IdValid; eapply QuoteCongValid; irrValid); first [apply natValid|irrValid].
    + irrValid.
    + apply natValid.
    + irrValid.
    + irrValid.
    + irrValid.
  Qed.

(*

  Lemma FundTmEqStepEval : forall Γ t u k v,
    FundTmEq Γ (arr tNat tNat) t t ->
    FundTm Γ (arr tNat (arr tNat tPNat)) run ->
    dnf t -> Closed.closed0 t ->
    (forall k' : nat, k' < k -> FundTmEq Γ tNat (qRun t u k') tZero) ->
    FundTmEq Γ tNat (qRun t u k) (tSucc (qNat v)) ->
    FundTmEq Γ tNat (tStep t (qNat u)) (qNat k).
  Proof.
  intros * [] [] ?? Hnil []; unshelve eapply (mkFundTmEq (s := set)).
  - assumption.
  - apply natValid.
  - eapply StepEvalValid; tea.
    + irrValid.
    + irrValid.
    + intros k' Hk'; specialize (Hnil k' Hk') as []; now irrValid.
    + irrValid.
  Qed.

  Lemma FundTmEqStepCong : forall Γ t t' u u',
    FundTmEq Γ (arr tNat tNat) t t' -> FundTmEq Γ tNat u u' ->
    FundTm Γ (arr tNat (arr tNat tPNat)) run ->
    FundTmEq Γ tNat (tStep t u) (tStep t' u').
  Proof.
  intros * [] [] [] **; unshelve eapply (mkFundTmEq (s := set)).
  - assumption.
  - apply natValid.
  - apply StepCongValid; try irrValid.
  Qed.

  Lemma FundTmEqReflectEval : forall Γ t u k v,
    FundTmEq Γ (arr tNat tNat) t t ->
    FundTm Γ (arr tNat (arr tNat tPNat)) run ->
    dnf t -> Closed.closed0 t ->
    (forall k' : nat, k' < k -> FundTmEq Γ tNat (qRun t u k') tZero) ->
    FundTmEq Γ tNat (qRun t u k) (tSucc (qNat v)) ->
    FundTmEq Γ (tTotal t (qNat u)) (tReflect t (qNat u)) (qEvalTm k v).
  Proof.
  intros * [] [] ?? Hnil []; unshelve eapply (mkFundTmEq (s := set)).
  - assumption.
  - eapply (totalValid (l := one)).
    + irrValid.
    + irrValid.
    + apply qNatValid.
  - eapply ReflectEvalValid; tea.
    + irrValid; exact one.
    + irrValid.
    + intros k' Hk'; specialize (Hnil k' Hk') as []; now irrValid.
    + irrValid.
  Qed.

  Lemma FundTmEqReflectCong : forall Γ t t' u u',
    FundTmEq Γ (arr tNat tNat) t t' -> FundTmEq Γ tNat u u' ->
    FundTm Γ (arr tNat (arr tNat tPNat)) run ->
    FundTmEq Γ (tTotal t u) (tReflect t u) (tReflect t' u').
  Proof.
  intros * [] [] [] **; unshelve eapply (mkFundTmEq (s := set)).
  - assumption.
  - eapply (totalValid (l := one)); try irrValid.
  - apply ReflectCongValid; irrValid.
  Qed.
*)

  Lemma FundTmEqPiCong : forall (Γ : context) (A B C D : term),
    FundTm Γ U A ->
    FundTmEq Γ U A B ->
    FundTmEq (Γ,, A @ set) U C D ->
    FundTmEq Γ U (tProd A C) (tProd B D).
  Proof.
    funds.
    (* assert (VA' : [Γ ||-v<one> A | VΓ]) by now eapply univValid. *)
    assert (VAB : [Γ ||-v<one> A ≅ B @ set | VΓ ]) by now unshelve (eapply univValid; irrValid).
    eapply mkFundTmEq. eapply PiValidU; tea; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqAppCong : forall (Γ : context) (a b f g A B : term),
    FundTmEq Γ (tProd A B) f g ->
    FundTmEq Γ A a b ->
    FundTmEq Γ B[a..] (tApp f a) (tApp g b).
  Proof.
    intros * [s VΓ VΠ Vfg] fab; sort_to_set VΠ s.
    pose (VB := validΠcod VΠ).
    pose proof (Vab := FundTmEq_at (validΠdom VΠ) fab).
    unshelve epose proof (appcongValid (a:=a) (b:=b) Vfg _); [irrValid|].
    now eapply mkFundTmEq'.
  Qed.

  Lemma FundTmEqLambdaCong : forall (Γ : context) (t u A A' A'' B : term),
    FundTy Γ A set ->
    FundTyEq Γ set A A' ->
    FundTyEq Γ set A A'' ->
    FundTy (Γ,, A @ set) B set ->
    FundTmEq (Γ,, A @ set) B t u -> FundTmEq Γ (tProd A B) (tLambda A' t) (tLambda A'' u).
  Proof.
    intros * [VΓ] [? VA'] [? VA''] [] ?; align_funds.
    assert (VAeq : [_ ||-v<one> A' ≅ A'' @ set | VΓ]) by irrValid.
    pose proof (validSnoc _ VA'); pose proof (validSnoc _ VA'').
    assert (VB : [_ ||-v<one> B @ set | validSnoc VΓ VAeq]) by irrValid.
    assert (Vteq : [_ ||-v<one> t ≅ u : _ | _ | VB]) by irrValid.
    pose proof (lamCongValid VAeq  VB Vteq).
    eapply mkFundTmEq.
    eapply irrValidTm; tea; eapply PiValid; irrValid.
    Unshelve.  all: first [assumption|unshelve eapply PiValid; irrValid| irrValid].
  Qed.

  Lemma FundTmEqFunEta : forall (Γ : context) (f A B : term),
    FundTm Γ (tProd A B) f -> FundTmEq Γ (tProd A B) (tLambda A (tApp f⟨↑⟩ (tRel 0))) f.
  Proof.
  intros * [s VΓ VΠ Vf]; sort_to_set VΠ s; eapply mkFundTmEq.
  eapply etaValid; irrValid.
  Unshelve.
  + tea.
  + now eapply validΠdom.
  + now eapply validΠcod.
  Qed.

  Lemma FundTmEqRefl : forall (Γ : context) (t A : term),
    FundTm Γ A t ->
    FundTmEq Γ A t t.
  Proof.
    intros * []; eapply mkFundTmEq; tea; now eapply reflValidTm.
  Qed.

  Lemma FundTmEqSym : forall (Γ : context) (t t' A : term),
    FundTmEq Γ A t t' ->
    FundTmEq Γ A t' t.
  Proof.
    intros * []; unshelve eapply mkFundTmEq; tea; irrValid.
  Qed.

  Lemma FundTmEqTrans : forall (Γ : context) (t t' t'' A : term),
    FundTmEq Γ A t t' ->
    FundTmEq Γ A t' t'' ->
    FundTmEq Γ A t t''.
  Proof.
    intros * [] ?; align_funds; unshelve eapply mkFundTmEq; tea; irrValid.
  Qed.

  Lemma FundTmEqConv : forall (Γ : context) (t t' A B : term) (s : sort),
    FundTmEq Γ A t t' ->
    FundTyEq Γ s A B ->
    FundTmEq Γ B t t'.
  Proof.
    intros * ? []; align_funds; unshelve eapply mkFundTmEq; tea; irrValid.
  Qed.

  Lemma FundTyNat : forall Γ : context, FundCon Γ -> FundTy Γ tNat set.
  Proof.
    intros ??; unshelve econstructor; tea;  eapply natValid.
  Qed.

  Lemma FundTmNat : forall Γ : context, FundCon Γ -> FundTm Γ U tNat.
  Proof.
    intros ??; unshelve eapply (mkFundTm (s := set)); tea.
    2: eapply natValidU.
  Qed.

  Lemma FundTmZero : forall Γ : context, FundCon Γ -> FundTm Γ tNat tZero.
  Proof.
    intros; unshelve eapply (mkFundTm (s := set)); tea.
    2:eapply zeroValid.
  Qed.

  Lemma FundTmSucc : forall (Γ : context) (n : term),
    FundTm Γ tNat n -> FundTm Γ tNat (tSucc n).
  Proof.
    funds; unshelve eapply (mkFundTm (s := set)); tea; now eapply succValid'.
  Qed.

  Lemma FundTmNatElim : forall (Γ : context) (P hz hs n : term),
    FundTy (Γ,, tNat @ set) P set ->
    FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy P) hs ->
    FundTm Γ tNat n -> FundTm Γ P[n..] (tNatElim P hz hs n).
  Proof.
    intros * [? VP] fz; intros; destruct_funds.
    pose proof (substTy_at (natValid VΓ0) VP (zeroValid VΓ0)); align_funds.
    unshelve eapply (mkFundTm (s := set)); tea.
    2: eapply natElimValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTyEmpty : forall Γ : context, FundCon Γ -> FundTy Γ (tEmpty set) set.
  Proof.
    intros ??; unshelve econstructor; tea;  eapply emptyValid.
  Qed.

  Lemma FundTmEmpty : forall Γ : context, FundCon Γ -> FundTm Γ U (tEmpty set).
  Proof.
    intros ??; unshelve eapply (mkFundTm (s := set)); tea.
    2: eapply emptyValidU.
  Qed.

  Lemma FundTmEmptyElim : forall (Γ : context) (P n : term) (s : sort),
    FundTy (Γ,, tEmpty set @ set) P s ->
    FundTm Γ (tEmpty set) n -> FundTm Γ P[n..] (tEmptyElim set P n).
  Proof.
    funds; unshelve eapply (mkFundTm (s := s)); tea.
    2: eapply emptyElimValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqSuccCong : forall (Γ : context) (n n' : term),
    FundTmEq Γ tNat n n' -> FundTmEq Γ tNat (tSucc n) (tSucc n').
  Proof.
    funds; unshelve eapply (mkFundTmEq (s := set)); tea; now eapply succValid'.
  Qed.

  Lemma FundTmEqNatElimCong : forall (Γ : context)
      (P P' hz hz' hs hs' n n' : term),
    FundTyEq (Γ,, tNat @ set) set P P' ->
    FundTmEq Γ P[tZero..] hz hz' ->
    FundTmEq Γ (elimSuccHypTy P) hs hs' ->
    FundTmEq Γ tNat n n' ->
    FundTmEq Γ P[n..] (tNatElim P hz hs n) (tNatElim P' hz' hs' n').
  Proof.
    intros * [? VP0] fz; intros; destruct_funds.
    pose proof (substTy_at (natValid VΓ0) VP0 (zeroValid VΓ0)); align_funds.
    pose proof (VP := irrValidTy (VΓ1 := validSnoc VΓ0 (natValid (l := one) VΓ0)) (lrefl VΓ) VP0).
    eapply mkFundTmEq', natElimCongValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqNatElimZero : forall (Γ : context) (P hz hs : term),
    FundTy (Γ,, tNat @ set) P set ->
    FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy P) hs ->
    FundTmEq Γ P[tZero..] (tNatElim P hz hs tZero) hz.
  Proof.
    intros * [? VP] fz; intros; destruct_funds.
    pose proof (substTy_at (natValid VΓ0) VP (zeroValid VΓ0)); align_funds.
    pose proof (VP' := irrValidTy (VΓ1 := validSnoc VΓ0 (natValid (l := one) VΓ0)) (lrefl VΓ) VP).
    eapply mkFundTmEq', (natElimZeroValid VΓ0 VP'); irrValid.
  Qed.

  Lemma FundTmEqNatElimSucc : forall (Γ : context) (P hz hs n : term),
    FundTy (Γ,, tNat @ set) P set ->
    FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy P) hs ->
    FundTm Γ tNat n ->
    FundTmEq Γ P[(tSucc n)..] (tNatElim P hz hs (tSucc n))
      (tApp (tApp hs n) (tNatElim P hz hs n)).
  Proof.
    intros * [? VP] fz; intros; destruct_funds.
    pose proof (substTy_at (natValid VΓ0) VP (zeroValid VΓ0)); align_funds.
    unshelve eapply (mkFundTmEq (s := set)); tea.
    2: eapply natElimSuccValid; try irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqEmptyElimCong : forall (Γ : context)
      (P P' n n' : term) (s : sort),
    FundTyEq (Γ,, tEmpty set @ set) s P P' ->
    FundTmEq Γ (tEmpty set) n n' ->
    FundTmEq Γ P[n..] (tEmptyElim set P n) (tEmptyElim set P' n').
  Proof.
    intros * [? VP0] fn; destruct_funds.
    pose proof (VP := irrValidTy (VΓ1 := validSnoc VΓ0 (emptyValid (l := one) VΓ0)) (lrefl VΓ) VP0).
    eapply mkFundTmEq', (emptyElimCongValid VΓ0 VP); irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTySig : forall (Γ : context) (A B : term),
  FundTy Γ A set -> FundTy (Γ,, A @ set) B set -> FundTy Γ (tSig A B) set.
  Proof.
    intros * [] []; unshelve econstructor; tea.
    unshelve eapply SigValid; tea; irrValid.
  Qed.

  Lemma FundTmSig : forall (Γ : context) (A B : term),
    FundTm Γ U A ->
    FundTm (Γ,, A @ set) U B -> FundTm Γ U (tSig A B).
  Proof.
    funds; unshelve eapply (mkFundTm (s := set)).
    3:eapply SigValidU; irrValid.
    tea.
    Unshelve. 1: now eapply univValid. irrValid.
  Qed.

  Lemma FundTmPair : forall (Γ : context) (A B a b : term),
    FundTy Γ A set ->
    FundTy (Γ,, A @ set) B set ->
    FundTm Γ A a ->
    FundTm Γ B[a..] b -> FundTm Γ (tSig A B) (tPair A B a b).
  Proof.
    intros * [] [] fa fb; align_funds.
    pose proof (substTy_at VA VA0 Vt); align_funds.
    unshelve eapply (mkFundTm (s := set)).
    3: eapply pairValid; irrValid.
    tea.
    Unshelve. 2-4: irrValid.
  Qed.

  Lemma FundTmFst : forall (Γ : context) (A B p : term),
    FundTm Γ (tSig A B) p -> FundTm Γ A (tFst p).
  Proof.
    funds; unshelve eapply (mkFundTm (s := set)).
    3: eapply fstValid; try irrValid.
    2: now eapply validΣdom.
    Unshelve. 2: eapply validΣcod.
  Qed.

  Lemma FundTmSnd : forall (Γ : context) (A B p : term),
    FundTm Γ (tSig A B) p -> FundTm Γ B[(tFst p)..] (tSnd p).
  Proof.
    funds; eapply mkFundTm.
    unshelve eapply sndValid; cycle 2;
    try first [now eapply validΣdom | now eapply validΣcod| irrValid].
  Qed.

  Lemma FundTyEqSigCong : forall (Γ : context) (A B C D : term),
    FundTy Γ A set ->
    FundTyEq Γ set A B ->
    FundTyEq (Γ,, A @ set) set C D -> FundTyEq Γ set (tSig A C) (tSig B D).
  Proof.
    intros * [] [] [].
    unshelve econstructor.
    2: eapply SigValid; tea; try irrValid.
    tea. Unshelve. tea.
  Qed.

  Lemma FundTmEqSigCong :forall (Γ : context) (A A' B B' : term),
    FundTm Γ U A ->
    FundTmEq Γ U A A' ->
    FundTmEq (Γ,, A @ set) U B B' -> FundTmEq Γ U (tSig A B) (tSig A' B').
  Proof.
    funds; unshelve eapply (mkFundTmEq (s := set)).
    3: eapply SigValidU ; tea; try irrValid.
    tea.
    Unshelve.
    + unshelve (eapply univValid; irrValid); irrValid.
    + irrValid.
  Qed.

  Lemma FundTmEqPairCong : forall (Γ : context) (A A' A'' B B' B'' a a' b b' : term),
    FundTy Γ A set ->
    FundTyEq Γ set A A' ->
    FundTyEq Γ set A A'' ->
    FundTyEq (Γ,, A @ set) set B B' ->
    FundTyEq (Γ,, A @ set) set B B'' ->
    FundTmEq Γ A a a' ->
    FundTmEq Γ B[a..] b b' -> FundTmEq Γ (tSig A B) (tPair A' B' a b) (tPair A'' B'' a' b').
  Proof.
    intros * [VΓ VA] [? VA'] [? VA''] [? VB] [? VB''] fa fb.
    pose proof (Va := FundTmEq_at VA fa).
    pose proof (Vb := FundTmEq_at (substTy_at VA (lrefl VB) Va) fb).
    assert (VAeq : [_ ||-v<one> A' ≅ A'' @ set | VΓ]) by irrValid.
    pose proof (validSnoc _ VA'); pose proof (validSnoc _ VA'').
    assert (VBeq0 : [_ ||-v<one> B ≅ B' @ set | validSnoc VΓ VAeq]) by irrValid.
    assert (VBeq1 : [_ ||-v<one> B ≅ B'' @ set | validSnoc VΓ VAeq]) by irrValid.
    assert (VBeq2 : [_ ||-v<one> B' ≅ B'' @ set | validSnoc VΓ VAeq]) by irrValid.
    assert (Vaeq : [_ ||-v<one> a ≅ a' : _ | _ | VAeq]) by irrValid.
    pose proof (substS VBeq0 Vaeq).
    pose proof (substS VBeq1 Vaeq).
    pose (VBaeq := substS VBeq2 Vaeq).
    assert (Vbeq : [_ ||-v<one> b ≅ b' : _ | _ | VBaeq]) by irrValid.
    epose (pairCongValid _ _ _ Vaeq Vbeq).
    eapply mkFundTmEq.
    eapply irrValidTm; tea; unshelve eapply SigValid; irrValid.
    Unshelve. 1,3: tea. unshelve eapply SigValid; irrValid.
  Qed.

  Lemma FundTmEqSigEta : forall (Γ : context) (A B p : term),
    FundTm Γ (tSig A B) p -> FundTmEq Γ (tSig A B) (tPair A B (tFst p) (tSnd p)) p.
  Proof.
  intros * [s VΓ VΣ Vp]; sort_to_set VΣ s; eapply mkFundTmEq.
  eapply sigEtaValid; irrValid.
  Unshelve.
  + tea.
  + now eapply validΣdom.
  + now eapply validΣcod.
  Qed.

  Lemma FundTmEqFstCong : forall (Γ : context) (A B p p' : term),
    FundTmEq Γ (tSig A B) p p' -> FundTmEq Γ A (tFst p) (tFst p').
  Proof.
    funds; unshelve eapply (mkFundTmEq (s := set)).
    3: eapply fstValid; irrValid.
    2: now eapply validΣdom.
    Unshelve. 2: eapply validΣcod.
  Qed.

  Lemma FundTmEqFstBeta : forall (Γ : context) (A B a b : term),
    FundTy Γ A set ->
    FundTy (Γ,, A @ set) B set ->
    FundTm Γ A a ->
    FundTm Γ B[a..] b -> FundTmEq Γ A (tFst (tPair A B a b)) a.
  Proof.
    intros * [] [] fa fb; align_funds.
    pose proof (substTy_at VA VA0 Vt); align_funds.
    unshelve eapply (mkFundTmEq (s := set)).
    3: eapply pairFstValid; irrValid.
    2: irrValid.
    tea.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqSndCong : forall (Γ : context) (A B p p' : term),
    FundTmEq Γ (tSig A B) p p' -> FundTmEq Γ B[(tFst p)..] (tSnd p) (tSnd p').
  Proof.
    intros * [s ? VΣ]; sort_to_set VΣ s.
    assert (Vp : [_ ||-v<one> p ≅ p' : _ | _ | SigValid _ (validΣdom VΣ) (validΣcod VΣ)]) by irrValid.
    pose (t := sndValid _ _ _ Vp); set (VBfst := substS _ _) in t.
    eapply mkFundTmEq. eapply irrValidTm; tea; irrValid.
    Unshelve. all: first [eassumption| irrValid].
  Qed.


  Lemma FundTmEqSndBeta : forall (Γ : context) (A B a b : term),
    FundTy Γ A set ->
    FundTy (Γ,, A @ set) B set ->
    FundTm Γ A a ->
    FundTm Γ B[a..] b ->
    FundTmEq Γ B[(tFst (tPair A B a b))..] (tSnd (tPair A B a b)) b.
  Proof.
    intros * [] [] fa fb; align_funds.
    pose proof (substTy_at VA VA0 Vt); align_funds.
    unshelve epose (Vsnd := pairSndValid (B:=B) (a:=a) (b:=b) _ VA _ _ _).
    1-3: irrValid.
    ltac2:(HoistLetIn.hoist_let_in @Vsnd).
    unshelve eapply (mkFundTmEq (s := set)); [tea| irrValid|].
    unshelve eapply irrValidTm, pairSndValid.
    9: tea. 2: tea. 2-4: irrValid.
  Qed.

  Lemma FundTyId : forall (Γ : context) (A x y : term),
    FundTy Γ A set -> FundTm Γ A x -> FundTm Γ A y -> FundTy Γ (tId A x y) set.
  Proof.
    funds.
    unshelve econstructor; tea.
    unshelve eapply IdValid; try irrValid.
  Qed.


  Lemma FundTmId : forall (Γ : context) (A x y : term),
    FundTm Γ U A -> FundTm Γ A x -> FundTm Γ A y -> FundTm Γ U (tId A x y).
  Proof.
    intros * fA fx fy; destruct_funds.
    assert [_ ||-v<one> A @ set | VΓ] by now eapply univValid.
    align_funds; unshelve eapply (mkFundTm (s := set)).
    2: eapply UValid.
    1: exact VΓ.
    unshelve eapply IdValidU ; cycle 1; first [exact one| irrValid].
  Qed.

  Lemma FundTmRefl : forall (Γ : context) (A x : term),
    FundTy Γ A set -> FundTm Γ A x -> FundTm Γ (tId A x x) (tRefl A x).
  Proof.
    funds; unshelve eapply (mkFundTm (s := set)).
    3: now eapply reflValid.
    now eapply IdValid.
  Qed.

  Lemma FundTmIdElim : forall (Γ : context) (A x P hr y e : term) (s : sort),
    FundTy Γ A set ->
    FundTm Γ A x ->
    FundTy ((Γ,, A @ set),, tId A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set) P s ->
    FundTm Γ P[tRefl A x .: x..] hr ->
    FundTm Γ A y -> FundTm Γ (tId A x y) e -> FundTm Γ P[e .: y..] (tIdElim A x P hr y e).
  Proof.
    intros * [VΓ VA] fx [? VP] fhr fy fe; destruct_funds.
    pose proof (Vx := FundTm_at VA fx); pose proof (Vy := FundTm_at VA fy).
    pose proof (VΓext := idElimMotiveCtxEq VΓ VA Vx).
    assert (VP' : [_ ||-v<one> P @ s | VΓext]) by (eapply irrValidTy; [|exact VP]; now eapply lrefl).
    pose proof (Vhr := FundTm_at (substIdElimMotive VΓ VA Vx VΓext VP' Vx (IdValid VΓ VA Vx Vx) (reflValid VΓ VA Vx _)) fhr).
    assert (VId : [_ ||-v<one> tId A x y @ set | VΓ]) by now eapply IdValid.
    assert (Ve : [_ ||-v<one> e : _ | _ | VId]) by irrValid.
    eapply mkFundTm.
    now eapply (IdElimValid VΓ VA Vx VΓext VP' Vhr Vy VId Ve).
  Qed.

  Lemma FundTyEqId : forall (Γ : context) (A A' x x' y y' : term),
    FundTyEq Γ set A A' ->
    FundTmEq Γ A x x' -> FundTmEq Γ A y y' -> FundTyEq Γ set (tId A x y) (tId A' x' y').
  Proof.
    funds.
    unshelve econstructor; tea.
    eapply IdValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqIdCong : forall (Γ : context) (A A' x x' y y' : term),
    FundTmEq Γ U A A' ->
    FundTmEq Γ A x x' -> FundTmEq Γ A y y' -> FundTmEq Γ U (tId A x y) (tId A' x' y').
  Proof.
    intros * fA fx fy; destruct_funds.
    assert [_ ||-v<one> A ≅ A' @ set | VΓ] by now eapply univValid.
    align_funds; unshelve eapply (mkFundTmEq (s := set)).
    3: unshelve (eapply IdValidU; first [irrValid | tea]).
    all: first [exact one | eassumption | irrValid].
  Qed.

  Lemma FundTmEqReflCong : forall (Γ : context) (A A' x x' : term),
    FundTyEq Γ set A A' -> FundTmEq Γ A x x' -> FundTmEq Γ (tId A x x) (tRefl A x) (tRefl A' x').
  Proof.
    funds; unshelve eapply (mkFundTmEq (s := set)); tea.
    2: eapply reflValid; try irrValid.
    eapply IdValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqIdElimCong : forall (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term) (s : sort),
    FundTy Γ A set ->
    FundTm Γ A x ->
    FundTyEq Γ set A A' ->
    FundTmEq Γ A x x' ->
    FundTyEq ((Γ,, A @ set),, tId A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set) s P P' ->
    FundTmEq Γ P[tRefl A x .: x..] hr hr' ->
    FundTmEq Γ A y y' ->
    FundTmEq Γ (tId A x y) e e' -> FundTmEq Γ P[e .: y..] (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
  Proof.
    intros * [VΓ VA] _ [? VA0] fx [? VP] fhr fy fe; destruct_funds.
    assert (VA' : [_ ||-v<one> A ≅ A' @ set | VΓ]) by irrValid.
    pose proof (Vx := FundTmEq_at VA' fx); pose proof (Vy := FundTmEq_at VA' fy).
    pose proof (VΓext := idElimMotiveCtxEq VΓ VA' Vx).
    assert (VP' : [_ ||-v<one> P ≅ P' @ s | VΓext]) by (eapply irrValidTy; [|exact VP]; now eapply lrefl).
    pose proof (Vhr := FundTmEq_at (substIdElimMotive VΓ VA' Vx VΓext VP' Vx (IdValid VΓ VA' Vx Vx) (reflValid VΓ VA' Vx _)) fhr).
    assert (VId : [_ ||-v<one> tId A x y ≅ tId A' x' y' @ set | VΓ]) by now eapply IdValid.
    assert (Ve : [_ ||-v<one> e ≅ e' : _ | _ | VId]) by irrValid.
    eapply mkFundTmEq'.
    now eapply (IdElimValid VΓ VA' Vx VΓext VP' Vhr Vy VId Ve).
  Qed.


  Lemma FundTmEqIdElimRefl : forall (Γ : context) (A x P hr y A' z : term) (s : sort),
    FundTy Γ A set ->
    FundTm Γ A x ->
    FundTy ((Γ,, A @ set),, tId A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A ⟩ (tRel 0) @ set) P s ->
    FundTm Γ P[tRefl A x .: x..] hr ->
    FundTm Γ A y ->
    FundTy Γ A' set ->
    FundTm Γ A z ->
    FundTyEq Γ set A A' ->
    FundTmEq Γ A x y ->
    FundTmEq Γ A x z -> FundTmEq Γ P[tRefl A' z .: y..] (tIdElim A x P hr y (tRefl A' z)) hr.
  Proof.
    intros * [VΓ VA] fx [? VP] fhr fy [] fz [? VAA'] fxy fxz.
    pose proof (Vx := FundTm_at VA fx).
    pose proof (VΓext := idElimMotiveCtxEq VΓ VA Vx).
    assert (VP' : [_ ||-v<one> P @ s | VΓext]) by (eapply irrValidTy; [|exact VP]; now eapply lrefl).
    pose proof (Vhr := FundTm_at (substIdElimMotive VΓ VA Vx VΓext VP' Vx (IdValid VΓ VA Vx Vx) (reflValid VΓ VA Vx _)) fhr).
    align_funds.
    pose (VA' := urefl VAA').
    assert [_ ||-v<one> x ≅ z : _ | _ | VA'] by irrValid.
    assert [_ ||-v<one> y ≅ z : _ | _ | VA'] by irrValid.
    eapply mkFundTmEq.
    eapply IdElimReflValid; irrValid.
    Unshelve.
      1: tea. 1,2: irrValid.
      + unshelve eapply idElimMotiveCtxEq; tea; first [exact one |irrValid].
      + irrValid.
      + unshelve (eapply IdValid; irrValid); irrValid.
      + eapply irrValidTm.
        2: eapply reflValid, urefl; tea.
        1: eapply IdValid; irrValid.
        exact one.
    Unshelve.
      2: tea. 3: irrValid.
      2:eapply IdValid; now symmetry.
  Qed.


Lemma Fundamental : (forall Γ : context, [ |-[ de ] Γ ] -> FundCon (ta := ta) Γ)
    × (forall (Γ : context) (A : term) (s : sort), [Γ |-[ de ] A @ s] -> FundTy (ta := ta) Γ A s)
    × (forall (Γ : context) (A t : term), [Γ |-[ de ] t : A] -> FundTm (ta := ta) Γ A t)
    × (forall (Γ : context) (s : sort) (A B : term), [Γ |-[ de ] A ≅ B @ s] -> FundTyEq (ta := ta) Γ s A B)
    × (forall (Γ : context) (A t u : term), [Γ |-[ de ] t ≅ u : A] -> FundTmEq (ta := ta) Γ A t u).
  Proof.
  apply WfDeclInduction.
  + intros; now apply FundConNil.
  + intros; now eapply FundConCons.
  + intros; now apply FundTyU.
  + intros; now apply FundTyPROP.
  + intros; now apply FundTyPi.
  + intros; now apply FundTyNat.
  + intros; now apply FundTyEmpty.
  + intros; now apply FundTySig.
  + intros; now apply FundTyId.
  + intros; now apply FundTyUniv.
  + intros; now eapply FundTmVar.
  + intros; now apply FundTmProd.
  + intros; now apply FundTmLambda.
  + intros; now eapply FundTmApp.
  + intros; now apply FundTmNat.
  + intros; now apply FundTmZero.
  + intros; now apply FundTmSucc.
  + intros; now apply FundTmNatElim.
  + intros; now apply FundTmEmpty.
  + intros; now eapply FundTmEmptyElim.
  + intros; now apply FundTmSig.
  + intros; now apply FundTmPair.
  + intros; now eapply FundTmFst.
  + intros; now eapply FundTmSnd.
  + intros; now eapply FundTmId.
  + intros; now eapply FundTmRefl.
  + intros; now eapply FundTmIdElim.
  + intros; now eapply FundTmQuote.
  + intros; now eapply FundTmInject.
(*   + intros; now apply FundTmStep. *)
(*   + intros; now apply FundTmReflect. *)
  + intros; now eapply FundTmConv.
  + intros; now apply FundTyEqPiCong.
  + intros; now apply FundTyEqSigCong.
  + intros; now eapply FundTyEqId.
  + intros; now apply FundTyEqRefl.
  + intros; now apply FundTyEqUniv.
  + intros; now apply FundTyEqSym.
  + intros; now eapply FundTyEqTrans.
  + intros; now apply FundTmEqBRed.
  + intros; now apply FundTmEqQuoteEval.
  + intros; now apply FundTmEqQuoteCong.
  + intros; now apply FundTmEqInjectEval.
  + intros; now apply FundTmEqInjectCong.
(*   + intros; now eapply FundTmEqStepEval. *)
(*   + intros; now eapply FundTmEqStepCong. *)
(*   + intros; now apply FundTmEqReflectEval. *)
(*   + intros; now apply FundTmEqReflectCong. *)
  + intros; now apply FundTmEqPiCong.
  + intros; now eapply FundTmEqAppCong.
  + intros; now apply FundTmEqLambdaCong.
  + intros; now apply FundTmEqFunEta.
  + intros; now apply FundTmEqSuccCong.
  + intros; now apply FundTmEqNatElimCong.
  + intros; now apply FundTmEqNatElimZero.
  + intros; now apply FundTmEqNatElimSucc.
  + intros; now eapply FundTmEqEmptyElimCong.
  + intros; now apply FundTmEqSigCong.
  + intros; now apply FundTmEqPairCong.
  + intros; now apply FundTmEqSigEta.
  + intros; now eapply FundTmEqFstCong.
  + intros; now apply FundTmEqFstBeta.
  + intros; now eapply FundTmEqSndCong.
  + intros; now apply FundTmEqSndBeta.
  + intros; now apply FundTmEqIdCong.
  + intros; now apply FundTmEqReflCong.
  + intros; now eapply FundTmEqIdElimCong.
  + intros; now eapply FundTmEqIdElimRefl.
  + intros; now apply FundTmEqRefl.
  + intros; now eapply FundTmEqConv.
  + intros; now apply FundTmEqSym.
  + intros; now eapply FundTmEqTrans.
  Qed.

(** ** Well-typed substitutions are also valid *)

  Corollary Fundamental_subst Γ Δ σ (wfΓ : [|-[ta] Γ ]) :
    [|-[de] Δ] ->
    [Γ |-[de]s σ : Δ] ->
    FundSubst Γ Δ wfΓ σ.
  Proof.
    intros HΔ.
    induction 1 as [|σ Δ A s Hσ IH Hσ0].
    - exists validEmpty.
      now constructor.
    - inversion HΔ as [|??? HΔ' HA] ; subst ; clear HΔ ; refold.
      destruct IH ; tea.
      apply Fundamental in Hσ0 as [??? Hσ0].
      eapply Fundamental in HA; destruct HA.
      unshelve econstructor.
      1: now eapply validSnoc.
      unshelve econstructor.
      + now eapply irrelevanceSubst.
      + now eapply redValidTm'.
  Qed.

  Corollary Fundamental_subst_conv Γ Δ σ σ' (wfΓ : [|-[ta] Γ ]) :
    [|-[de] Δ] ->
    [Γ |-[de]s σ ≅ σ' : Δ] ->
    FundSubstConv Γ Δ wfΓ σ σ'.
  Proof.
    intros HΔ.
    induction 1 as [|σ τ Δ A s Hσ IH Hσ0].
    - unshelve econstructor.
      1: eapply validEmpty.
      all: now econstructor.
    - inversion HΔ as [|??? HΔ' HA] ; subst ; clear HΔ ; refold.
      destruct IH ; tea.
      apply Fundamental in Hσ0 as [??? Hστ] ; cbn in *.
      eapply Fundamental in HA; destruct HA as [? HA].
      unshelve econstructor.
      + now eapply validSnoc.
      + unshelve econstructor.
        1: now eapply irrelevanceSubst.
        now eapply irrLRSort, redValidTm.
  Qed.

End Fundamental.
