(** * LogRel.Fundamental: declarative typing implies the logical relation, for any generic instance. *)
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.Validity Require Import Validity Irrelevance Properties ValidityTactics.
From LogRel.Validity.Introductions Require Import Application Universe Pi Lambda Var Nat Empty SimpleArr Sigma Id Transport Squash Box.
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
    {Γ : context} {s : sort} {A t : term}
  : Type := {
    VΓ : [||-v Γ ];
    VA : [ Γ ||-v< one > A @ s | VΓ ];
    Vt : [ Γ ||-v< one > t : A | VΓ | VA ];
  }.
  Arguments FundTm {_ _ _ _ _ _ _ _ _ _}.
End FundTm.

Export FundTm(FundTm,Build_FundTm).

Module FundTmEq.
  Record FundTmEq `{GenericTypingProperties}
    {Γ : context} {s : sort} {A t u : term}
  : Type := {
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
  Import DeclarativeTypingData.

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

  Lemma FundTyPi (Γ : context) (F G : term) (sF sG : sort)
    (fF : FundTy Γ F sF) (fG : FundTy (Γ,, F @ sF) G sG)
    : FundTy Γ (tProd F sF G) sG.
  Proof.
    destruct fF as [ VΓ VF ]. destruct fG as [ VΓF VG ].
    econstructor.
    unshelve eapply (PiValid VΓ); irrValid.
  Qed.

  Lemma FundTyUniv (Γ : context) (A : term) (s : sort)
    (fA : FundTm Γ set (tSort s) A)
    : FundTy Γ A s.
  Proof.
    destruct fA as [ VΓ VU RA]. econstructor.
    now eapply univValid.
  Qed.

  Lemma FundTmVar : forall (Γ : context) (n : nat) decl s,
    FundCon Γ ->
    in_ctx Γ n decl s -> FundTm Γ s decl (tRel n).
  Proof.
    intros Γ n d s FΓ hin.
    destruct (in_ctx_valid hin FΓ) as (?&?&VA).
    unshelve econstructor; tea.
    + now eapply lrefl, embValidTyOne.
    + now eapply varnValid.
  Qed.

  Lemma FundTmProd : forall (Γ : context) (A B : term) (sA sB : sort),
    FundTm Γ set (tSort sA) A ->
    FundTm (Γ,, A @ sA) set (tSort sB) B -> FundTm Γ set (tSort sB) (tProd A sA B).
  Proof.
    intros * [] []; econstructor.
    unshelve eapply PiValidU;
    first [now eapply sortValid| now eapply univValid| irrValid | tea].
  Qed.

  Lemma FundTmLambda : forall (Γ : context) (A B t : term) (sA sB : sort),
    FundTy Γ A sA ->
    FundTm (Γ,, A @ sA) sB B t -> FundTm Γ sB (tProd A sA B) (tLambda A sA t).
  Proof.
    intros * [] []; econstructor.
    unshelve (eapply lamValid; irrValid); irrValid.
    Unshelve. tea.
  Qed.

  Lemma FundTmApp : forall (Γ : context) (f a A B : term) (sA sB : sort),
    FundTm Γ sB (tProd A sA B) f ->
    FundTm Γ sA A a -> FundTm Γ sB B[a..] (tApp f a sA).
  Proof.
    intros * [] []; econstructor.
    now eapply appValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmQuote : forall (Γ : context) (A t : term),
    FundTy Γ A set ->
    FundTmEq Γ set A t t -> FundTm Γ set tNat (tQuote A t).
  Proof.
    intros * [] []; unshelve econstructor.
    + assumption.
    + apply natValid.
    + unshelve eapply QuoteCongValid; irrValid.
  Qed.

  Lemma FundTmInject : forall (Γ : context) (A t u e : term),
    FundTy Γ A set ->
    FundTm Γ set A t -> FundTm Γ set A u -> FundTm Γ set (tId set tNat (tQuote A t) (tQuote A u)) e -> FundTm Γ set (tId set A t u) (tInject A t u e).
  Proof.
  intros * [] [] [] [].
  unshelve econstructor.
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
    FundTmEq Γ set (arr tNat tNat) t t -> FundTmEq Γ set tNat u u ->
    FundTm Γ set (arr tNat (arr tNat tPNat)) run ->
    FundTm Γ set tNat (tStep t u).
  Proof.
    intros * [] [] []; unshelve econstructor.
    + assumption.
    + apply natValid.
    + apply StepValid; irrValid.
  Qed.

  Lemma FundTmReflect : forall (Γ : context) (t u : term),
    FundTmEq Γ set (arr tNat tNat) t t -> FundTmEq Γ set tNat u u ->
    FundTm Γ set (arr tNat (arr tNat tPNat)) run ->
    FundTm Γ set (tTotal t u) (tReflect t u).
  Proof.
    intros * [] [] []; unshelve econstructor.
    + assumption.
    + eapply totalValid; irrValid; exact one.
    + eapply ReflectValid; irrValid.
  Qed.
*)

  Lemma FundTmConv : forall (Γ : context) (t A B : term) (s : sort),
    FundTm Γ s A t ->
    FundTyEq Γ s A B -> FundTm Γ s B t.
  Proof.
    intros * [] []; econstructor.
    irrValid.
    Unshelve. tea. irrValid.
  Qed.

  Lemma FundTyEqPiCong : forall (Γ : context) (A B C D : term) (sA sB : sort),
    FundTy Γ A sA ->
    FundTyEq Γ sA A B ->
    FundTyEq (Γ,, A @ sA) sB C D -> FundTyEq Γ sB (tProd A sA C) (tProd B sA D).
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
    FundTmEq Γ set (tSort s) A B -> FundTyEq Γ s A B.
  Proof.
    intros * [?? VAB].
    unshelve econstructor; tea; now eapply univValid.
  Qed.

  Lemma FundTmEqBRed : forall (Γ : context) (a t A B : term) (sA sB : sort),
    FundTy Γ A sA ->
    FundTm (Γ,, A @ sA) sB B t ->
    FundTm Γ sA A a -> FundTmEq Γ sB B[a..] (tApp (tLambda A sA t) a sA) t[a..].
  Proof.
    intros * [] [] []; econstructor.
    eapply betaValid; irrValid.
    Unshelve. all: cycle 2; irrValid.
  Qed.

  Lemma FundTmEqQuoteEval : forall (Γ : context) (A t : term),
    FundTy Γ A set ->
    FundTmEq Γ set A t t -> dnf t -> Closed.closed0 t ->
    FundTmEq Γ set tNat (tQuote A t) (qNat (quote (erase t))).
  Proof.
  intros * [] [] ? ?; unshelve econstructor.
  - assumption.
  - apply natValid.
  - unshelve eapply QuoteEvalValid; tea; irrValid.
  Qed.

  Lemma FundTmEqQuoteCong : forall (Γ : context) (A A' t t' : term),
    FundTyEq Γ set A A' ->
    FundTmEq Γ set A t t' -> FundTmEq Γ set tNat (tQuote A t) (tQuote A' t').
  Proof.
  intros * [] []; unshelve econstructor.
  - assumption.
  - apply natValid.
  - unshelve eapply QuoteCongValid; irrValid.
  Qed.

  Lemma FundTmEqInjectEval : forall (Γ : context) (A X t u x : term),
    FundTy Γ A set ->
    FundTyEq Γ set X tNat ->
    FundTm Γ set A t -> FundTm Γ set A u -> FundTmEq Γ set tNat x (tQuote A t) -> FundTmEq Γ set tNat x (tQuote A u) ->
    FundTmEq Γ set (tId set A t u) (tInject A t u (tRefl set X x)) (tRefl set A t).
  Proof.
  intros * [] [] [] [] [] []; unshelve econstructor.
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
    FundTmEq Γ set A t t' -> FundTmEq Γ set A u u' -> FundTmEq Γ set (tId set tNat (tQuote A t) (tQuote A u)) e e' ->
    FundTmEq Γ set (tId set A t u) (tInject A t u e) (tInject A' t' u' e').
  Proof.
  intros * [] [] [] [].
  unshelve econstructor.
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
    FundTmEq Γ set (arr tNat tNat) t t ->
    FundTm Γ set (arr tNat (arr tNat tPNat)) run ->
    dnf t -> Closed.closed0 t ->
    (forall k' : nat, k' < k -> FundTmEq Γ set tNat (qRun t u k') tZero) ->
    FundTmEq Γ set tNat (qRun t u k) (tSucc (qNat v)) ->
    FundTmEq Γ set tNat (tStep t (qNat u)) (qNat k).
  Proof.
  intros * [] [] ?? Hnil []; unshelve econstructor.
  - assumption.
  - apply natValid.
  - eapply StepEvalValid; tea.
    + irrValid.
    + irrValid.
    + intros k' Hk'; specialize (Hnil k' Hk') as []; now irrValid.
    + irrValid.
  Qed.

  Lemma FundTmEqStepCong : forall Γ t t' u u',
    FundTmEq Γ set (arr tNat tNat) t t' -> FundTmEq Γ set tNat u u' ->
    FundTm Γ set (arr tNat (arr tNat tPNat)) run ->
    FundTmEq Γ set tNat (tStep t u) (tStep t' u').
  Proof.
  intros * [] [] [] **; unshelve econstructor.
  - assumption.
  - apply natValid.
  - apply StepCongValid; try irrValid.
  Qed.

  Lemma FundTmEqReflectEval : forall Γ t u k v,
    FundTmEq Γ set (arr tNat tNat) t t ->
    FundTm Γ set (arr tNat (arr tNat tPNat)) run ->
    dnf t -> Closed.closed0 t ->
    (forall k' : nat, k' < k -> FundTmEq Γ set tNat (qRun t u k') tZero) ->
    FundTmEq Γ set tNat (qRun t u k) (tSucc (qNat v)) ->
    FundTmEq Γ set (tTotal t (qNat u)) (tReflect t (qNat u)) (qEvalTm k v).
  Proof.
  intros * [] [] ?? Hnil []; unshelve econstructor.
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
    FundTmEq Γ set (arr tNat tNat) t t' -> FundTmEq Γ set tNat u u' ->
    FundTm Γ set (arr tNat (arr tNat tPNat)) run ->
    FundTmEq Γ set (tTotal t u) (tReflect t u) (tReflect t' u').
  Proof.
  intros * [] [] [] **; unshelve econstructor.
  - assumption.
  - eapply (totalValid (l := one)); try irrValid.
  - apply ReflectCongValid; irrValid.
  Qed.
*)

  Lemma FundTmEqPiCong : forall (Γ : context) (A B C D : term) (sA sB : sort),
    FundTm Γ set (tSort sA) A ->
    FundTmEq Γ set (tSort sA) A B ->
    FundTmEq (Γ,, A @ sA) set (tSort sB) C D ->
    FundTmEq Γ set (tSort sB) (tProd A sA C) (tProd B sA D).
  Proof.
    intros * [] [] [].
    (* assert (VA' : [Γ ||-v<one> A | VΓ]) by now eapply univValid. *)
    assert (VAB : [Γ ||-v<one> A ≅ B @ sA | VΓ ]) by now unshelve (eapply univValid; irrValid).
    econstructor. eapply PiValidU; tea; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqAppCong : forall (Γ : context) (a b f g A B : term) (sA sB : sort),
    FundTmEq Γ sB (tProd A sA B) f g ->
    FundTmEq Γ sA A a b ->
    FundTmEq Γ sB B[a..] (tApp f a sA) (tApp g b sA).
  Proof.
    intros * [? VΠ] [?? Vab]; pose (VB := validΠcod VΠ).
    opector; tea.
    1: unshelve (eapply lrefl, substS; tea; irrValid); irrValid.
    unshelve epose proof (appcongValid (a:=a) (b:=b) Vtu _); [irrValid|].
    (* Completeness issue with irrValid... *)
    (* irrValid. *)
    eapply irrValidTm; tea.
  Qed.

  Lemma FundTmEqLambdaCong : forall (Γ : context) (t u A A' A'' B : term) (sA sB : sort),
    FundTy Γ A sA ->
    FundTyEq Γ sA A A' ->
    FundTyEq Γ sA A A'' ->
    FundTmEq (Γ,, A @ sA) sB B t u -> FundTmEq Γ sB (tProd A sA B) (tLambda A' sA t) (tLambda A'' sA u).
  Proof.
    intros * [VΓ] [? VA'] [? VA''] [].
    assert (VAeq : [_ ||-v<one> A' ≅ A'' @ sA | VΓ]) by irrValid.
    pose proof (validSnoc _ VA'); pose proof (validSnoc _ VA'').
    assert (VB : [_ ||-v<one> B @ sB | validSnoc VΓ VAeq]) by irrValid.
    assert (Vteq : [_ ||-v<one> t ≅ u : _ | _ | VB]) by irrValid.
    pose proof (lamCongValid VAeq  VB Vteq).
    econstructor.
    eapply irrValidTm; tea; eapply PiValid; irrValid.
    Unshelve.  all: first [assumption|unshelve eapply PiValid; irrValid| irrValid].
  Qed.

  Lemma FundTmEqFunEta : forall (Γ : context) (f A B : term) (sA sB : sort),
    FundTm Γ sB (tProd A sA B) f -> FundTmEq Γ sB (tProd A sA B) (tLambda A sA (tApp f⟨↑⟩ (tRel 0) sA)) f.
  Proof.
  intros * [VΓ VΠ Vf]; econstructor.
  eapply etaValid; irrValid.
  Unshelve.
  + tea.
  + now eapply validΠdom.
  + now eapply validΠcod.
  Qed.

  Lemma FundTmEqRefl : forall (Γ : context) (t A : term) (s : sort),
    FundTm Γ s A t ->
    FundTmEq Γ s A t t.
  Proof.
    intros * []; econstructor; tea; now eapply reflValidTm.
  Qed.

  Lemma FundTmEqSym : forall (Γ : context) (t t' A : term) (s : sort),
    FundTmEq Γ s A t t' ->
    FundTmEq Γ s A t' t.
  Proof.
    intros * []; unshelve econstructor; tea; irrValid.
  Qed.

  Lemma FundTmEqTrans : forall (Γ : context) (t t' t'' A : term) (s : sort),
    FundTmEq Γ s A t t' ->
    FundTmEq Γ s A t' t'' ->
    FundTmEq Γ s A t t''.
  Proof.
    intros * [] []; unshelve econstructor; irrValid.
  Qed.

  Lemma FundTmEqPropIrrel : forall (Γ : context) (t t' A : term),
    FundTm Γ prop A t ->
    FundTm Γ prop A t' ->
    FundTmEq Γ prop A t t'.
  Proof.
    intros * [VΓ VA Vt] [? ? Vt']; exists VΓ VA.
    eapply irrelValidTmProp; [tea|irrValid].
  Qed.

  Lemma FundTmEqConv : forall (Γ : context) (t t' A B : term) (s : sort),
    FundTmEq Γ s A t t' ->
    FundTyEq Γ s A B ->
    FundTmEq Γ s B t t'.
  Proof.
    intros * [] []; unshelve econstructor; irrValid.
  Qed.

  Lemma FundTyNat : forall Γ : context, FundCon Γ -> FundTy Γ tNat set.
  Proof.
    intros ??; unshelve econstructor; tea;  eapply natValid.
  Qed.

  Lemma FundTmNat : forall Γ : context, FundCon Γ -> FundTm Γ set U tNat.
  Proof.
    intros ??; unshelve econstructor; tea.
    2: eapply natValidU.
  Qed.

  Lemma FundTmZero : forall Γ : context, FundCon Γ -> FundTm Γ set tNat tZero.
  Proof.
    intros; unshelve econstructor; tea.
    2:eapply zeroValid.
  Qed.

  Lemma FundTmSucc : forall (Γ : context) (n : term),
    FundTm Γ set tNat n -> FundTm Γ set tNat (tSucc n).
  Proof.
    intros * []; unshelve econstructor; tea; now eapply succValid'.
  Qed.

  Lemma FundTmNatElim : forall (Γ : context) (s : sort) (P hz hs n : term),
    FundTy (Γ,, tNat @ set) P s ->
    FundTm Γ s P[tZero..] hz ->
    FundTm Γ s (elimSuccHypTy s P) hs ->
    FundTm Γ set tNat n -> FundTm Γ s P[n..] (tNatElim s P hz hs n).
  Proof.
    intros * [] [] [] []; unshelve econstructor; tea.
    2: eapply natElimValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTyEmpty : forall (Γ : context) (s : sort), FundCon Γ -> FundTy Γ (tEmpty s) s.
  Proof.
    intros ???; unshelve econstructor; tea;  eapply emptyValid.
  Qed.

  Lemma FundTmEmpty : forall (Γ : context) (s : sort), FundCon Γ -> FundTm Γ set (tSort s) (tEmpty s).
  Proof.
    intros ???; unshelve econstructor; tea.
    2: eapply emptyValidSort.
  Qed.

  Lemma FundTmEmptyElim : forall (Γ : context) (s : sort) (P n : term) (s' : sort),
    FundTy (Γ,, tEmpty s @ s) P s' ->
    FundTm Γ s (tEmpty s) n -> FundTm Γ s' P[n..] (tEmptyElim s P n).
  Proof.
    intros * [] []; unshelve econstructor; tea.
    2: eapply emptyElimValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqSuccCong : forall (Γ : context) (n n' : term),
    FundTmEq Γ set tNat n n' -> FundTmEq Γ set tNat (tSucc n) (tSucc n').
  Proof.
    intros * []; unshelve econstructor; tea; now eapply succValid'.
  Qed.

  Lemma FundTmEqNatElimCong : forall (Γ : context) (s : sort)
      (P P' hz hz' hs hs' n n' : term),
    FundTyEq (Γ,, tNat @ set) s P P' ->
    FundTmEq Γ s P[tZero..] hz hz' ->
    FundTmEq Γ s (elimSuccHypTy s P) hs hs' ->
    FundTmEq Γ set tNat n n' ->
    FundTmEq Γ s P[n..] (tNatElim s P hz hs n) (tNatElim s P' hz' hs' n').
  Proof.
    intros * [? VP0] [VΓ0] [] []; opector; tea.
    1: unshelve (eapply lrefl, substS; irrValid); eapply natValid.
    unshelve (eapply irrValidTm; [|eapply natElimCongValid]; irrValid); irrValid.
  Qed.

  Lemma FundTmEqNatElimZero : forall (Γ : context) (s : sort) (P hz hs : term),
    FundTy (Γ,, tNat @ set) P s ->
    FundTm Γ s P[tZero..] hz ->
    FundTm Γ s (elimSuccHypTy s P) hs ->
    FundTmEq Γ s P[tZero..] (tNatElim s P hz hs tZero) hz.
  Proof.
    intros * [] [] []; unshelve econstructor; tea.
    2: eapply natElimZeroValid; try irrValid.
    Unshelve. irrValid.
  Qed.

  Lemma FundTmEqNatElimSucc : forall (Γ : context) (s : sort) (P hz hs n : term),
    FundTy (Γ,, tNat @ set) P s ->
    FundTm Γ s P[tZero..] hz ->
    FundTm Γ s (elimSuccHypTy s P) hs ->
    FundTm Γ set tNat n ->
    FundTmEq Γ s P[(tSucc n)..] (tNatElim s P hz hs (tSucc n))
      (tApp (tApp hs n set) (tNatElim s P hz hs n) s).
  Proof.
    intros * [] [] [] []; unshelve econstructor; tea.
    2: eapply natElimSuccValid; try irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqEmptyElimCong : forall (Γ : context) (s : sort)
      (P P' n n' : term) (s' : sort),
    FundTyEq (Γ,, tEmpty s @ s) s' P P' ->
    FundTmEq Γ s (tEmpty s) n n' ->
    FundTmEq Γ s' P[n..] (tEmptyElim s P n) (tEmptyElim s P' n').
  Proof.
    intros * [? VP0 ] [VΓ0]; opector; tea.
    1: unshelve (eapply lrefl, substS; irrValid); eapply emptyValid.
    eapply irrValidTm.
    2: eapply emptyElimCongValid; irrValid.
    tea.
    Unshelve.  all: first [exact Γ| exact one| eassumption| irrValid].
  Qed.

  Lemma FundTySig : forall (Γ : context) (A B : term),
  FundTy Γ A set -> FundTy (Γ,, A @ set) B set -> FundTy Γ (tSig A B) set.
  Proof.
    intros * [] []; unshelve econstructor; tea.
    unshelve eapply SigValid; tea; irrValid.
  Qed.

  Lemma FundTmSig : forall (Γ : context) (A B : term),
    FundTm Γ set U A ->
    FundTm (Γ,, A @ set) set U B -> FundTm Γ set U (tSig A B).
  Proof.
    intros * [] []; unshelve econstructor.
    3:eapply SigValidU; irrValid.
    tea.
    Unshelve. 1: now eapply univValid. irrValid.
  Qed.

  Lemma FundTmPair : forall (Γ : context) (A B a b : term),
    FundTy Γ A set ->
    FundTy (Γ,, A @ set) B set ->
    FundTm Γ set A a ->
    FundTm Γ set B[a..] b -> FundTm Γ set (tSig A B) (tPair A B a b).
  Proof.
    intros * [] [] [] []; unshelve econstructor.
    3: eapply pairValid; irrValid.
    tea.
    Unshelve. 2-4: irrValid.
  Qed.

  Lemma FundTmFst : forall (Γ : context) (A B p : term),
    FundTm Γ set (tSig A B) p -> FundTm Γ set A (tFst p).
  Proof.
    intros * []; unshelve econstructor.
    3: eapply fstValid; try irrValid.
    2: now eapply validΣdom.
    Unshelve. 2: eapply validΣcod.
  Qed.

  Lemma FundTmSnd : forall (Γ : context) (A B p : term),
    FundTm Γ set (tSig A B) p -> FundTm Γ set B[(tFst p)..] (tSnd p).
  Proof.
    intros * []; econstructor.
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
    FundTm Γ set U A ->
    FundTmEq Γ set U A A' ->
    FundTmEq (Γ,, A @ set) set U B B' -> FundTmEq Γ set U (tSig A B) (tSig A' B').
  Proof.
    intros * [] [] []; unshelve econstructor.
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
    FundTmEq Γ set A a a' ->
    FundTmEq Γ set B[a..] b b' -> FundTmEq Γ set (tSig A B) (tPair A' B' a b) (tPair A'' B'' a' b').
  Proof.
    intros * [VΓ VA] [? VA'] [? VA''] [? VB] [? VB''] [?? Va] [?? Vb].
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
    econstructor.
    eapply irrValidTm; tea; unshelve eapply SigValid; irrValid.
    Unshelve. 1,3: tea. unshelve eapply SigValid; irrValid.
  Qed.

  Lemma FundTmEqSigEta : forall (Γ : context) (A B p : term),
    FundTm Γ set (tSig A B) p -> FundTmEq Γ set (tSig A B) (tPair A B (tFst p) (tSnd p)) p.
  Proof.
  intros * [VΓ VΣ Vp]; econstructor.
  eapply sigEtaValid; irrValid.
  Unshelve.
  + tea.
  + now eapply validΣdom.
  + now eapply validΣcod.
  Qed.

  Lemma FundTmEqFstCong : forall (Γ : context) (A B p p' : term),
    FundTmEq Γ set (tSig A B) p p' -> FundTmEq Γ set A (tFst p) (tFst p').
  Proof.
    intros * []; unshelve econstructor.
    3: eapply fstValid; irrValid.
    2: now eapply validΣdom.
    Unshelve. 2: eapply validΣcod.
  Qed.

  Lemma FundTmEqFstBeta : forall (Γ : context) (A B a b : term),
    FundTy Γ A set ->
    FundTy (Γ,, A @ set) B set ->
    FundTm Γ set A a ->
    FundTm Γ set B[a..] b -> FundTmEq Γ set A (tFst (tPair A B a b)) a.
  Proof.
    intros * [] [] [] [].
    unshelve econstructor.
    3: eapply pairFstValid; irrValid.
    2: irrValid.
    tea.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqSndCong : forall (Γ : context) (A B p p' : term),
    FundTmEq Γ set (tSig A B) p p' -> FundTmEq Γ set B[(tFst p)..] (tSnd p) (tSnd p').
  Proof.
    intros * [? VΣ].
    assert (Vp : [_ ||-v<one> p ≅ p' : _ | _ | SigValid _ (validΣdom VΣ) (validΣcod VΣ)]) by irrValid.
    pose (t := sndValid _ _ _ Vp); set (VBfst := substS _ _) in t.
    econstructor. eapply irrValidTm; tea; irrValid.
    Unshelve. all: first [eassumption| irrValid].
  Qed.


  Lemma FundTmEqSndBeta : forall (Γ : context) (A B a b : term),
    FundTy Γ A set ->
    FundTy (Γ,, A @ set) B set ->
    FundTm Γ set A a ->
    FundTm Γ set B[a..] b ->
    FundTmEq Γ set B[(tFst (tPair A B a b))..] (tSnd (tPair A B a b)) b.
  Proof.
    intros * [] [] [] [].
    unshelve epose (Vsnd := pairSndValid (B:=B) (a:=a) (b:=b) _ VA _ _ _).
    1-3: irrValid.
    ltac2:(HoistLetIn.hoist_let_in @Vsnd).
    unshelve econstructor; [tea| irrValid|].
    unshelve eapply irrValidTm, pairSndValid.
    9: tea. 2: tea. 2-4: irrValid.
  Qed.

  Lemma FundTyId : forall (Γ : context) (s : sort) (A x y : term),
    FundTy Γ A set -> FundTm Γ set A x -> FundTm Γ set A y -> FundTy Γ (tId s A x y) s.
  Proof.
    intros * [] [] [].
    unshelve econstructor; tea.
    unshelve eapply IdValid; try irrValid.
  Qed.


  Lemma FundTmId : forall (Γ : context) (s : sort) (A x y : term),
    FundTm Γ set U A -> FundTm Γ set A x -> FundTm Γ set A y -> FundTm Γ set (tSort s) (tId s A x y).
  Proof.
      intros * [] [] [].
      unshelve econstructor; tea.
      1: eapply sortValid.
      unshelve eapply IdValidSort ; cycle 1; first [exact one| irrValid].
  Qed.

  Lemma FundTmRefl : forall (Γ : context) (s : sort) (A x : term),
    FundTy Γ A set -> FundTm Γ set A x -> FundTm Γ s (tId s A x x) (tRefl s A x).
  Proof.
    intros * [] []; unshelve econstructor.
    3: now eapply reflValid.
    now eapply IdValid.
  Qed.

  Lemma FundTmIdElim : forall (Γ : context) (A x P hr y e : term) (s : sort),
    FundTy Γ A set ->
    FundTm Γ set A x ->
    FundTy ((Γ,, A @ set),, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set) P s ->
    FundTm Γ s P[tRefl set A x .: x..] hr ->
    FundTm Γ set A y -> FundTm Γ set (tId set A x y) e -> FundTm Γ s P[e .: y..] (tIdElim A x P hr y e).
  Proof.
    intros * [] [?? Vx] [? VP] [?? Vhr] [?? Vy] [?? Ve].
    unshelve epose proof (Velim := IdElimValid (hr:=hr) (hr':=hr) _ _ _ _ VP _ _ _ Ve).
    1-4: irrValid.
    ltac2:(HoistLetIn.hoist_let_in @Velim).
    now unshelve econstructor.
  Qed.

  Lemma FundTyEqId : forall (Γ : context) (s : sort) (A A' x x' y y' : term),
    FundTyEq Γ set A A' ->
    FundTmEq Γ set A x x' -> FundTmEq Γ set A y y' -> FundTyEq Γ s (tId s A x y) (tId s A' x' y').
  Proof.
    intros * [] [] [].
    unshelve econstructor; tea.
    eapply IdValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqIdCong : forall (Γ : context) (s : sort) (A A' x x' y y' : term),
    FundTmEq Γ set U A A' ->
    FundTmEq Γ set A x x' -> FundTmEq Γ set A y y' -> FundTmEq Γ set (tSort s) (tId s A x y) (tId s A' x' y').
  Proof.
    intros * [] [] []; unshelve econstructor.
    3: unshelve (eapply IdValidSort; first [irrValid | tea]).
    all: first [exact one | eassumption | irrValid].
  Qed.

  Lemma FundTmEqReflCong : forall (Γ : context) (s : sort) (A A' x x' : term),
    FundTyEq Γ set A A' -> FundTmEq Γ set A x x' -> FundTmEq Γ s (tId s A x x) (tRefl s A x) (tRefl s A' x').
  Proof.
    intros * [] []; unshelve econstructor; tea.
    2: eapply reflValid; try irrValid.
    eapply IdValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqIdElimCong : forall (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term) (s : sort),
    FundTy Γ A set ->
    FundTm Γ set A x ->
    FundTyEq Γ set A A' ->
    FundTmEq Γ set A x x' ->
    FundTyEq ((Γ,, A @ set),, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set) s P P' ->
    FundTmEq Γ s P[tRefl set A x .: x..] hr hr' ->
    FundTmEq Γ set A y y' ->
    FundTmEq Γ set (tId set A x y) e e' -> FundTmEq Γ s P[e .: y..] (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
  Proof.
    intros * [] [?? Vx] [? VA'] [?? Vx'] [? VP] [?? Vhr] [?? Vy] [?? Ve].
    unshelve epose proof (VΓext :=idElimMotiveCtxEq (x:=x) (x':=x') _ VA' _); [irrValid|].
    unfold idElimMotiveCtxEqStmt in *.
    assert (VPext : [ _ ||-v<one> P ≅ P' @ s | VΓext]) by irrValid.
    unshelve epose proof (VId := IdValid (s:=set) (x:=x) (x':=x') (y:=y) (y':=y') _ VA' _ _).
    1-2: irrValid.
    assert (Ve' : [_ ||-v<one> e ≅ e' : _ | _ | VId]) by irrValid.
    unshelve epose proof (Velim := IdElimValid (hr:=hr) (hr':=hr') _ _ _ _ VPext _ _ VId Ve').
    1-4: irrValid.
    ltac2:(HoistLetIn.hoist_let_in @Velim).
    unshelve econstructor; tea.
    1: irrValid.
    eapply irrValidTm; tea.
    irrValid.
    Unshelve. tea.
  Qed.


  Lemma FundTmEqIdElimRefl : forall (Γ : context) (A x P hr y A' z : term) (s : sort),
    FundTy Γ A set ->
    FundTm Γ set A x ->
    FundTy ((Γ,, A @ set),, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A ⟩ (tRel 0) @ set) P s ->
    FundTm Γ s P[tRefl set A x .: x..] hr ->
    FundTm Γ set A y ->
    FundTy Γ A' set ->
    FundTm Γ set A z ->
    FundTyEq Γ set A A' ->
    FundTmEq Γ set A x y ->
    FundTmEq Γ set A x z -> FundTmEq Γ s P[tRefl set A' z .: y..] (tIdElim A x P hr y (tRefl set A' z)) hr.
  Proof.
    intros * [] [] [] [] [] [] [] [? VAA'] [] [].
    pose (VA' := urefl VAA').
    assert [_ ||-v<one> x ≅ z : _ | _ | VA'] by irrValid.
    assert [_ ||-v<one> y ≅ z : _ | _ | VA'] by irrValid.
    econstructor.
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

  Lemma FundTmEqTransportCong : forall (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term) (s : sort),
    FundTyEq Γ set A A' ->
    FundTmEq Γ set A x x' ->
    FundTyEq (Γ,, A @ set) s P P' ->
    FundTmEq Γ s P[x..] hr hr' ->
    FundTmEq Γ set A y y' ->
    FundTmEq Γ prop (tId prop A x y) e e' ->
    FundTmEq Γ s P[y..] (tTransport A x P hr y e) (tTransport A' x' P' hr' y' e').
  Proof.
    intros * [VΓ VA] [] [] [] [] [].
    assert (Vx : [_ ||-v<one> x ≅ x' : _ | _ | VA]) by irrValid.
    assert (Vy : [_ ||-v<one> y ≅ y' : _ | _ | VA]) by irrValid.
    assert (VP : [_ ||-v<one> P ≅ P' @ s | validSnoc VΓ VA]) by irrValid.
    pose proof (VId := IdValid (s:=prop) VΓ VA Vx Vy).
    assert (Vhr : [_ ||-v<one> hr ≅ hr' : _ | _ | substS VP Vx]) by irrValid.
    assert (Ve : [_ ||-v<one> e ≅ e' : _ | _ | VId]) by irrValid.
    pose proof (Vt := transportCongValid VΓ VA Vx VP Vhr Vy VId Ve); cbn zeta in Vt.
    unshelve econstructor; [exact VΓ|exact (lrefl (substS VP Vy))|irrValid].
  Qed.

  Lemma FundTmTransport : forall (Γ : context) (A x x₀ P hr y y₀ e : term) (s : sort),
    FundTy Γ A set ->
    FundTmEq Γ set A x x₀ ->
    FundTy (Γ,, A @ set) P s ->
    FundTm Γ s P[x..] hr ->
    FundTmEq Γ set A y y₀ ->
    FundTm Γ prop (tId prop A x y) e ->
    FundTm Γ s P[y..] (tTransport A x₀ P hr y₀ e).
  Proof.
    intros * [] ? [] [] ? [].
    assert (Vtr : FundTmEq Γ s P[y..] (tTransport A x P hr y e) (tTransport A x₀ P hr y₀ e)).
    { apply FundTmEqTransportCong; tea; now econstructor. }
    destruct Vtr as [?? Vtr]; econstructor.
    etransitivity; [symmetry|]; exact Vtr.
  Qed.

  Lemma FundTmEqTransportRefl : forall (Γ : context) (A x P hr y e : term) (s : sort),
    FundTy Γ A set ->
    FundTy (Γ,, A @ set) P s ->
    FundTm Γ s P[x..] hr ->
    FundTmEq Γ set A x y ->
    FundTm Γ prop (tId prop A x y) e ->
    FundTmEq Γ s P[y..] (tTransport A x P hr y e) hr.
  Proof.
    intros * [VΓ VA] [] [] [] [].
    assert (Vxy : [_ ||-v<one> x ≅ y : _ | _ | VA]) by irrValid.
    assert (VP : [_ ||-v<one> P @ s | validSnoc VΓ VA]) by irrValid.
    assert (VId : [_ ||-v<one> tId prop A x y @ prop | VΓ]) by irrValid.
    assert (Vhr : [_ ||-v<one> hr : _ | _ | substS VP (lrefl Vxy)]) by irrValid.
    assert (Ve : [_ ||-v<one> e : _ | _ | VId]) by irrValid.
    pose proof (Vtr := transportReflValid VΓ VA VP Vxy Vhr VId Ve); cbn zeta in Vtr.
    unshelve econstructor; [| |exact Vtr].
  Qed.

  Lemma FundTySquash : forall (Γ : context) (A : term),
    FundTy Γ A set -> FundTy Γ (tSquash A) prop.
  Proof.
    intros * []; econstructor; now eapply squashValid.
  Qed.

  Lemma FundTyEqSquashCong : forall (Γ : context) (A A' : term),
    FundTyEq Γ set A A' -> FundTyEq Γ prop (tSquash A) (tSquash A').
  Proof.
    intros * []; econstructor; now eapply squashValid.
  Qed.

  Lemma FundTmEqSquashCong : forall (Γ : context) (A A' : term),
    FundTmEq Γ set U A A' -> FundTmEq Γ set PROP (tSquash A) (tSquash A').
  Proof.
    intros * [VΓ]; exists VΓ (PROPValid VΓ).
    eapply squashValidPROP; irrValid.
  Qed.

  Lemma FundTmSquash : forall (Γ : context) (A : term),
    FundTm Γ set U A -> FundTm Γ set PROP (tSquash A).
  Proof.
    intros * [VΓ]; exists VΓ (PROPValid VΓ).
    eapply squashValidPROP; irrValid.
  Qed.

  Lemma FundTmEqInhabitsCong : forall (Γ : context) (A A' t t' : term),
    FundTyEq Γ set A A' ->
    FundTmEq Γ set A t t' ->
    FundTmEq Γ prop (tSquash A) (tInhabits A t) (tInhabits A' t').
  Proof.
    intros * [VΓ VA] [].
    exists VΓ (lrefl (squashValid VΓ VA)).
    eapply (inhabitsValid VΓ VA); irrValid.
  Qed.

  Lemma FundTmInhabits : forall (Γ : context) (A t : term),
    FundTy Γ A set ->
    FundTm Γ set A t ->
    FundTm Γ prop (tSquash A) (tInhabits A t).
  Proof.
    intros * [VΓ VA] [].
    exists VΓ (squashValid VΓ VA).
    eapply (inhabitsValid VΓ VA); irrValid.
  Qed.

  Lemma FundTmEqSquashElimCong : forall (Γ : context) (A A' P P' h h' t t' : term),
    FundTyEq Γ set A A' ->
    FundTyEq (Γ,, tSquash A @ prop) prop P P' ->
    FundTmEq Γ prop (elimInhabitsHypTy A P) h h' ->
    FundTmEq Γ prop (tSquash A) t t' ->
    FundTmEq Γ prop P[t..] (tSquashElim A P h t) (tSquashElim A' P' h' t').
  Proof.
    intros * [VΓ VA] [] [] [].
    pose proof (VS := squashValid VΓ VA).
    assert (VP : [_ ||-v<one> P ≅ P' @ prop | validSnoc VΓ VS]) by irrValid.
    pose proof (Vhyp := elimInhabitsHypTyValid VΓ VA VS VP).
    assert (Vh : [_ ||-v<one> h ≅ h' : _ | _ | Vhyp]) by irrValid.
    assert (Vt : [_ ||-v<one> t ≅ t' : _ | _ | VS]) by irrValid.
    pose proof (Velim := squashElimCongValid VΓ VA VS VP Vhyp Vh Vt); cbn zeta in Velim.
    unshelve econstructor; [exact VΓ|exact (lrefl (substS VP Vt))|irrValid].
  Qed.

  Lemma FundTmSquashElim : forall (Γ : context) (A P h t : term),
    FundTy Γ A set ->
    FundTy (Γ,, tSquash A @ prop) P prop ->
    FundTm Γ prop (elimInhabitsHypTy A P) h ->
    FundTm Γ prop (tSquash A) t ->
    FundTm Γ prop P[t..] (tSquashElim A P h t).
  Proof.
    intros * [] [] [] [].
    enough (Velim : FundTmEq Γ prop P[t..] (tSquashElim A P h t) (tSquashElim A P h t)).
    { destruct Velim; now econstructor. }
    apply FundTmEqSquashElimCong; now econstructor.
  Qed.

  Lemma FundTmEqSquashElimInhabits : forall (Γ : context) (A A' P h a : term),
    FundTy Γ A set ->
    FundTy (Γ,, tSquash A @ prop) P prop ->
    FundTm Γ prop (elimInhabitsHypTy A P) h ->
    FundTy Γ A' set ->
    FundTyEq Γ set A A' ->
    FundTm Γ set A a ->
    FundTmEq Γ prop P[(tInhabits A' a)..] (tSquashElim A P h (tInhabits A' a)) (tApp h a set).
  Proof.
    intros * [VΓ VA] [] [?? Vh0] _ [? VAA0] [?? Va0].
    pose proof (VS := squashValid VΓ VA).
    assert (VP : [_ ||-v<one> P @ prop | validSnoc VΓ VS]) by irrValid.
    assert (VAA : [_ ||-v<one> A ≅ A' @ set | VΓ]) by irrValid.
    assert (Va : [_ ||-v<one> a : _ | _ | VAA]) by irrValid.
    assert (Va' : [_ ||-v<one> a : _ | _ | VA]) by irrValid.
    pose proof (Vhyp := elimInhabitsHypTyValid VΓ VA VS VP).
    assert (Vh : [_ ||-v<one> h : _ | _ | Vhyp]) by irrValid.
    pose proof (Vinh := inhabitsValid VΓ VAA Va VS).
    pose proof (VPa := urefl (substS VP Vinh)).
    assert (VPeq : [_ ||-v<one> P[(tInhabits A a)..] ≅ P[(tInhabits A' a)..] @ prop | VΓ]).
    { exact (substS VP Vinh). }
    assert (Vapp : [_ ||-v<one> tApp h a set : _ | _ | lrefl VPeq]).
    { eapply appcongValid'; [exact Vh|irrValid|now rewrite elimInhabitsHypTy_cod]. }
    exists VΓ VPa.
    eapply (squashElimInhabitsValid VΓ VAA VS VP Vhyp Vh Va); irrValid.
  Qed.

  Lemma FundTyBox : forall (Γ : context) (A : term),
    FundTy Γ A prop -> FundTy Γ (tBox A) set.
  Proof.
    intros * []; econstructor; now eapply boxValid.
  Qed.

  Lemma FundTyEqBoxCong : forall (Γ : context) (A A' : term),
    FundTyEq Γ prop A A' -> FundTyEq Γ set (tBox A) (tBox A').
  Proof.
    intros * []; econstructor; now eapply boxValid.
  Qed.

  Lemma FundTmEqBoxCong : forall (Γ : context) (A A' : term),
    FundTmEq Γ set PROP A A' -> FundTmEq Γ set U (tBox A) (tBox A').
  Proof.
    intros * [VΓ]; exists VΓ (UValid VΓ).
    eapply boxValidU; irrValid.
  Qed.

  Lemma FundTmBox : forall (Γ : context) (A : term),
    FundTm Γ set PROP A -> FundTm Γ set U (tBox A).
  Proof.
    intros * [VΓ]; exists VΓ (UValid VΓ).
    eapply boxValidU; irrValid.
  Qed.

  Lemma FundTmEqReturnCong : forall (Γ : context) (A A' t t' : term),
    FundTyEq Γ prop A A' ->
    FundTmEq Γ prop A t t' ->
    FundTmEq Γ set (tBox A) (tReturn A t) (tReturn A' t').
  Proof.
    intros * [VΓ VA] [].
    exists VΓ (lrefl (boxValid VΓ VA)).
    eapply (returnValid VΓ VA); irrValid.
  Qed.

  Lemma FundTmReturn : forall (Γ : context) (A t : term),
    FundTy Γ A prop ->
    FundTm Γ prop A t ->
    FundTm Γ set (tBox A) (tReturn A t).
  Proof.
    intros * [VΓ VA] [].
    exists VΓ (boxValid VΓ VA).
    eapply (returnValid VΓ VA); irrValid.
  Qed.

  Lemma FundTmEqBoxElimCong : forall (Γ : context) (A A' P P' h h' t t' : term) (s : sort),
    FundTyEq Γ prop A A' ->
    FundTyEq (Γ,, tBox A @ set) s P P' ->
    FundTmEq Γ s (elimBoxHypTy A P) h h' ->
    FundTmEq Γ set (tBox A) t t' ->
    FundTmEq Γ s P[t..] (tBoxElim A P h t) (tBoxElim A' P' h' t').
  Proof.
    intros * [VΓ VA] [] [] [].
    pose proof (VB := boxValid VΓ VA).
    assert (VP : [_ ||-v<one> P ≅ P' @ s | validSnoc VΓ VB]) by irrValid.
    pose proof (Vhyp := elimBoxHypTyValid VΓ VA VB VP).
    assert (Vh : [_ ||-v<one> h ≅ h' : _ | _ | Vhyp]) by irrValid.
    assert (Vt : [_ ||-v<one> t ≅ t' : _ | _ | VB]) by irrValid.
    pose proof (Velim := boxElimCongValid VΓ VA VB VP Vhyp Vh Vt); cbn zeta in Velim.
    unshelve econstructor; [exact VΓ|exact (lrefl (substS VP Vt))|irrValid].
  Qed.

  Lemma FundTmBoxElim : forall (Γ : context) (A P h t : term) (s : sort),
    FundTy Γ A prop ->
    FundTy (Γ,, tBox A @ set) P s ->
    FundTm Γ s (elimBoxHypTy A P) h ->
    FundTm Γ set (tBox A) t ->
    FundTm Γ s P[t..] (tBoxElim A P h t).
  Proof.
    intros * [] [] [] [].
    enough (Velim : FundTmEq Γ s P[t..] (tBoxElim A P h t) (tBoxElim A P h t)).
    { destruct Velim; now econstructor. }
    apply FundTmEqBoxElimCong; now econstructor.
  Qed.

  Lemma FundTmEqBoxElimReturn : forall (Γ : context) (A A' P h a : term) (s : sort),
    FundTy Γ A prop ->
    FundTy (Γ,, tBox A @ set) P s ->
    FundTm Γ s (elimBoxHypTy A P) h ->
    FundTy Γ A' prop ->
    FundTyEq Γ prop A A' ->
    FundTm Γ prop A a ->
    FundTmEq Γ s P[(tReturn A' a)..] (tBoxElim A P h (tReturn A' a)) (tApp h a prop).
  Proof.
    intros * [VΓ VA] [] [?? Vh0] _ [? VAA0] [?? Va0].
    pose proof (VB := boxValid VΓ VA).
    assert (VP : [_ ||-v<one> P @ s | validSnoc VΓ VB]) by irrValid.
    assert (VAA : [_ ||-v<one> A ≅ A' @ prop | VΓ]) by irrValid.
    assert (Va : [_ ||-v<one> a : _ | _ | VAA]) by irrValid.
    assert (Va' : [_ ||-v<one> a : _ | _ | VA]) by irrValid.
    pose proof (Vhyp := elimBoxHypTyValid VΓ VA VB VP).
    assert (Vh : [_ ||-v<one> h : _ | _ | Vhyp]) by irrValid.
    pose proof (Vinh := returnValid VΓ VAA Va VB).
    pose proof (VPa := urefl (substS VP Vinh)).
    assert (VPeq : [_ ||-v<one> P[(tReturn A a)..] ≅ P[(tReturn A' a)..] @ s | VΓ]).
    { exact (substS VP Vinh). }
    assert (Vapp : [_ ||-v<one> tApp h a prop : _ | _ | lrefl VPeq]).
    { eapply appcongValid'; [exact Vh|irrValid|now rewrite elimBoxHypTy_cod]. }
    exists VΓ VPa.
    eapply (boxElimReturnValid VΓ VAA VB VP Vhyp Vh Va); irrValid.
  Qed.

Lemma Fundamental : (forall Γ : context, [ |-[ de ] Γ ] -> FundCon (ta := ta) Γ)
    × (forall (Γ : context) (A : term) (s : sort), [Γ |-[ de ] A @ s] -> FundTy (ta := ta) Γ A s)
    × (forall (Γ : context) (s : sort) (A t : term), [Γ |-[ de ] t : A @ s] -> FundTm (ta := ta) Γ s A t)
    × (forall (Γ : context) (s : sort) (A B : term), [Γ |-[ de ] A ≅ B @ s] -> FundTyEq (ta := ta) Γ s A B)
    × (forall (Γ : context) (s : sort) (A t u : term), [Γ |-[ de ] t ≅ u : A @ s] -> FundTmEq (ta := ta) Γ s A t u).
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
  + intros; now apply FundTySquash.
  + intros; now apply FundTyBox.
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
  + intros; now eapply FundTmTransport.
  + intros; now apply FundTmSquash.
  + intros; now apply FundTmInhabits.
  + intros; now apply FundTmSquashElim.
  + intros; now apply FundTmBox.
  + intros; now apply FundTmReturn.
  + intros; now apply FundTmBoxElim.
  + intros; now eapply FundTmQuote.
  + intros; now eapply FundTmInject.
(*   + intros; now apply FundTmStep. *)
(*   + intros; now apply FundTmReflect. *)
  + intros; now eapply FundTmConv.
  + intros; now apply FundTyEqPiCong.
  + intros; now apply FundTyEqSigCong.
  + intros; now eapply FundTyEqId.
  + intros; now apply FundTyEqSquashCong.
  + intros; now apply FundTyEqBoxCong.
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
  + intros; now eapply FundTmEqTransportCong.
  + intros; now eapply FundTmEqTransportRefl.
  + intros; now apply FundTmEqSquashCong.
  + intros; now apply FundTmEqInhabitsCong.
  + intros; now apply FundTmEqSquashElimCong.
  + intros; now apply FundTmEqSquashElimInhabits.
  + intros; now apply FundTmEqBoxCong.
  + intros; now apply FundTmEqReturnCong.
  + intros; now apply FundTmEqBoxElimCong.
  + intros; now apply FundTmEqBoxElimReturn.
  + intros; now apply FundTmEqRefl.
  + intros; now eapply FundTmEqConv.
  + intros; now apply FundTmEqSym.
  + intros; now eapply FundTmEqTrans.
  + intros; now apply FundTmEqPropIrrel.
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
      apply Fundamental in Hσ0 as [?? Hσ0].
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
      apply Fundamental in Hσ0 as [?? Hστ] ; cbn in *.
      eapply Fundamental in HA; destruct HA as [? HA].
      unshelve econstructor.
      + now eapply validSnoc.
      + unshelve econstructor.
        1: now eapply irrelevanceSubst.
        eapply irrLREq; [reflexivity| now eapply redValidTm].
  Qed.

End Fundamental.
