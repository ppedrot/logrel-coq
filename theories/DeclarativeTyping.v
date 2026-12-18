(** * LogRel.DeclarativeTyping: specification of conversion and typing, in a declarative fashion. *)
From Stdlib Require Import ssreflect.
From smpl Require Import Smpl.
From LogRel Require Import Utils Syntax.All.

Set Primitive Projections.

(** Definitions in this file should be understood as the _specification_ of conversion
or typing, done in a declarative fashion. For instance, we _demand_ that conversion
be transitive by adding a corresponding rule. *)

(** ** Definitions *)
Section Definitions.

  (* We locally disable typing notations to be able to use them in the definition
  here before declaring the instance to which abstract notations are bound. *)
  Close Scope typing_scope.


  (** Typing and conversion are mutually defined inductive relations. To avoid having
  to bother with elimination of propositions, we put them in the Type sort. *)

  (** **** Context well-formation *)
  Inductive WfContextDecl : context -> Type :=
  | connil : [ |- ε ]
  | concons {Γ A s} : 
    [ |- Γ ] -> 
    [Γ |- A @ s] -> 
    [ |-  Γ ,, A @ s ]
  (** **** Type well-formation *)
  with WfTypeDecl  : context -> term -> sort -> Type :=
  | wfTypeU {Γ} : 
    [ |- Γ ] -> 
    [Γ |- U @ set] 
  | wfTypePROP {Γ} : 
    [ |- Γ ] -> 
    [Γ |- PROP @ set]
  | wfTypeProd {Γ} {A sA B sB} : 
    [Γ |- A @ sA] -> 
    [Γ ,, A @ sA |- B @ sB] -> 
    [Γ |- tProd A sA B @ sB]
  | wfTypeNat {Γ} : 
    [ |- Γ ] ->
    [Γ |- tNat @ set]
  | wfTypeEmpty {Γ s} : 
    [ |- Γ ] ->
    [Γ |- tEmpty s @ s]
  | wfTypeSig {Γ} {A B} : 
    [Γ |- A @ set] -> 
    [Γ ,, A @ set |- B @ set] -> 
    [Γ |- tSig A B @ set]
  | wftTypeId {Γ} {s A x y} :
    [Γ |- A @ set] ->
    [Γ |- x : A @ set] ->
    [Γ |- y : A @ set] ->
    [Γ |- tId s A x y @ s]
  | wftTypeSquash {Γ} {A} :
    [Γ |- A @ set] ->
    [Γ |- tSquash A @ prop]
  | wftTypeBox {Γ} {A} :
    [Γ |- A @ prop] ->
    [Γ |- tBox A @ set]
  | wfTypeSort {Γ} {A s} :
    [Γ |- A : tSort s @ set] -> 
    [Γ |- A @ s]
  (** **** Typing *)
  with TypingDecl : context -> sort -> term -> term -> Type :=
  | wfVar {Γ} {n decl s} :
    [ |- Γ ] ->
    in_ctx Γ n decl s ->
    [Γ |- tRel n : decl @ s]
  | wfTermProd {Γ} {A sA B sB} :
    [Γ |- A : tSort sA @ set] -> 
    [Γ ,, A @ sA |- B : tSort sB @ set] ->
    [Γ |- tProd A sA B : tSort sB @ set]
  | wfTermLam {Γ} {A sA B sB t} :
    [Γ |- A @ sA] ->        
    [Γ ,, A @ sA |- t : B @ sB] -> 
    [Γ |- tLambda A sA t : tProd A sA B @ sB]
  | wfTermApp {Γ} {f a A sA B sB} :
    [Γ |- f : tProd A sA B @ sB] -> 
    [Γ |- a : A @ sA] -> 
    [Γ |- tApp f a sA : B[a..] @ sB]
  | wfTermNat {Γ} :
    [ |- Γ ] ->
    [Γ |- tNat : U @ set]
  | wfTermZero {Γ} :
    [ |- Γ ] ->
    [Γ |- tZero : tNat @ set]
  | wfTermSucc {Γ n} :
    [Γ |- n : tNat @ set] ->
    [Γ |- tSucc n : tNat @ set]
  | wfTermNatElim {Γ P hz hs n} :
    [Γ ,, tNat @ set |- P @ set] ->
    [Γ |- hz : P[tZero..] @ set] ->
    [Γ |- hs : elimSuccHypTy P @ set] ->
    [Γ |- n : tNat @ set] ->
    [Γ |- tNatElim P hz hs n : P[n..] @ set]
  | wfTermEmpty {Γ s} :
    [ |- Γ ] ->
    [Γ |- tEmpty s : tSort s @ set]
  (* [tEmpty prop] can be eliminated into any sort *)
  | wfTermEmptyElim {Γ s P e s'} :
    [Γ ,, tEmpty s @ s |- P @ s'] ->
    [Γ |- e : tEmpty s @ s] ->
    [Γ |- tEmptyElim s P e : P[e..] @ s']
  | wfTermSig {Γ} {A B} :
    [Γ |- A : U @ set] -> 
    [Γ ,, A @ set |- B : U @ set] ->
    [Γ |- tSig A B : U @ set]
  | wfTermPair {Γ} {A B a b} :
    [Γ |- A @ set] ->
    [Γ,, A @ set |- B @ set] ->
    [Γ |- a : A @ set] -> 
    [Γ |- b : B[a..] @ set] ->
    [Γ |- tPair A B a b : tSig A B @ set]
  | wfTermFst {Γ A B p} :
    [Γ |- p : tSig A B @ set] ->
    [Γ |- tFst p : A @ set]
  | wfTermSnd {Γ A B p} :
    [Γ |- p : tSig A B @ set] ->
    [Γ |- tSnd p : B[(tFst p)..] @ set]
  | wfTermId {Γ} {s A x y} :
    [Γ |- A : U @ set] ->
    [Γ |- x : A @ set] ->
    [Γ |- y : A @ set] ->
    [Γ |- tId s A x y : tSort s @ set]
  | wfTermRefl {Γ s A x} :
    [Γ |- A @ set] ->
    [Γ |- x : A @ set] ->
    [Γ |- tRefl s A x : tId s A x x @ s]
  | wfTermIdElim {Γ A x P hr y e s} :
    [Γ |- A @ set] ->
    [Γ |- x : A @ set] ->
    [Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P @ s] ->
    [Γ |- hr : P[tRefl set A x .: x..] @ s] ->
    [Γ |- y : A @ set] ->
    [Γ |- e : tId set A x y @ set] ->
    [Γ |- tIdElim A x P hr y e : P[e .: y..] @ s]
  (* [tId prop] can be eliminated into any sort, but the predicate does not depend on the proof *)
  (* The endpoints are reduced by transport, so the rule is stated up to their conversion. Otherwise,
    typing the reducts would require [P[y..] ≅ P[y₀..]], which is not available before the fundamental
    lemma. *)
  | wfTermTransport {Γ A x x₀ P hr y y₀ e s} :
    [Γ |- A @ set] ->
    [Γ |- x ≅ x₀ : A @ set] ->
    [Γ ,, A @ set |- P @ s] ->
    [Γ |- hr : P[x..] @ s] ->
    [Γ |- y ≅ y₀ : A @ set] ->
    [Γ |- e : tId prop A x y @ prop] ->
    [Γ |- tTransport A x₀ P hr y₀ e : P[y..] @ s]
  | wfTermSquash {Γ A} :
    [Γ |- A : U @ set] ->
    [Γ |- tSquash A : PROP @ set]
  | wfTermInhabits {Γ A t} :
    [Γ |- A @ set] ->
    [Γ |- t : A @ set] ->
    [Γ |- tInhabits A t : tSquash A @ prop]
  | wfTermSquashElim {Γ A P h t} :
    [Γ |- A @ set] ->
    [Γ,, tSquash A @ prop |- P @ prop] ->
    [Γ |- h : elimInhabitsHypTy A P @ prop] ->
    [Γ |- t : tSquash A @ prop] ->
    [Γ |- tSquashElim A P h t : P[t..] @ prop]
  | wfTermBox {Γ A} :
    [Γ |- A : PROP @ set] ->
    [Γ |- tBox A : U @ set]
  | wfTermReturn {Γ A t} :
    [Γ |- A @ prop] ->
    [Γ |- t : A @ prop] ->
    [Γ |- tReturn A t : tBox A @ set]
  | wfTermBoxElim {Γ A P h t s} :
    [Γ |- A @ prop] ->
    [Γ,, tBox A @ set |- P @ s] ->
    [Γ |- h : elimBoxHypTy A P @ s] ->
    [Γ |- t : tBox A @ set] ->
    [Γ |- tBoxElim A P h t : P[t..] @ s]
  | wfTermQuote {Γ A t} :
    [Γ |- A @ set] ->
    [Γ |- t ≅ t : A @ set] ->
    [Γ |- tQuote A t : tNat @ set]
  | wfTermInject {Γ A t u e} :
    [Γ |- A @ set] ->
    [Γ |- t : A @ set] ->
    [Γ |- u : A @ set] ->
    [Γ |- e : tId set tNat (tQuote A t) (tQuote A u) @ set ] ->
    [Γ |- tInject A t u e : tId set A t u @ set]
(*   | wfTermStep {Γ} {t u} : *)
(*     [Γ |- t ≅ t : arr tNat tNat @ set] -> *)
(*     [Γ |- u ≅ u : tNat @ set] -> *)
(*     [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*     [Γ |- tStep t u : tNat @ set] *)
(*   | wfTermReflect {Γ} {t u} : *)
(*     [Γ |- t ≅ t : arr tNat tNat @ set] -> *)
(*     [Γ |- u ≅ u : tNat @ set] -> *)
(*     [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*     [Γ |- tReflect t u : tTotal t u @ set] *)
  | wfTermConv {Γ} {t A B s} :
    [Γ |- t : A @ s] -> 
    [Γ |- A ≅ B @ s] -> 
    [Γ |- t : B @ s]
  (** **** Conversion of types *)
  with ConvTypeDecl : context -> sort -> term -> term  -> Type :=  
  | TypePiCong {Γ} {A B C D sA sB} :
    [Γ |- A @ sA] ->
    [Γ |- A ≅ B @ sA] ->
    [Γ ,, A @ sA |- C ≅ D @ sB] ->
    [Γ |- tProd A sA C ≅ tProd B sA D @ sB]
  | TypeSigCong {Γ} {A B C D} :
    [Γ |- A @ set] ->
    [Γ |- A ≅ B @ set] ->
    [Γ ,, A @ set |- C ≅ D @ set] ->
    [Γ |- tSig A C ≅ tSig B D @ set]
  | TypeIdCong {Γ s A A' x x' y y'} :
    (* [Γ |- A] -> ?  *)
    [Γ |- A ≅ A' @ set] ->
    [Γ |- x ≅ x' : A @ set] ->
    [Γ |- y ≅ y' : A @ set] ->
    [Γ |- tId s A x y ≅ tId s A' x' y' @ s]
  | TypeSquashCong {Γ A A'} :
    [Γ |- A ≅ A' @ set] ->
    [Γ |- tSquash A ≅ tSquash A' @ prop]
  | TypeBoxCong {Γ A A'} :
    [Γ |- A ≅ A' @ prop] ->
    [Γ |- tBox A ≅ tBox A' @ set]
  | TypeRefl {Γ} {A s} : 
    [Γ |- A @ s] ->
    [Γ |- A ≅ A @ s]
  | convUniv {Γ} {A B s} :
    [Γ |- A ≅ B : tSort s @ set] -> 
    [Γ |- A ≅ B @ s]
  | TypeSym {Γ} {A B s} :
    [Γ |- A ≅ B @ s] ->
    [Γ |- B ≅ A @ s]
  | TypeTrans {Γ} {A B C s} :
    [Γ |- A ≅ B @ s] ->
    [Γ |- B ≅ C @ s] ->
    [Γ |- A ≅ C @ s]
  (** **** Conversion of terms *)
  with ConvTermDecl : context -> sort -> term -> term -> term -> Type :=
  | TermBRed {Γ} {a t A sA B sB} :
    [Γ |- A @ sA] ->
    [Γ ,, A @ sA |- t : B @ sB] ->
    [Γ |- a : A @ sA] ->
    [Γ |- tApp (tLambda A sA t) a sA ≅ t[a..] : B[a..] @ sB]
  | TermQuoteRed {Γ A t} :
    [Γ |- A @ set] ->
    [Γ |- t ≅ t : A @ set] ->
    dnf t -> closed0 t ->
    [Γ |- tQuote A t ≅ qNat (quote (erase t)) : tNat @ set]
  | TermQuoteCong {Γ A A' t t'} :
    [Γ |- A @ set] ->
    [Γ |- A ≅ A' @ set] ->
    [Γ |- t ≅ t' : A @ set] ->
    [Γ |- tQuote A t ≅ tQuote A' t' : tNat @ set]
  | TermInjectEval {Γ A X t u x} :
    [Γ |- A @ set] ->
    [Γ |- X @ set] ->
    [Γ |- X ≅ tNat @ set] ->
    [Γ |- t : A @ set] ->
    [Γ |- u : A @ set] ->
    [Γ |- x ≅ tQuote A t : tNat @ set] ->
    [Γ |- x ≅ tQuote A u : tNat @ set] ->
    [Γ |- tInject A t u (tRefl set X x) ≅ tRefl set A t : tId set A t u @ set]
  | TermInjectCong {Γ A A' t t' u u' e e'} :
    [Γ |- A @ set] ->
    [Γ |- A ≅ A' @ set] ->
    [Γ |- t ≅ t' : A @ set] ->
    [Γ |- u ≅ u' : A @ set] ->
    [Γ |- e ≅ e' : tId set tNat (tQuote A t) (tQuote A u) @ set ] ->
    [Γ |- tInject A t u e ≅ tInject A' t' u' e' : tId set A t u @ set]
(*   | TermStepRed {Γ} {t u k v} : *)
(*     [Γ |- t ≅ t : arr tNat tNat @ set] -> *)
(*     [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*     dnf t -> closed0 t -> *)
(*     (forall k', k' < k -> [Γ |- qRun t u k' ≅ tZero : tNat @ set]) -> *)
(*     [Γ |- qRun t u k ≅ tSucc (qNat v) : tNat @ set] -> *)
(*     [Γ |- tStep t (qNat u) ≅ qNat k : tNat @ set] *)
(*   | TermStepCong {Γ} {t t' u u'} : *)
(*     [Γ |- t ≅ t' : arr tNat tNat @ set] -> *)
(*     [Γ |- u ≅ u' : tNat @ set] -> *)
(*     [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*     [Γ |- tStep t u ≅ tStep t' u' : tNat @ set] *)
(*   | TermReflectRed {Γ} {t u k v} : *)
(*     [Γ |- t ≅ t : arr tNat tNat @ set] -> *)
(*     [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*     dnf t -> closed0 t -> *)
(*     (forall k', k' < k -> [Γ |- qRun t u k' ≅ tZero : tNat @ set]) -> *)
(*     [Γ |- qRun t u k ≅ tSucc (qNat v) : tNat @ set] -> *)
(*     [Γ |- tReflect t (qNat u) ≅ qEvalTm k v : tTotal t (qNat u) @ set] *)
(*   | TermReflectCong {Γ} {t t' u u'} : *)
(*     [Γ |- t ≅ t' : arr tNat tNat @ set] -> *)
(*     [Γ |- u ≅ u' : tNat @ set] -> *)
(*     [Γ |- run : arr tNat (arr tNat tPNat) @ set] -> *)
(*     [Γ |- tReflect t u ≅ tReflect t' u' : tTotal t u @ set] *)
  | TermPiCong {Γ} {A B C D sA sB} :
    [Γ |- A : tSort sA @ set] ->
    [Γ |- A ≅ B : tSort sA @ set] ->
    [Γ ,, A @ sA |- C ≅ D : tSort sB @ set] ->
    [Γ |- tProd A sA C ≅ tProd B sA D : tSort sB @ set]
  | TermAppCong {Γ} {a b f g A sA B sB} :
    [Γ |- f ≅ g : tProd A sA B @ sB] ->
    [Γ |- a ≅ b : A @ sA] ->
    [Γ |- tApp f a sA ≅ tApp g b sA : B[a..] @ sB]
  | TermLambdaCong {Γ} {t u A A' A'' sA B sB} :
    [Γ |- A @ sA] ->
    [Γ |- A ≅ A' @ sA] ->
    [Γ |- A ≅ A'' @ sA] ->
    [Γ,, A @ sA |- t ≅ u : B @ sB] ->
    [Γ |- tLambda A' sA t ≅ tLambda A'' sA u : tProd A sA B @ sB]
  | TermFunEta {Γ} {f A sA B sB} :
    [Γ |- f : tProd A sA B @ sB] ->
    [Γ |- tLambda A sA (eta_expand sA f) ≅ f : tProd A sA B @ sB]
  | TermSuccCong {Γ} {n n'} :
    [Γ |- n ≅ n' : tNat @ set] ->
    [Γ |- tSucc n ≅ tSucc n' : tNat @ set]
  | TermNatElimCong {Γ P P' hz hz' hs hs' n n'} :
    [Γ ,, tNat @ set |- P ≅ P' @ set] ->
    [Γ |- hz ≅ hz' : P[tZero..] @ set] ->
    [Γ |- hs ≅ hs' : elimSuccHypTy P @ set] ->
    [Γ |- n ≅ n' : tNat @ set] ->
    [Γ |- tNatElim P hz hs n ≅ tNatElim P' hz' hs' n' : P[n..] @ set]        
  | TermNatElimZero {Γ P hz hs} :
    [Γ ,, tNat @ set |- P @ set] ->
    [Γ |- hz : P[tZero..] @ set] ->
    [Γ |- hs : elimSuccHypTy P @ set] ->
    [Γ |- tNatElim P hz hs tZero ≅ hz : P[tZero..] @ set]
  | TermNatElimSucc {Γ P hz hs n} :
    [Γ ,, tNat @ set |- P @ set] ->
    [Γ |- hz : P[tZero..] @ set] ->
    [Γ |- hs : elimSuccHypTy P @ set] ->
    [Γ |- n : tNat @ set] ->
    [Γ |- tNatElim P hz hs (tSucc n) ≅ tApp (tApp hs n set) (tNatElim P hz hs n) set : P[(tSucc n)..] @ set]
  | TermEmptyElimCong {Γ s P P' e e' s'} :
    [Γ ,, tEmpty s @ s |- P ≅ P' @ s'] ->
    [Γ |- e ≅ e' : tEmpty s @ s] ->
    [Γ |- tEmptyElim s P e ≅ tEmptyElim s P' e' : P[e..] @ s']
  | TermSigCong {Γ} {A A' B B'} :
    [Γ |- A : U @ set] ->
    [Γ |- A ≅ A' : U @ set] ->
    [Γ ,, A @ set |- B ≅ B' : U @ set] ->
    [Γ |- tSig A B ≅ tSig A' B' : U @ set]
  | TermPairCong {Γ A A' A'' B B' B'' a a' b b'} :
    [Γ |- A @ set] ->
    [Γ |- A ≅ A' @ set] ->
    [Γ |- A ≅ A'' @ set] ->
    [Γ,, A @ set |- B ≅ B' @ set] ->
    [Γ,, A @ set |- B ≅ B'' @ set] ->
    [Γ |- a ≅ a' : A @ set] ->
    [Γ |- b ≅ b' : B[a..] @ set] ->
    [Γ |- tPair A' B' a b ≅ tPair A'' B'' a' b' : tSig A B @ set]
  | TermPairEta {Γ} {A B p} :
    [Γ |- p : tSig A B @ set] ->
    [Γ |- tPair A B (tFst p) (tSnd p) ≅ p : tSig A B @ set]
  | TermFstCong {Γ A B p p'} :
    [Γ |- p ≅ p' : tSig A B @ set] ->
    [Γ |- tFst p ≅ tFst p' : A @ set]
  | TermFstBeta {Γ A B a b} :
    [Γ |- A @ set] ->
    [Γ ,, A @ set |- B @ set] ->
    [Γ |- a : A @ set] ->
    [Γ |- b : B[a..] @ set] ->
    [Γ |- tFst (tPair A B a b) ≅ a : A @ set]
  | TermSndCong {Γ A B p p'} :
    [Γ |- p ≅ p' : tSig A B @ set] ->
    [Γ |- tSnd p ≅ tSnd p' : B[(tFst p)..] @ set]
  | TermSndBeta {Γ A B a b} :
    [Γ |- A @ set] ->
    [Γ ,, A @ set |- B @ set] ->
    [Γ |- a : A @ set] ->
    [Γ |- b : B[a..] @ set] ->
    [Γ |- tSnd (tPair A B a b) ≅ b : B[(tFst (tPair A B a b))..] @ set]
  | TermIdCong {Γ s A A' x x' y y'} :
    (* [Γ |- A] -> ?  *)
    [Γ |- A ≅ A' : U @ set] ->
    [Γ |- x ≅ x' : A @ set] ->
    [Γ |- y ≅ y' : A @ set] ->
    [Γ |- tId s A x y ≅ tId s A' x' y' : tSort s @ set]
  | TermReflCong {Γ s A A' x x'} :
    [Γ |- A ≅ A' @ set] ->
    [Γ |- x ≅ x' : A @ set] ->
    [Γ |- tRefl s A x ≅ tRefl s A' x' : tId s A x x @ s]
  | TermIdElim {Γ A A' x x' P P' hr hr' y y' e e' s} :
    (* Parameters well formed: required for stability by weakening,
      in order to show that the context Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set
      remains well-formed under weakenings *)
    [Γ |- A @ set] ->
    [Γ |- x : A @ set] ->
    [Γ |- A ≅ A' @ set] ->
    [Γ |- x ≅ x' : A @ set] ->
    [Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P ≅ P' @ s] ->
    [Γ |- hr ≅ hr' : P[tRefl set A x .: x..] @ s] ->
    [Γ |- y ≅ y' : A @ set] ->
    [Γ |- e ≅ e' : tId set A x y @ set] ->
    [Γ |- tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : P[e .: y..] @ s]
  | TermIdElimRefl {Γ A x P hr y A' z s} :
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
    [Γ |- tIdElim A x P hr y (tRefl set A' z) ≅ hr : P[tRefl set A' z .: y..] @ s]
  | TermTransportCong {Γ A A' x x' P P' hr hr' y y' e e' s} :
    [Γ |- A @ set] ->
    [Γ |- A ≅ A' @ set] ->
    [Γ |- x ≅ x' : A @ set] ->
    [Γ ,, A @ set |- P ≅ P' @ s] ->
    [Γ |- hr ≅ hr' : P[x..] @ s] ->
    [Γ |- y ≅ y' : A @ set] ->
    [Γ |- e ≅ e' : tId prop A x y @ prop] ->
    [Γ |- tTransport A x P hr y e ≅ tTransport A' x' P' hr' y' e' : P[y..] @ s]
  (* Transport computes as soon as the endpoints are convertible, whatever the proof is *)
  | TermTransportRefl {Γ A x P hr y e s} :
    [Γ |- A @ set] ->
    [Γ ,, A @ set |- P @ s] ->
    [Γ |- hr : P[x..] @ s] ->
    [Γ |- x ≅ y : A @ set] ->
    [Γ |- e : tId prop A x y @ prop] ->
    [Γ |- tTransport A x P hr y e ≅ hr : P[y..] @ s]
  | TermSquashCong {Γ A A'} :
    [Γ |- A ≅ A' : U @ set] ->
    [Γ |- tSquash A ≅ tSquash A' : PROP @ set]
  | TermInhabitsCong {Γ A A' t t'} :
    [Γ |- A ≅ A' @ set] ->
    [Γ |- t ≅ t' : A @ set] ->
    [Γ |- tInhabits A t ≅ tInhabits A' t' : tSquash A @ prop]
  | TermSquashElimCong {Γ A A' P P' h h' t t'} :
    [Γ |- A @ set] ->
    [Γ |- A ≅ A' @ set] ->
    [Γ,, tSquash A @ prop |- P ≅ P' @ prop] ->
    [Γ |- h ≅ h' : elimInhabitsHypTy A P @ prop] ->
    [Γ |- t ≅ t' : tSquash A @ prop] ->
    [Γ |- tSquashElim A P h t ≅ tSquashElim A' P' h' t' : P[t..] @ prop]
  | TermSquashElimInhabits {Γ A A' P h a} :
    [Γ |- A @ set] ->
    [Γ,, tSquash A @ prop |- P @ prop] ->
    [Γ |- h : elimInhabitsHypTy A P @ prop] ->
    [Γ |- A' @ set] ->
    [Γ |- A ≅ A' @ set] ->
    [Γ |- a : A @ set] ->
    [Γ |- tSquashElim A P h (tInhabits A' a) ≅ tApp h a set : P[(tInhabits A' a)..] @ prop]
  | TermBoxCong {Γ A A'} :
    [Γ |- A ≅ A' : PROP @ set] ->
    [Γ |- tBox A ≅ tBox A' : U @ set]
  | TermReturnCong {Γ A A' t t'} :
    [Γ |- A ≅ A' @ prop] ->
    [Γ |- t ≅ t' : A @ prop] ->
    [Γ |- tReturn A t ≅ tReturn A' t' : tBox A @ set]
  | TermBoxElimCong {Γ A A' P P' h h' t t' s} :
    [Γ |- A @ prop] ->
    [Γ |- A ≅ A' @ prop] ->
    [Γ,, tBox A @ set |- P ≅ P' @ s] ->
    [Γ |- h ≅ h' : elimBoxHypTy A P @ s] ->
    [Γ |- t ≅ t' : tBox A @ set] ->
    [Γ |- tBoxElim A P h t ≅ tBoxElim A' P' h' t' : P[t..] @ s]
  | TermBoxElimReturn {Γ A A' P h a s} :
    [Γ |- A @ prop] ->
    [Γ,, tBox A @ set |- P @ s] ->
    [Γ |- h : elimBoxHypTy A P @ s] ->
    [Γ |- A' @ prop] ->
    [Γ |- A ≅ A' @ prop] ->
    [Γ |- a : A @ prop] ->
    [Γ |- tBoxElim A P h (tReturn A' a) ≅ tApp h a prop : P[(tReturn A' a)..] @ s]
  | TermRefl {Γ} {t A s} :
    [Γ |- t : A @ s] -> 
    [Γ |- t ≅ t : A @ s]
  | TermConv {Γ} {t t' A B s} :
    [Γ |- t ≅ t': A @ s] ->
    [Γ |- A ≅ B @ s] ->
    [Γ |- t ≅ t': B @ s]
  | TermSym {Γ} {t t' A s} :
    [Γ |- t ≅ t' : A @ s] ->
    [Γ |- t' ≅ t : A @ s]
  | TermTrans {Γ} {t t' t'' A s} :
    [Γ |- t ≅ t' : A @ s] ->
    [Γ |- t' ≅ t'' : A @ s] ->
    [Γ |- t ≅ t'' : A @ s]
  | TermPropIrrel {Γ} {t t' A} :
    [Γ |- t : A @ prop] ->
    [Γ |- t' : A @ prop] ->
    [Γ |- t ≅ t' : A @ prop]

  where "[   |- Γ ]" := (WfContextDecl Γ)
  and   "[ Γ |- T @ s ]" := (WfTypeDecl Γ T s)
  and   "[ Γ |- t : T @ s ]" := (TypingDecl Γ s T t)
  and   "[ Γ |- A ≅ B @ s ]" := (ConvTypeDecl Γ s A B)
  and   "[ Γ |- t ≅ t' : T @ s ]" := (ConvTermDecl Γ s T t t').

  (** (Typed) reduction is defined afterwards,
  rather than mutually with the other relations. *)

  Record RedClosureDecl (Γ : context) (A : class) (t u : term) := {
    reddecl_typ : match A with istype s => [Γ |- t @ s] | isterm A s => [Γ |- t : A @ s] end;
    reddecl_red : RedClosureAlg (deep := false) t u;
    reddecl_conv : match A with istype s => [ Γ |- t ≅ u @ s ] | isterm A s => [Γ |- t ≅ u : A @ s] end;
  }.

  Notation "[ Γ |- t ⤳* t' ∈ A ]" := (RedClosureDecl Γ A t t').

(** ** Declarative neutral conversion *)

(** We have two notions of "convertible neutrals". The first is relatively weak, and says only that
  the two terms are neutral and are convertible (wrt. standard conversion). The good side is that
  it can be shown to satisfy the interface of generic typing already. The bad side is that it does not
  give us strong enough inversion principles. *)

  Record WeakDeclNeutralConversion (Γ : context) (s : sort) (A : term) (t u : term) := {
    convnedecl_whne_l : whne t;
    convnedecl_whne_r : whne u;
    convnedecl_conv : [ Γ |- t ≅ u : A @ s ];
  }.

(** The second, much stronger notion compares neutrals only "structurally".
  In particular, it does *not* embed transitivity.
  The price is that at this stage we cannot show that it is transitive, yet – we need injectivity of
  type constructors for that. So we defer that until that later point. *)

  Inductive DeclNeutralConversion (Γ : context) : sort -> term -> term -> term -> Type :=

  | neuConvRel T n s : [|- Γ] -> in_ctx Γ n T s -> [Γ |- tRel n ~ tRel n : T @ s]

  | neuConvApp A sA B sB n n' a a' :
      [Γ |- n ~ n' : tProd A sA B @ sB] ->
      [Γ |- a ≅ a' : A @ sA] ->
      [Γ |- tApp n a sA ~ tApp n' a' sA : B[a..] @ sB]

  | neuConvNat {P P' hz hz' hs hs' n n'} :
      [Γ |- n ~ n' : tNat @ set] ->
      [Γ ,, tNat @ set |- P ≅ P' @ set] ->
      [Γ |- hz ≅ hz' : P[tZero..] @ set] ->
      [Γ |- hs ≅ hs' : elimSuccHypTy P @ set] ->
      [Γ |- tNatElim P hz hs n ~ tNatElim P' hz' hs' n' : P[n..] @ set]

  | neuConvEmpty {P P' e e' s} :
      [Γ ,, tEmpty set @ set |- P ≅ P' @ s] ->
      [Γ |- e ~ e' : tEmpty set @ set] ->
      [Γ |- tEmptyElim set P e ~ tEmptyElim set P' e' : P[e..] @ s]

  (* The argument is irrelevant, so it does not have to be neutral *)
  | neuConvEmptyProp {P P' e e' s} :
      [Γ ,, tEmpty prop @ prop |- P ≅ P' @ s] ->
      [Γ |- e ≅ e' : tEmpty prop @ prop] ->
      [Γ |- tEmptyElim prop P e ~ tEmptyElim prop P' e' : P[e..] @ s]

  | neuConvFst {A B p p'} :
      [Γ |- p ~ p' : tSig A B @ set] ->
      [Γ |- tFst p ~ tFst p' : A @ set]

  | neuConvSnd {A B p p'} :
      [Γ |- p ~ p' : tSig A B @ set] ->
      [Γ |- tSnd p ~ tSnd p' : B[(tFst p)..] @ set]

  | neuConvId {A A' x x' P P' hr hr' y y' e e' s} :
      [Γ |- A ≅ A' @ set] ->
      [Γ |- x ≅ x' : A @ set] ->
      [Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P ≅ P' @ s] ->
      [Γ |- hr ≅ hr' : P[tRefl set A x .: x..] @ s] ->
      [Γ |- y ≅ y' : A @ set] ->
      [Γ |- e ~ e' : tId set A x y @ set] ->
      [Γ |- tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..] @ s]

  (* The proof is irrelevant, so it does not have to be neutral *)
  | neuConvTransport {A A' x x' P P' hr hr' y y' e e' s} :
      [Γ |- A ≅ A' @ set] ->
      [Γ |- x ≅ x' : A @ set] ->
      [Γ ,, A @ set |- P ≅ P' @ s] ->
      [Γ |- hr ≅ hr' : P[x..] @ s] ->
      [Γ |- y ≅ y' : A @ set] ->
      [Γ |- e ≅ e' : tId prop A x y @ prop] ->
      dnf x -> dnf x' -> dnf y -> dnf y' -> ~ eqnf x y -> ~ eqnf x' y' ->
      [Γ |- tTransport A x P hr y e ~ tTransport A' x' P' hr' y' e' : P[y..] @ s]

  | neuConvSquash {A A' P P' h h' e e'} :
      [Γ |- A ≅ A' @ set] ->
      [Γ,, tSquash A @ prop |- P ≅ P' @ prop] ->
      [Γ |- h ≅ h' : elimInhabitsHypTy A P @ prop] ->
      [Γ |- e ~ e' : tSquash A @ prop] ->
      [Γ |- tSquashElim A P h e ~ tSquashElim A' P' h' e' : P[e..] @ prop]

  | neuConvBox {A A' P P' h h' e e' s} :
      [Γ |- A ≅ A' @ prop] ->
      [Γ,, tBox A @ set |- P ≅ P' @ s] ->
      [Γ |- h ≅ h' : elimBoxHypTy A P @ s] ->
      [Γ |- e ~ e' : tBox A @ set] ->
      [Γ |- tBoxElim A P h e ~ tBoxElim A' P' h' e' : P[e..] @ s]

  | neuConvConv {A B n n' s} :
      [Γ |- n ~ n' : A @ s] ->
      [Γ |- A ≅ B @ s] ->
      [Γ |- n ~ n' : B @ s]

  where "[ Γ |- m ~ n : A @ s ]" := (DeclNeutralConversion Γ s A m n).

End Definitions.

Definition TermRedClosure Γ s A t u := RedClosureDecl Γ (isterm A s) t u.
Definition TypeRedClosure Γ s A B := RedClosureDecl Γ (istype s) A B.

Notation "[ Γ |- t ⤳* u ∈ A ]" := (RedClosureDecl Γ A t u).

(** ** Instances *)
(** Used for printing (see Notations) and as a support for the generic typing
properties used for the logical relation (see GenericTyping). *)
Module DeclarativeTypingData.

  Definition de : tag.
  Proof.
  constructor.
  Qed.

  #[export] Instance WfContext_Decl : WfContext de := WfContextDecl.
  #[export] Instance WfType_Decl : WfType de := WfTypeDecl.
  #[export] Instance Typing_Decl : Typing de := TypingDecl.
  #[export] Instance ConvType_Decl : ConvType de := ConvTypeDecl.
  #[export] Instance ConvTerm_Decl : ConvTerm de := ConvTermDecl.
  #[export] Instance RedType_Decl : RedType de := TypeRedClosure.
  #[export] Instance RedTerm_Decl : RedTerm de := TermRedClosure.
  #[export] Instance ConvNeuConv_Decl : ConvNeuConv de := DeclNeutralConversion.

  Ltac fold_decl :=
    change WfContextDecl with (wf_context (ta := de)) in * ;
    change WfTypeDecl with (wf_type (ta := de)) in *;
    change TypingDecl with (typing (ta := de)) in * ;
    change ConvTypeDecl with (conv_type (ta := de)) in * ;
    change ConvTermDecl with (conv_term (ta := de)) in * ;
    change TypeRedClosure with (red_ty (ta := de)) in *;
    change TermRedClosure with (red_tm (ta := de)) in *;
    change DeclNeutralConversion with (conv_neu_ty (ta := de)) in *.

  Smpl Add fold_decl : refold.

End DeclarativeTypingData.

(** This weaker instance is necessary to break circularity: indeed, we can only derive
  that the above instance is an instance of generic typing once we have injectivity
  of type constructors, because we need said injectivity to show that neutral conversion
  is transitive. So we will first instantiate the logical relation once with this
  weaker instance, obtain injectivity of type constructors, then derive that the above
  instance is also an instance of generic typing, then instantiate the logical relation again.
*)
Module WeakDeclarativeTypingData.

  Import DeclarativeTypingData.
  #[export] Remove Hints DeclNeutralConversion : typeclass_instances.
  #[export] Instance ConvNeuConv_WeakDecl : ConvNeuConv de := WeakDeclNeutralConversion.

End WeakDeclarativeTypingData.

Import DeclarativeTypingData.

(** ** Induction principles *)

(** We use Scheme to generate mutual induction principle. Sadly, Scheme uses
the product of the standard library, which is not universe polymorphic, which
causes universe issues, typically in the fundamental lemma. So
we use some Ltac code to generate properly polymorphic versions of the inductive
principle. We also use Ltac to generate the conclusion of the mutual induction
proof, to alleviate the user from the need to write it down every time: they
only need write the predicates to be proven. *)
Section InductionPrinciples.

Scheme 
    Minimality for WfContextDecl Sort Type with
    Minimality for WfTypeDecl   Sort Type with
    Minimality for TypingDecl    Sort Type with
    Minimality for ConvTypeDecl  Sort Type with
    Minimality for ConvTermDecl  Sort Type.

Combined Scheme _WfDeclInduction from
    WfContextDecl_rect_nodep,
    WfTypeDecl_rect_nodep,
    TypingDecl_rect_nodep,
    ConvTypeDecl_rect_nodep,
    ConvTermDecl_rect_nodep.

Let _WfDeclInductionType :=
  ltac:(let ind := fresh "ind" in
      pose (ind := _WfDeclInduction);
      refold ;
      let ind_ty := type of ind in
      exact ind_ty).

Let WfDeclInductionType :=
  ltac: (let ind := eval cbv delta [_WfDeclInductionType] zeta
    in _WfDeclInductionType in
    let ind' := polymorphise ind in
  exact ind').

Lemma WfDeclInduction : WfDeclInductionType.
Proof.
  intros PCon PTy PTm PTyEq PTmEq **.
  pose proof (_WfDeclInduction PCon PTy PTm PTyEq PTmEq) as H.
  destruct H as [?[?[? []]]].
  all: try (assumption ; fail).
  repeat (split;[assumption|]); assumption.
Qed.

Definition WfDeclInductionConcl :=
  ltac:(
    let t := eval cbv delta [WfDeclInductionType] beta in WfDeclInductionType in
    let t' := remove_steps t in
    exact t').

End InductionPrinciples.

Arguments WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq : rename.

(** ** Generation *)

(** The generation lemma (the name comes from the PTS literature), gives a 
stronger inversion principle on typing derivations, that give direct access
to the last non-conversion rule, and bundle together all conversions.

Note that because we do not yet know that [Γ |- t : T @ set] implies [Γ |- T],
we cannot use reflexivity in the case where the last rule was not a conversion
one, and we get the slightly clumsy disjunction of either an equality or a
conversion proof. We get a better version of generation later on, once we have
this implication. *)

(*
Definition termGenData (Γ : context) (t T : term) : Type :=
  match t with
    | tRel n => ∑ decl, [× T = decl, [|- Γ]& in_ctx Γ n decl]
    | tProd A B =>  [× T = U, [Γ |- A : U @ set] & [Γ,, A @ set |- B : U @ set]]
    | tLambda A t => ∑ B, [× T = tProd A B, [Γ |- A] & [Γ,, A @ set |- t : B @ set]]
    | tApp f a => ∑ A B, [× T = B[a..], [Γ |- f : tProd A B @ set] & [Γ |- a : A @ set]]
    | tSort _ => False
    | tNat => T = U
    | tZero => T = tNat
    | tSucc n => T = tNat × [Γ |- n : tNat @ set]
    |  tNatElim P hz hs n =>
      [× T = P[n..], [Γ,, tNat @ set |- P], [Γ |- hz : P[tZero..] @ set], [Γ |- hs : elimSuccHypTy P @ set] & [Γ |- n : tNat @ set]]
    | tEmpty _ => T = U
    | tEmptyElim _ P e =>
      [× T = P[e..], [Γ,, tEmpty set @ set |- P] & [Γ |- e : tEmpty set @ set]]
    | tSig A B => [× T = U, [Γ |- A : U @ set] & [Γ ,, A @ set |- B : U @ set]]
    | tPair A B a b =>
     [× T = tSig A B, [Γ |- A], [Γ,, A @ set |- B], [Γ |- a : A @ set] & [Γ |- b : B[a..] @ set]]
    | tFst p => ∑ A B, T = A × [Γ |- p : tSig A B @ set]
    | tSnd p => ∑ A B, T = B[(tFst p)..] × [Γ |- p : tSig A B @ set]
    | tId s A x y => [× T = tSort s, [Γ |- A : U @ set], [Γ |- x : A @ set] & [Γ |- y : A @ set]]
    | tRefl s A x => [× T = tId s A x x, [Γ |- A] & [Γ |- x : A @ set]]
    | tIdElim A x P hr y e => 
      [× T = P[e .: y..], [Γ |- A], [Γ |- x : A @ set], [Γ,, A @ set,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P], [Γ |- hr : P[tRefl set A x .: x..] @ set], [Γ |- y : A @ set] & [Γ |- e : tId set A x y @ set]]
    | tQuote _ => False
  end.

(* Use `termGen` from later on instead after this file. *)
Lemma _termGen Γ t A :
  [Γ |- t : A @ set] ->
  ∑ A', (termGenData Γ t A') × ((A' = A) + [Γ |- A' ≅ A]).
Proof.
  induction 1.
  all: try (eexists ; split ; [..|left ; reflexivity] ; cbn ; by_prod_splitter).
  + destruct IHTypingDecl as [? [? [-> | ]]].
    * prod_splitter; tea; now right.
    * prod_splitter; tea; right; now eapply TypeTrans.
Qed.

Lemma prod_ty_inv Γ A B :
  [Γ |- tProd A B] ->
  [Γ |- A] × [Γ,, A @ set |- B].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  - easy.
  - eapply _termGen in H as (?&[]&_) ; subst.
    split ; now econstructor.
Qed.

Lemma sig_ty_inv Γ A B :
  [Γ |- tSig A B] ->
  [Γ |- A] × [Γ,, A @ set |- B].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  - easy.
  - eapply _termGen in H as (?&[]&_) ; subst.
    split ; now econstructor.
Qed.

Lemma id_ty_inv Γ A x y :
  [Γ |- tId set A x y] ->
  [× [Γ |- A], [Γ |- x : A @ set] & [Γ |- y : A @ set]].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  - easy.
  - eapply _termGen in H as (?&[]&_) ; subst.
    split ; try easy ; now econstructor.
Qed.

Lemma neutral_ty_inv Γ A :
  [Γ |- A] -> whne A -> [Γ |- A : U @ set].
Proof.
  intros Hty Hne.
  inversion Hty ; subst ; refold.
  1-6: inversion Hne.
  easy.
Qed.
*)