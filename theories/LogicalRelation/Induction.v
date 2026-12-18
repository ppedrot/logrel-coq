(** * LogRel.LogicalRelation.Induction: good induction principles for the logical relation. *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.

Set Universe Polymorphism.

(** As Coq is not currently able to define induction principles for nested inductive types
as our LR, we need to prove them by hand. We use this occasion to write down principles which
do not directly correspond to what LR would give us. More precisely, our induction principles:
- handle the two levels uniformly, rather than having to do two separate
  proofs, one at level zero and one at level one;
- apply directly to an inhabitant of the bundled logical relation, rather than the raw LR;
- give a more streamlined minor premise to prove for the case of Π type reducibility,
  which hides the separation needed in LR between the reducibility data and its adequacy
  (ie the two ΠA and ΠAad arguments to constructor LRPi).
Also, and crucially, all induction principles are universe-polymorphic, so that their usage
does not create global constraints on universes. *)

Section Inductions.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

(** ** Embedding *)

(** Reducibility at a lower level implies reducibility at a higher level, and their decoding are the
same. Both need to be proven simultaneously, because of contravariance in the product case. *)

  Fixpoint LR_embedding@{i j k l} {l l'} (l_ : l << l')
    {Γ A B s tmeq} (lr : LogRel@{i j k l} l Γ A B s tmeq) {struct lr}
    : (LogRel@{i j k l} l' Γ A B s tmeq) :=
    let embedPolyAd {Γ A A' B B' sdom scod} {PA : PolyRedPack Γ A A' B B' sdom scod} (PAad : PolyRedPackAdequate _ PA) :=
        {|
          PolyRedPack.shpAd (Δ : context) (ρ : Δ ≤ _) (h : [  |- Δ]) :=
            LR_embedding l_ (PAad.(PolyRedPack.shpAd) ρ h) ;
          PolyRedPack.posAd (Δ : context) (a b : term) (ρ : Δ ≤ _) (h : [  |- Δ])
              (ha : [PolyRedPack.shpRed PA ρ h | Δ ||- a ≅ b : _ @ _]) :=
            LR_embedding l_ (PAad.(PolyRedPack.posAd) ρ h ha)
        |}
    in
    match lr with
    | LRU _ H =>
        match
          (match l_ with Oi => fun H' => elim H'.(URedTy.lt) end H)
        with end
    | LRPROP _ H =>
        match
          (match l_ with Oi => fun H' => elim H'.(URedTy.lt) end H)
        with end
    | LRne _ neA => LRne _ neA
    | LRPi _ ΠA ΠAad => LRPi _ ΠA (embedPolyAd ΠAad)
    | LRNat _ NA => LRNat _ NA
    | LREmpty _ NA => LREmpty _ NA
    | LRSig _ PA PAad => LRSig _ PA (embedPolyAd PAad)
    | LRId _ IA IAad => LRId _ IA {| IdRedTyPack.tyAd := LR_embedding l_ IAad.(IdRedTyPack.tyAd) ; |}
    | LRSquash _ SA SAad => LRSquash _ SA {| SquashRedTyPack.tyAd := LR_embedding l_ SAad.(SquashRedTyPack.tyAd) ; |}
    | LRBox _ BA BAad => LRBox _ BA {| BoxRedTyPack.tyAd := LR_embedding l_ BAad.(BoxRedTyPack.tyAd) ; |}
    end.

  (** A basic induction principle, that handles only the first point in the list above *)

  Notation PolyHyp P Γ ΠA HAad G :=
    ((forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ]), P (HAad.(PolyRedPack.shpAd) ρ h)) ->
      (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
        (ha : [ ΠA.(PolyRedPack.shpRed) ρ h | Δ ||- a ≅ b: _ @ _ ]),
        P (HAad.(PolyRedPack.posAd) ρ h ha)) -> G).

  Theorem LR_rect@{i j k o}
    (l : TypeLevel)
    (rec : forall l', l' << l -> RedRel@{i j})
    (P : forall {Γ A B s tmeq}, LR@{i j k} rec Γ A B s tmeq  -> Type@{o}) :

    (forall (Γ : context) A B (h : [Γ ||-U<l> A ≅ B]),
      P (LRU rec h)) ->

    (forall (Γ : context) A B (h : [Γ ||-PROP<l> A ≅ B]),
      P (LRPROP rec h)) ->

    (forall (Γ : context) (A B : term) (s : sort) (neA : [Γ ||-ne A ≅ B @ s]),
      P (LRne rec neA)) ->

    (forall (Γ : context) (A B : term) (sdom scod : sort) (ΠA : PiRedTyPack@{j} Γ A B sdom scod) (HAad : PiRedTyAdequate (LR rec) ΠA),
      PolyHyp P Γ ΠA HAad (P (LRPi rec ΠA HAad))) ->

    (forall Γ A B (NA : [Γ ||-Nat A ≅ B]), P (LRNat rec NA)) ->

    (forall Γ A B s (NA : [Γ ||-Empty A ≅ B @ s]), P (LREmpty rec NA)) ->

    (forall (Γ : context) (A B : term) (ΠA : SigRedTyPack@{j} Γ A B) (HAad : SigRedTyAdequate (LR rec) ΠA),
      PolyHyp P Γ ΠA HAad (P (LRSig rec ΠA HAad))) ->

    (forall Γ A B s (IA : IdRedTyPack@{j} Γ s A B) (IAad : IdRedTyAdequate (LR rec) IA),
      P IAad.(IdRedTyPack.tyAd) ->
      (* (forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), P (IAad.(IdRedTyPack.tyKripkeAd) ρ wfΔ)) -> *)
      P (LRId rec IA IAad)) ->

    (forall Γ A B (SA : SquashRedTyPack@{j} Γ A B) (SAad : SquashRedTyAdequate (LR rec) SA),
      P SAad.(SquashRedTyPack.tyAd) -> P (LRSquash rec SA SAad)) ->

    (forall Γ A B (BA : BoxRedTyPack@{j} Γ A B) (BAad : BoxRedTyAdequate (LR rec) BA),
      P BAad.(BoxRedTyPack.tyAd) -> P (LRBox rec BA BAad)) ->

    forall (Γ : context) (A B : term) (s : sort) (tmeq  : term -> term -> Type@{j}) (lr : LR@{i j k} rec Γ A B s tmeq),
      P lr.
  Proof.
    cbn.
    intros HU HPROP Hne HPi HNat HEmpty HSig HId HSquash HBox.
    fix HRec 6.
    destruct lr.
    - eapply HU.
    - eapply HPROP.
    - eapply Hne.
    - eapply HPi.
      all: intros ; eapply HRec.
    - eapply HNat.
    - eapply HEmpty.
    - eapply HSig.
      all: intros; eapply HRec.
    - eapply HId; intros; eapply HRec.
    - eapply HSquash; eapply HRec.
    - eapply HBox; eapply HRec.
  Defined.

  Definition LR_rec@{i j k} := LR_rect@{i j k Set}.

  Notation PolyHypLogRel P Γ ΠA G :=
    ((forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ]), P (ΠA.(PolyRed.shpRed) ρ h).(LRAd.adequate)) ->
    (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (ha : [ Δ ||-< _ > a ≅ b : _ |  ΠA.(PolyRed.shpRed) ρ h ]),
      P (ΠA.(PolyRed.posRed) ρ h ha).(LRAd.adequate)) -> G).

  (** Induction principle specialized to LogRel as the reducibility relation on lower levels *)
  Theorem LR_rect_LogRelRec@{i j k l o}
    (P : forall {l Γ A B s tmeq}, LogRel@{i j k l} l Γ A B s tmeq -> Type@{o}) :

    (forall l (Γ : context) A B (h : [Γ ||-U<l> A ≅ B]),
      P (LRU (LogRelRec l) h)) ->

    (forall l (Γ : context) A B (h : [Γ ||-PROP<l> A ≅ B]),
      P (LRPROP (LogRelRec l) h)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (s : sort) (neA : [Γ ||-ne A ≅ B @ s]),
      P (LRne (LogRelRec l) neA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (sdom scod : sort) (ΠA : PiRedTy@{i j k l} Γ l A B sdom scod),
      PolyHypLogRel P Γ ΠA (P (LRPi' ΠA).(LRAd.adequate ))) ->

    (forall l Γ A B (NA : [Γ ||-Nat A ≅ B]), P (LRNat (LogRelRec l) NA)) ->

    (forall l Γ A B s (NA : [Γ ||-Empty A ≅ B @ s]), P (LREmpty (LogRelRec l) NA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigRedTy@{i j k l} Γ l A B),
      PolyHypLogRel P Γ ΠA (P (LRSig' ΠA).(LRAd.adequate ))) ->

    (forall l Γ A B s (IA :  [Γ ||-Id<l> A ≅ B @ s]),
      P (IA.(IdRedTy.tyRed).(LRAd.adequate)) ->
      (* (forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), P (IA.(IdRedTy.tyKripke) ρ wfΔ).(LRAd.adequate)) -> *)

      P (LRId' IA).(LRAd.adequate)) ->

    (forall l Γ A B (SA : [Γ ||-Squash<l> A ≅ B]),
      P (SA.(SquashRedTy.tyRed).(LRAd.adequate)) -> P (LRSquash' SA).(LRAd.adequate)) ->

    (forall l Γ A B (BA : [Γ ||-Box<l> A ≅ B]),
      P (BA.(BoxRedTy.tyRed).(LRAd.adequate)) -> P (LRBox' BA).(LRAd.adequate)) ->

    forall (l : TypeLevel) (Γ : context) (A B : term) (s : sort) (tmeq  : term -> term -> Type@{k})
      (lr : LR@{j k l} (LogRelRec@{i j k} l) Γ A B s tmeq),
      P lr.
  Proof.
    intros ??? HPi ?? HSig HId HSquash HBox **; eapply LR_rect@{j k l o}.
    1,2,3,5,6: auto.
    - intros; eapply (HPi _ _ _ _ _ _ (ParamRedTy.from HAad)); eauto.
    - intros; eapply (HSig _ _ _ _ (ParamRedTy.from HAad)); eauto.
    - intros; eapply (HId _ _ _ _ _ (IdRedTy.from IAad)) ; eauto.
    - intros; eapply (HSquash _ _ _ _ (SquashRedTy.from SAad)) ; eauto.
    - intros; eapply (HBox _ _ _ _ (BoxRedTy.from BAad)) ; eauto.
  Defined.

  Notation PolyHypTyUr P Γ ΠA G :=
    ((forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ]), P (ΠA.(PolyRed.shpRed) ρ h)) ->
    (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (ha : [ ΠA.(PolyRed.shpRed) ρ h | Δ ||- a ≅ b : _ @ _ ]),
      P (ΠA.(PolyRed.posRed) ρ h ha)) -> G).

  Theorem LR_rect_TyUr@{i j k l o}
    (P : forall {l Γ A B s}, [LogRel@{i j k l} l | Γ ||- A ≅ B @ s] -> Type@{o}) :

    (forall l (Γ : context) A B (h : [Γ ||-U<l> A ≅ B]),
      P (LRU_ h)) ->

    (forall l (Γ : context) A B (h : [Γ ||-PROP<l> A ≅ B]),
      P (LRPROP_ h)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (s : sort) (neA : [Γ ||-ne A ≅ B @ s]),
      P (LRne_ l neA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (sdom scod : sort) (ΠA : PiRedTy@{i j k l} Γ l A B sdom scod),
      PolyHypTyUr P Γ ΠA (P (LRPi' ΠA))) ->

    (forall l Γ A B (NA : [Γ ||-Nat A ≅ B]), P (LRNat_ l NA)) ->

    (forall l Γ A B s (NA : [Γ ||-Empty A ≅ B @ s]), P (LREmpty_ l NA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigRedTy@{i j k l} Γ l A B),
      PolyHypTyUr P Γ ΠA (P (LRSig' ΠA))) ->

    (forall l Γ A B s (IA :  [Γ ||-Id<l> A ≅ B @ s]),
      P (IA.(IdRedTy.tyRed)) ->
      (* (forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), P (IA.(IdRedTy.tyKripke) ρ wfΔ)) -> *)
      P (LRId' IA)) ->

    (forall l Γ A B (SA : [Γ ||-Squash<l> A ≅ B]),
      P (SA.(SquashRedTy.tyRed)) -> P (LRSquash' SA)) ->

    (forall l Γ A B (BA : [Γ ||-Box<l> A ≅ B]),
      P (BA.(BoxRedTy.tyRed)) -> P (LRBox' BA)) ->

    forall (l : TypeLevel) (Γ : context) (A B : term) (s : sort) (lr : [LogRel@{i j k l} l | Γ ||- A ≅ B @ s]),
      P lr.
  Proof.
    intros HU HPROP Hne HPi HNat HEmpty HSig HId HSquash HBox l Γ A B s lr.
    apply (LR_rect_LogRelRec@{i j k l o} (fun l Γ A B s _ lr => P l Γ A B s (LRbuild lr))).
    all: auto.
  Defined.

  Theorem LR_case_TyUr@{i j k l o}
    (P : forall {l Γ A B s}, [LogRel@{i j k l} l | Γ ||- A ≅ B @ s] -> Type@{o}) :

    (forall l (Γ : context) A B (h : [Γ ||-U<l> A ≅ B]),
      P (LRU_ h)) ->

    (forall l (Γ : context) A B (h : [Γ ||-PROP<l> A ≅ B]),
      P (LRPROP_ h)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (s : sort) (neA : [Γ ||-ne A ≅ B @ s]),
      P (LRne_ l neA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (sdom scod : sort) (ΠA : PiRedTy@{i j k l} Γ l A B sdom scod),
      P (LRPi' ΠA)) ->

    (forall l Γ A B (NA : [Γ ||-Nat A ≅ B]), P (LRNat_ l NA)) ->

    (forall l Γ A B s (NA : [Γ ||-Empty A ≅ B @ s]), P (LREmpty_ l NA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigRedTy@{i j k l} Γ l A B),
      P (LRSig' ΠA)) ->

    (forall l Γ A B s (IA :  [Γ ||-Id<l> A ≅ B @ s]),
      P (LRId' IA)) ->

    (forall l Γ A B (SA : [Γ ||-Squash<l> A ≅ B]),
      P (LRSquash' SA)) ->

    (forall l Γ A B (BA : [Γ ||-Box<l> A ≅ B]),
      P (LRBox' BA)) ->

    forall (l : TypeLevel) (Γ : context) (A B : term) (s : sort) (lr : [LogRel@{i j k l} l | Γ ||- A ≅ B @ s]),
      P lr.
  Proof. intros; now apply LR_rect_TyUr. Defined.

End Inductions.

(* induction lr using LR_rect_TyUr fails with "Cannot recognize the conclusion of an induction scheme" *)
(* the tactic indLR lr expects an identifier lr : [Γ ||-<l> A ≅ B @ s]  and applies the induction principle *)
Ltac indLR lr :=
  match type of lr with
  | [ ?Γ ||-< ?l > ?A ≅ ?B @ ?s ] =>
    pattern l, Γ, A, B, s, lr; apply LR_rect_TyUr; clear l Γ A B s lr; intros l Γ A B
  end.

Ltac caseLR lr :=
  match type of lr with
  | [ ?Γ ||-< ?l > ?A ≅ ?B @ ?s ] =>
    pattern l, Γ, A, B, s, lr; apply LR_case_TyUr; clear l Γ A B s lr; intros l Γ A B
  end.

(** ** Inversion principles *)

Instance whredTyLR `{GenericTypingProperties} {Γ l s} : WhRedTyRel Γ s (LRAdequate Γ (LogRel l) s).
Proof.
  unshelve econstructor; intros ?? lr; caseLR lr;
    try first [now eapply whredtyL | now eapply whredtyR | now eapply whredty_conv];
    intros s; try first [now eapply whredtyL | now eapply whredtyR | now eapply whredty_conv];
    intros ? ΠA; first [exact (PiRedTy.whredL ΠA) | exact (PiRedTy.whredR ΠA) | exact (whredty_conv (WhRedTyRel := PiRedTyWhRed) ΠA)].
Defined.

Instance whredTmLR `{GenericTypingProperties} {Γ A B l s} (RAB : [Γ ||-<l> A ≅ B @ s]) :
  WhRedTmRel Γ s (whredtyL RAB).(tyred_whnf) (RAB.(LRPack.eqTm)).
Proof.
  caseLR RAB; intros; try typeclasses eauto.
  - apply URedTmEqWhRedRel.
  - apply PROPRedTmEqWhRedRel.
  - apply neRedTmWhRedTm.
  - apply IdRedTmWhRedRel.
  - apply SquashRedTmWhRedRel.
  - apply BoxRedTmWhRedRel.
Defined.


Section Inversions.
  Context `{GenericTypingProperties}.

  Lemma whredL_conv {Γ l s A B} (lr : [Γ ||-<l> A ≅ B @ s]) : [Γ |- A ≅ (whredtyL lr).(tyred_whnf) @ s].
  Proof.
    pose proof (whredty_conv lr); destruct (whredtyL lr); cbn in *.
    eapply convty_exp.
    1: gtyping.
    1: eapply redty_refl; gtyping.
    now eapply lrefl.
  Qed.

  Definition pidom (A : term) :=
    match A with | tProd dom _ _ => dom | _ => A end.


  Definition picod (A : term) :=
    match A with | tProd _ _ cod => cod | _ => A end.

  Definition sigdom (A : term) :=
    match A with | tSig dom _ => dom | _ => A end.

  Definition sigcod (A : term) :=
    match A with | tSig _ cod => cod | _ => A end.

  Definition idparam (A : term) :=
    match A with | tId _ P _ _ => P | _ => A end.

  Definition idlhs (A : term) :=
    match A with | tId _ _ lhs _ => lhs | _ => A end.

  Definition idrhs (A : term) :=
    match A with | tId _ _ _ rhs => rhs | _ => A end.

  Definition squashparam (A : term) :=
    match A with | tSquash P => P | _ => A end.

  Definition boxparam (A : term) :=
    match A with | tBox P => P | _ => A end.

  (** All the type formers live in sort [set], except for [tEmpty], [tId] and [tProd] which exist in all
    sorts and [tSquash] which only lives in [prop]. *)
  Definition invLRTyEqL {Γ l s A B A'} (lr : [Γ ||-<l> A ≅ B @ s]) (w : isType A') : Type :=
    match s as s return [Γ ||-<l> A ≅ B @ s] -> Type with
    | set => fun lr =>
      match w with
      | @UnivType s' =>
        match s' with
        | set => ∑ (h : [Γ ||-U<l> A ≅ B]), lr = LRU_ h
        | prop => ∑ (h : [Γ ||-PROP<l> A ≅ B]), lr = LRPROP_ h
        end
      | @ProdType sdom _ _ => ∑ (h : [Γ ||-Π<l> A ≅ B @ sdom, set]), [× lr = LRPi' h, h.(ParamRedTy.domL) = pidom A' & h.(ParamRedTy.codL) = picod A']
      | NatType => ∑ (h : [Γ ||-Nat A ≅ B]), lr = LRNat_ l h
      | EmptyType => ∑ (h : [Γ ||-Empty A ≅ B @ set]), lr = LREmpty_ l h
      | SigType => ∑ (h : [Γ ||-Σ<l> A ≅ B]), [× lr = LRSig' h, h.(ParamRedTy.domL) = sigdom A' & h.(ParamRedTy.codL) = sigcod A']
      | IdType => ∑ (h : [Γ||-Id<l> A ≅ B @ set]), [× lr = LRId' h, h.(IdRedTy.tyL) = idparam A', h.(IdRedTy.lhsL) = idlhs A' & h.(IdRedTy.rhsL) = idrhs A']
      | NeType _ => ∑ (h : [Γ ||-ne A ≅ B @ set]), lr = LRne_ l h × h.(neRedTy.tyL) = A'
      | SquashType => False
      | BoxType => ∑ (h : [Γ ||-Box<l> A ≅ B]), lr = LRBox' h × h.(BoxRedTy.tyL) = boxparam A'
      end
    | prop => fun lr =>
      match w with
      | @ProdType sdom _ _ => ∑ (h : [Γ ||-Π<l> A ≅ B @ sdom, prop]), [× lr = LRPi' h, h.(ParamRedTy.domL) = pidom A' & h.(ParamRedTy.codL) = picod A']
      | EmptyType => ∑ (h : [Γ ||-Empty A ≅ B @ prop]), lr = LREmpty_ l h
      | IdType => ∑ (h : [Γ||-Id<l> A ≅ B @ prop]), [× lr = LRId' h, h.(IdRedTy.tyL) = idparam A', h.(IdRedTy.lhsL) = idlhs A' & h.(IdRedTy.rhsL) = idrhs A']
      | SquashType => ∑ (h : [Γ ||-Squash<l> A ≅ B]), lr = LRSquash' h × h.(SquashRedTy.tyL) = squashparam A'
      | NeType _ => ∑ (h : [Γ ||-ne A ≅ B @ prop]), lr = LRne_ l h × h.(neRedTy.tyL) = A'
      | _ => False
      end
    end lr.

  Lemma invLREqL {Γ l s A B A'} (lr : [Γ ||-<l> A ≅ B @ s]) (r : [A ⤳* A']) (w : isType A') : invLRTyEqL lr w.
  Proof.
    assert (A' = (whredtyL lr).(tyred_whnf)); subst.
    1: eapply whred_det; try apply isType_whnf; tea; gtyping.
    assert (forall T (w1 w2 : isType T), invLRTyEqL lr w1 = invLRTyEqL lr w2) as HLR.
    { clear. intros T w1 w2; DepElim.depelim w1; DepElim.depelim w2; cbn; try reflexivity; try inversion w. }
    assert (invLRTyEqL lr w = invLRTyEqL lr (whredtyL lr).(tyred_whnf_isType)) as Hrw; [|rewrite Hrw; clear Hrw HLR].
    { apply HLR. }
    clear r w;  indLR lr; cbn; intros.
    4: destruct scod.
    3,7,9: destruct s.
    all: repeat esplit.
  Qed.

  Lemma invLREqL_whred {Γ l s l' s' A A' B} (RAA' : [Γ ||-<l'> A ≅ A' @ s']) (lr : [Γ ||-<l> A ≅ B @ s]) : invLRTyEqL lr (whredtyL RAA').(tyred_whnf_isType).
  Proof. apply invLREqL; gtyping. Qed.

  Lemma invLREqL_whred' {Γ l s l' s' A B C} (RAB : [Γ ||-<l> A ≅ B @ s]) (lr : [Γ ||-<l'> B ≅ C @ s']) : invLRTyEqL lr (whredtyR RAB).(tyred_whnf_isType).
  Proof. apply invLREqL; gtyping. Qed.

  Lemma invLRU {Γ l B} : [Γ ||-<l> U ≅ B @ set] -> [Γ ||-U<l> U ≅ B].
  Proof.
    intros; now unshelve eapply (invLREqL (s:=set) _ redIdAlg (UnivType (s:=set))).π1.
  Qed.

  Lemma invLRPROP {Γ l B} : [Γ ||-<l> PROP ≅ B @ set] -> [Γ ||-PROP<l> PROP ≅ B].
  Proof.
    intros; now unshelve eapply (invLREqL (s:=set) _ redIdAlg (UnivType (s:=prop))).π1.
  Qed.

  Lemma invLRne {Γ l s A B} : whne A -> [Γ ||-<l> A ≅ B @ s] -> [Γ ||-ne A ≅ B @ s].
  Proof.
    intros ? RA; destruct s.
    - now unshelve eapply (invLREqL (s:=set) _ redIdAlg (NeType _)).π1.
    - now unshelve eapply (invLREqL (s:=prop) _ redIdAlg (NeType _)).π1.
  Qed.

  Lemma invLRΠ {Γ l dom sdom cod scod B} :
    [Γ ||-<l> tProd dom sdom cod ≅ B @ scod] -> [Γ ||-Π<l> tProd dom sdom cod ≅ B @ sdom, scod].
  Proof.
    intros; destruct scod.
    - now unshelve eapply (invLREqL (s:=set) _ redIdAlg ProdType).π1.
    - now unshelve eapply (invLREqL (s:=prop) _ redIdAlg ProdType).π1.
  Qed.

  Lemma invLRΣ {Γ l dom cod B} : [Γ ||-<l> tSig dom cod ≅ B @ set] -> [Γ ||-Σ<l> tSig dom cod ≅ B].
  Proof.
    intros; now unshelve eapply  (invLREqL (s:=set) _ redIdAlg SigType).π1.
  Qed.

  Lemma invLRId {Γ l s A x y B} : [Γ ||-<l> tId s A x y ≅ B @ s] -> [Γ ||-Id<l> tId s A x y ≅ B @ s].
  Proof.
    intros; destruct s.
    - now unshelve eapply (invLREqL (s:=set) _ redIdAlg IdType).π1.
    - now unshelve eapply (invLREqL (s:=prop) _ redIdAlg IdType).π1.
  Qed.

  Lemma invLRSquash {Γ l A B} : [Γ ||-<l> tSquash A ≅ B @ prop] -> [Γ ||-Squash<l> tSquash A ≅ B].
  Proof.
    intros; now unshelve eapply (invLREqL (s:=prop) _ redIdAlg SquashType).π1.
  Qed.

  Lemma invLRBox {Γ l A B} : [Γ ||-<l> tBox A ≅ B @ set] -> [Γ ||-Box<l> tBox A ≅ B].
  Proof.
    intros; now unshelve eapply (invLREqL (s:=set) _ redIdAlg BoxType).π1.
  Qed.

End Inversions.
