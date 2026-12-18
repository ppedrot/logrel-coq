From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Induction Irrelevance Escape Weakening Neutral Transitivity Reduction.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Ltac redSubst t :=
  repeat lazymatch goal with
  | [H : [_ |- ?X :⤳*: ?Y @ _] |- _] =>
    try (unify t X;
      assert (eeqsubst : X = Y) by (eapply redtywf_whnf ; gen_typing);
      try (injection eeqsubst; intros); subst); block H
  end; unblock.

Section Normalization.
Context `{GenericTypingProperties}.

Program Definition normRedNe0 {Γ s A B} (h : [Γ ||-ne A ≅ B @ s]) (wh : whne A) :
  [Γ ||-ne A ≅ B @ s] :=
  {| neRedTy.tyL := A ; neRedTy.tyR := h.(neRedTy.tyR)|}.
Next Obligation.
  pose proof (LRne_ zero h); escape; now eapply redtywf_refl.
Qed.
Next Obligation. now destruct h. Qed.
Next Obligation. destruct h; cbn; now redSubst A. Qed.


Program Definition normRedΠl {Γ F sdom G scod B l} (h : [Γ ||-Π<l> tProd F sdom G ≅ B @ sdom, scod])
  : [Γ ||-Π<l> tProd F sdom G ≅ B @ sdom, scod] :=
  {| ParamRedTy.domL := F ;
     ParamRedTy.codL := G ;
     ParamRedTy.domR := h.(ParamRedTy.domR) ;
     ParamRedTy.codR := h.(ParamRedTy.codR) ; |}.
Solve All Obligations with
  (intros ; destruct h as [???? [] ?]; tea; cbn; redSubst (tProd F sdom G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΠr {Γ A F sdom G scod l} (h : [Γ ||-Π<l> A ≅ tProd F sdom G @ sdom, scod])
  : [Γ ||-Π<l> A ≅ tProd F sdom G @ sdom, scod] :=
  {| ParamRedTy.domR := F ;
     ParamRedTy.codR := G ;
     ParamRedTy.domL := h.(ParamRedTy.domL) ;
     ParamRedTy.codL := h.(ParamRedTy.codL) ; |}.
Solve All Obligations with
  (intros ; destruct h as [???? ? []]; tea; cbn; redSubst (tProd F sdom G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΣl {Γ F G B l} (h : [Γ ||-Σ<l> tSig F G ≅ B])
  : [Γ ||-Σ<l> tSig F G ≅ B] :=
  {| ParamRedTy.domL := F ;
     ParamRedTy.codL := G ;
     ParamRedTy.domR := h.(ParamRedTy.domR) ;
     ParamRedTy.codR := h.(ParamRedTy.codR) ; |}.
Solve All Obligations with
  (intros ; destruct h as [???? [] ?]; tea; cbn; redSubst (tSig F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΣr {Γ F G B l} (h : [Γ ||-Σ<l> B ≅ tSig F G])
  : [Γ ||-Σ<l> B ≅ tSig F G ] :=
  {| ParamRedTy.domR := F ;
     ParamRedTy.codR := G ;
     ParamRedTy.domL := h.(ParamRedTy.domL) ;
     ParamRedTy.codL := h.(ParamRedTy.codL) ; |}.
Solve All Obligations with
  (intros ; destruct h as [???? ? []]; tea; cbn; redSubst (tSig F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).


Definition normRedΠ {Γ F F' sdom G G' scod l} (h : [Γ ||-<l> tProd F sdom G ≅ tProd F' sdom G' @ scod]) : [Γ ||-Π<l> tProd F sdom G ≅ tProd F' sdom G' @ sdom, scod] :=
  normRedΠr (normRedΠl (invLRΠ h)).

Definition normRedΣ {Γ F F' G G' l} (h : [Γ ||-<l> tSig F G ≅ tSig F' G' @ set]) : [Γ ||-Σ<l> tSig F G ≅ tSig F' G'] :=
  normRedΣr (normRedΣl (invLRΣ h)).


#[program]
Definition normRedIdl {Γ s A x y B l} (h : [Γ ||-Id<l> tId s A x y ≅ B @ s])
  : [Γ ||-Id<l> tId s A x y ≅ B @ s] :=
  {| IdRedTy.tyL := A ; IdRedTy.lhsL := x ; IdRedTy.rhsL := y ;
     IdRedTy.tyR := h.(IdRedTy.tyR) ; IdRedTy.lhsR := h.(IdRedTy.lhsR) ; IdRedTy.rhsR := h.(IdRedTy.rhsR) ; |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (tId s A x y);
  tea; first [now eapply irrLR | eapply redtywf_refl; gtyping].

#[program]
Definition normRedIdr {Γ s A x y B l} (h : [Γ ||-Id<l> B ≅ tId s A x y @ s])
  : [Γ ||-Id<l> B ≅ tId s A x y @ s] :=
  {| IdRedTy.tyR := A ; IdRedTy.lhsR := x ; IdRedTy.rhsR := y ;
     IdRedTy.tyL := h.(IdRedTy.tyL) ; IdRedTy.lhsL := h.(IdRedTy.lhsL) ; IdRedTy.rhsL := h.(IdRedTy.rhsL) ; |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (tId s A x y);
  tea; first [now eapply irrLR | eapply redtywf_refl; gtyping].


Definition normRedId {Γ s A A' x x' y y' l} (h : [Γ ||-<l> tId s A x y ≅ tId s A' x' y' @ s]) : [Γ ||-Id<l> tId s A x y ≅ tId s A' x' y' @ s] :=
  normRedIdr (normRedIdl (invLRId h)).

#[program]
Definition normRedSquashl {Γ A B l} (h : [Γ ||-Squash<l> tSquash A ≅ B])
  : [Γ ||-Squash<l> tSquash A ≅ B] :=
  {| SquashRedTy.tyL := A ; SquashRedTy.tyR := h.(SquashRedTy.tyR) |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (tSquash A);
  tea; eapply redtywf_refl; gtyping.

#[program]
Definition normRedSquashr {Γ A B l} (h : [Γ ||-Squash<l> B ≅ tSquash A])
  : [Γ ||-Squash<l> B ≅ tSquash A] :=
  {| SquashRedTy.tyR := A ; SquashRedTy.tyL := h.(SquashRedTy.tyL) |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (tSquash A);
  tea; eapply redtywf_refl; gtyping.

Definition normRedSquash {Γ A A' l} (h : [Γ ||-<l> tSquash A ≅ tSquash A' @ prop]) : [Γ ||-Squash<l> tSquash A ≅ tSquash A'] :=
  normRedSquashr (normRedSquashl (invLRSquash h)).

#[program]
Definition normRedBoxl {Γ A B l} (h : [Γ ||-Box<l> tBox A ≅ B])
  : [Γ ||-Box<l> tBox A ≅ B] :=
  {| BoxRedTy.tyL := A ; BoxRedTy.tyR := h.(BoxRedTy.tyR) |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (tBox A);
  tea; eapply redtywf_refl; gtyping.

#[program]
Definition normRedBoxr {Γ A B l} (h : [Γ ||-Box<l> B ≅ tBox A])
  : [Γ ||-Box<l> B ≅ tBox A] :=
  {| BoxRedTy.tyR := A ; BoxRedTy.tyL := h.(BoxRedTy.tyL) |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (tBox A);
  tea; eapply redtywf_refl; gtyping.

Definition normRedBox {Γ A A' l} (h : [Γ ||-<l> tBox A ≅ tBox A' @ set]) : [Γ ||-Box<l> tBox A ≅ tBox A'] :=
  normRedBoxr (normRedBoxl (invLRBox h)).

End Normalization.
