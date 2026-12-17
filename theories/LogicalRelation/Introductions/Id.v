From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section IdRed.
  Context `{GenericTypingProperties}.

  Lemma IdRed0 {Γ l s A A' t t' u u'} (RA : [Γ ||-<l> A ≅ A' @ set]) :
      [RA | Γ ||- t ≅ t' : _ @ _] ->
      [RA | Γ ||- u ≅ u' : _ @ _] ->
      [Γ ||-Id<l> tId s A t u ≅ tId s A' t' u' @ s].
  Proof.
    intros; exists A A' t t' u u' RA; tea.
    1,2: eapply redtywf_refl; escape; gtyping.
    1: escape; gtyping.
    typeclasses eauto.
  Defined.

  Lemma IdRed {Γ l s A A' t t' u u'} (RA : [Γ ||-<l> A ≅ A' @ set]) :
      [RA | Γ ||- t ≅ t' : _ @ _] ->
      [RA | Γ ||- u ≅ u' : _ @ _] ->
      [Γ ||-<l> tId s A t u ≅ tId s A' t' u' @ s].
  Proof. intros; apply LRId'; now eapply IdRed0. Defined.


  Lemma IdCongRedU@{i j k l} {Γ l A A' t t' u u'}
      (RU : [LogRel@{i j k l} l | Γ ||- U ≅ U @ set])
      (RU' := invLRU RU)
      (RA : [LogRel@{i j k l} (URedTy.level RU') | Γ ||- A ≅ A' @ set]) :
    [RU | _ ||- A ≅ A' : U @ _] ->
    [RA | _ ||- t ≅ t' : _ @ _] ->
    [RA | _ ||- u ≅ u' : _ @ _] ->
    [RU | _ ||- tId set A t u ≅ tId set A' t' u' : U @ _].
  Proof.
    intros RAU Rtt' Ruu'.
    enough [LRU_ RU' | _ ||- tId set A t u ≅ tId set A' t' u': U @ set] by now eapply irrLREq.
    escape.
    unshelve eexists {| URedTm.te := tId set A t u |} {| URedTm.te := tId set A' t' u' |}; cbn.
    2,4: constructor.
    1,2: eapply redtmwf_refl.
    1,2: eapply ty_Id; tea; now eapply ty_conv.
    1: now eapply convtm_Id.
    unshelve eapply redTyRecBwd, IdRed.
    1: now eapply cumLR.
    all: now eapply irrLR.
  Qed.


  Lemma IdCongRedPROP@{i j k l} {Γ l A A' t t' u u'}
      (RU0 : [LogRel@{i j k l} l | Γ ||- U ≅ U @ set])
      (RU : [LogRel@{i j k l} l | Γ ||- PROP ≅ PROP @ set])
      (RU' := invLRPROP RU)
      (RA : [LogRel@{i j k l} (URedTy.level RU') | Γ ||- A ≅ A' @ set]) :
    [RU0 | _ ||- A ≅ A' : U @ _] ->
    [RA | _ ||- t ≅ t' : _ @ _] ->
    [RA | _ ||- u ≅ u' : _ @ _] ->
    [RU | _ ||- tId prop A t u ≅ tId prop A' t' u' : PROP @ _].
  Proof.
    intros RAU Rtt' Ruu'.
    enough [LRPROP_ RU' | _ ||- tId prop A t u ≅ tId prop A' t' u': PROP @ set] by now eapply irrLREq.
    escape.
    unshelve eexists {| PROPRedTm.te := tId prop A t u |} {| PROPRedTm.te := tId prop A' t' u' |}; cbn.
    2,4: constructor.
    1,2: eapply redtmwf_refl.
    1,2: eapply ty_Id; tea; now eapply ty_conv.
    1: now eapply convtm_Id.
    unshelve eapply redTyRecBwd, IdRed.
    1: now eapply cumLR.
    all: now eapply irrLR.
  Qed.


Lemma reflCongRed0 {Γ l s A A0 A' B x x'}
  (RA : [Γ ||-<l> A ≅ A0 @ set])
  (wfA' : [Γ |- A' @ set])
  (eqA : [Γ |- A ≅ A' @ set])
  (Rxx : [RA | _ ||- x ≅ x' : _ @ _])
  (RIA : [Γ ||-<l> tId s A x x ≅ B @ s]) :
  [RIA | _ ||- tRefl s A x ≅ tRefl s A' x' : _ @ _].
Proof.
  set (RIA' := normRedIdl (invLRId RIA)).
  enough [LRId' RIA' | _ ||- tRefl s A x ≅ tRefl s A' x' : _ @ _] by now eapply irrLREq.
  escape.
  assert [Γ |- tId s A' x' x' ≅ tId s A x x @ s] by (symmetry; gtyping).
  exists (tRefl s A x) (tRefl s A' x').
  1,2: eapply redtmwf_refl; cbn.
  1: gtyping.
  1: eapply ty_conv; [|tea]; gtyping.
  1: cbn; gtyping.
  assert (Hs : (s = set) + (s = prop)) by (destruct s; auto); destruct Hs as [|Hs].
  - constructor; tea.
    1: eapply ty_conv; tea.
    1: cbn; now eapply lrefl.
    all: first [now eapply irrLREq| now eapply lrefl, irrLREq].
  - assert [Γ |- tId s A x x @ s] by gtyping.
    assert [Γ |- tRefl s A x : tId s A x x @ s] by gtyping.
    assert [Γ |- tRefl s A' x' : tId s A x x @ s] by (eapply ty_conv; [|tea]; gtyping).
    assert [Γ |- tRefl s A x ≅ tRefl s A' x' : tId s A x x @ s] by gtyping.
    constructor; constructor; tea; cbn.
    subst s; eapply convneu_irrel; tea; [now eapply lrefl|now eapply urefl].
Qed.

Lemma reflCongRed {Γ l s A A' x x'}
  (RA : [Γ ||-<l> A ≅ A' @ set])
  (Rxx : [RA | _ ||- x ≅ x' : _ @ _])
  (RIA : [Γ ||-<l> tId s A x x ≅ tId s A' x' x' @ s]) :
  [RIA | _ ||- tRefl s A x ≅ tRefl s A' x' : _ @ _].
Proof.
  escape; now eapply reflCongRed0.
Qed.

(* Unused ? *)
Lemma reflCongRed' {Γ l s A Al Ar x xl xr}
  (RA : [Γ ||-<l> A @ set])
  (wtyAl : [Γ |- Al @ set])
  (wtyAr : [Γ |- Ar @ set])
  (convtyAAl : [Γ |- A ≅ Al @ set])
  (convtyAAr : [Γ |- A ≅ Ar @ set])
  (Rxxl : [RA | _ ||- x ≅ xl : _ @ _])
  (Rxxr : [RA | _ ||- x ≅ xr : _ @ _])
  (RIA : [Γ ||-<l> tId s A x x @ s]) :
  [RIA | _ ||- tRefl s Al xl ≅ tRefl s Ar xr : _ @ _].
Proof. etransitivity; [symmetry|]; now eapply (reflCongRed0 RA), irrLR. Qed.

Lemma idElimPropCongRed {Γ l s A A' x x' P P' hr hr' y y' e e'}
  (RA : [Γ ||-<l> A ≅ A' @ set])
  (Rxx' : [RA | _ ||- x ≅ x' : _ @ _])
  (RIAxx : [Γ ||-<l> tId set A x x ≅ tId set A' x' x' @ set])
  (RP0 : [Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P @ s])
  (RP0' : [Γ ,, A' @ set ,, tId set A'⟨@wk1 Γ set A'⟩ x'⟨@wk1 Γ set A'⟩ (tRel 0) @ set |- P' @ s])
  (RPP0 : [Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P ≅ P' @ s])
  (RP : forall {y y' e e'}
    (Ryy' : [RA | _ ||- y ≅ y' : _ @ _])
    {RIAxy : [Γ ||-<l> tId set A x y ≅ tId set A' x' y' @ set]}
    (Ree' : [ RIAxy | _ ||- e ≅ e' : _ @ _]),
    [Γ ||-<l> P[e .: y..] ≅ P'[e' .: y'..] @ s])
  (Rrfl := (reflCongRed RA Rxx' RIAxx))
  (Rhrhr' : [RP Rxx' Rrfl | _ ||- hr ≅ hr' : _ @ _])
  (Ryy' : [RA | _ ||- y ≅ y' : _ @ _])
  (RIAxy : [Γ ||-<l> tId set A x y ≅ tId set A' x' y' @ set])
  (Ree' : [RIAxy | _ ||- e ≅ e' : _ @ _])
  (Pee' : IdPropEq (normRedId RIAxy) e e') :
  [RP Ryy' Ree' | _ ||- tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : _ @ _].
Proof.
  pose proof (RP _ _ _ _ Rxx' _ Rrfl).
  pose proof (RP _ _ _ _ Ryy' _ Ree').
  destruct Pee' as [B B' z z' ??????? xz xz' yz yz'|]; cbn in *; escape.
  - eapply redSubstTmEq; cycle 1.
    + eapply redtm_idElimRefl; tea.
      transitivity z; [|symmetry]; tea.
    + eapply redtm_idElimRefl; tea.
      1-4: eapply ty_conv; tea.
      1: transitivity A; tea; now symmetry.
      2: eapply convtm_conv; [transitivity x; tea; now symmetry|tea].
      eapply convtm_conv; [transitivity y; tea|tea].
      transitivity z; symmetry; tea.
      transitivity x; tea; now symmetry.
    + assert [RA | _ ||- x ≅ y' : _ @ _].
      1: transitivity y; tea; transitivity z; [|symmetry]; now eapply irrLR.
      eapply irrLRConv; tea.
      unshelve (etransitivity; [|symmetry]; eapply RP; cycle 3; tea).
      1: now eapply IdRed.
      now eapply reflCongRed0.
  - eapply reflectLR.
    + now eapply ty_IdElim.
    + eapply ty_conv; [|symmetry; tea].
      eapply ty_IdElim; tea.
      all: eapply ty_conv; tea.
    + eapply convneu_IdElim; tea.
      destruct r;  now cbn in *.
Qed.


Lemma idElimCongRed {Γ l s A A' x x' P P' hr hr' y y' e e'}
  (RA : [Γ ||-<l> A ≅ A' @ set])
  (Rxx' : [RA | _ ||- x ≅ x' : _ @ _])
  (RIAxx : [Γ ||-<l> tId set A x x ≅ tId set A' x' x' @ set])
  (RP0 : [Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P @ s])
  (RP0' : [Γ ,, A' @ set ,, tId set A'⟨@wk1 Γ set A'⟩ x'⟨@wk1 Γ set A'⟩ (tRel 0) @ set |- P' @ s])
  (RPP0 : [Γ ,, A @ set ,, tId set A⟨@wk1 Γ set A⟩ x⟨@wk1 Γ set A⟩ (tRel 0) @ set |- P ≅ P' @ s])
  (RP : forall {y y' e e'}
    (Ryy' : [RA | _ ||- y ≅ y' : _ @ _])
    {RIAxy : [Γ ||-<l> tId set A x y ≅ tId set A' x' y' @ set]}
    (Ree' : [ RIAxy | _ ||- e ≅ e' : _ @ _]),
    [Γ ||-<l> P[e .: y..] ≅ P'[e' .: y'..] @ s])
  (Rrfl := (reflCongRed RA Rxx' RIAxx))
  (Rhrhr' : [RP Rxx' Rrfl | _ ||- hr ≅ hr' : _ @ _])
  (Ryy' : [RA | _ ||- y ≅ y' : _ @ _])
  (RIAxy : [Γ ||-<l> tId set A x y ≅ tId set A' x' y' @ set])
  (Ree' : [RIAxy | _ ||- e ≅ e' : _ @ _]) :
  [RP Ryy' Ree' | _ ||- tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : _ @ _].
Proof.
  assert (nRee' : [LRId' (normRedId RIAxy) | Γ ||- e ≅ e' : _ @ _]) by now eapply irrLREq.
  pose proof (redTmFwd' nRee') as [].
  eapply redSubstTmEq.
  + eapply irrLRConv.
    2: unshelve (eapply idElimPropCongRed; cycle 4; [exact (nRee'.(IdRedTmEq.prop))| tea..]); tea.
    2: now eapply irrLR.
    etransitivity; [|symmetry]; eapply RP; cycle 1; [now eapply lrefl| tea..].
  + escape; eapply redtm_idElim; tea; eapply tmr_wf_red; exact (whredtmL nRee').(tmred_whnf_red).
  + escape; eapply redtm_idElim; tea.
    1,3: now eapply ty_conv.
    2: eapply redtm_conv; [eapply tmr_wf_red; exact (whredtmR nRee').(tmred_whnf_red)|].
    2: unfold IdRedTy.outTy; cbn; gtyping.
    eapply ty_conv; tea; eapply escapeEq, RP; tea.
Qed.


End IdRed.
