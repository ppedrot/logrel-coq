(** * LogRel.LogicalRelation.Introductions.Transport: reducibility of the eliminator of [tId prop]. *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe Id EqComplete.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Transport.

Context `{GenericTypingProperties}.
Context {SN : SNTypingProperties ta _ _ _ _ _}.

(** Transport computes as soon as the endpoints are convertible, without looking at the proof. *)
Lemma redtm_transport_conv {Γ A x P hr y e s} :
  [Γ |- A @ set] ->
  [Γ ,, A @ set |- P @ s] ->
  [Γ |- hr : P[x..] @ s] ->
  [Γ |- x ≅ y : A @ set] ->
  [Γ |- e : tId prop A x y @ prop] ->
  [Γ |- tTransport A x P hr y e ⤳* hr : P[y..] @ s].
Proof.
intros ??? Hxy ?.
destruct (snty_nf _ _ _ _ _ Hxy) as (x₀&y₀&[]&[]&?&?&Heq).
eapply (redtm_evaltransport (x' := x₀) (y' := y₀)); eauto.
Qed.

Context {SNC : SNCompleteTypingProperties ta _ _ _ _ _ _}.

(** There is no reducibility hypothesis on the proofs: they are irrelevant, so it is enough for them
  to be well-typed. The behaviour of transport is determined by the normal forms of the endpoints. *)
Lemma transportCongRed {Γ l s A A' x x' P P' hr hr' y y' e e'}
  (RA : [Γ ||-<l> A ≅ A' @ set])
  (Rxx' : [RA | _ ||- x ≅ x' : _ @ _])
  (WP : [Γ ,, A @ set |- P @ s])
  (WP' : [Γ ,, A' @ set |- P' @ s])
  (WPP' : [Γ ,, A @ set |- P ≅ P' @ s])
  (RP : forall {y y'} (Ryy' : [RA | _ ||- y ≅ y' : _ @ _]), [Γ ||-<l> P[y..] ≅ P'[y'..] @ s])
  (Rhrhr' : [RP Rxx' | _ ||- hr ≅ hr' : _ @ _])
  (Ryy' : [RA | _ ||- y ≅ y' : _ @ _])
  (We : [Γ |- e : tId prop A x y @ prop])
  (We' : [Γ |- e' : tId prop A' x' y' @ prop])
  (Wee' : [Γ |- e ≅ e' : tId prop A x y @ prop]) :
  [RP Ryy' | _ ||- tTransport A x P hr y e ≅ tTransport A' x' P' hr' y' e' : _ @ _].
Proof.
pose proof (RPx := RP _ _ Rxx').
pose proof (RPy := RP _ _ Ryy').
assert (Wxx' : [Γ |- x ≅ x' : A @ set]) by now escape.
assert (Wyy' : [Γ |- y ≅ y' : A @ set]) by now escape.
destruct (snty_nf _ _ _ _ _ Wxx') as (x₀&x₀'&Hx₀&Hx₀'&?&?&Hxx'); specialize (Hxx' eq_refl).
destruct (snty_nf _ _ _ _ _ Wyy') as (y₀&y₀'&Hy₀&Hy₀'&?&?&Hyy'); specialize (Hyy' eq_refl).
destruct (eqnf_dec x₀ y₀) as [Hxy|Hxy].
- (* The endpoints are convertible, hence reducibly so by completeness: both sides compute *)
  assert (Rxy : [RA | _ ||- x ≅ y : _ @ _]).
  { eapply red_eqnf_complete; tea; now eapply lrefl. }
  assert (Rxy' : [RA | _ ||- x ≅ y' : _ @ _]) by now etransitivity.
  pose proof (RPxy := RP _ _ Rxy').
  eapply redSubstTmEq.
  + eapply irrLRConv, Rhrhr'.
    etransitivity; [exact RPxy|now symmetry].
  + escape; eapply redtm_transport_conv; tea.
  + assert (Wx'y' : [Γ |- x' ≅ y' : A' @ set]).
    { escape; eapply convtm_conv; [|tea].
      etransitivity; [symmetry; exact Wxx'|tea]. }
    escape; eapply redtm_transport_conv; tea.
    now eapply ty_conv.
- (* The endpoints are distinct: both sides are stuck *)
  assert (Hxy' : ~ eqnf x₀' y₀').
  { intros Heq; apply Hxy; unfold eqnf in *; congruence. }
  destruct Hx₀, Hx₀', Hy₀, Hy₀'.
  escape.
  assert [Γ |- x ≅ x₀' : A @ set] by now etransitivity.
  assert [Γ |- y ≅ y₀' : A @ set] by now etransitivity.
  assert [Γ |- x' ≅ x₀' : A' @ set] by now eapply convtm_conv.
  assert [Γ |- y' ≅ y₀' : A' @ set] by now eapply convtm_conv.
  assert [Γ |- hr' : P'[x'..] @ s] by now eapply ty_conv.
  eapply (redSubstTmEq (ul := tTransport A x₀ P hr y₀ e) (ur := tTransport A' x₀' P' hr' y₀' e')).
  + eapply reflectLR.
    * eapply (ty_transport (x := x) (y := y)); tea.
    * eapply ty_conv; [|symmetry; tea].
      eapply (ty_transport (x := x') (y := y')); tea.
    * eapply (convneu_transport (x := x) (y := y)); tea.
  + eapply redtm_transport; tea.
  + eapply redtm_transport; tea.
Qed.

End Transport.
