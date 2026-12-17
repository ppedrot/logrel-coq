From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.

Section UniverseReducibility.
  Context `{GenericTypingProperties}.

  Lemma redUOneCtx {Γ s} : [|- Γ] -> URedTy one Γ s (tSort s) (tSort s).
  Proof.
    intros ; econstructor; [easy| |]; eapply redtywf_refl; destruct s; gen_typing.
  Defined.

  Lemma redUOne {Γ l s s' A} : [Γ ||-<l> A @ s] -> URedTy one Γ s' (tSort s') (tSort s').
  Proof.
    intros ?%escape; eapply redUOneCtx; gen_typing.
  Defined.

  Lemma UnivEq'@{i j k l} {Γ A B l s} (rU : [ LogRel@{i j k l} l | Γ ||- tSort s ≅ tSort s @ set ]) (rA : [ LogRel@{i j k l} l | Γ ||- A ≅ B : tSort s | rU])
    : [ LogRel@{i j k l} zero | Γ ||- A ≅ B @ s].
  Proof.
    destruct s.
    - now assert [ LogRel@{i j k l} one | Γ ||- A ≅ B : U | LRU_@{i j k l} (redUOne rU)]
        as [??? hA%redTyRecFwd%cumLR]
      by (eapply irrLREqCum; tea; reflexivity).
    - now assert [ LogRel@{i j k l} one | Γ ||- A ≅ B : PROP | LRPROP_@{i j k l} (redUOne rU)]
        as [??? hA%redTyRecFwd%cumLR]
      by (eapply irrLREqCum; tea; reflexivity).
  Qed.

  Lemma UnivEq@{i j k l} {Γ A B l s} l' (rU : [ LogRel@{i j k l} l | Γ ||- tSort s ≅ tSort s @ set]) (rA : [ LogRel@{i j k l} l | Γ ||- A ≅ B : tSort s | rU])
    : [ LogRel@{i j k l} l' | Γ ||- A ≅ B @ s].
  Proof.
    destruct l'.
    - eapply (UnivEq' rU rA).
    - econstructor. eapply LR_embedding.
      + exact Oi.
      + apply (UnivEq' rU rA).
  Qed.

End UniverseReducibility.
