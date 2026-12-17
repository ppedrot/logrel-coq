From Stdlib Require Import ssrbool.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section PolyValidity.

  Context `{GenericTypingProperties}.

  Lemma mkParamRedTy {T sdom scod}
    (wtyT : forall Γ A B, [Γ |- A @ sdom] -> [Γ,, A @ sdom |- B @ scod] -> [Γ |- T A B @ scod])
    (convT : forall Γ A A' B B', [Γ |- A @ sdom] -> [Γ |- A ≅ A' @ sdom] -> [Γ,, A @ sdom |- B ≅ B' @ scod] -> [Γ |- T A B ≅ T A' B' @ scod])
    {Γ l A A' B B'} (wfΓ : [|-Γ]) (PA : PolyRed Γ l A A' B B' sdom scod) :
    ParamRedTy T Γ l (T A B) (T A' B') sdom scod.
  Proof.
    pose proof (instKripke wfΓ PA.(PolyRed.shpRed)).
    pose proof (instKripkeFam wfΓ PA.(PolyRed.posRed)).
    pose proof (instKripkeFamConv wfΓ PA.(PolyRed.posRed)).
    escape.
    exists A A' B B'; tea.
    1,2: econstructor; tea; eapply redtywf_refl; eauto.
    eauto.
  Defined.

End PolyValidity.
