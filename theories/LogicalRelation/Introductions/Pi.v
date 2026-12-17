From Stdlib Require Import ssrbool.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Poly.

Set Universe Polymorphism.

Section PolyRedPi.
  Context `{GenericTypingProperties}.

  Lemma LRPiPoly0 {Γ l A A' B B' sdom scod} (wfΓ : [|- Γ]) (PAB : PolyRed Γ l A A' B B' sdom scod) : [Γ ||-Π<l> tProd A sdom B ≅ tProd A' sdom B' @ sdom, scod].
  Proof.
    eapply (mkParamRedTy (T:=fun dom cod => tProd dom sdom cod)); tea; intros; gtyping.
  Defined.

  Definition LRPiPoly {Γ l A A' B B' sdom scod} (wfΓ : [|- Γ]) (PAB : PolyRed Γ l A A' B B' sdom scod) :
    [Γ ||-<l> tProd A sdom B ≅ tProd A' sdom B' @ scod] :=
    LRPi' (LRPiPoly0 wfΓ PAB).

End PolyRedPi.
