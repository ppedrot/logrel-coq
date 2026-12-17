From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import  Properties Introductions.Application.
From LogRel.Validity Require Import Validity Irrelevance Properties Pi ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Application.
Context `{GenericTypingProperties}.

Set Printing Universes.

Lemma appcongValid {Γ Γ' F F' sF G G' sG t u a b l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VΠFG : [Γ ||-v<l> tProd F sF G ≅ tProd F' sF G' @ sG | VΓ]}
  (Vtu : [Γ ||-v<l> t ≅ u : tProd F sF G | VΓ | VΠFG])
  (Vab : [Γ ||-v<l> a ≅ b : F | VΓ | _])
  (VGa := substSΠ VΠFG Vab) :
  [Γ ||-v<l> tApp t a sF ≅ tApp u b sF : G[a..] | VΓ | VGa].
Proof.
  constructor; intros; instValid Vσσ'; cbn.
  unshelve eapply irrLREq; cycle -1.
  1: eapply (appcongTerm RVΠFG RVtu RVab).
  all: refold; now rewrite <-!singleSubstComm'.
Qed.

Lemma appcongValid' {Γ Γ' F F' sF G G' sG C C' t u a b l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VΠFG : [Γ ||-v<l> tProd F sF G ≅ tProd F' sF G' @ sG | VΓ]}
  (Vtu : [Γ ||-v<l> t ≅ u : tProd F sF G | VΓ | VΠFG])
  (Vab : [Γ ||-v<l> a ≅ b : F | VΓ | validΠdom VΠFG])
  (VC : [Γ ||-v<l> C ≅ C' @ sG | VΓ])
  (eqC : C = G[a..]):
  [Γ ||-v<l> tApp t a sF ≅ tApp u b sF : C | VΓ | VC].
Proof.
  eapply irrValidTm, appcongValid; tea.
  rewrite <-eqC; irrValid.
  Unshelve. all: irrValid.
Qed.

Lemma appValid {Γ F sF G sG t u l}
  {VΓ : [||-v Γ]}
  (* {VF : [Γ ||-v<l> F | VΓ]} *)
  {VΠFG : [Γ ||-v<l> tProd F sF G @ sG | VΓ]}
  (Vt : [Γ ||-v<l> t : tProd F sF G | VΓ | VΠFG])
  (Vu : [Γ ||-v<l> u : F | VΓ | _])
  (VGu := substSΠ VΠFG Vu) :
  [Γ ||-v<l> tApp t u sF : G[u..] | VΓ | VGu].
Proof.
  eapply lrefl, appcongValid; tea.
Qed.


End Application.
