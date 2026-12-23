From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.Validity Require Import Validity Irrelevance Properties Pi Application Lambda Var.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section SimpleArrValidity.

  Context `{GenericTypingProperties}.

  Lemma simpleArrValid {l Γ Γ' sF sG F F' G G'} (VΓ : [||-v Γ ≅ Γ'])
    (VF : [Γ ||-v< l > F ≅ F' @ sF | VΓ ])
    (VG : [Γ ||-v< l > G ≅ G' @ sG | VΓ]) :
    [Γ ||-v<l> sarr F sF G ≅ sarr F' sF G' @ sG | VΓ].
  Proof.
    unshelve eapply PiValid; tea.
    erewrite <-2!wk1_ren_on.
    now eapply wk1ValidTy.
  Qed.

  Lemma simple_appValid {Γ Γ' t t' u u' sF sG F F' G G' l}
    (VΓ : [||-v Γ ≅ Γ'])
    {VF : [Γ ||-v<l> F ≅ F' @ sF | VΓ]}
    (VG : [Γ ||-v<l> G ≅ G' @ sG | VΓ])
    (VΠ : [Γ ||-v<l> sarr F sF G ≅ sarr F' sF G' @ sG | VΓ])
    (Vt : [Γ ||-v<l> t ≅ t' : sarr F sF G | _ | VΠ])
    (Vu : [Γ ||-v<l> u ≅ u' : F | _ | VF]) :
    [Γ ||-v<l> tApp t u sF ≅ tApp t' u' sF : G| _ | VG].
  Proof.
    unshelve (eapply irrValidTmRfl;[|now eapply appcongValid]).
    1: now eapply irrValidTmRfl.
    now bsimpl.
  Qed.

End SimpleArrValidity.
