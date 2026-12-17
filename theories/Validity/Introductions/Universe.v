From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe.
From LogRel.Validity Require Import Validity Irrelevance Properties.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Universe.
Context `{GenericTypingProperties} {Γ Γ' : context}.

Lemma UValid (VΓ : [||-v Γ ≅ Γ' ]) : [Γ ||-v<one> U @ set | VΓ].
Proof.  unshelve econstructor; intros; now eapply LRU_, redUOneCtx. Defined.

Lemma PROPValid (VΓ : [||-v Γ ≅ Γ' ]) : [Γ ||-v<one> PROP @ set | VΓ].
Proof.  unshelve econstructor; intros; now eapply LRPROP_, redUOneCtx. Defined.

Lemma sortValid s (VΓ : [||-v Γ ≅ Γ' ]) : [Γ ||-v<one> tSort s @ set | VΓ].
Proof. destruct s; [apply UValid|apply PROPValid]. Defined.

Lemma univValid {A A' l s} l' {VΓ : [||-v Γ ≅ Γ']}
  {VU : [Γ ||-v<l> tSort s @ set | VΓ]}
  (VA : [Γ ||-v<l> A ≅ A' : tSort s | VΓ | VU]) :
  [Γ ||-v<l'> A ≅ A' @ s | VΓ].
Proof. constructor; intros ???? Vσ ; eapply UnivEq; exact (validTmExt VA _ Vσ). Qed.

End Universe.