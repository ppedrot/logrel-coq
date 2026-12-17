From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Poly Pi Application.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section SimpleArrow.
  Context `{GenericTypingProperties}.

  Lemma shiftPolyRed {Γ l A A' B B'} : [Γ ||-<l> A ≅ A' @ set] -> [Γ ||-<l> B ≅ B' @ set] -> PolyRed Γ l A A' B⟨↑⟩ B'⟨↑⟩ set set.
  Proof.
    intros; escape; unshelve econstructor.
    - intros; now eapply wkLR.
    - intros; rewrite 2!shift_subst_scons; now eapply wkLR.
  Qed.

  Lemma ArrRedTy0 {Γ l A A' B B'} : [Γ ||-<l> A ≅ A' @ set] -> [Γ ||-<l> B ≅ B' @ set] -> [Γ ||-Π<l> arr A B ≅ arr A' B' @ set, set].
  Proof.
    intros RA RB.
    eapply LRPiPoly0, shiftPolyRed; tea; escape; gtyping.
  Qed.

  Lemma ArrRedTy {Γ l A A' B B'} : [Γ ||-<l> A ≅ A' @ set] -> [Γ ||-<l> B ≅ B' @ set] -> [Γ ||-<l> arr A B ≅ arr A' B' @ set].
  Proof. intros; eapply LRPi'; now eapply ArrRedTy0. Qed.

  Lemma polyRedArrExt {Γ l A A' B B' C C'} : PolyRed Γ l A A' B B' set set -> PolyRed Γ l A A' C C' set set -> PolyRed Γ l A A' (arr B C) (arr B' C') set set.
  Proof.
    intros [RA RB] [RA' RC]; unshelve econstructor; tea.
    now unshelve (intros; rewrite 2!subst_arr; eapply ArrRedTy; [eapply RB|eapply RC]; tea; now eapply irrLR).
  Qed.

  Lemma simple_appcongTerm {Γ t t' u u' F F' G G' l}
    {RF : [Γ ||-<l> F ≅ F' @ set]}
    (RG : [Γ ||-<l> G ≅ G' @ set])
    (RΠ : [Γ ||-<l> arr F G ≅ arr F' G' @ set])
    (Rtt' : [Γ ||-<l> t ≅ t' : _ | RΠ])
    (Ruu' : [Γ ||-<l> u ≅ u' : F | RF ]) :
      [Γ ||-<l> tApp t u set ≅ tApp t' u' set : G | RG].
  Proof.
    unshelve (eapply irrLREq, appcongTerm; tea);
    erewrite !shift_subst1; tea; reflexivity.
  Qed.

End SimpleArrow.
