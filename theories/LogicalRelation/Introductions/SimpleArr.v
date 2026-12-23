From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Poly Pi Application.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section SimpleArrow.
  Context `{GenericTypingProperties}.

  Lemma shiftPolyRed {Γ l sA sB A A' B B'} : [Γ ||-<l> A ≅ A' @ sA] -> [Γ ||-<l> B ≅ B' @ sB] -> PolyRed Γ l A A' B⟨↑⟩ B'⟨↑⟩ sA sB.
  Proof.
    intros; escape; unshelve econstructor.
    - intros; now eapply wkLR.
    - intros; rewrite 2!shift_subst_scons; now eapply wkLR.
  Qed.

  Lemma ArrRedTy0 {Γ l sA sB A A' B B'} : [Γ ||-<l> A ≅ A' @ sA] -> [Γ ||-<l> B ≅ B' @ sB] -> [Γ ||-Π<l> sarr A sA B ≅ sarr A' sA B' @ sA, sB].
  Proof.
    intros RA RB.
    eapply LRPiPoly0, shiftPolyRed; tea; escape; gtyping.
  Qed.

  Lemma ArrRedTy {Γ l sA sB A A' B B'} : [Γ ||-<l> A ≅ A' @ sA] -> [Γ ||-<l> B ≅ B' @ sB] -> [Γ ||-<l> sarr A sA B ≅ sarr A' sA B' @ sB].
  Proof. intros; eapply LRPi'; now eapply ArrRedTy0. Qed.

  Lemma polyRedArrExt {Γ l A A' B B' C C'} : PolyRed Γ l A A' B B' set set -> PolyRed Γ l A A' C C' set set -> PolyRed Γ l A A' (arr B C) (arr B' C') set set.
  Proof.
    intros [RA RB] [RA' RC]; unshelve econstructor; tea.
    now unshelve (intros; rewrite 2!subst_arr; eapply ArrRedTy; [eapply RB|eapply RC]; tea; now eapply irrLR).
  Qed.

  Lemma simple_appcongTerm {Γ t t' u u' sF sG F F' G G' l}
    {RF : [Γ ||-<l> F ≅ F' @ sF]}
    (RG : [Γ ||-<l> G ≅ G' @ sG])
    (RΠ : [Γ ||-<l> sarr F sF G ≅ sarr F' sF G' @ sG])
    (Rtt' : [Γ ||-<l> t ≅ t' : _ | RΠ])
    (Ruu' : [Γ ||-<l> u ≅ u' : F | RF ]) :
      [Γ ||-<l> tApp t u sF ≅ tApp t' u' sF : G | RG].
  Proof.
    unshelve (eapply irrLREq, appcongTerm; tea);
    erewrite !shift_subst1; tea; reflexivity.
  Qed.

End SimpleArrow.
