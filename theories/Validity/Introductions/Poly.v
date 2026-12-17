From Stdlib Require Import ssrbool.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Poly.
From LogRel.Validity Require Import Validity Irrelevance Properties Introductions.Universe.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Lemma eq_subst_1 F G Δ σ : G[up_term_term σ] = G[tRel 0 .: σ⟨ @wk1 Δ set F[σ] ⟩].
Proof.
  now bsimpl.
Qed.

Lemma eq_subst_2 G a ρ σ : G[up_term_term σ][a .: ρ >> tRel] = G[a .: σ⟨ρ⟩].
Proof.
  bsimpl ; now substify.
Qed.


Section PolyValidity.

  Context `{GenericTypingProperties}.

  Context {l Γ Γ' F F' G G'} (VΓ : [||-v Γ ≅ Γ'])
    (VF : [Γ ||-v< l > F ≅ F' @ set | VΓ ])
    (VG : [Γ ,, F @ set ||-v< l > G ≅ G' @ set | validSnoc VΓ VF]).

  Context {Δ σ σ'} (wfΔ : [ |-[ ta ] Δ]) (Vσ : [VΓ | Δ ||-v σ ≅ σ' : _ | wfΔ]).

  Lemma substPolyRed : PolyRed Δ l F[σ] F'[σ'] G[up_term_term σ] G'[up_term_term σ'] set set.
  Proof.
    opector.
    - intros; eapply wkLR; tea; now eapply validTyExt.
    - intros. rewrite 2!eq_subst_2.
      now unshelve now eapply validTyExt; tea; eapply consWkSubstEq.
  Qed.


  Lemma substParamRedTy {T}
    (wtyT : forall Γ A B, [Γ |- A @ set] -> [Γ,, A @ set |- B @ set] -> [Γ |- T A B @ set])
    (convT : forall Γ A A' B B', [Γ |- A @ set] -> [Γ |- A ≅ A' @ set] -> [Γ,, A @ set |- B ≅ B' @ set] -> [Γ |- T A B ≅ T A' B' @ set]) :
    ParamRedTy T Δ l (T F[σ] G[up_term_term σ]) (T F'[σ'] G'[up_term_term σ']) set set.
  Proof. apply mkParamRedTy; tea; apply substPolyRed. Qed.

End PolyValidity.


