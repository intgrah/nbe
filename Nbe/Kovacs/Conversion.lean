import Nbe.Kovacs.Substitution
import Nbe.Kovacs.NormalForm
namespace Stlc

inductive Conv : Tm Γ A → Tm Γ A → Prop where
  | η : (t : Tm Γ (.arr A B)) →
      Conv t (.arr_intro (.arr_elim (t.ope .wk) (.var .vz)))
  | β : (t : Tm (A :: Γ) B) → (t' : Tm Γ A) →
      Conv (.arr_elim (.arr_intro t) t') (Tm.sub (.cons .id t') t)
  | arr_intro : Conv t t' → Conv (.arr_intro t) (.arr_intro t')
  | arr_elim : Conv f f' → Conv a a' → Conv (.arr_elim f a) (.arr_elim f' a')
  | refl : Conv t t
  | symm : Conv t t' → Conv t' t
  | trans : Conv t t' → Conv t' t'' → Conv t t''

theorem Conv.ope (σ : OPE Δ Γ) (h : Conv t t') : Conv (Tm.ope σ t) (Tm.ope σ t') := by
  induction h generalizing Δ with
  | arr_intro _ ih => exact .arr_intro (ih (.keep σ))
  | arr_elim _ _ ihf iha => exact .arr_elim (ihf σ) (iha σ)
  | refl => exact .refl
  | symm _ ih => exact .symm (ih σ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ σ) (ih₂ σ)
  | @η _ A _ t =>
    simp only [Tm.ope]
    have key : Tm.ope (@OPE.wk A _) (Tm.ope σ t) =
               Tm.ope (.keep σ) (Tm.ope (@OPE.wk A _) t) := by
      rw [← Tm.ope_comp, ← Tm.ope_comp]; congr 1
      show OPE.drop (σ.comp OPE.id) = OPE.drop (OPE.id.comp σ)
      rw [OPE.comp_id, OPE.id_comp]
    rw [← key]; exact .η (Tm.ope σ t)
  | @β _ A _ t t' =>
    simp only [Tm.ope]
    suffices h : Tm.sub (Sub.cons Sub.id (Tm.ope σ t')) (Tm.ope (.keep σ) t) =
                 Tm.ope σ (Tm.sub (Sub.cons Sub.id t') t) by
      rw [← h]; exact .β _ _
    rw [← Tm.sub_eos (.keep σ) (Sub.cons Sub.id (Tm.ope σ t')) t,
        ← Tm.sub_soe (Sub.cons Sub.id t') σ t]
    congr 1
    show Sub.cons (Sub.eos σ Sub.id) (Tm.ope σ t') =
         Sub.cons (Sub.id.soe σ) (Tm.ope σ t')
    rw [Sub.eos_id_right, Sub.id_soe]

end Stlc
