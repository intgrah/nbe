namespace Stlc

inductive Ty where
  | base : Ty
  | arr : Ty → Ty → Ty

abbrev Ctx := List Ty

inductive Var : Ctx → Ty → Type where
  | vz : Var (A :: Γ) A
  | vs : Var Γ A → Var (B :: Γ) A

inductive Tm : Ctx → Ty → Type where
  | var : Var Γ A → Tm Γ A
  | arr_intro : Tm (A :: Γ) B → Tm Γ (.arr A B)
  | arr_elim : Tm Γ (.arr A B) → Tm Γ A → Tm Γ B

end Stlc
