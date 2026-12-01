import Nbe.Kovacs.Embedding
namespace Stlc

mutual
inductive Nf : Ctx → Ty → Type where
  | ne : Neutral Γ .base → Nf Γ .base
  | arr_intro : Nf (A :: Γ) B → Nf Γ (.arr A B)

inductive Neutral : Ctx → Ty → Type where
  | var : Var Γ A → Neutral Γ A
  | arr_elim : Neutral Γ (.arr A B) → Nf Γ A → Neutral Γ B
end

mutual
def Nf.ope (σ : OPE Γ Δ) : Nf Δ A → Nf Γ A
  | .ne n => .ne (Neutral.ope σ n)
  | .arr_intro t => .arr_intro (Nf.ope (.keep σ) t)

def Neutral.ope (σ : OPE Γ Δ) : Neutral Δ A → Neutral Γ A
  | .var v => .var (Var.ope σ v)
  | .arr_elim f a => .arr_elim (Neutral.ope σ f) (Nf.ope σ a)
end

mutual
theorem Nf.ope_comp (σ : OPE Δ Ξ) (δ : OPE Γ Δ) (t : Nf Ξ A) :
    Nf.ope (σ.comp δ) t = Nf.ope δ (Nf.ope σ t) := by
  match t with
  | .ne n => exact congrArg Nf.ne (Neutral.ope_comp σ δ n)
  | .arr_intro t => exact congrArg Nf.arr_intro (Nf.ope_comp (.keep σ) (.keep δ) t)

theorem Neutral.ope_comp (σ : OPE Δ Ξ) (δ : OPE Γ Δ) (t : Neutral Ξ A) :
    Neutral.ope (σ.comp δ) t = Neutral.ope δ (Neutral.ope σ t) := by
  match t with
  | .var v => exact congrArg Neutral.var (Var.ope_comp σ δ v)
  | .arr_elim f a =>
    exact congr (congrArg Neutral.arr_elim (Neutral.ope_comp σ δ f)) (Nf.ope_comp σ δ a)
end

mutual
@[simp] theorem Nf.ope_id (t : Nf Γ A) : Nf.ope .id t = t := by
  match t with
  | .ne n => exact congrArg Nf.ne (Neutral.ope_id n)
  | .arr_intro t => exact congrArg Nf.arr_intro (Nf.ope_id t)

@[simp] theorem Neutral.ope_id (t : Neutral Γ A) : Neutral.ope .id t = t := by
  match t with
  | .var v => exact congrArg Neutral.var (Var.ope_id v)
  | .arr_elim f a =>
    exact congr (congrArg Neutral.arr_elim (Neutral.ope_id f)) (Nf.ope_id a)
end

mutual
def Nf.toTm : Nf Γ A → Tm Γ A
  | .ne n => n.toTm
  | .arr_intro t => .arr_intro t.toTm

def Neutral.toTm : Neutral Γ A → Tm Γ A
  | .var v => .var v
  | .arr_elim f a => .arr_elim f.toTm a.toTm
end

mutual
theorem Neutral.toTm_ope_nat (σ : OPE Δ Γ) (n : Neutral Γ A) :
    (Neutral.ope σ n).toTm = Tm.ope σ n.toTm := by
  match n with
  | .var _ => rfl
  | .arr_elim f a =>
    exact congr (congrArg Tm.arr_elim (Neutral.toTm_ope_nat σ f)) (Nf.toTm_ope_nat σ a)

theorem Nf.toTm_ope_nat (σ : OPE Δ Γ) (n : Nf Γ A) :
    (Nf.ope σ n).toTm = Tm.ope σ n.toTm := by
  match n with
  | .ne n => exact Neutral.toTm_ope_nat σ n
  | .arr_intro t => exact congrArg Tm.arr_intro (Nf.toTm_ope_nat (.keep σ) t)
end

end Stlc
