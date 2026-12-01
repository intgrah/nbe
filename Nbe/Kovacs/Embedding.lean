import Nbe.Kovacs.Syntax
namespace Stlc

inductive OPE : Ctx → Ctx → Type where
  | nil : OPE [] []
  | drop : OPE Γ Δ → OPE (A :: Γ) Δ
  | keep : OPE Γ Δ → OPE (A :: Γ) (A :: Δ)

def OPE.id : {Γ : Ctx} → OPE Γ Γ
  | [] => .nil
  | _ :: _ => .keep .id

abbrev OPE.wk : OPE (A :: Γ) Γ := .drop .id

def OPE.comp : OPE Δ Ξ → OPE Γ Δ → OPE Γ Ξ
  | σ, .nil => σ
  | σ, .drop δ => .drop (σ.comp δ)
  | .drop σ, .keep δ => .drop (σ.comp δ)
  | .keep σ, .keep δ => .keep (σ.comp δ)

@[simp] theorem OPE.id_comp : (σ : OPE Γ Δ) → OPE.id.comp σ = σ
  | .nil => rfl
  | .drop σ => congrArg OPE.drop (OPE.id_comp σ)
  | .keep σ => congrArg OPE.keep (OPE.id_comp σ)

@[simp] theorem OPE.comp_id : (σ : OPE Γ Δ) → σ.comp .id = σ
  | .nil => rfl
  | .drop σ => congrArg OPE.drop (OPE.comp_id σ)
  | .keep σ => congrArg OPE.keep (OPE.comp_id σ)

theorem OPE.comp_assoc : (σ : OPE Ξ Ω) → (δ : OPE Δ Ξ) → (ν : OPE Γ Δ) →
    (σ.comp δ).comp ν = σ.comp (δ.comp ν)
  | _, _, .nil => rfl
  | σ, δ, .drop ν => congrArg OPE.drop (OPE.comp_assoc σ δ ν)
  | σ, .drop δ, .keep ν => congrArg OPE.drop (OPE.comp_assoc σ δ ν)
  | .drop σ, .keep δ, .keep ν => congrArg OPE.drop (OPE.comp_assoc σ δ ν)
  | .keep σ, .keep δ, .keep ν => congrArg OPE.keep (OPE.comp_assoc σ δ ν)

def Var.ope : OPE Γ Δ → Var Δ A → Var Γ A
  | .drop σ, v => .vs (Var.ope σ v)
  | .keep _, .vz => .vz
  | .keep σ, .vs v => .vs (Var.ope σ v)

@[simp] theorem Var.ope_id : (v : Var Γ A) → Var.ope .id v = v
  | .vz => rfl
  | .vs v => congrArg Var.vs (Var.ope_id v)

theorem Var.ope_comp : (σ : OPE Δ Ξ) → (δ : OPE Γ Δ) → (v : Var Ξ A) →
    Var.ope (σ.comp δ) v = Var.ope δ (Var.ope σ v)
  | .nil, .nil, v => nomatch v
  | σ, .drop δ, v => congrArg Var.vs (Var.ope_comp σ δ v)
  | .drop σ, .keep δ, v => congrArg Var.vs (Var.ope_comp σ δ v)
  | .keep _, .keep _, .vz => rfl
  | .keep σ, .keep δ, .vs v => congrArg Var.vs (Var.ope_comp σ δ v)

def Tm.ope (σ : OPE Γ Δ) : Tm Δ A → Tm Γ A
  | .var v => .var (Var.ope σ v)
  | .arr_intro t => .arr_intro (Tm.ope (.keep σ) t)
  | .arr_elim f a => .arr_elim (Tm.ope σ f) (Tm.ope σ a)

@[simp] theorem Tm.ope_id : (t : Tm Γ A) → Tm.ope .id t = t
  | .var v => congrArg Tm.var (Var.ope_id v)
  | .arr_intro t => congrArg Tm.arr_intro (Tm.ope_id t)
  | .arr_elim f a => congr (congrArg Tm.arr_elim (Tm.ope_id f)) (Tm.ope_id a)

theorem Tm.ope_comp (σ : OPE Δ Ξ) (δ : OPE Γ Δ) : (t : Tm Ξ A) →
    Tm.ope (σ.comp δ) t = Tm.ope δ (Tm.ope σ t)
  | .var v => congrArg Tm.var (Var.ope_comp σ δ v)
  | .arr_intro t => congrArg Tm.arr_intro (Tm.ope_comp (.keep σ) (.keep δ) t)
  | .arr_elim f a => congr (congrArg Tm.arr_elim (Tm.ope_comp σ δ f)) (Tm.ope_comp σ δ a)

end Stlc
