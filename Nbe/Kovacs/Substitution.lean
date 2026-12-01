import Nbe.Kovacs.Embedding
namespace Stlc

inductive Sub (Γ : Ctx) : Ctx → Type where
  | nil : Sub Γ []
  | cons : Sub Γ Δ → Tm Γ A → Sub Γ (A :: Δ)

def Sub.soe : Sub Δ Ξ → OPE Γ Δ → Sub Γ Ξ
  | .nil, _ => .nil
  | .cons σ t, δ => .cons (σ.soe δ) (t.ope δ)

def Sub.eos : OPE Δ Ξ → Sub Γ Δ → Sub Γ Ξ
  | .nil, δ => δ
  | .drop σ, .cons δ _ => Sub.eos σ δ
  | .keep σ, .cons δ t => .cons (Sub.eos σ δ) t

def Sub.drop (σ : Sub Γ Δ) : Sub (A :: Γ) Δ := σ.soe .wk
def Sub.keep (σ : Sub Γ Δ) : Sub (A :: Γ) (A :: Δ) := .cons σ.drop (.var .vz)

def OPE.toSub : OPE Γ Δ → Sub Γ Δ
  | .nil => .nil
  | .drop σ => (OPE.toSub σ).drop
  | .keep σ => (OPE.toSub σ).keep

def Var.sub : Sub Γ Δ → Var Δ A → Tm Γ A
  | .cons _ t, .vz => t
  | .cons σ _, .vs v => Var.sub σ v

def Tm.sub (σ : Sub Γ Δ) : Tm Δ A → Tm Γ A
  | .var v => Var.sub σ v
  | .arr_intro t => .arr_intro (Tm.sub σ.keep t)
  | .arr_elim f a => .arr_elim (Tm.sub σ f) (Tm.sub σ a)

def Sub.id : {Γ : Ctx} → Sub Γ Γ
  | [] => .nil
  | _ :: _ => Sub.id.keep

def Sub.comp : Sub Δ Ξ → Sub Γ Δ → Sub Γ Ξ
  | .nil, _ => .nil
  | .cons σ t, δ => .cons (σ.comp δ) (Tm.sub δ t)

theorem Sub.soe_soe (σ : Sub Ξ Ω) (δ : OPE Δ Ξ) (ν : OPE Γ Δ) :
    (σ.soe δ).soe ν = σ.soe (δ.comp ν) := by
  induction σ with
  | nil => rfl
  | cons σ t ih => exact congr (congrArg Sub.cons ih) (Tm.ope_comp δ ν t).symm

theorem Sub.eos_soe (σ : OPE Ξ Ω) (δ : Sub Δ Ξ) (ν : OPE Γ Δ) :
    (Sub.eos σ δ).soe ν = Sub.eos σ (δ.soe ν) := by
  induction σ with
  | nil => rfl
  | drop σ ih => match δ with | .cons δ _ => exact ih δ
  | keep σ ih => match δ with | .cons δ t => exact congrArg (Sub.cons · (t.ope ν)) (ih δ)

@[simp] theorem Sub.eos_id (σ : Sub Γ Δ) : Sub.eos .id σ = σ := by
  induction σ with
  | nil => rfl
  | cons σ _ ih => exact congrArg (Sub.cons · _) ih

theorem Sub.id_soe : (σ : OPE Γ Δ) → Sub.id.soe σ = σ.toSub
  | .nil => rfl
  | @OPE.drop _ _ A σ => by
    simp only [OPE.toSub, Sub.drop]
    have h := (Sub.soe_soe Sub.id σ (@OPE.wk A _)).symm
    simp only [OPE.comp, OPE.comp_id] at h
    rw [h, Sub.id_soe σ]
  | @OPE.keep _ _ A σ => by
    simp only [OPE.toSub, Sub.keep, Sub.drop]
    show Sub.cons ((Sub.id.soe (@OPE.wk A _)).soe (.keep σ)) (.var .vz) =
         Sub.cons (σ.toSub.soe (@OPE.wk A _)) (.var .vz)
    congr 1
    have h1 := Sub.soe_soe Sub.id (@OPE.wk A _) (.keep σ)
    simp only [OPE.comp, OPE.id_comp] at h1
    have h2 := (Sub.soe_soe Sub.id σ (@OPE.wk A _)).symm
    simp only [OPE.comp, OPE.comp_id] at h2
    rw [h1, h2, Sub.id_soe σ]

theorem Sub.eos_id_right : (σ : OPE Γ Δ) → Sub.eos σ Sub.id = σ.toSub
  | .nil => rfl
  | @OPE.drop _ _ A σ => by
    simp only [OPE.toSub, Sub.drop]
    show Sub.eos σ (Sub.id.soe (@OPE.wk A _)) = σ.toSub.soe (@OPE.wk A _)
    rw [← Sub.eos_soe σ Sub.id (@OPE.wk A _), Sub.eos_id_right σ]
  | @OPE.keep _ _ A σ => by
    simp only [OPE.toSub, Sub.keep, Sub.drop]
    show Sub.cons (Sub.eos σ (Sub.id.soe (@OPE.wk A _))) (.var .vz) =
         Sub.cons (σ.toSub.soe (@OPE.wk A _)) (.var .vz)
    congr 1
    rw [← Sub.eos_soe σ Sub.id (@OPE.wk A _), Sub.eos_id_right σ]

theorem Var.sub_eos : (σ : OPE Δ Ξ) → (δ : Sub Γ Δ) → (v : Var Ξ A) →
    Var.sub (Sub.eos σ δ) v = Var.sub δ (Var.ope σ v)
  | .nil, _, v => nomatch v
  | .drop σ, .cons δ _, v => Var.sub_eos σ δ v
  | .keep _, .cons _ _, .vz => rfl
  | .keep σ, .cons δ _, .vs v => Var.sub_eos σ δ v

theorem Tm.sub_eos (σ : OPE Δ Ξ) (δ : Sub Γ Δ) : (t : Tm Ξ A) →
    Tm.sub (Sub.eos σ δ) t = Tm.sub δ (Tm.ope σ t)
  | .var v => Var.sub_eos σ δ v
  | .arr_intro t => by
    simp only [sub, ope]; congr 1
    rw [show (Sub.eos σ δ).keep = Sub.eos (.keep σ) δ.keep from by
      simp only [Sub.keep, Sub.drop, Sub.eos]
      exact congrArg (Sub.cons · (.var .vz)) (Sub.eos_soe σ δ .wk)]
    exact Tm.sub_eos (.keep σ) δ.keep t
  | .arr_elim f a =>
    by simp only [sub]; congr 1; exact Tm.sub_eos σ δ f; exact Tm.sub_eos σ δ a

theorem Var.sub_soe : (σ : Sub Δ Ξ) → (δ : OPE Γ Δ) → (v : Var Ξ A) →
    Var.sub (σ.soe δ) v = Tm.ope δ (Var.sub σ v)
  | .cons _ _, _, .vz => rfl
  | .cons σ _, δ, .vs v => Var.sub_soe σ δ v

theorem Tm.sub_soe (σ : Sub Δ Ξ) (δ : OPE Γ Δ) : (t : Tm Ξ A) →
    Tm.sub (σ.soe δ) t = Tm.ope δ (Tm.sub σ t)
  | .var v => Var.sub_soe σ δ v
  | .arr_intro t => by
    simp only [sub, ope]; congr 1
    rw [show (σ.soe δ).keep = σ.keep.soe (.keep δ) from by
      simp only [Sub.keep, Sub.drop, Sub.soe, Tm.ope, Var.ope]
      congr 1; rw [Sub.soe_soe, Sub.soe_soe]; congr 1
      change OPE.drop (δ.comp .id) = OPE.drop (OPE.id.comp δ)
      rw [OPE.comp_id, OPE.id_comp]]
    exact Tm.sub_soe σ.keep (.keep δ) t
  | .arr_elim f a =>
    by simp only [sub]; congr 1; exact Tm.sub_soe σ δ f; exact Tm.sub_soe σ δ a

theorem Sub.soe_comp (σ : Sub Ξ Ω) (δ : OPE Δ Ξ) (ν : Sub Γ Δ) :
    (σ.soe δ).comp ν = σ.comp (Sub.eos δ ν) := by
  induction σ with
  | nil => rfl
  | cons σ t ih => exact congr (congrArg Sub.cons ih) (Tm.sub_eos δ ν t).symm

theorem Sub.comp_soe (σ : Sub Ξ Ω) (δ : Sub Δ Ξ) (ν : OPE Γ Δ) :
    (σ.comp δ).soe ν = σ.comp (δ.soe ν) := by
  induction σ with
  | nil => rfl
  | cons σ t ih => exact congr (congrArg Sub.cons ih) (Tm.sub_soe δ ν t).symm

theorem Var.sub_comp : (σ : Sub Δ Ξ) → (δ : Sub Γ Δ) → (v : Var Ξ A) →
    Var.sub (σ.comp δ) v = Tm.sub δ (Var.sub σ v)
  | .cons _ _, _, .vz => rfl
  | .cons σ _, δ, .vs v => Var.sub_comp σ δ v

theorem Tm.sub_comp (σ : Sub Δ Ξ) (δ : Sub Γ Δ) : (t : Tm Ξ A) →
    Tm.sub (σ.comp δ) t = Tm.sub δ (Tm.sub σ t)
  | .var v => Var.sub_comp σ δ v
  | .arr_intro t => by
    simp only [sub]; congr 1
    rw [show (σ.comp δ).keep = σ.keep.comp δ.keep from by
      simp only [Sub.keep, Sub.drop, Sub.comp, Tm.sub, Var.sub]
      congr 1; rw [Sub.comp_soe, Sub.soe_comp]
      change σ.comp (δ.soe .wk) = σ.comp (Sub.eos OPE.id (δ.soe .wk))
      rw [Sub.eos_id]]
    exact Tm.sub_comp σ.keep δ.keep t
  | .arr_elim f a =>
    by simp only [sub]; congr 1; exact Tm.sub_comp σ δ f; exact Tm.sub_comp σ δ a

theorem Var.sub_id : (v : Var Γ A) → Var.sub .id v = .var v
  | .vz => rfl
  | .vs v => by
    show Var.sub (Sub.id.soe .wk) v = _
    rw [Var.sub_soe, Var.sub_id]; simp [Tm.ope, Var.ope]

@[simp] theorem Tm.sub_id : (t : Tm Γ A) → Tm.sub .id t = t
  | .var v => Var.sub_id v
  | .arr_intro t => congrArg Tm.arr_intro (Tm.sub_id t)
  | .arr_elim f a => by simp only [sub]; congr 1; exact Tm.sub_id f; exact Tm.sub_id a

theorem Sub.comp_id (σ : Sub Γ Δ) : σ.comp .id = σ := by
  induction σ with
  | nil => rfl
  | cons σ t ih => simp only [Sub.comp]; rw [ih]; simp [Tm.sub_id]

theorem Sub.id_comp (σ : Sub Γ Δ) : Sub.id.comp σ = σ := by
  induction σ with
  | nil => rfl
  | cons σ t ih =>
    show Sub.cons ((Sub.id.soe .wk).comp (Sub.cons σ t)) t = Sub.cons σ t
    congr 1
    rw [Sub.soe_comp]
    show Sub.id.comp (Sub.eos OPE.id σ) = σ
    rw [Sub.eos_id]
    exact ih

theorem Sub.comp_assoc (σ : Sub Ξ Ω) (δ : Sub Δ Ξ) (ν : Sub Γ Δ) :
    (σ.comp δ).comp ν = σ.comp (δ.comp ν) := by
  induction σ with
  | nil => rfl
  | cons σ t ih => exact congr (congrArg Sub.cons ih) (Tm.sub_comp δ ν t).symm

end Stlc
