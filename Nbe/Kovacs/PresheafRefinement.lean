import Nbe.Kovacs.Normalization
import Nbe.Kovacs.Substitution
namespace Stlc

@[simp] theorem Ty.Sem.ope_id : {A : Ty} → (s : A.Sem Γ) → Ty.Sem.ope OPE.id s = s
  | .base, n => Nf.ope_id n
  | .arr .., f => by
    funext Δ δ a; show f (OPE.id.comp δ) a = f δ a; rw [OPE.id_comp]

theorem Ty.Sem.ope_comp : {A : Ty} → (σ : OPE Δ Ξ) → (δ : OPE Γ Δ) →
    (s : A.Sem Ξ) → Ty.Sem.ope (σ.comp δ) s = Ty.Sem.ope δ (Ty.Sem.ope σ s)
  | .base, σ, δ, n => Nf.ope_comp σ δ n
  | .arr .., σ, δ, f => by
    funext Ω ν a; show f ((σ.comp δ).comp ν) a = f (σ.comp (δ.comp ν)) a
    rw [OPE.comp_assoc]

@[simp] theorem Env.ope_id : (env : Env Γ Δ) → Env.ope .id env = env
  | .nil => rfl
  | .cons env a => congr (congrArg Env.cons (Env.ope_id env)) (Ty.Sem.ope_id a)

theorem Env.ope_comp (σ : OPE Δ Ξ) (δ : OPE Γ Δ) : (env : Env Ω Ξ) →
    Env.ope (σ.comp δ) env = Env.ope δ (Env.ope σ env)
  | .nil => rfl
  | .cons env a =>
    congr (congrArg Env.cons (Env.ope_comp σ δ env)) (Ty.Sem.ope_comp σ δ a)

theorem Var.eval_nat (v : Var Γ A) (σ : OPE Δ Ξ) (env : Env Γ Ξ) :
    v.eval (env.ope σ) = Ty.Sem.ope σ (v.eval env) := by
  match v, env with
  | .vz, .cons _ _ => rfl
  | .vs v, .cons env _ => exact Var.eval_nat v σ env

def Ty.Sem.Psh : {A : Ty} → A.Sem Γ → Prop
  | .base, _ => True
  | .arr A B, f =>
    ∀ {Δ : Ctx} (σ : OPE Δ Γ) {a : A.Sem Δ}, @Ty.Sem.Psh Δ A a →
      (∀ {Ω : Ctx} (δ : OPE Ω Δ),
        f (σ.comp δ) (Ty.Sem.ope δ a) = Ty.Sem.ope δ (f σ a))
      ∧ @Ty.Sem.Psh Δ B (f σ a)

theorem Ty.Sem.Psh.ope : {A : Ty} → (σ : OPE Δ Γ) →
    {s : A.Sem Γ} → @Ty.Sem.Psh Γ A s → @Ty.Sem.Psh Δ A (Ty.Sem.ope σ s)
  | .base, _, _, _ => trivial
  | .arr .., σ, _, hf => fun δ {a} ha =>
    have h := hf (σ.comp δ) ha
    And.intro
      (fun ν => by dsimp only [Ty.Sem.ope]; rw [← OPE.comp_assoc]; exact h.1 ν)
      h.2

inductive Env.Psh : Env Γ Δ → Prop where
  | nil : Env.Psh .nil
  | cons {A : Ty} {e : Env Γ Δ} {s : A.Sem Δ} :
      Env.Psh e → @Ty.Sem.Psh Δ A s → Env.Psh (.cons e s)

theorem Env.Psh.ope (σ : OPE Δ Γ) : {e : Env Ξ Γ} → Env.Psh e →
    Env.Psh (e.ope σ)
  | .nil, .nil => .nil
  | .cons .., .cons he ha => .cons (Env.Psh.ope σ he) (Ty.Sem.Psh.ope σ ha)

theorem Var.eval_psh : (v : Var Γ A) → {e : Env Γ Δ} → Env.Psh e →
    @Ty.Sem.Psh Δ A (v.eval e)
  | .vz, _, .cons _ ha => ha
  | .vs v, _, .cons he _ => Var.eval_psh v he

mutual
theorem Tm.eval_psh : (t : Tm Γ A) → (e : Env Γ Δ) → Env.Psh e →
    @Ty.Sem.Psh Δ A (t.eval e)
  | .var v, _, he => Var.eval_psh v he
  | .arr_intro t, e, he => fun σ {a} ha =>
    And.intro
      (fun δ => by
        show Tm.eval t (.cons (Env.ope (σ.comp δ) e) (Ty.Sem.ope δ a)) =
             Ty.Sem.ope δ (Tm.eval t (.cons (Env.ope σ e) a))
        rw [Env.ope_comp]
        exact Tm.eval_nat t δ (.cons (Env.ope σ e) a)
          (Env.Psh.cons (he.ope σ) ha))
      (Tm.eval_psh t (.cons (Env.ope σ e) a) (Env.Psh.cons (he.ope σ) ha))
  | .arr_elim f a, e, he => by
    have hf : @Ty.Sem.Psh Δ (.arr _ _) (f.eval e) := Tm.eval_psh f e he
    have ha := Tm.eval_psh a e he
    exact (hf .id ha).2

theorem Tm.eval_nat : (t : Tm Γ A) → (σ : OPE Δ Ξ) →
    (e : Env Γ Ξ) → Env.Psh e →
    t.eval (e.ope σ) = Ty.Sem.ope σ (t.eval e)
  | .var v, σ, e, _ => Var.eval_nat v σ e
  | .arr_intro t, σ, e, _ => by
    funext Ω δ a
    show Tm.eval t (.cons (Env.ope δ (Env.ope σ e)) a) =
         Tm.eval t (.cons (Env.ope (σ.comp δ) e) a)
    rw [Env.ope_comp]
  | .arr_elim f a, σ, e, he => by
    dsimp only [Tm.eval]
    rw [Tm.eval_nat f σ e he, Tm.eval_nat a σ e he]
    dsimp only [Ty.Sem.ope]
    rw [OPE.comp_id]
    have hf : @Ty.Sem.Psh _ (.arr _ _) (f.eval e) := Tm.eval_psh f e he
    have ha := Tm.eval_psh a e he
    have h := (hf .id ha).1 σ
    dsimp only [Ty.Sem.ope] at h
    rw [OPE.id_comp] at h
    exact h.symm
end

mutual
def reify_nat : (A : Ty) → (σ : OPE Δ Γ) → (s : A.Sem Γ) → @Ty.Sem.Psh Γ A s →
    Nf.ope σ (reify A s) = reify A (Ty.Sem.ope σ s)
  | .base, _, _, _ => rfl
  | .arr A B, σ, f, hf => by
    simp only [reify, Nf.ope]; congr 1
    sorry

def reflect_nat : (A : Ty) → (σ : OPE Δ Γ) → (n : Neutral Γ A) →
    Ty.Sem.ope σ (reflect A n) = reflect A (n.ope σ)
  | .base, _, _ => rfl
  | .arr A B, σ, n => by
    funext Ω δ a
    show reflect B (.arr_elim (Neutral.ope (σ.comp δ) n) (reify A a)) =
         reflect B (.arr_elim (Neutral.ope δ (Neutral.ope σ n)) (reify A a))
    rw [Neutral.ope_comp]

def reflect_psh : (A : Ty) → (n : Neutral Γ A) → @Ty.Sem.Psh Γ A (reflect A n)
  | .base, _ => trivial
  | .arr A B, n => fun σ {a} ha =>
    And.intro
      (fun δ => by
        show reflect B (.arr_elim (.ope (σ.comp δ) n) (reify A (Ty.Sem.ope δ a))) =
             Ty.Sem.ope δ (reflect B (.arr_elim (.ope σ n) (reify A a)))
        rw [reflect_nat B δ (.arr_elim (.ope σ n) (reify A a))]
        congr 1
        exact congr (congrArg Neutral.arr_elim (Neutral.ope_comp σ δ n))
                     (reify_nat A δ a ha).symm)
      (reflect_psh B (.arr_elim (.ope σ n) (reify A a)))
end

theorem Env.id_psh : {Γ : Ctx} → (@Env.id Γ).Psh
  | [] => .nil
  | _ :: _ => .cons (Env.id_psh.ope .wk) (reflect_psh _ (.var .vz))

def Env.eos : OPE Γ Δ → Env Γ Ξ → Env Δ Ξ
  | .nil, env => env
  | .drop σ, .cons env _ => Env.eos σ env
  | .keep σ, .cons env a => .cons (Env.eos σ env) a

theorem Env.eos_nat : (σ : OPE Γ Δ) → (δ : OPE Ω Ξ) → (env : Env Γ Ξ) →
    Env.eos σ (env.ope δ) = (Env.eos σ env).ope δ
  | .nil, _, _ => rfl
  | .drop σ, δ, .cons env _ => Env.eos_nat σ δ env
  | .keep σ, δ, .cons env _ => congrArg (Env.cons · _) (Env.eos_nat σ δ env)

@[simp] theorem Env.eos_id : (env : Env Γ Δ) → Env.eos .id env = env
  | .nil => rfl
  | .cons env _ => congrArg (Env.cons · _) (Env.eos_id env)

theorem Var.eval_eos : (σ : OPE Γ Δ) → (env : Env Γ Ξ) → (v : Var Δ A) →
    (Var.ope σ v).eval env = v.eval (Env.eos σ env)
  | .nil, .nil, v => nomatch v
  | .drop σ, .cons env _, v => Var.eval_eos σ env v
  | .keep _, .cons _ _, .vz => rfl
  | .keep σ, .cons env _, .vs v => Var.eval_eos σ env v

theorem Tm.eval_eos (σ : OPE Γ Δ) (env : Env Γ Ξ) : (t : Tm Δ A) →
    (Tm.ope σ t).eval env = t.eval (Env.eos σ env)
  | .var v => Var.eval_eos σ env v
  | .arr_intro t => by
    funext Ω δ a
    show Tm.eval (Tm.ope (.keep σ) t) (.cons (Env.ope δ env) a) =
         Tm.eval t (.cons (Env.ope δ (Env.eos σ env)) a)
    rw [Tm.eval_eos (.keep σ) (.cons (Env.ope δ env) a) t]
    show Tm.eval t (.cons (Env.eos σ (Env.ope δ env)) a) =
         Tm.eval t (.cons (Env.ope δ (Env.eos σ env)) a)
    rw [Env.eos_nat]
  | .arr_elim f a => by
    simp only [Tm.ope, Tm.eval]
    rw [Tm.eval_eos σ env f, Tm.eval_eos σ env a]

end Stlc
