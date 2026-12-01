import Nbe.Kovacs.NormalForm
namespace Stlc

def Ty.Sem : Ty → Ctx → Type
  | .base, Γ => Nf Γ .base
  | .arr A B, Γ => ∀ {Δ : Ctx}, OPE Δ Γ → A.Sem Δ → B.Sem Δ

def Ty.Sem.ope : {A : Ty} → OPE Δ Γ → A.Sem Γ → A.Sem Δ
  | .base, σ, n => Nf.ope σ n
  | .arr .., σ, f => fun δ => f (σ.comp δ)

inductive Env : Ctx → Ctx → Type where
  | nil : Env [] Δ
  | cons : Env Γ Δ → A.Sem Δ → Env (A :: Γ) Δ

def Env.ope (σ : OPE Δ Γ) : Env Ξ Γ → Env Ξ Δ
  | .nil => .nil
  | .cons env a => .cons (env.ope σ) (Ty.Sem.ope σ a)

def Var.eval : Var Γ A → Env Γ Δ → A.Sem Δ
  | .vz, .cons _ a => a
  | .vs v, .cons env _ => v.eval env

def Tm.eval : Tm Γ A → Env Γ Δ → A.Sem Δ
  | .var v, env => v.eval env
  | .arr_intro t, env => fun σ a => t.eval (.cons (env.ope σ) a)
  | .arr_elim f a, env => f.eval env .id (a.eval env)

mutual
def reify : (A : Ty) → A.Sem Γ → Nf Γ A
  | .base, n => n
  | .arr A B, f => .arr_intro (reify B (f .wk (reflect A (.var .vz))))

def reflect : (A : Ty) → Neutral Γ A → A.Sem Γ
  | .base, n => .ne n
  | .arr A B, n => fun σ a => reflect B (.arr_elim (n.ope σ) (reify A a))
end

def Env.id : {Γ : Ctx} → Env Γ Γ
  | [] => .nil
  | _ :: _ => Env.cons (Env.id.ope .wk) (reflect _ (.var .vz))

def nf (t : Tm Γ A) : Nf Γ A := reify _ (t.eval .id)

end Stlc
