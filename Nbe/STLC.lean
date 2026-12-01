inductive Ty where
  | unit : Ty
  | empty : Ty
  | prod : Ty → Ty → Ty
  | coprod : Ty → Ty → Ty
  | arr : Ty → Ty → Ty
deriving DecidableEq

inductive Tm where
  | var : Nat → Tm
  | unit_intro : Tm -- ()
  | empty_elim : Ty → Tm → Tm -- absurd
  | prod_intro : Tm → Tm → Tm -- pairing
  | prod_elim₁ : Tm → Tm -- fst
  | prod_elim₂ : Tm → Tm -- snd
  | coprod_intro₁ : Ty → Tm → Tm -- inl
  | coprod_intro₂ : Ty → Tm → Tm -- inr
  | coprod_elim : Tm → Tm → Tm → Tm -- cases
  | arr_intro : Ty → Tm → Tm -- lambda
  | arr_elim : Tm → Tm → Tm -- application
deriving Inhabited

def Tm.shift (d c : Nat) : Tm → Tm
  | .var n => if n ≥ c then .var (n + d) else .var n
  | .unit_intro => .unit_intro
  | .empty_elim A t => .empty_elim A (t.shift d c)
  | .prod_intro a b => .prod_intro (a.shift d c) (b.shift d c)
  | .prod_elim₁ p => .prod_elim₁ (p.shift d c)
  | .prod_elim₂ p => .prod_elim₂ (p.shift d c)
  | .coprod_intro₁ B a => .coprod_intro₁ B (a.shift d c)
  | .coprod_intro₂ A b => .coprod_intro₂ A (b.shift d c)
  | .coprod_elim s t₁ t₂ => .coprod_elim (s.shift d c) (t₁.shift d (c + 1)) (t₂.shift d (c + 1))
  | .arr_intro A t => .arr_intro A (t.shift d (c + 1))
  | .arr_elim f a => .arr_elim (f.shift d c) (a.shift d c)

def Tm.subst (j : Nat) (s : Tm) : Tm → Tm
  | .var n =>
    if n = j then Tm.shift j 0 s
    else if n > j then .var (n - 1)
    else .var n
  | .unit_intro => .unit_intro
  | .empty_elim A t => .empty_elim A (Tm.subst j s t)
  | .prod_intro a b => .prod_intro (Tm.subst j s a) (Tm.subst j s b)
  | .prod_elim₁ p => .prod_elim₁ (Tm.subst j s p)
  | .prod_elim₂ p => .prod_elim₂ (Tm.subst j s p)
  | .coprod_intro₁ B a => .coprod_intro₁ B (Tm.subst j s a)
  | .coprod_intro₂ A b => .coprod_intro₂ A (Tm.subst j s b)
  | .coprod_elim e t₁ t₂ => .coprod_elim (Tm.subst j s e) (Tm.subst (j + 1) s t₁) (Tm.subst (j + 1) s t₂)
  | .arr_intro A t => .arr_intro A (Tm.subst (j + 1) s t)
  | .arr_elim f a => .arr_elim (Tm.subst j s f) (Tm.subst j s a)

abbrev Ctx := List Ty

set_option hygiene false in
notation:max Γ " ⊢ " t " : " τ => HasType Γ t τ

inductive HasType : Ctx → Tm → Ty → Type where
  | var :
    (Γ[n]? = some A) →
    (Γ ⊢ .var n : A)
  | unit_intro :
    (Γ ⊢ .unit_intro : .unit)
  | empty_elim :
    (Γ ⊢ t : .empty) →
    (Γ ⊢ .empty_elim A t : A)
  | prod_intro :
    (Γ ⊢ a : A) →
    (Γ ⊢ b : B) →
    (Γ ⊢ .prod_intro a b : .prod A B)
  | prod_elim₁ :
    (Γ ⊢ p : .prod A B) →
    (Γ ⊢ .prod_elim₁ p : A)
  | prod_elim₂ :
    (Γ ⊢ p : .prod A B) →
    (Γ ⊢ .prod_elim₂ p : B)
  | coprod_intro₁ :
    (Γ ⊢ a : A) →
    (Γ ⊢ .coprod_intro₁ B a : .coprod A B)
  | coprod_intro₂ :
    (Γ ⊢ b : B) →
    (Γ ⊢ .coprod_intro₂ A b : .coprod A B)
  | coprod_elim :
    (Γ ⊢ s : .coprod A B) →
    ((A :: Γ) ⊢ t₁ : C) →
    ((B :: Γ) ⊢ t₂ : C) →
    (Γ ⊢ .coprod_elim s t₁ t₂ : C)
  | arr_intro :
    ((A :: Γ) ⊢ t : B) →
    (Γ ⊢ .arr_intro A t : .arr A B)
  | arr_elim :
    (Γ ⊢ f : .arr A B) →
    (Γ ⊢ a : A) →
    (Γ ⊢ .arr_elim f a : B)

def typeCheck (Γ : Ctx) : (t : Tm) → Option (Σ A : Ty, Γ ⊢ t : A)
  | .var n =>
    match h : Γ[n]? with
    | some A => some ⟨A, .var h⟩
    | none => none
  | .unit_intro => some ⟨.unit, .unit_intro⟩
  | .empty_elim A t => do
    let ⟨ty, ht⟩ ← typeCheck Γ t
    match ty, ht with
    | .empty, ht => some ⟨A, .empty_elim ht⟩
    | _, _ => none
  | .prod_intro a b => do
    let ⟨A, ha⟩ ← typeCheck Γ a
    let ⟨B, hb⟩ ← typeCheck Γ b
    some ⟨.prod A B, .prod_intro ha hb⟩
  | .prod_elim₁ p => do
    let ⟨ty, hp⟩ ← typeCheck Γ p
    match ty, hp with
    | .prod A _, hp => some ⟨A, .prod_elim₁ hp⟩
    | _, _ => none
  | .prod_elim₂ p => do
    let ⟨ty, hp⟩ ← typeCheck Γ p
    match ty, hp with
    | .prod _ B, hp => some ⟨B, .prod_elim₂ hp⟩
    | _, _ => none
  | .coprod_intro₁ B a => do
    let ⟨A, ha⟩ ← typeCheck Γ a
    some ⟨.coprod A B, .coprod_intro₁ ha⟩
  | .coprod_intro₂ A b => do
    let ⟨B, hb⟩ ← typeCheck Γ b
    some ⟨.coprod A B, .coprod_intro₂ hb⟩
  | .coprod_elim s t₁ t₂ => do
    let ⟨tys, hs⟩ ← typeCheck Γ s
    match tys, hs with
    | .coprod A B, hs => do
      let ⟨C₁, ht₁⟩ ← typeCheck (A :: Γ) t₁
      let ⟨C₂, ht₂⟩ ← typeCheck (B :: Γ) t₂
      if h : C₁ = C₂ then
        some ⟨C₁, .coprod_elim hs ht₁ (h ▸ ht₂)⟩
      else none
    | _, _ => none
  | .arr_intro A t => do
    let ⟨B, ht⟩ ← typeCheck (A :: Γ) t
    some ⟨.arr A B, .arr_intro ht⟩
  | .arr_elim f a => do
    let ⟨tyf, hf⟩ ← typeCheck Γ f
    let ⟨A', ha⟩ ← typeCheck Γ a
    match tyf, hf with
    | .arr A B, hf =>
      if h : A = A' then
        some ⟨B, .arr_elim hf (h ▸ ha)⟩
      else none
    | _, _ => none

theorem typeCheck_complete (h : (Γ ⊢ t : A)) : ∃ p, typeCheck Γ t = some ⟨A, p⟩ := by
  induction h with
  | var hv =>
    refine ⟨.var hv, ?_⟩
    simp [typeCheck]; split
    · next h => cases h.symm.trans hv; rfl
    · simp_all
  | unit_intro => exact ⟨.unit_intro, rfl⟩
  | empty_elim _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨.empty_elim p, ?_⟩
    simp [typeCheck, h]
  | prod_intro _ _ ih₁ ih₂ =>
    have ⟨p₁, h₁⟩ := ih₁
    have ⟨p₂, h₂⟩ := ih₂
    refine ⟨.prod_intro p₁ p₂, ?_⟩
    simp [typeCheck, h₁, h₂]
  | prod_elim₁ _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨.prod_elim₁ p, ?_⟩
    simp [typeCheck, h]
  | prod_elim₂ _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨.prod_elim₂ p, ?_⟩
    simp [typeCheck, h]
  | coprod_intro₁ _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨.coprod_intro₁ p, ?_⟩
    simp [typeCheck, h]
  | coprod_intro₂ _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨.coprod_intro₂ p, ?_⟩
    simp [typeCheck, h]
  | coprod_elim _ _ _ ih₁ ih₂ ih₃ =>
    have ⟨p₁, h₁⟩ := ih₁
    have ⟨p₂, h₂⟩ := ih₂
    have ⟨p₃, h₃⟩ := ih₃
    refine ⟨.coprod_elim p₁ p₂ p₃, ?_⟩
    simp [typeCheck, h₁, h₂, h₃]
  | arr_intro _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨.arr_intro p, ?_⟩
    simp [typeCheck, h]
  | arr_elim _ _ ih₁ ih₂ =>
    have ⟨p₁, h₁⟩ := ih₁
    have ⟨p₂, h₂⟩ := ih₂
    refine ⟨.arr_elim p₁ p₂, ?_⟩
    simp [typeCheck, h₁, h₂]

instance (Γ : Ctx) (t : Tm) (A : Ty) : Decidable (Nonempty (Γ ⊢ t : A)) :=
  match h : typeCheck Γ t with
  | some ⟨A', p⟩ =>
    if heq : A = A' then
      isTrue ⟨heq ▸ p⟩
    else
      isFalse fun ⟨h'⟩ => by
        have ⟨_, hc⟩ := typeCheck_complete h'
        rw [hc] at h
        cases h
        contradiction
  | none =>
    isFalse fun ⟨h'⟩ => by
      have ⟨_, hc⟩ := typeCheck_complete h'
      simp_all

inductive Conv : Ctx → Tm → Tm → Ty → Prop where
  | arr_beta :
    Conv Γ (.arr_elim (.arr_intro A t) a) (Tm.subst 0 a t) B
  | prod_beta₁ :
    Conv Γ (.prod_elim₁ (.prod_intro a b)) a A
  | prod_beta₂ :
    Conv Γ (.prod_elim₂ (.prod_intro a b)) b B
  | coprod_beta₁ :
    Conv Γ (.coprod_elim (.coprod_intro₁ B a) t₁ t₂) (Tm.subst 0 a t₁) C
  | coprod_beta₂ :
    Conv Γ (.coprod_elim (.coprod_intro₂ A b) t₁ t₂) (Tm.subst 0 b t₂) C
  | arr_eta :
    Conv Γ (.arr_intro A (.arr_elim (Tm.shift 1 0 f) (.var 0))) f (.arr A B)
  | prod_eta :
    Conv Γ (.prod_intro (.prod_elim₁ p) (.prod_elim₂ p)) p (.prod A B)
  | unit_eta :
    Conv Γ t .unit_intro .unit
  | refl :
    Conv Γ t t A
  | symm :
    Conv Γ t t' A → Conv Γ t' t A
  | trans :
    Conv Γ t t' A → Conv Γ t' t'' A → Conv Γ t t'' A
  | empty_elim_cong :
    Conv Γ t t' .empty → Conv Γ (.empty_elim A t) (.empty_elim A t') A
  | prod_intro_cong :
    Conv Γ a a' A → Conv Γ b b' B →
    Conv Γ (.prod_intro a b) (.prod_intro a' b') (.prod A B)
  | prod_elim₁_cong :
    Conv Γ p p' (.prod A B) → Conv Γ (.prod_elim₁ p) (.prod_elim₁ p') A
  | prod_elim₂_cong :
    Conv Γ p p' (.prod A B) → Conv Γ (.prod_elim₂ p) (.prod_elim₂ p') B
  | coprod_intro₁_cong :
    Conv Γ a a' A → Conv Γ (.coprod_intro₁ B a) (.coprod_intro₁ B a') (.coprod A B)
  | coprod_intro₂_cong :
    Conv Γ b b' B → Conv Γ (.coprod_intro₂ A b) (.coprod_intro₂ A b') (.coprod A B)
  | coprod_elim_cong :
    Conv Γ s s' (.coprod A B) → Conv (A :: Γ) t₁ t₁' C → Conv (B :: Γ) t₂ t₂' C →
    Conv Γ (.coprod_elim s t₁ t₂) (.coprod_elim s' t₁' t₂') C
  | arr_intro_cong :
    Conv (A :: Γ) t t' B → Conv Γ (.arr_intro A t) (.arr_intro A t') (.arr A B)
  | arr_elim_cong :
    Conv Γ f f' (.arr A B) → Conv Γ a a' A →
    Conv Γ (.arr_elim f a) (.arr_elim f' a') B

namespace NbE

inductive Vertebra where
  | empty_elim : Ty → Vertebra
  | prod_elim₁ : Vertebra
  | prod_elim₂ : Vertebra
  | coprod_elim : Tm → Tm → Vertebra
  | arr_elim : Tm → Vertebra

def Vertebra.apply (v : Vertebra) (t : Tm) : Tm :=
  match v with
  | .empty_elim A => .empty_elim A t
  | .prod_elim₁ => .prod_elim₁ t
  | .prod_elim₂ => .prod_elim₂ t
  | .coprod_elim t₁ t₂ => .coprod_elim t t₁ t₂
  | .arr_elim a => .arr_elim t a

inductive Ne where
  | var : Nat → Ne
  | elim : Ne → Vertebra → Ne

def Ne.toTm : Ne → Tm
  | .var n => .var n
  | .elim e v => v.apply e.toTm

inductive Coprod (A B : Type) where
  | ne : Ne → Coprod A B
  | inl : A → Coprod A B
  | inr : B → Coprod A B

def Sem : Ty → Type
  | .unit => Unit
  | .empty => Ne
  | .prod A B => Sem A × Sem B
  | .coprod A B => Coprod (Sem A) (Sem B)
  | .arr A B => Sem A → Sem B

mutual

def reify (A : Ty) (v : Sem A) (lvl : Nat) : Tm :=
  match A, v with
  | .unit, () => .unit_intro
  | .empty, e => e.toTm
  | .prod A B, (a, b) => .prod_intro (reify A a lvl) (reify B b lvl)
  | .coprod _ _, .ne e => e.toTm
  | .coprod A B, .inl a => .coprod_intro₁ B (reify A a lvl)
  | .coprod A B, .inr b => .coprod_intro₂ A (reify B b lvl)
  | .arr A B, f => .arr_intro A (reify B (f (reflect A (.var lvl) lvl)) (lvl + 1))

def reflect (A : Ty) (e : Ne) (lvl : Nat) : Sem A :=
  match A with
  | .unit => ()
  | .empty => e
  | .prod A B => (reflect A (.elim e .prod_elim₁) lvl, reflect B (.elim e .prod_elim₂) lvl)
  | .coprod _ _ => .ne e
  | .arr A B => fun a =>
    reflect B (.elim e (.arr_elim (reify A a lvl))) lvl

end

abbrev Env (Γ : Ctx) := (i : Fin Γ.length) → Sem Γ[i]

def Env.nil : Env [] := fun i => i.elim0

def Env.cons (v : Sem A) (env : Env Γ) : Env (A :: Γ)
  | ⟨0, _⟩ => v
  | ⟨i + 1, h⟩ => env ⟨i, Nat.lt_of_succ_lt_succ h⟩

def eval (env : Env Γ) (lvl : Nat) : (Γ ⊢ t : A) → Sem A
  | .var (n := n) h =>
    have hi : n < Γ.length :=
      Decidable.of_not_not fun hc => absurd h (by simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)])
    have heq : Γ[n] = A := by
      have := List.getElem?_eq_getElem hi; rw [this] at h; exact Option.some.inj h
    heq ▸ env ⟨n, hi⟩
  | .unit_intro => ()
  | .empty_elim d => reflect A (.elim (eval env lvl d) (.empty_elim A)) lvl
  | .prod_intro da db => (eval env lvl da, eval env lvl db)
  | .prod_elim₁ dp => (eval env lvl dp).1
  | .prod_elim₂ dp => (eval env lvl dp).2
  | .coprod_intro₁ da => .inl (eval env lvl da)
  | .coprod_intro₂ db => .inr (eval env lvl db)
  | .coprod_elim ds dt₁ dt₂ =>
    match eval env lvl ds with
    | .ne e =>
      reflect _ (.elim e (.coprod_elim
        (reify _ (eval (Env.cons (reflect _ (.var lvl) lvl) env) (lvl + 1) dt₁) (lvl + 1))
        (reify _ (eval (Env.cons (reflect _ (.var lvl) lvl) env) (lvl + 1) dt₂) (lvl + 1)))) lvl
    | .inl a => eval (Env.cons a env) lvl dt₁
    | .inr b => eval (Env.cons b env) lvl dt₂
  | .arr_intro dt => fun a => eval (Env.cons a env) lvl dt
  | .arr_elim df da => eval env lvl df (eval env lvl da)

def idEnv (lvl : Nat) : (Γ : Ctx) → Env Γ
  | [] => Env.nil
  | A :: Γ => Env.cons (reflect A (.var lvl) (lvl + 1)) (idEnv (lvl + 1) Γ)

def nbe (d : Γ ⊢ t : A) : Tm :=
  reify A (eval (idEnv 0 Γ) Γ.length d) Γ.length

mutual

inductive IsNf : Tm → Prop where
  | unit_intro : IsNf .unit_intro
  | prod_intro : IsNf a → IsNf b → IsNf (.prod_intro a b)
  | coprod_intro₁ : IsNf a → IsNf (.coprod_intro₁ B a)
  | coprod_intro₂ : IsNf b → IsNf (.coprod_intro₂ A b)
  | arr_intro : IsNf t → IsNf (.arr_intro A t)
  | ne : IsNe e → IsNf e

inductive IsNe : Tm → Prop where
  | var : IsNe (.var n)
  | empty_elim : IsNe e → IsNe (.empty_elim A e)
  | prod_elim₁ : IsNe e → IsNe (.prod_elim₁ e)
  | prod_elim₂ : IsNe e → IsNe (.prod_elim₂ e)
  | coprod_elim : IsNe e → IsNf t₁ → IsNf t₂ → IsNe (.coprod_elim e t₁ t₂)
  | arr_elim : IsNe e → IsNf a → IsNe (.arr_elim e a)

end

def Vertebra.good : Vertebra → Prop
  | .empty_elim _ => True
  | .prod_elim₁ => True
  | .prod_elim₂ => True
  | .coprod_elim t₁ t₂ => IsNf t₁ ∧ IsNf t₂
  | .arr_elim t => IsNf t

def Ne.good : Ne → Prop
  | .var _ => True
  | .elim e v => e.good ∧ v.good

theorem Vertebra.apply_isNe {v : Vertebra} {t : Tm}
    (hv : Vertebra.good v) (ht : IsNe t) : IsNe (Vertebra.apply v t) :=
  match v with
  | empty_elim _ => .empty_elim ht
  | prod_elim₁ => .prod_elim₁ ht
  | prod_elim₂ => .prod_elim₂ ht
  | coprod_elim _ _ => .coprod_elim ht hv.1 hv.2
  | arr_elim _ => .arr_elim ht hv

theorem Ne.toTm_isNe {e : Ne} (h : Ne.good e) : IsNe e.toTm := by
  induction e with
  | var => exact .var
  | elim e v ih => exact Vertebra.apply_isNe h.2 (ih h.1)

def SemGood : (A : Ty) → Sem A → Prop
  | .unit, _ => True
  | .empty, e => Ne.good e
  | .prod A B, (a, b) => SemGood A a ∧ SemGood B b
  | .coprod _ _, .ne e => Ne.good e
  | .coprod A _, .inl a => SemGood A a
  | .coprod _ B, .inr b => SemGood B b
  | .arr A B, f => ∀ a, SemGood A a → SemGood B (f a)

mutual

theorem reify_isNf {A : Ty} {v : Sem A} {lvl : Nat}
    (hv : SemGood A v) : IsNf (reify A v lvl) := by
  match A, v, hv with
  | .unit, (), _ => exact .unit_intro
  | .empty, e, he => exact .ne (Ne.toTm_isNe he)
  | .prod A B, (a, b), ⟨ha, hb⟩ =>
    exact .prod_intro (reify_isNf ha) (reify_isNf hb)
  | .coprod _ _, .ne e, he => exact .ne (Ne.toTm_isNe he)
  | .coprod A _, .inl a, ha => exact .coprod_intro₁ (reify_isNf ha)
  | .coprod _ B, .inr b, hb => exact .coprod_intro₂ (reify_isNf hb)
  | .arr A B, f, hf =>
    exact .arr_intro (reify_isNf (hf _ (reflect_good trivial)))

theorem reflect_good {A : Ty} {e : Ne} {lvl : Nat}
    (he : Ne.good e) : SemGood A (reflect A e lvl) := by
  match A with
  | .unit => trivial
  | .empty => exact he
  | .prod A B =>
    exact ⟨reflect_good ⟨he, trivial⟩, reflect_good ⟨he, trivial⟩⟩
  | .coprod _ _ => exact he
  | .arr A B =>
    intro a ha
    exact reflect_good ⟨he, reify_isNf ha⟩

end

def EnvGood {Γ : Ctx} (env : Env Γ) : Prop := ∀ i, SemGood Γ[i] (env i)

theorem Env.nil_good : EnvGood (Env.nil : Env []) := fun i => i.elim0

theorem Env.cons_good {A : Ty} {v : Sem A} {Γ : Ctx} {env : Env Γ}
    (hv : SemGood A v) (henv : EnvGood env) : EnvGood (Env.cons v env) := by
  intro ⟨i, hi⟩
  cases i with
  | zero => exact hv
  | succ i => exact henv ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem eval_good {Γ : Ctx} {env : Env Γ} {lvl : Nat}
    (henv : EnvGood env) : (d : (Γ ⊢ t : A)) → SemGood A (eval env lvl d)
  | .var (n := n) h => by
    have hi : n < Γ.length :=
      Decidable.of_not_not fun hc => absurd h (by simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)])
    have heq : Γ[n] = A := by
      have := List.getElem?_eq_getElem hi; rw [this] at h; exact Option.some.inj h
    subst heq; exact henv ⟨n, hi⟩
  | .unit_intro => trivial
  | .empty_elim d =>
    reflect_good ⟨eval_good henv d, trivial⟩
  | .prod_intro da db => ⟨eval_good henv da, eval_good henv db⟩
  | .prod_elim₁ dp => (eval_good henv dp).1
  | .prod_elim₂ dp => (eval_good henv dp).2
  | .coprod_intro₁ da => eval_good henv da
  | .coprod_intro₂ db => eval_good henv db
  | .coprod_elim ds dt₁ dt₂ => by
    simp only [eval]
    have hvs := eval_good (lvl := lvl) henv ds
    match eval env lvl ds, hvs with
    | .ne e, (he : Ne.good e) =>
      apply reflect_good
      refine ⟨he, ?_, ?_⟩
      all_goals
        apply reify_isNf
        apply eval_good
        apply Env.cons_good
        apply reflect_good
        · trivial
        · exact henv
    | .inl a, (ha : SemGood _ a) => exact eval_good (Env.cons_good ha henv) dt₁
    | .inr b, (hb : SemGood _ b) => exact eval_good (Env.cons_good hb henv) dt₂
  | .arr_intro dt => fun a ha => eval_good (Env.cons_good ha henv) dt
  | .arr_elim df da => eval_good henv df (eval env lvl da) (eval_good henv da)

theorem idEnv_good (lvl : Nat) (Γ : Ctx) : EnvGood (idEnv lvl Γ) := by
  induction Γ generalizing lvl with
  | nil => exact Env.nil_good
  | cons A Γ ih =>
    exact Env.cons_good (reflect_good trivial) (ih (lvl + 1))

theorem nbe_isNf (d : (Γ ⊢ t : A)) : IsNf (nbe d) :=
  reify_isNf (eval_good (idEnv_good 0 Γ) d)

theorem nbe_sound (d : (Γ ⊢ t : A)) : Conv Γ t (nbe d) A := by
  sorry

end NbE
