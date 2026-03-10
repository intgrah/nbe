inductive Ty where
  | tvar : Nat → Ty
  | unit : Ty
  | empty : Ty
  | prod : Ty → Ty → Ty
  | coprod : Ty → Ty → Ty
  | arr : Ty → Ty → Ty
  | «forall» : Ty → Ty
deriving DecidableEq

inductive Tm where
  | var : Nat → Tm
  | unit_intro : Tm
  | empty_elim : Ty → Tm → Tm
  | prod_intro : Tm → Tm → Tm
  | prod_elim₁ : Tm → Tm
  | prod_elim₂ : Tm → Tm
  | coprod_intro₁ : Ty → Tm → Tm
  | coprod_intro₂ : Ty → Tm → Tm
  | coprod_elim : Tm → Tm → Tm → Tm
  | arr_intro : Ty → Tm → Tm
  | arr_elim : Tm → Tm → Tm
  | forall_intro : Tm → Tm
  | forall_elim : Tm → Ty → Tm

def Ty.shift (d c : Nat) : Ty → Ty
  | .tvar n => if n ≥ c then .tvar (n + d) else .tvar n
  | .unit => .unit
  | .empty => .empty
  | .prod A B => .prod (A.shift d c) (B.shift d c)
  | .coprod A B => .coprod (A.shift d c) (B.shift d c)
  | .arr A B => .arr (A.shift d c) (B.shift d c)
  | .forall A => .forall (A.shift d (c + 1))

def Ty.subst (j : Nat) (S : Ty) : Ty → Ty
  | .tvar n =>
    if n = j then S.shift j 0
    else if n > j then .tvar (n - 1)
    else .tvar n
  | .unit => .unit
  | .empty => .empty
  | .prod A B => .prod (Ty.subst j S A) (Ty.subst j S B)
  | .coprod A B => .coprod (Ty.subst j S A) (Ty.subst j S B)
  | .arr A B => .arr (Ty.subst j S A) (Ty.subst j S B)
  | .forall A => .forall (Ty.subst (j + 1) S A)

abbrev Ctx := List Ty

set_option hygiene false in
notation:max Γ " ⊢ " t " : " τ => HasType Γ t τ

inductive HasType : Ctx → Tm → Ty → Prop where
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
  | forall_intro :
    ((Γ.map (Ty.shift 1 0)) ⊢ t : A) →
    (Γ ⊢ .forall_intro t : .forall A)
  | forall_elim :
    (Γ ⊢ t : .forall A) →
    (Γ ⊢ .forall_elim t B : Ty.subst 0 B A)

def typeCheck (Γ : Ctx) : (t : Tm) → Option { A : Ty // Γ ⊢ t : A }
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
  | .forall_intro t => do
    let ⟨A, ht⟩ ← typeCheck (Γ.map (Ty.shift 1 0)) t
    some ⟨.forall A, .forall_intro ht⟩
  | .forall_elim t B => do
    let ⟨ty, ht⟩ ← typeCheck Γ t
    match ty, ht with
    | .forall A, ht => some ⟨Ty.subst 0 B A, .forall_elim ht⟩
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
  | forall_intro _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨.forall_intro p, ?_⟩
    simp [typeCheck, h]
  | forall_elim _ ih =>
    have ⟨p, h⟩ := ih
    refine ⟨.forall_elim p, ?_⟩
    simp [typeCheck, h]

instance (Γ : Ctx) (t : Tm) (A : Ty) : Decidable (Γ ⊢ t : A) :=
  match h : typeCheck Γ t with
  | some ⟨A', p⟩ =>
    if heq : A = A' then
      isTrue (heq ▸ p)
    else
      isFalse fun h' => by
        have ⟨_, hc⟩ := typeCheck_complete h'
        apply heq
        simpa [hc] using h
  | none =>
    isFalse fun h' => by
      have ⟨_, hc⟩ := typeCheck_complete h'
      simp [hc] at h
