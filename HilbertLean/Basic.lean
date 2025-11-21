import Mathlib.Data.Set.Insert

namespace HilbertLean

variable (σ : Nat)

-- Language definition

inductive Form : Type
| atom : Fin σ → Form
| bot  : Form
| impl : Form → Form → Form
| box  : Form → Form
deriving Repr

open Form

prefix:100 "#"  => atom
notation "⊥"    => bot
infixr:55 " ⊃ " => impl
notation:max "~" p => p ⊃ ⊥
notation p " & " q => ~(p ⊃ ~q)
notation p " ∨ " q => ~((~p) & (~q))
prefix:75 "◻"   => box
prefix:75 "◇"   => fun p => ~(◻ (~p))

@[reducible]
def Ctx (σ : Nat) : Type := Set (Form σ)  -- Form σ → Prop

notation "·"        => {}
notation Γ " ⸴ " p  => Set.insert p Γ

-- Proof system

variable {σ : Nat}

inductive Prf : Ctx σ → Form σ → Prop where
| ax  {Γ} {p} (h : p ∈ Γ) : Prf Γ p
| pl1 {Γ} {p q}           : Prf Γ (p ⊃ (q ⊃ p))
| pl2 {Γ} {p q r}         : Prf Γ ((p ⊃ (q ⊃ r)) ⊃ ((p ⊃ q) ⊃ (p ⊃ r)))
| pl3 {Γ} {p q}           : Prf Γ (((~p) ⊃ ~q) ⊃ (((~p) ⊃ q) ⊃ p))
| mp {Γ} {p q} (hpq: Prf Γ (p ⊃ q)) (hp : Prf Γ p) 
                          : Prf Γ q

notation Γ "⊢ₛ₅" p => Prf Γ p
notation Γ "⊬ₛ₅" p => Prf Γ p → False

-- Proof examples

open Prf

lemma id {p : Form σ} {Γ : Ctx σ} : Γ ⊢ₛ₅ p ⊃ p :=
    mp (mp (@pl2 σ Γ p (p ⊃ p) p) pl1) pl1

theorem deduction {Γ : Ctx σ} {p q : Form σ} : ((Γ ⸴ p) ⊢ₛ₅ q) → (Γ ⊢ₛ₅ p ⊃ q) := by
  generalize h_eq : (Γ ⸴ p) = Γ'
  intro h
  induction h with
  --| ax  {Γ} {p} (h : p ∈ Γ) : prf Γ p
  | ax h' =>
    subst h_eq
    cases h' with -- p' ∈ (Γ, p) <=> p' = p ∨ p' ∈ Γ
    | inl heq =>  rw [heq]
                  exact id
    | inr hin =>  exact mp pl1 (ax hin)
    -- ax hin : Γ ⊢ p'
    -- pl1 {Γ} {p := p', q := p} : Γ ⊢ (p' ⊃ (p ⊃ p'))
  | pl1 => exact mp pl1 pl1
  | pl2 => exact mp pl1 pl2
  | pl3 => exact mp pl1 pl3
  | mp _ _ h_hppq h_hp =>
    apply mp
    · exact mp pl2 h_hppq
    exact h_hp

lemma sub_weak {Γ Δ : Ctx σ} {p : Form σ} : (Δ ⊢ₛ₅ p) → (Δ ⊆ Γ) → (Γ ⊢ₛ₅ p) := by
  intros h s
  induction h with
  | ax h' =>  apply ax
              exact s h'
  | pl1   =>  exact pl1
  | pl2   =>  exact pl2
  | pl3   =>  exact pl3
  | mp _ _ h_hpq h_hp =>
    apply mp
    · exact h_hpq
    exact h_hp

lemma weak {Γ : Ctx σ} {p q : Form σ} : (Γ ⊢ₛ₅ p) → ((Γ ⸴ q) ⊢ₛ₅ p) := by
  intro h
  apply sub_weak h
  apply Set.subset_insert

end HilbertLean
