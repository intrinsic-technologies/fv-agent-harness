import Kernel.Proofs.UserAccessStackForm
import Kernel.Proofs.UserInstrCanonical

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.maxSteps 360

def StackStep (i : Fin 16) (s : BusCpu) (n : Nat) (act : UserInstr.Prefix.SM Unit) : Prop :=
  (∃ e k, (UserInstr.Prefix.Fault e ∨ e = UserInstr.Prefix.ud) ∧ ∀ z, UserInstr.Prefix.Variant i s z →
    act.run (afterFetches z n) = (.error e,afterFetches z k)) ∨
  ∃ r : Except Fault Unit, ∃ ip regs o events ops, UserInstr.Canonical ip ∧
    Confined i ops ∧ (∀ e, r = .error e → DataFault e) ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      act.run (afterFetches z n) = (r,stackOut {z with Next_IP := ip} regs o events ops)

variable {s : BusCpu} {i : Fin 16} {n j : Nat} {ip : Addr} {α : Type}
  {act other : UserInstr.Prefix.SM Unit}

theorem StackStep.form (can : UserInstr.Canonical ip)
    (form : StackForm i (afterFetches s n) ip act) : StackStep i s n act := by
  rcases form with ud | ⟨r,regs,o,ev,ops,hc,f,run⟩
  · exact .inl ⟨_,n,.inr rfl,fun _ hz => ud _ (variantAfter hz n)⟩
  · exact .inr ⟨r,ip,regs,o,ev,ops,can,hc,f,fun _ hz => run _ (variantAfter hz n)⟩

theorem StackStep.lift (ok : StackStep i s j other)
    (eq : ∀ z, UserInstr.Prefix.Variant i s z →
      act.run (afterFetches z n) = other.run (afterFetches z j)) : StackStep i s n act := by
  rcases ok with ⟨e,k,bad,fail⟩ | ⟨r,a,regs,o,ev,ops,can,hc,f,run⟩
  · exact .inl ⟨e,k,bad,fun z hz => (eq z hz).trans (fail z hz)⟩
  · exact .inr ⟨r,a,regs,o,ev,ops,can,hc,f,fun z hz => (eq z hz).trans (run z hz)⟩

theorem StackStep.bind {a : UserInstr.Prefix.SM α} {k : α → UserInstr.Prefix.SM Unit}
    (read : UserInstr.Prefix.Reads i s n a) (rest : ∀ x j, StackStep i s j (k x)) :
    StackStep i s n (a >>= k) := by
  obtain ⟨r,j,err,run⟩ := read
  cases r with
  | error e => exact .inl ⟨e,j,.inl (err e rfl),fun z hz => specM_bind_run_error _ _ (run z hz)⟩
  | ok x => exact (rest x j).lift (fun z hz => specM_bind_run _ _ (run z hz))

end Kernel.Proofs.Direct.UserAccess
