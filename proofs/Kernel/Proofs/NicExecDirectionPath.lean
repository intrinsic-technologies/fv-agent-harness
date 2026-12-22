import Kernel.Proofs.RegistryPCFlow
import Kernel.Proofs.LoaderBoundaryDirectionGuard

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxHeartbeats 300000

def SafeSite (x : View) (pc : Addr) (op : Form) : Prop :=
  (PC.Site (Marked Direct.Site) pc op ∧ ∀ s, FlowCert.SafeLog (op.eval x s).write.journal) ∨
    PC.Site (Marked FlowCert.DmaSite) pc op

inductive GuardPath : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → GuardPath 0 x Q
  | issue {n x Q pc op} : SafeSite x pc op → x.pc = pc → op.guard x →
      (∀ sample, GuardPath n ((op.eval x sample).apply x) Q) → GuardPath (n+1) x Q

variable {x : View} {n m : Nat} {Q R : View → Prop} {pc : Addr} {op : Form}

theorem SafeSite.original (site : SafeSite x pc op) : PC.SafeSite x pc op := by
  rcases site with ⟨s,log⟩ | s
  · exact .inl ⟨⟨s.original.1,s.skip⟩,log⟩
  · exact .inr ⟨s.original.1,s.skip⟩

theorem SafeSite.flags (site : SafeSite x pc op) (sample : Sample) :
    dfBit (op.eval x sample).flags = dfBit x.flags :=
  site.elim (fun s => s.1.original.2 x sample) (fun s => s.original.2 x sample)

theorem GuardPath.ofGuard (h : Guard n x Q) : GuardPath n x Q := by
  induction h with
  | done hx => exact .done hx
  | issue site ip g safe _ ih => exact .issue (.inl ⟨site,safe⟩) ip g ih

theorem GuardPath.direction (h : GuardPath n x Q) : PC.GuardPath n x (KeepsDirection x Q) := by
  induction h with
  | done result => exact .done ⟨result,rfl⟩
  | issue site ip guard _ ih =>
    refine .issue site.original ip guard fun s => (ih s).weaken ?_
    intro y endState
    exact ⟨endState.1,endState.2.trans (site.flags s)⟩

theorem GuardPath.bind (h : GuardPath n x Q) (next : ∀ y, Q y → GuardPath m y R) :
    GuardPath (n+m) x R := by
  induction h with
  | done hx => rw [Nat.zero_add]; exact next _ hx
  | issue site ip g _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g fun sample => ih sample next

theorem GuardPath.weaken (h : GuardPath n x Q) (f : ∀ y, Q y → R y) : GuardPath n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem GuardPath.atPc (eq : x.pc = pc)
    (path : GuardPath n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : GuardPath n x Q := by
  rw [← eq] at path
  exact path

end Kernel.Proofs.Direct.LoaderBoundary.Direction
