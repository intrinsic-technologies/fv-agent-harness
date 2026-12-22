import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.FlowCertGuardBridge
import Kernel.Proofs.RegistryPC

namespace Kernel.Proofs.Registry.PC
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Direct
set_option autoImplicit false
set_option maxHeartbeats 300000

def SafeSite (x : View) (pc : Addr) (op : Form) : Prop :=
  (PC.Site Direct.Site pc op ∧ ∀ s, FlowCert.SafeLog (op.eval x s).write.journal) ∨
    PC.Site FlowCert.DmaSite pc op

inductive GuardPath : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → GuardPath 0 x Q
  | issue {n x Q pc op} : SafeSite x pc op → x.pc = pc → op.guard x →
      (∀ sample, GuardPath n ((op.eval x sample).apply x) Q) → GuardPath (n+1) x Q

variable {x : View} {n m : Nat} {Q R : View → Prop} {pc : Addr} {op : Form}

theorem SafeSite.original (h : SafeSite x pc op) : FlowCert.SafeSite x pc op :=
  h.imp (fun s => ⟨s.1.original,s.2⟩) (fun s => s.original)

theorem SafeSite.skip (h : SafeSite x pc op) : pc ≠ KernelLinkMap.pinned.execCloexecPc :=
  h.elim (fun s => s.1.skip) (fun s => s.skip)

theorem GuardPath.guarded (h : GuardPath n x Q) : FlowCert.GuardPath n x Q := by
  induction h with
  | done hx => exact .done hx
  | issue site ip g _ ih => exact .issue site.original ip g ih

theorem GuardPath.next (h : GuardPath n x Q) (more : n ≠ 0) :
    x.pc ≠ KernelLinkMap.pinned.execCloexecPc := by
  cases h with
  | done => exact (more rfl).elim
  | issue site ip _ _ => exact ip.symm ▸ site.skip

theorem GuardPath.bind (h : GuardPath n x Q)
    (next : ∀ y, Q y → GuardPath m y R) : GuardPath (n+m) x R := by
  induction h with
  | done hx => rw [Nat.zero_add]; exact next _ hx
  | issue site ip g _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g fun sample => ih sample next

theorem GuardPath.weaken (h : GuardPath n x Q) (f : ∀ y, Q y → R y) : GuardPath n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem GuardPath.ofGuard (h : PC.Guard n x Q) : GuardPath n x Q := by
  induction h with
  | done hx => exact .done hx
  | issue site ip g safe _ ih => exact .issue (.inl ⟨site,safe⟩) ip g ih

end Kernel.Proofs.Registry.PC
