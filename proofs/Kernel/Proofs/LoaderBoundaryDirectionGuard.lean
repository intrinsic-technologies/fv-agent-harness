import Kernel.Proofs.LoaderBoundaryDirection
import Kernel.Proofs.LoaderBoundarySegments

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
open X86 X86.Machine X86Proofs Kernel.Spec Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

inductive Guard : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Guard 0 x Q
  | issue {n x Q pc op} : PC.Site (Marked Direct.Site) pc op → x.pc = pc → op.guard x →
      (∀ sample, NicExec.SafeJournal (op.eval x sample).write.journal) →
      (∀ sample, Guard n ((op.eval x sample).apply x) Q) → Guard (n+1) x Q

variable {n m : Nat} {Q R : View → Prop} {x : View}

theorem Guard.bind (h : Guard n x Q) (next : ∀ y, Q y → Guard m y R) :
    Guard (n+m) x R := by
  induction h with
  | done result => rw [Nat.zero_add]; exact next _ result
  | issue site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g safe fun sample => ih sample next

theorem Guard.weaken (h : Guard n x Q) (f : ∀ y, Q y → R y) : Guard n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem Guard.cert (h : Guard n x Q) : PC.Cert (Marked Direct.Site) n x Q := by
  induction h with
  | done result => exact .done result
  | issue site ip g _ _ ih => exact .issue site ip g ih

theorem Guard.direction (h : Guard n x Q) : PC.Guard n x (KeepsDirection x Q) := by
  induction h with
  | done result => exact .done ⟨result,rfl⟩
  | issue site ip g safe _ ih =>
    refine .issue ⟨site.original.1,site.skip⟩ ip g safe ?_
    intro sample
    exact (ih sample).weaken fun _ post =>
      ⟨post.1,post.2.trans (site.original.2 _ sample)⟩

end Kernel.Proofs.Direct.LoaderBoundary.Direction
