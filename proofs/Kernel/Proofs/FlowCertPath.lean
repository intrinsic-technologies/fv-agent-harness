import Kernel.Proofs.FlowCertDma
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false

inductive DmaCert : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → DmaCert 0 x Q
  | issue {n x Q pc op} : Site pc op ∨ DmaSite pc op → x.pc = pc → op.guard x →
      (∀ sample, DmaCert n ((op.eval x sample).apply x) Q) → DmaCert (n+1) x Q

namespace DmaCert
variable {x : View} {n m : Nat} {Q R : View → Prop}

theorem bind (h : DmaCert n x Q) (next : ∀ y, Q y → DmaCert m y R) : DmaCert (n+m) x R := by
  induction h with
  | done result => rw [Nat.zero_add]; exact next _ result
  | issue site ip g _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g fun sample => ih sample next

theorem weaken (h : DmaCert n x Q) (f : ∀ y, Q y → R y) : DmaCert n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

end DmaCert
end Kernel.Proofs.Direct.FlowCert
