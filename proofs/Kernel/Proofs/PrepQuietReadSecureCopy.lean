import Kernel.Proofs.UserCopyRunGuardedLow
import Kernel.Proofs.PrepQuietReadCopy

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Execution
namespace Secure

open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)

abbrev Safe (w : InitialWorld) (i : Fin 16) :=
  HighCert.Guarded w (fun _ => False) (UserCopy.Bulk.slotStores true i)

variable {w : InitialWorld} {m : Ram} {i : Fin 16} {s ret : Addr} {x : View} {n : Nat}

theorem copy (hw : valid w) (file : Bool) (st : Stack s) (ctx : Resident m i)
    (va len : Addr) (size : len.toNat ≤ 4096) :
    ∃ n, ∀ {x : View}, x.pc = copyPC file → Source m i s va len x →
      Safe w i n x (Copied file i s va len x) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.guarded_slot hw m true i va len
  refine ⟨1+(n+tests file),?_⟩
  intro x pc src
  refine HighCert.Guarded.bind (HighCert.Guarded.ofDirect (send st pc src.sp)) ?_
  intro u c
  have arg : Direct.UserCopy.Bulk.user (!true) u = buf :=
    (c.regs 2 (by decide) (by decide)).trans src.src
  refine HighCert.Guarded.bind (run (src.request st ctx c) arg
    (fun _ _ => src.low st ctx c size)) ?_
  intro v r
  refine HighCert.Guarded.ofDirect ((test_copy (file := file) r.pc).weaken ?_)
  intro y t
  exact ⟨u,v,c,r,t⟩

end Secure
end Kernel.Proofs.Direct.SlotModel.SysRead
