import Kernel.Proofs.ProcessRingsKeepPhys
import Kernel.Proofs.NicAdminMacPhysRead
import Kernel.Proofs.SysTransitionReadBodyPublic

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.stack_away
    {s : Addr} (st : Stack s) (i : Nat) (hi : i < 8) :
    ¬ PhysKeep (s - 8 + BitVec.ofNat 64 i) := by
  have e1 : (s-8).toNat = s.toNat-8 := st.sub_nat 8 (by decide)
  have lo := st.lo
  have hi := st.hi
  have e2 := addr_sum (s-8) i (by omega)
  intro hp
  have := hp.bounds
  omega

end Kernel.Proofs.Direct.SlotModel.SysRead

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf delta)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep phys_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Secure

variable {w : InitialWorld} {C : Prop} {m : Ram} {i : Fin 16} {s : Addr}

theorem _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.copyTP
    (hw : valid w) (Ci : C → i ≠ 0) (file : Bool) (st : Stack s) (ctx : Resident m i)
    (va len : Addr) (size : len.toNat ≤ 4096) :
    ∃ n, ∀ {x : View}, x.pc = copyPC file → Source m i s va len x →
      HighCert.ATrackTP w C PhysKeep (fun _ => False) (UserCopy.Bulk.slotStores true i) n x
        (Copied file i s va len x) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyTameP hw m true i va len
  refine ⟨1+(n+tests file),?_⟩
  intro x pc src
  refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.send st pc src.sp) phys_kstack) ?_
  intro u c
  have arg : Direct.UserCopy.Bulk.user (!true) u = buf :=
    (c.regs 2 (by decide) (by decide)).trans src.src
  have low := src.low st ctx c size
  refine HighCert.ATrackTP.bind (HighCert.ATrackTP.journal_outside
    (run (q := buf) (src.request st ctx c) (fun _ _ => by rw [arg]; exact low.buffers _ true)
      (fun _ _ => low.journal fun write _ _ hit => ⟨write,hit⟩) Ci
      (fun _ j hj => SysTransition.low_private (by
        rw [PrepCopy.Pipe.buf_nat (show j < 4096 by omega)]
        omega))
      phys_kstack (fun p hp => by have := hp.bounds; omega)
      (fun j hj => SysTransition.PhysKeep.not_buf (by omega)) (fun _ _ => low.offKey hw))) ?_
  intro v r
  refine (HighCert.ATrackTP.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.test_copy (file := file) r.pc)
    phys_kstack).weaken ?_
  intro y t
  exact ⟨u,v,c,r,t⟩

end Secure
end Kernel.Proofs.Direct.SlotModel.SysRead

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
keep_read SlotModel.SysRead.Buffered.consumeTameP
keep_read SlotModel.SysRead.Secure.sys_readTameP
end Kernel.Proofs.Direct.SlotModel.SysTransition
