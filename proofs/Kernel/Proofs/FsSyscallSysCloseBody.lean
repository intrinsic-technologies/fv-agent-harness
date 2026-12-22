import Kernel.Proofs.FsRecoverySysClose
import Kernel.Proofs.RegistryPCJournalRule

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (Room)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.SysClose.call
    {x : View} {s : Addr} {j : Fin 128} {v : BitVec 16}
    (pc : x.pc = 0x202b10) (sp : x.regs[4] = s) (st : Room s 56)
    (ax : x.regs[0] = v.setWidth 64) (slot : v.toNat = j.val+1) :
    Kernel.Proofs.Registry.PC.Journal.Cert 5 x (Called x s j) := by
  have th : (s - 8#64).toNat + 8 = s.toNat ∧ (s - 8#64 - 8#64).toNat + 16 = s.toNat ∧
      (s - 8#64 - 8#64 - 8#64).toNat + 24 = s.toNat := st.three (by decide)
  have bounds := st
  unfold Room at bounds
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202b10 rfl unchanged) with [sp]
  · exact st.save (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.above (by omega) (by omega)
  slot_avoid_step (mark _ _ ip202b11 rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip202b14 rfl unchanged) with [Direct.RandomRun.dec32,
    Direct.RandomRun.dec_value,ax,Close.handle_low,Close.dec_handle slot]
  slot_avoid_step (mark _ _ ip202b16 rfl unchanged) with []
  refine AvoidCert.call (mark _ _ ip202b18 rfl unchanged) 0x2021e0 0x202b1d
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact (Close.Room.next (n := 48) st).save (by decide)
  · first
    | exact Kernel.Proofs.Registry.PC.Journal.above (by omega) (by omega)
    | (apply Kernel.Proofs.Registry.PC.Journal.above <;> simp <;> omega)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
registry_journal SlotModel.FsRecovery.SysClose.finish
registry_journal SlotModel.FsRecovery.SysClose.invalid
end Kernel.Proofs.Registry.PC.Journal
