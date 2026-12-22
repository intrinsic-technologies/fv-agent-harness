import Kernel.Proofs.SysCallDup2Acquire

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll avoid_fdArea)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (slot_nat flag_nat slot_word flag_inside)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {y : View} {p : Fin 16}

theorem install (pc : y.pc = 0x202e96) (di : y.regs[7] = procAddr p)
    (small : y.regs[2].toNat < 32) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 4 y (fun z => z.pc = 0x202ead ∧
      z.regs[0] = y.regs[2] ∧ KeepsRegs [0,14] y.regs z.regs ∧
      z.ram = Fcntl.put y.ram p y.regs[2] (y.regs[3].setWidth 16) (y.regs[14].setWidth 8 &&& 2)) := by
  have addr := slot_nat p small
  have flag := flag_nat p small
  have hp := p.isLt
  unfold slotAddr at addr
  unfold Fcntl.flagAddr slotAddr at flag
  have addr' : (procAddr p + y.regs[2] <<< 2 + 776#64).toNat =
      0x20d210 + 912*p.val + 776 + 4*y.regs[2].toNat := addr
  have flag' : (procAddr p + y.regs[2] <<< 2 + 778#64).toNat =
      (procAddr p + y.regs[2] <<< 2 + 776#64).toNat + 2 := flag
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202e96 rfl unchanged) with [andR14,Direct.PrepParams.byteAlu]
  slot_avoid_step (mark _ _ ip202e9a rfl unchanged) with [RoleLoader.store16,Direct.RoleLoader.store16,di]
  · exact slot_word p small
  · refine avoid_fdArea (n := 16) p ?_ ?_ <;> omega
  slot_avoid_step (mark _ _ ip202ea2 rfl unchanged) with [Form.store8X,di,Direct.PrepParams.low_byte]
  · exact flag_inside p small
  · refine avoid_fdArea (n := 8) p ?_ ?_ <;> omega
  slot_avoid_step (mark _ _ ip202eaa rfl unchanged) with [noGuard]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]
  · rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
