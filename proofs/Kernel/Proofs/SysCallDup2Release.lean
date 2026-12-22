import Kernel.Proofs.SysCallDup2Restore
import Kernel.Proofs.FsSyscallSysCloseBody

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll avoid_fdArea Room)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (slot_nat flag_nat slot_word flag_inside)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {y : View} {p : Fin 16} {s : Addr} {j : Fin 128} {v : BitVec 16}

structure Calling (s : Addr) (p : Fin 16) (j : Fin 128) (y z : View) : Prop where
  pc : z.pc = 0x2021e0
  sp : z.regs[4] = s-8
  arg : z.regs[7].setWidth 32 = BitVec.ofNat 32 j.val
  r15 : z.regs[15] = y.regs[7]
  r12 : z.regs[12] = y.regs[2]
  keep : KeepsRegs [0,4,7,12,15] y.regs z.regs
  ram : z.ram = memStore (Fcntl.put y.ram p y.regs[2] 0 0) (s-8) (0x202e90 : Addr)

theorem releaseCall (pc : y.pc = 0x202e6f) (di : y.regs[7] = procAddr p)
    (small : y.regs[2].toNat < 32) (sp : y.regs[4] = s) (st : Room s 48)
    (ax : y.regs[0] = v.setWidth 64) (slot : v.toNat = j.val+1) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 7 y (Calling s p j y) := by
  have addr := slot_nat p small
  have flag := flag_nat p small
  have hp := p.isLt
  unfold slotAddr at addr
  unfold Fcntl.flagAddr slotAddr at flag
  have addr' : (procAddr p + y.regs[2] <<< 2 + 776#64).toNat =
      0x20d210 + 912*p.val + 776 + 4*y.regs[2].toNat := addr
  have flag' : (procAddr p + y.regs[2] <<< 2 + 778#64).toNat =
      (procAddr p + y.regs[2] <<< 2 + 776#64).toNat + 2 := flag
  have bounds := st
  unfold Room at bounds
  have down : (s - 8#64).toNat = s.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8 ≤ s.toNat; omega))]
    rfl
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202e6f rfl unchanged) with [Form.legacyStoreImm16,di]
  · exact slot_word p small
  · refine avoid_fdArea (n := 16) p ?_ ?_ <;> omega
  slot_avoid_step (mark _ _ ip202e79 rfl unchanged) with [Form.legacyStoreImm8,di]
  · exact flag_inside p small
  · refine avoid_fdArea (n := 8) p ?_ ?_ <;> omega
  slot_avoid_step (mark _ _ ip202e81 rfl unchanged) with [Direct.RandomRun.dec32,
    Direct.RandomRun.dec_value,ax,FsRecovery.Close.handle_low,FsRecovery.Close.dec_handle slot]
  slot_avoid_step (mark _ _ ip202e83 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202e86 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202e88 rfl unchanged) with []
  refine AvoidCert.call (mark _ _ ip202e8b rfl unchanged) 0x2021e0 0x202e90
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · simpa [sp] using st.save (by decide)
  · refine (Kernel.Proofs.Registry.PC.Journal.above ?_ ?_).mono
      fun _ hp => FsRecovery.Close.ReleaseP.kept hp
    all_goals simp [sp]
    all_goals omega
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)
  · simp [sp,Fcntl.put]
    try rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
