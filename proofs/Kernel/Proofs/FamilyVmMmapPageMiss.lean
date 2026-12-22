import Kernel.Proofs.FamilyVmMmapPageMissJournal

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor2M cursor2M_nat brkArea)
open Kernel.Proofs.Direct.UserMap (layoutArea)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Proofs.Direct.Schedule (cell procTF)
open Kernel.Spec.PageTable (hugeBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState}

theorem fixRebase {u y : View} {m : Ram} {hv : Addr} (g : FixInv s u m)
    (hb : HugeBackWithFramePointer (rebase u m) hv y) : FixInv s u y.ram := by
  have sl := s.isLt
  refine ⟨g.layout.frame (hb.frame.mono fun p h => by unfold layoutArea Window at h; unfold Window; omega),
    g.frame.trans (hb.frame.mono fun p h => h.1.1),
    g.brk.trans (hb.frame.mono fun p h => by unfold brkArea Window at h; unfold Window; omega),
    ⟨hb.procw,hb.wbx,hb.r12,hb.r13,hb.r14,hb.r15,hb.bp,hb.ret⟩⟩

theorem SearchHead.unrebase {u y : View} {m : Ram} {hb : Addr} {q c : Nat}
    (h : SearchHead (rebase u m) hb q c y) : SearchHead u hb q c y :=
  ⟨h.pc,h.sp,h.bp,h.bx,h.run,h.size,h.edge⟩

abbrev ExitAt (v : Addr) (z : View) : Prop :=
  z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = v

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
