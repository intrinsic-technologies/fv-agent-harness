import Kernel.Proofs.ColdGuardSlotFcntlTrailSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.FsRun (lm)

open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline (Layout dup)

def Probe (s : Layout) : Prop :=
  ∀ {x : View} {p : Fin 16} {i : Nat}, i < 32 → x.pc = s.start →
    x.regs[s.arg.val] = procAddr p → x.regs[s.idx.val] = bump i →
    Trail 2 x (fun y => y.pc = (if memLoad x.ram (cell p i) 16 = 0 then s.hit else s.inc) ∧
      y.regs = x.regs ∧ y.ram = x.ram)

def Next (s : Layout) : Prop :=
  ∀ {x : View} {i : Nat}, i < 32 → x.pc = s.inc → x.regs[s.idx.val] = bump i →
    Trail 3 x (fun y => y.pc = s.pc (i+1) ∧
      y.regs = Vector.set x.regs s.idx.val (bump (i+1)) ∧ y.ram = x.ram)

fcntl_trace probeDup from WordCompare.Alloc.Inline.probeDup
fcntl_trace nextDup from WordCompare.Alloc.Inline.nextDup
fcntl_trace seek from WordCompare.Alloc.Inline.seek
fcntl_trace finishDup from WordCompare.Alloc.Inline.finishDup
fcntl_trace fcntl from WordCompare.Alloc.Inline.fcntl
fcntl_trace dupCheck from WordCompare.Alloc.Inline.dupCheck
fcntl_trace dupSign from WordCompare.Alloc.Inline.dupSign
fcntl_trace dupLoop from WordCompare.Alloc.Inline.dupLoop
fcntl_trace fcntlRun from WordCompare.Alloc.Inline.fcntlRun

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
