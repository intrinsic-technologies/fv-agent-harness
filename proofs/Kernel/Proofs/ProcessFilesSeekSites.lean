import Kernel.Proofs.ProcessFilesOther
import Kernel.Proofs.AssemblyVisitSeek

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

abbrev Kernel.Proofs.Direct.ProcessFiles.SeekCert := Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.ReleaseAll

copy_replay Kernel.Proofs.FileSeekReplay [
  Kernel.Proofs.Direct.SlotModel.SysSeek.Replay.Cert => Kernel.Proofs.Direct.ProcessFiles.SeekCert,
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert
] in Kernel.Proofs.Direct.SlotModel.SysSeek.Replay.run

namespace Kernel.Proofs.Direct.SlotModel.SysSeek.Replay
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Transport
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep Reply
  AtSchedule raxCell stateCell state_nat rax_nat rax_field)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.KernelObjects.FdPipe (FdTables)
open Kernel.Proofs.Direct.FsRun (Balanced)
open SysRead.Secure (procBytes)
open Kernel.Proofs.Direct.Schedule (procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x y z u : View}

theorem seekReply (start : Entry i x y)
    (h : Returned y (choose y.ram i y.regs[6] y.regs[2] y.regs[1]) z) :
    Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert ReleaseAll
      (replyCost z.regs[0]) z
      (fun u => AtSchedule u ∧ u.ram = memStore z.ram (raxCell i) z.regs[0]) := by
  have rep : Reply i z := ⟨h.pc,h.sp,
    (h.keep 3 (by decide) (by decide)).trans start.bx,
    (h.keep 15 (by decide) (by decide)).trans start.stride⟩
  have state : memLoad z.ram (stateCell i) 32 = 1 := by
    refine (h.process.load (n := 32) ?_).trans start.state
    unfold Inside procBytes
    rw [state_nat]
    exact ⟨by omega,by omega,by intro p lo hi; omega⟩
  have nr : memLoad z.ram (raxCell i) 64 = 6 := by
    rw [rax_field]
    exact ((h.saved start 14 (by decide)).read.trans start.number)
  have back := historyWriteback rep (h.top.trans start.top) state nr
  exact FsRecovery.SysClose.framedRelease (U := fun _ => True) back
end Kernel.Proofs.Direct.SlotModel.SysSeek.Replay
