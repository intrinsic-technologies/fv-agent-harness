import Kernel.Proofs.NicExecDirectionBase
import Kernel.Proofs.EntryRestoreStringFlow
import Kernel.Proofs.NicExecOffline

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction NicExec.stopWaitResult
end Kernel.Proofs.Direct.LoaderBoundary.Direction

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c : PlatformState} {i j : Nat} {r : Regs} {on : Bool} {v : BitVec 32}

theorem testWaitPC (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209471) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 2 i b
      (fun _ c => StringStep b c ∧ AfterTest w e b c) := by
  have test := StringStep.guarded (i := i) (sig := sig) he h.toReady
    (LoaderBoundary.Direction.Checked.NicExec.stopWaitResult (x := view b) pc).direction
  refine test.history.weaken ?_
  rintro j c ⟨path,_,step,live,y,⟨ip,regs,ram⟩,mt,fr⟩
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ q => q.1.1
  rw [ram] at fr
  have frame : Frame (NicAdmin.Protected w) b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => hp.1
  have tables := stopTables h.cpu.world (frame.mono fun _ hp => hp.1)
  exact ⟨step,readyAfter h quiet live tables,mt.pc.trans ip,mt.regs.trans regs,frame⟩

theorem reportPlanPC (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (cert : LoaderBoundary.Direction.Guard 5 (view b) (Reporting (view b) v)) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 5 i b
      (fun _ c => StringStep b c ∧ ReportEntry w e b v c) := by
  apply (StringStep.guarded (sig := sig) (i := i) he h cert.direction).weaken
  rintro j c ⟨step,live,y,out,mt,stable⟩
  have regs : c.cpu.GPR = y.regs := mt.regs
  have frame : Frame (fun p => Resume.StableByte w p ∧ ReportOutside p)
      b.cpu.external c.cpu.external :=
    (out.frame.mono fun _ hp => hp.2).trans (stable.mono fun _ hp => hp.1)
  refine ⟨step,live,mt.pc.trans out.pc,by rw [regs]; exact out.sp,
    (mt.mem.load (a := 0x123fe88) (n := 64) (by direct_guard [])).trans out.read,
    (mt.mem.load (a := 0x62a9dc) (n := 32) (by direct_guard [])).trans out.code,?_,?_,frame⟩
  · apply frame.load
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    refine ⟨Inputs.stable h.cpu.world (by unfold Inputs Workspace; omega),?_⟩
    unfold ReportOutside Window
    omega
  · apply MacLog.flag_frame
    intro k
    apply frame
    refine ⟨Inputs.stable h.cpu.world (.inl (.inl (MacLog.flag_bss k))),?_⟩
    change ReportOutside (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 k.val)
    unfold ReportOutside Window
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega

theorem reportAtPC (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (h : Live.Ready w e b)
    (cert : LoaderBoundary.Direction.Guard 5 (view b) (Reporting (view b) v))
    (status : Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i on)
    (saved : Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (frame : Frame (Preserved w) a.cpu.external b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 5 i b
      (fun j c => StringStep b c ∧ AtReport w e sig b₀ a r on v j c) := by
  apply (reportPlanPC (sig := sig) (i := i) he h cert).history.weaken
  rintro j c ⟨path,_,step,entry⟩
  have calls : Span e sig (Guarded w e sig) i b j c := path.map fun _ _ _ _ _ q => q.1
  have active := status.through pre.state pre.cover h.dma calls
    (fun _ _ _ _ _ q => Console.quiet_bar q.1) entry.flag
  exact ⟨step,entry.finish hb pre calls active saved bound frame⟩

end Kernel.Proofs.Direct.NicExec
