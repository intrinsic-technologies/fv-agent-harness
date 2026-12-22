import Kernel.Proofs.NicExecToWait
import Kernel.Proofs.PrefixPlanBasic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j : Nat}

structure AfterTest (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = if b.cpu.GPR[0].setWidth 32 = 0 then 0x209475 else 0x20947b
  regs : c.cpu.GPR = b.cpu.GPR
  frame : Frame (NicAdmin.Protected w) b.cpu.external c.cpu.external

theorem testWait (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209471) :
    Resume.PlanCost e sig (Guarded w e sig) 2 i b (fun _ c => AfterTest w e b c) := by
  have test := followGuard (i := i) (sig := sig) he h.toReady (stopWaitResult (x := view b) pc)
  refine test.history.weaken ?_
  rintro j c ⟨path,_,live,y,⟨ip,regs,ram⟩,mt,fr⟩
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ q => q.1
  rw [ram] at fr
  have frame : Frame (NicAdmin.Protected w) b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => hp.1
  have tables := stopTables h.cpu.world (frame.mono fun _ hp => hp.1)
  exact ⟨readyAfter h quiet live tables,mt.pc.trans ip,mt.regs.trans regs,frame⟩

structure AtExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x20947b
  regs : c.cpu.GPR = b.cpu.GPR
  frame : Frame (NicAdmin.Protected w) b.cpu.external c.cpu.external
  noTx : Span e sig EgressRun.QuietTx i b j c

end Kernel.Proofs.Direct.NicExec
