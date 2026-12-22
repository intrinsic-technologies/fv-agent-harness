import Kernel.Proofs.FlowCertAdminCoverage
import Kernel.Proofs.FlowCertProtectedPlans
import Kernel.Proofs.FlowCertSubmitRssPlan
import Kernel.Proofs.NicAdminProbeSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Registry

structure SubmitResume (w : InitialWorld) (e : PlatformEnv) (cmd : ByteArray)
    (r : Regs) (ret : Addr) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209f53
  sp : c.cpu.GPR[4] = 0x123fdf0
  bp : c.cpu.GPR[5] = 0x123fe80
  bx : c.cpu.GPR[3] = 0x123fed8
  r14 : c.cpu.GPR[14] = 0x123ff60
  reads : SubmitInput cmd c.cpu.external
  saved : SubmitSaved r ret c.cpu.external
  regs : KeepsRegs [0,1,2,3,4,5,6,7,8,14] r c.cpu.GPR

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {a b c : PlatformState} {i : Nat} {r : Regs} {ret : Addr} {cmd : ByteArray} {m : Ram}

theorem SubmitStart.resume (h : SubmitStart w e cmd ret a b) (ready : NicBar.Ready w e c)
    (pc : c.cpu.RIP = 0x209f53) (sp : c.cpu.GPR[4] = 0x123fdf0)
    (regs : KeepsRegs [0,1,2,4,6,7,8] b.cpu.GPR c.cpu.GPR)
    (reads : Frame SubmitRead b.cpu.external c.cpu.external)
    (kept : Frame (Window 0x123fe70 32) b.cpu.external c.cpu.external) :
    SubmitResume w e cmd a.cpu.GPR ret c := by
  refine ⟨ready,pc,sp,(regs 5 (by decide) (by decide)).trans h.bp,
    (regs 3 (by decide) (by decide)).trans h.bx,(regs 14 (by decide) (by decide)).trans h.r14,
    h.reads.frame reads,h.saved.frame kept,?_⟩
  intro idx lt ne
  rw [regs idx lt (by simp at ne ⊢; omega)]
  exact h.regs idx lt (by simp at ne ⊢; omega)

theorem AdminQuiet.afterGuarded {j : Nat} (quiet : AdminQuiet b)
    (path : Span e sig (PC.protect (NicExec.Guarded w e sig)) i b j c) :
    AdminQuiet c := by
  refine (quiet.cover path (fun g => g.1.1.tracked.quiet.2.2) ?_).1
  intro n x y z g
  obtain ⟨m,eq,fr⟩ := g.1.1.retired
  exact ⟨m,eq,fr.mono fun _ hp => .inr hp⟩

theorem SubmitRss.finish (rss : SubmitRss w e r ret a b) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e c) (pc : c.cpu.RIP = 0x20a044) (sp : c.cpu.GPR[4] = 0x123fdf0)
    (kept : Frame (Window 0x123fe70 32) b.cpu.external c.cpu.external) (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 9 i c
      (fun _ d => SubmitResult w e r ret (if c.cpu.GPR[0].setWidth 32 = 0 then 0 else 1) c d) :=
  submitExitProtected he ready
    (PC.Checked.FlowCert.submitRssReturn (x := view c) pc sp (rss.saved.frame kept) low)

end Kernel.Proofs.Direct.FlowCert
