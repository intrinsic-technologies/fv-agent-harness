import Kernel.Proofs.ColdGuardPagingNicWords
import Kernel.Proofs.ColdGuardPagingNicReport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {i j k t n : Nat} {r : Regs}

structure ResetState (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (k : Nat) (r : Regs) (i : Nat) (b : PlatformState) : Prop where
  ready : NicBar.Ready w e b
  report : BeforeReport w e sig model k i b
  mac : RunMac.Cursor w e sig model i b
  words : ResetWords r b.cpu.external

theorem ResetState.read (pre : ResetState w e sig model k r i b)
    (post : AfterRead w e sig model t i b j c) (ready : NicBar.Ready w e c)
    (words : ResetWords r c.cpu.external) : ResetState w e sig model k r j c :=
  ⟨ready,pre.report.read post.path ready post.frame,post.mac,words⟩

variable {s : GrubBoot.State} {source tail : PlatformEnv} {start : PlatformState}
  {P : Check} {R : Resume.Post}

end Kernel.Proofs.Direct.BootPair

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution BootPair
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b : PlatformState} {i l : Nat}

theorem Response.resetStart (out : Response w e sig model l a i b) (hb : Booted pin w e model)
    (start : NicExec.Start w e a) :
    ∃ k, 62 ≤ k ∧ k+10+Paging.cost ≤ l ∧ ResetState w e sig model k a.cpu.GPR i b := by
  obtain ⟨counters,k,lo,hi,report⟩ := out.reportInput hb start
  exact ⟨k,lo,hi,out.boot.read.ready,report,out.mac,.setup out.boot.read counters⟩

end Kernel.Proofs.Direct.RunGuardCold
