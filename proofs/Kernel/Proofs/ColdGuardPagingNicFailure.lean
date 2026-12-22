import Kernel.Proofs.ColdGuardPagingNicRun
import Kernel.Proofs.BootContinuationSpan
import Kernel.Proofs.NicExecOffline
import Kernel.Proofs.ColdGuardPagingNicShutdownPC
import Kernel.Proofs.BootContinuationFlag
import Kernel.Proofs.BootContinuationPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {i j k l : Nat} {r : Regs}

namespace BootPair

theorem BeforeReport.failurePath (pre : BeforeReport w e sig model k i b)
    (hb : Booted pin w e model) (cur : RunMac.Cursor w e sig model i b)
    (ready : NicBar.Ready w e b) (pc : b.cpu.RIP = 0x208ed0)
    (sp : b.cpu.GPR[4] = 0x123fe90) (down : memLoad b.cpu.external 0x62a9d8 32 = 0)
    (saved : NicExec.Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (Paired w e sig (NicExec.ShutdownStep w e sig)) i b (fun j c =>
      Span e sig (NicExec.ShutdownStep w e sig) i b j c ∧
      NicExec.AtReport w e sig model b r false (NicExec.failureCode (view b)) j c ∧
      BeforeReport w e sig model k j c) := by
  have plan := NicExec.reportOfflinePlan hb.2.1 hb (cur.beforeTx hb) ready pc sp down
    pre.session.nonzero saved bound
  have paired := planPairedWith (w := w) (H := Span e sig (NicExec.ShutdownStep w e sig) i b)
    plan (.zero _ _) (fun edge chk prev => ⟨by
      rcases chk with stop | read
      · exact stop.modelReplay
      · exact read.modelReplay,prev.snoc edge chk⟩)
  apply paired.weaken
  rintro j c ⟨out,path⟩
  exact ⟨path,out,pre.through (path.map fun _ _ _ _ edge q => q.beforeConsole edge)
    out.live out.frame⟩

open Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)

theorem ResetState.failureBootPC (state : ResetState w e sig model k r i b)
    (hb : Booted pin w e model) (pc : b.cpu.RIP = 0x208ed0)
    (sp : b.cpu.GPR[4] = 0x123fe90) (active : ∃ q : NicAdmin.Probe, q.Active b) :
    Resume.Plan e sig (PC.protect (Paired w e sig (NicExec.ShutdownStep w e sig))) i b (fun j c =>
      StringStep b c ∧ Span e sig (NicExec.ShutdownStep w e sig) i b j c ∧
      NicExec.AtReport w e sig model b r false (NicExec.failureCode (view b)) j c ∧
      BeforeReport w e sig model k j c ∧ RunMac.Cursor w e sig model j c ∧
      c.nic.dev = NicAdmin.ResetPhase.resetting.device ∧
      Span e sig (RunIngress.BootCheck e sig) i b j c) := by
  have plan := NicExec.reportOfflineBootTrace hb.2.1 hb (state.mac.beforeTx hb) state.ready pc sp
    state.words.off state.report.session.nonzero state.words.saved state.words.bound
  have paired := planPairedWith (w := w) (H := Span e sig (NicExec.ShutdownStep w e sig) i b)
    plan (.zero _ _) (fun edge chk prev => ⟨by
      rcases chk.1 with stop | read
      · exact stop.modelReplay
      · exact read.modelReplay,prev.snoc edge chk.1⟩)
  apply (paired.map (Q := PC.protect (Paired w e sig (NicExec.ShutdownStep w e sig)))
    (fun _ _ _ _ _ chk => ⟨⟨chk.1.1,chk.2⟩,chk.1.2⟩)).weaken
  rintro j c ⟨⟨fields,out,dev,reset⟩,path⟩
  have report := state.report.through (path.map fun _ _ _ _ edge step => step.beforeConsole edge)
    out.live out.frame
  exact ⟨fields,path,out,report,NicExec.shutdownCursor state.mac out.live path (reset.silent active),dev,
    reset.bootSpan active⟩

def ResetOrReportStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => ResetStep w e sig i b c o ∨ NicExec.ShutdownStep w e sig i b c o

structure ResetOrReport (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (l : Nat) (a : PlatformState) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  frame : Frame (Registry.nicFixed w) b.cpu.external c.cpu.external
  report : ∃ k, 62 ≤ k ∧ k+10+Paging.cost ≤ l ∧ BeforeReport w e sig model k j c
  exit : (ResetBranch w e sig model l a i b j c ∧ c.cpu.RIP = 0x2098a0) ∨
    (∃ u d, ResetBranch w e sig model l a i b u d ∧ d.cpu.RIP = 0x208ed0 ∧
      Span e sig (NicExec.ShutdownStep w e sig) u d j c ∧
      NicExec.AtReport w e sig model d a.cpu.GPR false (NicExec.failureCode (view d)) j c)
  offlineBoot : c.cpu.RIP = 0x20a130 → Span e sig (RunIngress.BootCheck e sig) i b j c

end BootPair

open BootPair

end Kernel.Proofs.Direct
