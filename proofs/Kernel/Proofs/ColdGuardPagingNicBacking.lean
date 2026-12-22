import Kernel.Proofs.ColdGuardPagingNicFailure

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {i j l : Nat} {o : StepObs} {m : Ram}

private theorem replayDma (xs : MacLog.Batch) (back : FlowCert.DmaBacked m) :
    FlowCert.DmaBacked (MacLog.replay m xs) := by
  induction xs generalizing m with
  | nil => exact back
  | cons item xs ih =>
    apply ih (m := PhysicalMemory.write m item.1 item.2)
    intro p hp
    rw [peek_write]
    split
    · rfl
    · exact back p hp

variable [Kernel.Proofs.NetworkConfig]

theorem NicExec.ShutdownStep.dmaBacked (h : NicExec.ShutdownStep w e sig i b c o)
    (edge : Edge e sig i b c o) (back : FlowCert.DmaBacked b.cpu.external) :
    FlowCert.DmaBacked c.cpu.external := by
  have cpu : MacLog.Replays e (raiseSignal (sig i) b) := by
    rcases h with (clear | bar) | read
    · exact (RunMac.quiet clear.1).replay
    · exact (RunMac.Issued.bar bar).1.cpu
    · exact (NicAdmin.ReadCheck.issued edge read).1.cpu
  obtain ⟨m,ret,journal⟩ := cpu
  have present : FlowCert.DmaBacked m := by
    unfold MacLog.Journal at journal
    rw [journal,(raised_fields (sig i) b).2.2.2.2.1]
    exact replayDma _ back
  obtain ⟨_,_,eq,_,_,_,service,_⟩ := cpu_retirement edge
  have mem := Option.some.inj (eq.symm.trans ret)
  intro p hp
  rw [← service,mem,Service.replay_byte]
  cases Service.lastStore o.deviceJournal p with
  | some => rfl
  | none => exact present p hp

theorem BootPair.ResetOrReport.dmaBacked
    (post : BootPair.ResetOrReport w e sig model l a i b j c) : FlowCert.DmaBacked c.cpu.external := by
  rcases post.exit with ⟨branch,_⟩ | ⟨u,d,branch,_,path,_⟩
  · obtain ⟨_,_,_,state⟩ := branch.state
    exact state.ready.dmaBacked
  · obtain ⟨_,_,_,state⟩ := branch.state
    exact path.fold (fun _ x => FlowCert.DmaBacked x.cpu.external) state.ready.dmaBacked
      (fun _ _ _ _ back edge step => step.dmaBacked edge back)

end Kernel.Proofs.Direct
