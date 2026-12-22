import Kernel.Proofs.ProcessSetupInitialUsers
import Kernel.Proofs.ProcessSetupInitialService
import Kernel.Proofs.ProcessSetupInitialGoal
import Kernel.Proofs.ProcessFilesBoot
import Kernel.Proofs.ProcessFilesInitialFrame
import Kernel.Proofs.ProcessLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j l : Nat}

def ScheduleTools : Prop :=
  ∀ {w e sig b k j l}, ServiceAt w e sig b k j l → ServiceCut w e sig b j l →
    ∃ d, k ≤ d ∧ d ≤ l ∧ ProcessView.User (traceWith e sig b) d 1 ∧
      ProcessFiles.Initial (traceWith e sig b d).cpu.external

theorem initialAtTools (calls : ServiceCase (fun _ => True)) (faults : ServiceTrap)
    (schedule : ScheduleTools)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k)
    (top : Transport.initialTopology ProcessView.link (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b l) (lo : k ≤ l)
    (stop : ProcessView.User (traceWith e sig b) l 1) :
    ∃ d, k ≤ d ∧ d ≤ l ∧ ProcessView.User (traceWith e sig b) d 1 ∧
      ProcessFiles.Initial (traceWith e sig b d).cpu.external := by
  have start : ProcessView.User (traceWith e sig b) k 0 := ⟨first.1,top.1.2.1⟩
  rcases firstKernelOrStop hb cov lo start stop.1 with
    ⟨same,_⟩ | ⟨j,kj,jl,records,entry,route⟩
  · exact absurd (Option.some.inj (same.2.symm.trans stop.2)) (by decide)
  have init := (ProcessFiles.checkedFirst hb first).metadata
    (records.mono fun _ hp => FsRun.TableBytes.records (.inl hp))
  have src := entry.src.user
  have boot := ProcessRun.boot_now (src.system.roles.boot 0 (.inl src.runnable) (by decide)).1
  have service : ServiceAt w e sig b k j l :=
    ⟨hb,first,cov,kj,jl,stop,entry,top,records,init,boot.fs,boot.fork⟩
  apply schedule service
  rcases route with ⟨n,ip,issued⟩ | trap
  · exact calls service issued trivial
  exact faults service trap

theorem toolsToCall (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b l)
    (alive : ∀ d, k ≤ d → d ≤ l → Transport.live ProcessRun.lm (traceWith e sig b d) 1)
    (stop : ProcessView.User (traceWith e sig b) l 1)
    (fresh : ∀ d, k ≤ d → d < l → ¬ ProcessView.Call pin (traceWith e sig b) 1 d)
    (lo : k ≤ j) (hi : j ≤ l) (start : ProcessView.User (traceWith e sig b) j 1)
    (init : ProcessFiles.Initial (traceWith e sig b j).cpu.external) :
    ProcessFiles.Initial (traceWith e sig b l).cpu.external := by
  rcases firstKernelOrStop hb cov hi start stop.1 with
    ⟨_,records⟩ | ⟨t,jt,tl,_,entry,route⟩
  · exact init.metadata (records.mono fun _ hp => FsRun.TableBytes.records (.inl hp))
  rcases route with ⟨_,_,issued⟩ | fault
  · exact (fresh t (by omega) tl issued.start.origin.entered).elim
  obtain ⟨d,lower,upper,dead⟩ := ProcessSwitch.faultDead ⟨entry,fault⟩ tl stop.1
  exact (dead (alive d (by omega) upper)).elim

theorem readyOfSchedule (calls : ServiceCase (fun _ => True)) (faults : ServiceTrap)
    (schedule : ScheduleTools) : ReadyAtFirstCall := by
  intro w e sig b k l hb first cov lo call fresh
  have sim := ProcessBoundary.replay (sig := sig) hb
  have user : ProcessView.User (Kernel.Spec.Execution.traceWith e sig b) l 1 :=
    ⟨call.1,call.2.1⟩
  have src := (ProcessBoundary.visit hb cov user).2.user
  have roles := ProcessRun.boot_now (src.system.roles.boot 1 (.inl src.runnable) (by decide)).1
  have alive := (ProcessSwitch.initialLive hb first cov user (by decide)).2
  have checked := sim.covered.mp cov
  obtain ⟨cut,done,_⟩ := ProcessLaunch.chosen hb first
  unfold ProcessView.User at user
  rw [sim.state cov] at user ⊢
  obtain ⟨j,kj,jl,start,init⟩ :=
    initialAtTools calls faults schedule hb cut done.2.first.topology checked lo user
  refine ⟨toolsToCall hb checked alive user ?_ kj jl start init,roles.fs,roles.uid⟩
  intro d kd dl
  have noCall := fresh d kd dl
  unfold ProcessView.Call Transport.entered at noCall ⊢
  rw [sim.state (cov.mono (Nat.le_of_lt dl)),sim.state (cov.mono dl)] at noCall
  exact noCall

end Kernel.Proofs.Direct.ProcessSetup
