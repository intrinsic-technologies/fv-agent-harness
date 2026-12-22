import Harness.Proofs.Guarantees.ToolsExecFramesDecision
import Harness.Proofs.Guarantees.ToolsExecFramesReturn
import Harness.Proofs.Guarantees.ClosureLaunch
import Harness.Proofs.ProcessWorkspaceStartViewExec
import Kernel.Proofs.FileExecProgress
import Kernel.Proofs.ProcessExecCommitRun
import Kernel.Proofs.ProcessOutExecLoad
import Kernel.Proofs.ProcessOutExecContext
import Kernel.Proofs.ProcessOutExecCleanupPlan
import Kernel.Proofs.ProcessOutExecFiles

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open Kernel.Spec.Guarantees Kernel.Proofs.Direct

namespace ExecFrames
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr}

private theorem nonzeroSaved (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 23)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (nz : (Kernel.Spec.Execution.traceWith e sig b l).cpu.GPR[0] ≠ 0) :
    Saved w e sig b i j l := by
  have boot := entry.here.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have user := next.stop.1
  rw [sim.state cov] at user
  have raw : regRax (traceWith e sig b j).cpu = 23 := BitVec.eq_of_toNat_eq nr
  by_cases cap : Assembly.Slice.ExecClosed i (traceWith e sig b) j
  · exact denied entry call raw cap next.order user
  have src := ProcessFiles.Exec.service entry
  obtain ⟨_,first⟩ := dispatchPhysical src call
  obtain ⟨k,a,lo,hi,phys,_,ent,pre,guard⟩ :=
    ProcessSwitch.byUser first (fun h => h.priv) rfl entry.here.covered next.order user
  obtain ⟨cost,pos,run⟩ := decision call.env (SlotModel.kernelHandler call.env)
    entry.src call entry.here.restricted pre ent raw cap
  have cut := src.backedVisit.forgetBacking.cut phys
  have plan := PreCheckS.physical cut ⟨j,cut.order,entry.src.user.cpu.ready.slot.user.cpl⟩
    (execOrigin src guard) (ProcessFiles.Exec.dispatchMemory entry pre) run
  obtain ⟨m,c,km,ml,steps,_,⟨result,slots⟩,_,path,rest⟩ :=
    ProcessSwitch.byUser plan (fun h => h.priv) cut.actual cut.covered hi user
  have long : j+1+1 ≤ m := by omega
  obtain ⟨u,route,_,other,sel,_,rejected|accepted⟩ := result
  · obtain ⟨z,v,mt,fail,nb,kept⟩ := rejected
    exact refused entry call pre ent path slots route sel mt fail nb kept long ml user
  obtain ⟨ready,inode,kept⟩ := accepted
  have frame := outsideFromStack ent route kept
  have start := mixedCommitInput entry call pre ent path sel frame long ⟨_,_,ready⟩ nr
  have reply := start.replyWords (commitReplyWords ent route kept)
  have advance : ExecProgress w e sig b j i m c :=
    ⟨phys.trans steps,guard.trans rest,(CommitInput.frames frame).1.mono fun _ hp => .inr hp,
      refusalPeerFds frame,refusalQueueFrame frame⟩
  have commit : ProcessFiles.Exec.Commit :=
    ProcessFiles.Exec.commitStages ProcessOutside.Exec.loadBefore ProcessOutside.Exec.contextBefore
      ProcessOutside.Exec.cleanupBefore ProcessOutside.Exec.imageFiles ProcessOutside.Exec.releaseFiles
  obtain ⟨t,mt,_,_,_,_,_,_,_,tail⟩ :=
    commit entry call nr (by omega) start advance other inode reply (sim.covered.mp cov) ml (.inl user)
  obtain ⟨r,x,tr,rl,actual,fresh|dead⟩ := tail user
  · rw [← actual] at fresh
    obtain ⟨_,_,_,_,initial⟩ := execAtNext Harness.Proofs.Headline.closeLaunchAtBoot.1 boot cov next
      (by omega) rl fresh.1
    exact (nz (initial.gpr 0 (by decide))).elim
  have live := ProcessSwitch.nextLive boot cov next r (by omega) rl
  rw [actual] at live
  exact (dead live).elim

theorem unchanged (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i j)
    (nr : ProcessView.nr (Kernel.Spec.Execution.traceWith e sig b) j = 23)
    (nz : (Kernel.Spec.Execution.traceWith e sig b l).cpu.GPR[0] ≠ 0) :
    ProcessView.Unchanged i (Kernel.Spec.Execution.traceWith e sig b j)
      (Kernel.Spec.Execution.traceWith e sig b l) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  obtain ⟨entry,_,_,issued⟩ := ProcessBoundary.issued boot (cov.mono next.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt next.order))
  have saved := nonzeroSaved entry issued (by rw [← pre]; exact nr) cov next nz
  exact saved.unchanged issued Harness.Proofs.Headline.closeLaunchAtBoot.2.1 cov next

end ExecFrames

open Harness.Spec.Runtime

theorem ToolsExecFrames :
    AfterStart (fun r k n => ∀ i j l, k ≤ j → l ≤ k+n → ProcessView.Next r.state i j l →
      ProcessView.Call large r.state i j → ProcessView.Registers r.state j l →
      ProcessView.nr r.state j = 23 → (r.state l).cpu.GPR[0] ≠ 0 →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i)) := by
  intro r _ _ k n _ cov i j l _ hi next call _ nr nz
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have issued : ProcessView.Call pin r.state i j := by
    rw [pin_eq_pinned]
    exact call
  have frame := ExecFrames.unchanged boot (cov.mono hi) next issued nr nz
  exact ⟨frame.tables,frame.mappings,fun p hp _ => frame.bytes p hp id⟩

end Harness.Proofs.ProcessWorkspace.StartView
