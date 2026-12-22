import Kernel.Proofs.ProcessFileRegularCountExit
import Kernel.Proofs.ProcessFileRegularCountLanding
import Kernel.Proofs.ProcessOutsideRescan

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.SysTransition (AtBadExit)
open ProcessOutside.ScheduleProof (RejectCutsOf)
open ProcessSwitch (beforeUser reclaimedScan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

private theorem invalidBoth {x y : PlatformState} {z : View} {i : Fin 16} {ret : Addr}
    (bad : AtBadExit i ret (view x) z) (mt : Matches z (view y))
    (old : both x.cpu.external) : both y.cpu.external := by
  obtain ⟨a,c,restore,failed,call⟩ := bad.called
  have stack := call.frame
  rw [failed.ram] at stack
  refine readBoth ?_ (restoredBoth restore old)
  intro p hp
  have hi := hp.2
  have away : ¬ Window 0x123ff28 40 p := by unfold Window; omega
  exact (mt.mem p hp.input).trans (stack p away)

theorem rejectsBoth [Kernel.Proofs.NetworkConfig] : RejectCutsOf (Carries both) UserTarget := by
  constructor
  · intro w e sig b i ret k x t p bad cov le _ user
    have answer := p.saved bad.1
    obtain ⟨n,pos,plan⟩ := answer.reclaimOccupied p.resources bad.2
    obtain ⟨cv,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
    obtain ⟨d,y,lo,hi,_,act,out⟩ := beforeUser plan (fun hit => hit.1.kernelEnd)
      atX cv p.selected.ready.core.priv le user
    refine .inr ⟨d,y,by omega,hi,?_,reclaimedScan answer out,out.pick.start⟩
    unfold Carries
    rw [atX,act]
    intro old
    obtain ⟨_,_,_,_,_,orphan,_,_,_,_,mem,pop,_⟩ := out.pick.history
    obtain ⟨_,a,_,_,ex,_,_,_,_,entry,_⟩ := orphan.history
    obtain ⟨_,badExit,mt⟩ := ex.restore
    obtain ⟨_,start,clean⟩ := entry.cleanup
    have roles : Frame ProcessRun.RoleBytes x.cpu.external a.cpu.external :=
      ex.exit.guards.mono fun _ hp => .inr hp
    have live := (keptActive (i := i) roles).mpr (runActive answer.owner.runnable)
    exact cleanupBoth ⟨by decide,by decide⟩ start clean (mem.trans pop) live
      (invalidBoth badExit mt old)
  intro w e sig b m z i ret k x t p scan allowed run bad cov le _ user
  obtain ⟨r,g,kr,rt,_,atG,tf⟩ := beforeUser
    (ProcessOutside.ScheduleProof.Reject.failure p scan allowed run bad)
    (fun hit => hit.control.1.1.1.1.priv.2) p.actual p.covered
    p.reached.loaded.ctx.ready.core.priv le user
  have hb := scan.boot
  have release := trapRejectReleaseOccupied (sig := sig) (m := r)
    hb.1 hb.2.1 tf.exit tf.selected tf.releaseInput tf.field
  obtain ⟨j,c,rj,jt,_,atC,sweep⟩ := beforeUser release (fun hit => hit.1.kernelEnd)
    atG (cov.mono (Nat.le_of_lt rt)) tf.ctx.ready.core.priv (Nat.le_of_lt rt) user
  have tail := sweep.returnOccupied hb tf.ctx tf.exit tf.live
  obtain ⟨d,y,jd,dt,_,act,out⟩ := beforeUser tail (fun hit => hit.1.kernelEnd)
    atC (cov.mono (Nat.le_of_lt jt)) sweep.out.machine.ready.core.priv (Nat.le_of_lt jt) user
  refine .inr ⟨d,y,by omega,dt,?_,tf.scan out,out.entry⟩
  unfold Carries
  rw [p.actual,act]
  intro old
  obtain ⟨_,badExit,mt⟩ := tf.out
  obtain ⟨_,_,_,_,final,_,_,mem,_,_,pop⟩ := out.history
  obtain ⟨_,start,clean⟩ := final.out.cleanup
  have roles : Frame ProcessRun.RoleBytes x.cpu.external g.cpu.external :=
    tf.exit.guards.mono fun _ hp => .inr hp
  have live := (keptActive (i := i) roles).mpr
    ((SlotModel.ProcessRun.Orphan.frame_live (c := x) (.refl _) i).mp tf.live)
  exact cleanupBoth ⟨by decide,by decide⟩ start clean (mem.trans pop) live
    (invalidBoth badExit mt.ordinary old)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
