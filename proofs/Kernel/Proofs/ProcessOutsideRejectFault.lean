import Kernel.Proofs.ProcessOutsideRescanFrames
import Kernel.Proofs.ProcessOutsideRejectSweep
import Kernel.Proofs.ProcessOutsideRejectRich
import Kernel.Proofs.RunGuardPhysicalTrapOccupied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open SlotModel.FaultDispatch (RestorePoint ExitStack CleanupStep IdleControl exitLive)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.Schedule (stateWord)
open ProcessSwitch (InvalidReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f g x z : PlatformState} {k l m t : Nat} {i : Fin 16} {ret : Addr}

theorem control {o : StepObs} (s : Tick w e sig k f g o) : IdleControl w e sig k f g o := by
  obtain ⟨⟨step,safe,fr⟩,ctrl⟩ := s.control.1.1
  exact ⟨⟨⟨step,safe,fr.mono (fun _ hp => .inl hp)⟩,ctrl⟩,s.control.2⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem runPositions {P : Check} {R : Resume.Post} {n : Nat}
    (plan : Resume.PlanCost e sig P n l z R)
    (step : ∀ {r a c obs}, P r a c obs → Frame PositionBytes a.cpu.external c.cpu.external)
    (priv : ∀ {r a c obs}, P r a c obs → c.cpu.CPL = 0) (start : z.cpu.CPL = 0)
    (actual : traceWith e sig b l = z) (cov : CoveredPrefix e sig b l) (le : l ≤ t) :
    (Between (traceWith e sig b) l t ∧ (traceWith e sig b t).cpu.CPL = 0) ∨
      ∃ q d, l+n ≤ q ∧ q < t ∧ Between (traceWith e sig b) l q ∧
        PositionSpan (traceWith e sig b) l q ∧ Span e sig P l z q d ∧
        traceWith e sig b q = d ∧ R q d := by
  have cut {q d} (path : Span e sig P l z q d) : Between (traceWith e sig b) l q := by
    unfold Between
    rw [actual,(path.traced actual cov).2.1]
    exact path.fold (fun _ c => ProcessFiles.Update z.cpu.external c.cpu.external)
      ⟨fun _ _ _ _ _ => rfl,id⟩ fun _ _ _ _ prev _ hit =>
        prev.trans (metadata ((step hit).mono fun _ hp => .inl (.inl (.inl hp))))
  have partialCut {d} (path : Span e sig P l z t d) : (traceWith e sig b t).cpu.CPL = 0 := by
    rw [(path.traced actual cov).2.1]
    exact path.fold (fun _ c => c.cpu.CPL = 0) start fun _ _ _ _ _ _ hit => priv hit
  rcases plan.until le with ⟨q,d,path,lo,hi,out⟩ | ⟨d,path⟩
  · rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact .inl ⟨cut path,partialCut path⟩
    exact .inr ⟨q,d,lo,lt,cut path,positionSpan path actual cov step,path,
      (path.traced actual cov).2.1,out⟩
  exact .inl ⟨cut path,partialCut path⟩

theorem faultTail (tf : TrapFailure w e sig b x i ret k f m g)
    (s : TrapSweep w e sig i m g l z)
    (actual : traceWith e sig b l = z) (cov : CoveredPrefix e sig b t) (le : l ≤ t) :
    (Between (traceWith e sig b) l t ∧ (traceWith e sig b t).cpu.CPL = 0) ∨
      ∃ q d, l < q ∧ q < t ∧ Between (traceWith e sig b) l q ∧
        PositionSpan (traceWith e sig b) l q ∧ TrapReaped w e sig i m g q d := by
  have hb := tf.src.boot
  rcases runPositions (s.scanTrace hb.2.1)
    (fun hit p hp => Or.elim hp (actionRead hit.action p) (trapPool hb.1 hit.detail.control.1.1.1.1 p))
    (fun hit => hit.detail.control.1.1.1.1.priv.2) s.out.machine.ready.core.priv actual (cov.mono le) le
    with done | ⟨n,u,lo,lt,left,scanFrames,raw,atU,src,cache,root,pc,sp,mem⟩
  · exact .inl done
  have scan := raw.map (Q := TrapScanStep w e sig) fun _ _ _ _ _ hit => hit.logged
  have path := s.path.trans (scan.map fun _ _ _ _ _ hit => TrapScanStep.cleanup hit)
  have here := src.context tf.ctx (s.out.caches.trans cache) (CleanupStep.dataBlock path)
  have cert := pop (u := u) tf.exit s.out pc sp mem
  have plan := ScanLog.followTrap (P := Return.kept) (sig := sig) (k := n)
    (SlotModel.Trap.handler hb.2.1) here.ready here.back here.segments
    (fun p hp => Inputs.stable hb.1 (input p hp)) (Return.filtered cert) (.refl _)
  rcases runPositions plan (fun hit => trapPositions hb.1 hit)
    (fun hit => hit.control.1.1.1.1.priv.2) here.ready.core.priv atU
    (cov.mono (Nat.le_of_lt lt)) (Nat.le_of_lt lt)
    with last | ⟨q,d,len,hi,right,popFrames,steps,_,ready,back,_,keep,data,caches,_,y,⟨res,same⟩,mt⟩
  · exact .inl ⟨left.trans last.1,last.2⟩
  have tail := steps.map (Q := IdleControl w e sig) fun _ _ _ _ _ hit => control hit
  have fr := mt.mem
  rw [same] at fr
  have tables := fr.mono (Q := BootPT.area) fun _ hp => Inputs.tables hp
  have final := here.transfer ready back keep data (caches.cs here.cs) (caches.stack here.ss) tables
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  exact .inr ⟨q,d,by omega,hi,left.trans right,scanFrames.trans popFrames,
    ⟨l,z,n,u,s,scan,lo,mem,tail,len,fr⟩,final,keep.root.trans root,
    exitRestoreRoot (d := d) stack s.out (mem.trans fr),
    ⟨mt.pc.trans res.pc,by rw [mt.regs,res.sp],by rw [mt.regs,res.tf],
      (mt.mem.load (by direct_bounds)).trans res.ret⟩,
    exitLive (u := u) (f := d) s.out mem fr⟩

theorem fault (release : ProcRelease) (cleanup : Exec.Cleanup)
    (p : RestorePoint w e sig b m z i ret k f) (h : WaitingScan w e sig b m z none ret)
    (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (run : stateWord z.cpu.external i = 1)
    (bad : InvalidReply i f) (cov : CoveredPrefix e sig b t) (le : k ≤ t) :
    RestartCut w e sig b k t := by
  rcases throughPlan (failure p h allowed run bad)
    (fun _ hit => update (trapFrame h.boot.1 hit)) p.actual p.covered le
    with done | ⟨r,a,kr,rt,head,_,act,tf⟩
  · exact .inl done
  have plan := sweep (l := r) (sig := sig) release cleanup h.boot tf.exit tf.selected
    tf.releaseInput tf.resources.tables tf.field
  rcases throughPlan plan (fun _ hit => hit.2) act (cov.mono (Nat.le_of_lt rt)) (Nat.le_of_lt rt)
    with done | ⟨l,y,rl,lt,mid,_,atY,s⟩
  · exact .inl (head.trans done)
  rcases faultTail tf s atY cov (Nat.le_of_lt lt) with done | ⟨q,d,lq,qt,tail,_,out⟩
  · exact .inl ((head.trans mid).trans done.1)
  exact .inr ⟨q,d,by omega,qt,(head.trans mid).trans tail,tf.scan out,out.entry⟩

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
