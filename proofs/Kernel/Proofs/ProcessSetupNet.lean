import Kernel.Proofs.ProcessSetupNetSpec
import Kernel.Proofs.ProcessFilesInitialFrame
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.AssemblyRxLive
import Kernel.Proofs.VisitTxSendRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry ServiceVisits VisitInvariant PhysicalTick)
open SlotModel.SysTransition (IssuedCall OutsideCall OutsideS ScratchAway)
open SlotModel.Schedule (HeldBytes)
open SlotModel.NetRow
open Assembly.Slice (AnswerStop)
open ProcessSwitch (byUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {k j l n t : Nat} {ip : Addr}

private theorem networkCut {S : Addr → Prop} (h : ServiceAt w e sig b k j l)
    (away : ScratchAway S)
    (record : ∀ {p : Addr}, FsRun.Records p → OutsideCall 0 p → OutsideS 0 S p)
    (frame : Frame (OutsideS 0 S) (traceWith e sig b j).cpu.external c.cpu.external)
    (stop : AnswerStop w e sig b j 0 t c) (lo : j < t) (hi : t ≤ l) :
    ServiceCut w e sig b j l := by
  have held := OutsideS.held (v := 1) away frame (by decide)
  exact ⟨t,c,lo,hi,h.initial.metadata (frame.mono fun _ hp =>
    record (FsRun.TableBytes.records (.inl hp)) (ProcessFiles.metaOut hp)),
    held.mono fun _ hp => HeldBytes.ofParked hp,.inl stop⟩

private theorem receiveCut (h : ServiceAt w e sig b k j l)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35) :
    ServiceCut w e sig b j l := by
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
    h.entry
  have queue := h.entry.prior.2.2 (.inl h.entry.src.user.cpu.ready.slot.user.cpl)
  have res : RxResident e sig b j (traceWith e sig b j) := by
    intro up
    obtain ⟨_,head,_,managed⟩ := queue.1 up
    exact ⟨head,managed.toMarked.toBetween.toResident⟩
  obtain ⟨_,_,plan⟩ := rxAnswerPlanGuard ent.backedVisit.forgetBacking call svc nr
    (rxCallCutOfEntry ent call res)
  obtain ⟨t,c,lo,hi,_,_,out,stop⟩ :=
    byUser plan (fun s => s.1.1.priv) rfl h.entry.here.covered h.lt h.user.1
  exact networkCut h rxApart rxRecord out.frame stop (by omega) hi

private theorem transmitCut (h : ServiceAt w e sig b k j l)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 34) :
    ServiceCut w e sig b j l := by
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
    h.entry
  have queue := h.entry.prior.2.2 (.inl h.entry.src.user.cpu.ready.slot.user.cpl)
  have base := ent.backedVisit.forgetBacking
  obtain ⟨_,_,dispatch⟩ := VisitTx.dispatchPlan base call svc nr
  obtain ⟨i,a,ji,il,pre,_,d,init⟩ :=
    byUser dispatch (fun s => s.priv) rfl h.entry.here.covered h.lt h.user.1
  obtain ⟨_,_,run⟩ := VisitTx.Clean.body d ent call nr init queue.1
  obtain ⟨m,x,im,ml,path,_,hist,out⟩ :=
    byUser run (fun s => s.priv) init.actual init.covered il h.user.1
  have finish {u : Nat} {y : PlatformState} (iu : i ≤ u) (ul : u ≤ l)
      (body : Span e sig (PhysicalTick VisitInvariant w e sig b) i a u y)
      (ret : VisitTx.Returned w e sig b j a u y) : ServiceCut w e sig b j l := by
    have cur := base.cut (pre.trans body)
    have reply := VisitTx.Clean.reply ret (SlotModel.kernelHandler call.env) d body
    obtain ⟨t,c,ut,tl,tail,_,_,_,ans⟩ :=
      byUser reply (fun s => s.priv) cur.actual cur.covered ul h.user.1
    have stop := ans.stop ent call ((pre.trans body).trans tail) (by omega)
    exact networkCut h VisitTx.apart VisitTx.keepRecord ans.frame stop (by omega) tl
  rcases out with ret | fail
  · exact finish (by omega) ml path ret
  have first : Span e sig DmaRun.KernelData (j+1) (traceWith e sig b (j+1)) i a :=
    (rxPrefixGuarded b ent.here.boot.1 d.path).map fun _ _ _ _ _ s => VisitTx.Clean.cpuData s
  have good := VisitTx.Clean.through ent call queue.1 queue.2 (first.trans hist)
    (fun off => fail.up (d.down off))
  obtain ⟨_,_,teardown⟩ := VisitTx.Teardown.plan call fail (d.failedTables fail) good.1 good.2
  have cur := base.cut (pre.trans path)
  obtain ⟨u,y,mu,ul,after,_,ret,_⟩ :=
    byUser teardown (fun s => s.priv) cur.actual cur.covered ml h.user.1
  exact finish (by omega) ul (path.trans after) ret

theorem serviceNet : ServiceNet := by
  intro w e sig b k j l n ip h call num
  have o := call.start.origin
  have svc := (o.roles.active_service o.entered.2.1 o.runnable o.current).1
  rcases num with tx | rx
  · exact transmitCut h call svc (BitVec.eq_of_toNat_eq (by simpa using tx))
  exact receiveCut h call svc (BitVec.eq_of_toNat_eq (by simpa using rx))

end Kernel.Proofs.Direct.ProcessSetup
