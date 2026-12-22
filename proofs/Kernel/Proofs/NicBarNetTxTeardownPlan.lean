import Kernel.Proofs.NicBarNetTxTeardownCq
import Kernel.Proofs.SysCallAdminDestroyNext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant PassiveBytes AdminCut VisitBacking PhysicalPlan)
open Direct.RunGuardPhysicalTeardown (SentState Before After)
open Direct.SlotModel.NetRun.Admin.X.Low (AdminTickS AdminSplitSq)
open Direct.SlotModel.NetRun.Admin (AdminDone)
open Direct.SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y : PlatformState} {j k l t p n : Nat} {f : ByteArray} {ip : Addr}

theorem sqRunNext (handler : KernelHandler w e sig) (cut : FailedCut w e sig b j a k c)
    (tables : NicBar.Tables c.cpu.external c.cpu.CR3)
    (head : c.nic.dev.adminHead = 11) (clean : c.nic.dev.ctrl.failed = false)
    (at0 : AtSqR w e sig b j a k c t p f l y) :
    ∃ n, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n l y
      (fun fin d => AfterSq w e sig b j a k c l y fin d ∧
        memLoad d.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 12 ∧ DmaRun.Marker 12 d.cpu.external) := by
  have pre := at0.pre
  have hb := pre.live.cut.boot
  have hw := hb.1
  obtain ⟨_,_,_,_,_,_,failed,fly⟩ := cut.failed
  have kspan : Span e sig (SlotModel.KernelChecked w e sig) k c l y :=
    pre.path.map fun _ _ _ _ _ s => s.kernel
  have ready0 : HighCert.Ready w e y :=
    Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.readyAfter failed.ready pre.ready pre.keptC kspan
  obtain ⟨x,z,hat,mz⟩ := at0.call
  have call := Kernel.Proofs.Direct.SlotModel.NetRun.Destroy.AtAdmin.matched hat
    ⟨mz.pc,mz.regs,mz.flags,mz.mem⟩
  have tailC : memLoad c.cpu.external 0x62a9e0 16 = 11 := by
    have adm := fly.live.cut.balance.admin
    rw [fly.live.cut.actual] at adm
    exact adm fly.up
  have areaT : Inside AboveR 0x62a9e0 2 := ⟨by decide,by decide,fun _ lo hi => .inl (.inr ⟨lo,hi⟩)⟩
  have tail0 : memLoad (view y).ram 0x62a9e0 16 = BitVec.ofNat 16 11 :=
    (at0.above.load (n := 16) areaT).trans tailC
  obtain ⟨r,cutK⟩ := cut.adminCut head clean
  have cut0 : AdminCut w e sig b .sq r [] l y := adminCutThrough kernelEffects cutK kspan
  have ordered : DmaRun.Ordered y.nic.dev :=
    (fly.ordered head).view (cutK.idle.through hb cutK.active.scheduled.actual cutK.covered
      (kspan.map fun _ _ _ _ _ s => (kernelEffects s).1)).2
  have dma : c.nic.cfg.dma = c6iMetalLayout.nicDma := by
    have d0 := (DmaRun.config hb sig k).1
    change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = c6iMetalLayout.nicDma at d0
    rw [(raised_fields _ _).1,fly.live.cut.actual] at d0
    exact d0
  have empty : c.nic.dev.ctrl.adminTail = none := by
    have em := fly.flight.idle.empty
    rw [fly.flight.actual] at em
    exact em
  have acq := RunService.AcqSafe.through dma empty (cutK.active.acqChecks pre.path fun s =>
    let q := RunService.QuietCpu.kernel s.kernel
    ⟨q.cpu.acq q.empty,q.cpu.preserves q.empty q.register⟩)
  have marker0 : DmaRun.Marker 11 (view y).ram := (fly.markers.frame acq.2).sq
  have marker1 : DmaRun.Marker 12 (view y).ram := (fly.markers.frame acq.2).cq
  obtain ⟨n,plan⟩ := Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.adminRunSplitPollNextCertified
    (h := 11) (k := l) handler ready0 pre.state call tail0 (by decide) rfl at0.off
    pre.live.visit.calibrated.nonzero (tables.kept pre.keptC) cut0 (by decide) marker0 marker1
    pre.live.memory pre.live.active
  have sent0 : SentState w e sig b l y :=
    pre.path.fold (fun t z => SentState w e sig b t z) (SentState.failed cut)
      fun _ _ _ _ old edge s =>
        let q := RunService.QuietCpu.kernel s.kernel
        (old.step hb edge s.tick (q.cpu.preserves q.empty q.register)).2.2
  have before0 : Before w e sig b l y := (Before.failed cut).kernel hb kspan
  have complete := Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Mac.bellComplete
    (k0 := l) cut.adopted pre.order
  refine ⟨n,((adminRunLive pre.live sent0 at0.off complete plan).history).weaken ?_⟩
  rintro fin d ⟨phys,_,⟨done,split,keptYD,dataYD,tail12,marker12⟩,live,sent,off,ticks,ans⟩
  have keep := Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.AdminDone.keep hw done
  have stackKeep : Frame (Window 0x123fed8 72) (view y).ram d.cpu.external :=
    keep.mono fun q hq => Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.callerStack
      (Above.input (.inl hq)) (by unfold Window at hq; omega)
  have bpIn : Inside Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.AdminKeep 0x123fed0 8 := by
    have e1 : (0x123fed0 : Addr).toNat = 0x123fed0 := rfl
    refine ⟨by decide,by decide,fun q lo hi => ?_⟩
    rw [e1] at lo hi
    exact Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.callerStack
      (SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩))) (by omega)
  refine ⟨⟨done,⟨r,cut0,split⟩,before0,ordered,live,sent,off,(pre.path.map fun _ _ _ _ _ s => s.tick).trans ticks,
    pre.answer.trans ans,pre.keptA.trans keptYD,pre.dataA.trans dataYD,?_,?_,?_,?_,
    done.bp.trans at0.rbp⟩,tail12,marker12⟩
  · exact (cut.frame.trans (at0.above.mono fun _ hq => .inr hq)).trans
      (keep.mono fun _ hq => (Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.replyBell (w := w) hw hq).1)
  · exact (at0.above.mono fun _ hq => .inl (.inl hq)).trans stackKeep
  · exact (keep.load (n := 64) bpIn).trans at0.bp
  · exact cut0.back.through phys

theorem plan (call : IssuedCall w e sig b j 0 n ip) (cut : FailedCut w e sig b j a k c)
    (tables : NicBar.Tables c.cpu.external c.cpu.CR3)
    (head : c.nic.dev.adminHead = 11) (clean : c.nic.dev.ctrl.failed = false) :
    PhysicalPlan VisitInvariant w e sig b
      (fun l y => Returned w e sig b j a l y ∧ Tx.nicOffline FsRun.lm y) k c := by
  have handler : KernelHandler w e sig := kernelHandler call.env
  obtain ⟨t,p,f,n1,pos,plan1⟩ := toSqR handler cut
  have step : ∀ {l y}, AtSqR w e sig b j a k c t p f l y →
      ∃ m, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) m l y
        (fun l' y' => Returned w e sig b j a l' y' ∧ Tx.nicOffline FsRun.lm y') := by
    intro l y at0
    obtain ⟨n2,plan2⟩ := sqRunNext handler cut tables head clean at0
    refine bindV plan2 ?_
    rintro fin d ⟨s,tail12,marker12⟩
    by_cases eax : (view d).regs[0].setWidth 32 = 0
    · exact ⟨_,noCq s handler cut eax⟩
    · exact cqBranch s handler cut tables eax tail12 marker12
  obtain ⟨m,whole⟩ := RunGuardCold.Cost.bindVariable plan1 step
  exact ⟨n1+m,Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),whole⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
