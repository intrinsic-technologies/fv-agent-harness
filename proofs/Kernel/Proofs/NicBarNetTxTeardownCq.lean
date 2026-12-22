import Kernel.Proofs.NicBarNetTxTeardownFinish
import Kernel.Proofs.RunGuardPhysicalTeardownCqCut
import Kernel.Proofs.RunGuardCost

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant PassiveBytes AdminCut)
open Direct.RunGuardPhysicalTeardown (SentState Before After)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y d : PlatformState} {j k l fin : Nat}

theorem bindV {P : Check} {n i : Nat} {x : PlatformState} {R S : Resume.Post}
    (p : Resume.PlanCost e sig P n i x R)
    (next : ∀ {j y}, R j y → ∃ m, Resume.PlanCost e sig P m j y S) :
    ∃ m, Resume.PlanCost e sig P m i x S :=
  let ⟨m,q⟩ := RunGuardCold.Cost.bindVariable p next
  ⟨n+m,q⟩

theorem replyApartT {a : Addr} {n : Nat} (lo : 0x62a9d6 ≤ a.toNat) (h : a.toNat + n ≤ 0x123ff20)
    (hi : a.toNat + n ≤ 2^64) : Apart ReplyBytes a n :=
  ⟨hi,fun _ hq => replyApart lo h hq⟩

theorem tailWin.input {q : Addr} (h : Window 0x62a9e0 2 q) : Inputs q :=
  PassiveBytes.input (.inr (.inr (.inr (.inr h))))

variable [Kernel.Proofs.NetworkConfig]

theorem cqBranch (s : AfterSq w e sig b j a k c l y fin d) (handler : KernelHandler w e sig)
    (cut : FailedCut w e sig b j a k c) (tables : NicBar.Tables c.cpu.external c.cpu.CR3)
    (eax : (view d).regs[0].setWidth 32 ≠ 0)
    (tail12 : memLoad d.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 12)
    (marker12 : DmaRun.Marker 12 d.cpu.external) :
    ∃ m, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) m fin d
      (fun l' d' => Returned w e sig b j a l' d' ∧ Tx.nicOffline FsRun.lm d') := by
  have p0 := Post.ofSq s
  have hb := p0.live.cut.boot
  have hw := hb.1
  obtain ⟨r,cut0,split⟩ := s.split
  have ip : (view d).pc = 0x20a0bd := s.done.ip
  have dma : d.nic.cfg.dma = c6iMetalLayout.nicDma := by
    have d0 := (DmaRun.config hb sig fin).1
    change (raiseSignal (sig fin) (traceWith e sig b fin)).nic.cfg.dma = c6iMetalLayout.nicDma at d0
    rw [(raised_fields _ _).1,p0.live.cut.actual] at d0
    exact d0
  have empty : d.nic.dev.ctrl.adminTail = none := ((split.2 eax).2.2)
  refine bindV (p0.leaf handler
    (Kernel.Proofs.Registry.PC.TxStopJournal.sqResultK (x := view d) ip) ?_) ?_
  · rintro z ⟨_,_,ram⟩
    rw [ram]
    exact Frame.refl _
  rintro l1 x1 ⟨p1,path1,_,z1,⟨pc1,regs1,ram1⟩,m1⟩
  rw [ite_eq_right eax] at pc1
  have regsX1 : (view x1).regs = (view d).regs := m1.regs.trans regs1
  have bp1 : (view x1).regs[5] = 0x123fed0 := by rw [regsX1]; exact s.rbp
  have sp1 : (view x1).regs[4] = 0x123fe50 := by rw [regsX1]; exact s.done.sp
  refine bindV (p1.leaf handler
    (Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf.callCqK (x := view x1) (m1.pc.trans pc1) bp1 sp1) ?_) ?_
  · intro z hat
    exact hat.frame (replyApartT (by decide) (by decide) (by decide))
      (replyApartT (by decide) (by decide) (by decide))
  rintro l2 x2 ⟨p2,path2,_,z2,hat,m2⟩
  obtain ⟨r2,cut2⟩ := cqCut cut0 split eax s.before s.ordered (path1.trans path2)
  have call := Kernel.Proofs.Direct.SlotModel.NetRun.Destroy.AtAdmin.matched hat
    ⟨m2.pc,m2.regs,m2.flags,m2.mem⟩
  have t1 : Frame (Window 0x62a9e0 2) d.cpu.external x1.cpu.external := by
    have hm := m1.mem.mono (Q := Window 0x62a9e0 2) fun _ hq => tailWin.input hq
    rw [ram1] at hm
    exact hm
  have t2 : Frame (Window 0x62a9e0 2) (view x1).ram z2.ram :=
    hat.frame (winApartBelow (by decide) (by decide)) (winApartBelow (by decide) (by decide))
  have tailFr : Frame (Window 0x62a9e0 2) d.cpu.external x2.cpu.external :=
    (t1.trans t2).trans (m2.mem.mono fun _ hq => tailWin.input hq)
  have areaT : Inside (Window 0x62a9e0 2) 0x62a9e0 2 := ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have tail0 : memLoad (view x2).ram 0x62a9e0 16 = BitVec.ofNat 16 12 :=
    (tailFr.load (n := 16) areaT).trans tail12
  obtain ⟨_,_,_,_,packet⟩ := p0.sent
  obtain ⟨_,active⟩ := packet.receiver
  have acq := RunService.AcqSafe.through dma empty (active.acqChecks (path1.trans path2) fun s =>
    let q := RunService.QuietCpu.kernel s.1.1.kernel
    ⟨q.cpu.acq q.empty,q.cpu.preserves q.empty q.register⟩)
  have marker0 : DmaRun.Marker 12 (view x2).ram := marker12.frame acq.2
  have order : k ≤ l2 :=
    p2.ticks.fold (fun n _ => k ≤ n) (Nat.le_refl k) fun _ _ _ _ prior _ _ => Nat.le.step prior
  obtain ⟨n3,plan3⟩ := Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.adminRunSplitPollKeptCertified
    (h := 12) (k := l2) handler p2.ready p2.state call tail0 (by decide) rfl p2.off
    p2.live.visit.calibrated.nonzero (tables.kept ((keptSymm cut.kept).trans p2.keptA)) cut2
    (by decide) marker0 p2.live.memory p2.live.active
  have complete := Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Mac.bellComplete
    (k0 := l2) cut.adopted order
  refine bindV (adminRunLive p2.live p2.sent p2.off complete plan3) ?_
  rintro fin3 d3 ⟨⟨done2,split2,keptXD,dataXD⟩,live3,sent3,off3,ticks3,ans3⟩
  have keep := Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.AdminDone.keep hw done2
  have p3 : Post w e sig b j a k c fin3 d3 :=
    ⟨live3,After.cq p2.after cut2 split2.1,sent3,off3,done2.ready,done2.state,
      p2.ticks.trans ticks3,p2.answer.trans ans3,p2.keptA.trans keptXD,p2.dataA.trans dataXD,
      p2.reply.trans (keep.mono fun _ hq =>
        (Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.replyBell (w := w) hw hq).1)⟩
  have s1 : Frame (Window 0x123fed8 72) d.cpu.external x1.cpu.external := by
    have hm := m1.mem.mono (Q := Window 0x123fed8 72) fun _ hq => stackWin hq
    rw [ram1] at hm
    exact hm
  have s2 : Frame (Window 0x123fed8 72) (view x1).ram z2.ram :=
    hat.frame (winApart (by decide) (by decide)) (winApart (by decide) (by decide))
  have s3 : Frame (Window 0x123fed8 72) (view x2).ram d3.cpu.external :=
    keep.mono fun q hq => Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.callerStack
      (stackWin hq) (by unfold Window at hq; omega)
  have stack3 : Frame (Window 0x123fed8 72) c.cpu.external d3.cpu.external :=
    (((s.stack.trans s1).trans s2).trans (m2.mem.mono fun _ hq => stackWin hq)).trans s3
  exact ⟨_,finish p3 handler cut done2.ip done2.sp stack3⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
