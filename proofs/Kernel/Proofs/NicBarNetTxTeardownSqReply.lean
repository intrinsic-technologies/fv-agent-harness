import Kernel.Proofs.NicBarNetTxTeardownSq

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant Widen PassiveBytes)
open Direct.EgressRun (InFlight)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Avoid.TxFlag (stopped)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y : PlatformState} {j k l t p : Nat} {f : ByteArray}

def AboveR (q : Addr) : Prop := Above q ∨ ReplyBytes q

omit [Kernel.Proofs.NetworkConfig] in
theorem AboveR.input {q : Addr} (h : AboveR q) : Inputs q :=
  h.elim Above.input fun r => r.1

omit [Kernel.Proofs.NetworkConfig] in
theorem replyApart {a : Addr} {n : Nat} {q : Addr} (lo : 0x62a9d6 ≤ a.toNat) (h : a.toNat + n ≤ 0x123ff20)
    (hq : ReplyBytes q) : q.toNat < a.toNat ∨ a.toNat + n ≤ q.toNat := by
  rcases hq.2 with low | area | win | win
  · omega
  · unfold BootPT.area at area; omega
  · unfold Window at win; omega
  · unfold Window at win; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem stackApartR {a : Addr} {n : Nat} (lo : 0x62a9e2 ≤ a.toNat) (h : a.toNat + n ≤ 0x123fed8) :
    Apart AboveR a n :=
  ⟨(stackApart lo h).1,fun q hq => hq.elim ((stackApart lo h).2 q)
    (replyApart (by omega) (by omega))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem aboveRStop (x : View) :
    Frame AboveR x.ram (memStore (NetRun.Stop.runStack x) 0x62a9d8 0#32) := by
  unfold NetRun.Stop.runStack
  have flag : Apart AboveR (0x62a9d8 : Addr) (32/8) :=
    ⟨(aboveApart (a := (0x62a9d8 : Addr)) (n := 32/8) (by decide)).1,fun q hq =>
      hq.elim ((aboveApart (by decide)).2 q) (replyApart (by decide) (by decide))⟩
  exact (((BootPT.store_frame _ _ _ (stackApartR (by decide) (by decide))).trans
    (BootPT.store_frame _ _ _ (stackApartR (by decide) (by decide)))).trans
    (BootPT.store_frame _ _ _ (stackApartR (by decide) (by decide)))).trans
    (BootPT.store_frame _ _ _ flag)

structure AtSqR (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (a : PlatformState) (k : Nat) (c : PlatformState) (t p : Nat) (f : ByteArray)
    (l : Nat) (y : PlatformState) : Prop where
  pre : Pre w e sig b j a k c t p f l y
  off : Tx.nicOffline FsRun.lm y
  call : ∃ x z, Kernel.Proofs.Direct.SlotModel.NetRun.Destroy.AtAdmin .sq 0x123fe90 x z ∧ Matches z (view y)
  above : Frame AboveR c.cpu.external y.cpu.external
  bp : memLoad y.cpu.external 0x123fed0 64 = (view c).regs[5]
  rbp : (view y).regs[5] = 0x123fed0

theorem toSqRPlan {m h : Nat} {u : View} (handler : KernelHandler w e sig)
    (cut : FailedCut w e sig b j a k c) (failed : NetRun.TxComplete.Failed w e u c)
    (fly : Flying w e sig b j m p h f k c) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) (4 + (1 + ((2+6) + ((3+15) + 0)))) k c
      (fun l y => AtSqR w e sig b j a k c m p f l y) := by
  have start : Pre w e sig b j a k c m p f k c :=
    ⟨fly.live,fly.flight,.zero _ _,cut.answer,failed.ready.toReady,failed.state,cut.kept,cut.data,
      .refl _⟩
  have tailC : memLoad c.cpu.external 0x62a9e0 16 = 11 := by
    have adm := fly.live.cut.balance.admin
    rw [fly.live.cut.actual] at adm
    exact adm fly.up
  refine (start.leaf handler
    (Kernel.Proofs.Registry.PC.TxStopJournal.stopPushK (x := view c) failed.ip failed.sp)).bind ?_
  rintro l1 y1 ⟨r1,z1,⟨pc1,sp1,bp1,bx1,di1,ram1⟩,m1⟩
  refine (r1.flag handler pc1 m1 cut.adopted r1.order).bind ?_
  rintro l2 y2 ⟨r2,off2,m2⟩
  have fr2s : Frame Inputs (memStore (NetRun.Stop.runStack (view c)) 0x62a9d8 0#32) (view y2).ram := by
    have hm := m2.mem
    simp only [stopped] at hm
    rw [ram1] at hm
    exact hm
  have fr2 : Frame AboveR c.cpu.external y2.cpu.external :=
    (aboveRStop (view c)).trans (fr2s.mono fun _ hq => hq.input)
  have pc2 : (view y2).pc = 0x209430 := m2.pc
  have regs2 : (view y2).regs = z1.regs := m2.regs
  have arg2 : (view y2).regs[7] = 1 := by rw [regs2,di1]; exact failed.di
  have sp2 : (view y2).regs[4] = 0x123fec0 := by rw [regs2]; exact sp1
  have saved2 : NetRun.Stop.RunSaved (view c).regs (view y2).ram :=
    runSavedFrame (NetRun.Stop.runSaved (x := view c) failed.ret) fr2s
  have areaT : Inside AboveR 0x62a9e0 2 := ⟨by decide,by decide,fun _ lo hi => .inl (.inr ⟨lo,hi⟩)⟩
  have tail2 : memLoad (view y2).ram 0x62a9e0 16 = 11 := (fr2.load (n := 16) areaT).trans tailC
  have cert3 : Registry.PC.PhysicalJournal.Cert (2+6) (view y2) (fun z => z.pc = 0x20a050 ∧
      z.regs[4] = 0x123fed8 ∧ z.regs[3] = (view c).regs[3] ∧ z.regs[5] = (view c).regs[5] ∧
      z.ram = (view y2).ram) := by
    refine (Kernel.Proofs.Registry.PC.TxStopJournal.stopJeK (x := view y2) pc2 arg2).bind (m := 6) fun y hy => ?_
    have sv : NetRun.Stop.RunSaved (view c).regs y.ram := by rw [hy.2.2]; exact saved2
    refine AvoidCert.weaken (Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf.branchK hy.1 (by rw [hy.2.1]; exact sp2) sv) ?_
    rintro z (⟨_,pp⟩ | ⟨ne,_⟩)
    · exact ⟨pp.pc,pp.sp,pp.bx,pp.bp,pp.ram.trans hy.2.2⟩
    · exact absurd (by rw [hy.2.2]; exact tail2) ne
  refine (r2.leaf handler cert3).bind ?_
  rintro l3 y3 ⟨r3,z3,⟨pc3,sp3,bx3,bp3,ram3⟩,m3⟩
  have fr3 : Frame AboveR c.cpu.external y3.cpu.external := by
    have hm := m3.mem.mono (Q := AboveR) fun _ hq => hq.input
    rw [ram3] at hm
    exact fr2.trans hm
  have flag3 : Frame (Window 0x62a9d8 4) y2.cpu.external y3.cpu.external := by
    have hm := m3.mem.mono (Q := Window 0x62a9d8 4) fun _ hq => flagWin.input hq
    rw [ram3] at hm
    exact hm
  have ip4 : (view y3).pc = 0x20a050 := m3.pc.trans pc3
  have sp4 : (view y3).regs[4] = 0x123fed8 := by rw [m3.regs]; exact sp3
  have bpv : (view y3).regs[5] = (view c).regs[5] := by rw [m3.regs]; exact bp3
  have cert4 : Registry.PC.PhysicalJournal.Cert (3+15) (view y3) (fun z => ∃ x,
      Kernel.Proofs.Direct.SlotModel.NetRun.Destroy.AtAdmin .sq 0x123fe90 x z ∧ x.ram = memStore (view y3).ram 0x123fed0 (view y3).regs[5] ∧ x.regs[5] = 0x123fed0) := by
    refine (Kernel.Proofs.Registry.PC.TxStopJournal.beginK (x := view y3) ip4 sp4).bind (m := 15) fun y hy => ?_
    exact AvoidCert.weaken (Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf.callSqK hy.1 hy.2.2.1 hy.2.1) fun z hat => ⟨y,hat,hy.2.2.2,hy.2.2.1⟩
  refine (r3.leaf handler cert4).weaken ?_
  rintro l4 y4 ⟨r4,z4,⟨x4,at4,ram4,rbx4⟩,m4⟩
  have rbp4 : (view y4).regs[5] = 0x123fed0 := by
    rw [m4.regs,at4.keep 5 (by decide) (by decide)]
    exact rbx4
  have push : Frame AboveR (view y3).ram x4.ram := by
    rw [ram4]
    exact BootPT.store_frame _ _ _ (stackApartR (by decide) (by decide))
  have call : Frame AboveR x4.ram z4.ram :=
    at4.frame (stackApartR (by decide) (by decide)) (stackApartR (by decide) (by decide))
  have above4 : Frame AboveR c.cpu.external y4.cpu.external :=
    ((fr3.trans push).trans call).trans (m4.mem.mono fun _ hq => hq.input)
  have flagPush : Frame (Window 0x62a9d8 4) (view y3).ram x4.ram := by
    rw [ram4]
    exact BootPT.store_frame _ _ _ (winApartBelow (by decide) (by decide))
  have flagCall : Frame (Window 0x62a9d8 4) x4.ram z4.ram :=
    at4.frame (winApartBelow (by decide) (by decide)) (winApartBelow (by decide) (by decide))
  have off4 : Tx.nicOffline FsRun.lm y4 :=
    offFrame off2 (((flag3.trans flagPush).trans flagCall).trans
      (m4.mem.mono fun _ hq => flagWin.input hq))
  have stack : Inside Inputs 0x123fed0 8 :=
    (Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.stack8 (by decide) (by decide)).mono
      fun _ => Workspace.input
  have bpX : memLoad x4.ram 0x123fed0 64 = (view c).regs[5] := by
    rw [ram4,← bpv]
    exact memLoad_memStore_same _ _ _ (by decide) (by decide)
  have bpWin : Inside (Window 0x123fed0 8) 0x123fed0 8 := ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have bpZ : memLoad z4.ram 0x123fed0 64 = (view c).regs[5] :=
    ((at4.frame (winApart (by decide) (by decide)) (winApart (by decide) (by decide))).load (n := 64) bpWin).trans bpX
  exact ⟨r4,off4,⟨x4,z4,at4,m4⟩,above4,(m4.mem.load (n := 64) stack).trans bpZ,rbp4⟩

theorem toSqR (handler : KernelHandler w e sig) (cut : FailedCut w e sig b j a k c) :
    ∃ t p f n, 0 < n ∧ Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n k c
      (fun l y => AtSqR w e sig b j a k c t p f l y) := by
  obtain ⟨m,p,_,f,_,_,failed,fly⟩ := cut.failed
  exact ⟨m,p,f,_,by decide,toSqRPlan handler cut failed fly⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
