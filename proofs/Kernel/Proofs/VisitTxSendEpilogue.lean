import Kernel.Proofs.VisitTxSendChoices
import Kernel.Proofs.VisitTxSendPoll
import Kernel.Proofs.AssemblyQueueRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.NetRun.Send (Complete Exit Untouched Tail)
open Direct.SlotModel.NetRun.TxComplete (TxP saved Done)
open Direct.NetRun.DenialVisit (QueueCut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d z : PlatformState} {j i k t p h : Nat} {f : ByteArray} {q : Addr} {x y u : View}

structure LastCall (x y : View) : Prop where
  pc : y.pc = 0x2095e0
  sp : y.regs[4] = 0x123ff18
  len : y.regs[7] = x.regs[2]
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  idx : y.regs[15] = x.regs[15]
  fetch : memLoad y.ram 0x123ff18 64 = 0x200cae

omit [Kernel.Proofs.NetworkConfig] in
theorem LastCall.matched (enter : Complete x u y) (mt : Matches y (view d)) :
    LastCall x (view d) := by
  have area : Inside Direct.Inputs 0x123ff18 8 :=
    (NetRun.TxComplete.stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  exact ⟨mt.pc.trans enter.pc,by rw [mt.regs,enter.sp],by rw [mt.regs,enter.len],
    by rw [mt.regs,enter.bx],by rw [mt.regs,enter.bp],by rw [mt.regs,enter.idx],
    (mt.mem.load (n := 64) area).trans enter.fetch⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem LastCall.saved (call : LastCall x y) :
    memLoad (saved y) 0x123fee8 64 = x.regs[3] ∧
    memLoad (saved y) 0x123ff10 64 = x.regs[5] ∧
    memLoad (saved y) 0x123ff08 64 = x.regs[15] := by
  unfold NetRun.TxComplete.saved
  refine ⟨?_,?_,?_⟩
  · rw [read_past _ _ _ _ _ (by decide),read_back _ _ _ (by decide) (by decide)]
    exact call.bx
  · iterate 6 rw [read_past _ _ _ _ _ (by decide)]
    rw [read_back _ _ _ (by decide) (by decide)]
    exact call.bp
  · iterate 5 rw [read_past _ _ _ _ _ (by decide)]
    rw [read_back _ _ _ (by decide) (by decide)]
    exact call.idx

theorem LastCall.exit (call : LastCall x y) (done : Done w e y d) :
    Exit x x.regs[2] (view d) :=
  ⟨done.ip,done.sp,done.bx.trans call.saved.1,done.bp.trans call.saved.2.1,
    done.r15.trans call.saved.2.2,done.ax.trans call.len⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem headArea : Inside Untouched 0x62a9e4 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro q lo hi
  change 0x62a9e4 ≤ q.toNat at lo
  change q.toNat < 0x62a9e6 at hi
  exact ⟨Workspace.input (.inl (by omega)),by unfold Window; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tailArea : Inside TxP 0x62a9e6 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro q lo hi
  change 0x62a9e6 ≤ q.toNat at lo
  change q.toNat < 0x62a9e8 at hi
  exact .inr ⟨Workspace.input (.inl (by omega)),by unfold Window; omega,by unfold Window; omega⟩

theorem Published.indices (out : Published w e sig b j p h a f k c t z)
    (rank : Direct.EgressRun.Ranked e sig b p k c)
    (entry : Complete (view a) (view z) y) (mt : Matches y (view d)) :
    Phase.Head p d.cpu.external ∧ Tail (p+1) d.cpu.external := by
  have fr : Frame Direct.Inputs z.cpu.external d.cpu.external := by
    change Frame _ (view z).ram (view d).ram
    rw [← entry.ram]
    exact mt.mem
  have head := out.frame.trans (fr.mono fun _ hp => hp.1)
  obtain ⟨_,_,_,_,bell,_⟩ := out.issued
  exact ⟨(head.load (n := 16) headArea).trans rank.words.head,
    bell.ready.tail.frame ((doorAt bell).frame.trans fr)⟩

theorem Flying.finish (cur : Flying w e sig b j t p h f k c)
    (start : Flying w e sig b j t p h f i d)
    (head : Phase.Head p d.cpu.external) (tail : Tail (p+1) d.cpu.external)
    (done : Done w e (view d) c) (seen : Phase.Seen w e sig p i d k c)
    (frame : Frame TxP d.cpu.external c.cpu.external) :
    Idle w e sig b j (p+1) h k c := by
  have rank := seen.idle start.live.cut.boot start.flight
  have high : memLoad c.cpu.external 0x62a9e4 16 = BitVec.ofNat 16 (p+1) := by
    refine done.head.trans ?_
    change memLoad d.cpu.external 0x62a9e4#64 16 + 1 = _
    unfold Phase.Head at head
    rw [head]
    exact (BitVec.ofNat_add p 1).symm
  exact ⟨cur.live,cur.up,⟨rank,high,(frame.load (n := 16) tailArea).trans tail⟩,
    ⟨⟨cur.runtime.toResident,rank.idle,rank.slot.tail,rank.slot.pending⟩,cur.markers⟩,
    cur.bar,cur.regs⟩

theorem Idle.queue (cur : Idle w e sig b j p h k c) : QueueCut e sig b k c :=
  fun _ => ⟨p,h,cur.rank,cur.marked,cur.regs⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
