import Harness.Proofs.ProcessTransportAppHandshakeRoute
import Harness.Proofs.ProcessAppSendPath

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s : Slot.CPU} {i n : Nat} {vs : List Word}

open Secure.Setup

private theorem setFlag {op : ToolsArgs.Instruction Slot.Mem} (p : Point s i n vs) (next : Nat) (x : Word)
    (pin : Slice ServiceElf.image op.off op.raw)
    (pre : op.pre s) (dest : (op.effect s).rip = pcAt next)
    (wr : (op.effect s).writes = [⟨.mem x,(1 : BitVec 8)⟩])
    (w : DataWritable s x 1) (flag : Flag x)
    (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (destOK : SafeEdge i (pcAt next) := by decide)
    (valid : AppSend.Operand i op s := by appsend_operand)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (clean : AppSend.QuietSite (pcAt next) := by decide) :
    ∃ t, Point t next n vs ∧ AppSend.CleanWalk s t ∧ ServiceStep s t ∧ PutByte s t next x 1 ∧
      SameTransport s t ∧ gpr t = gpr s ∧
      Delta s t (stackPtr s).toNat ∧ memLoad t.external x 8 = 1 ∧
      ∀ a, a ≠ x → memLoad t.external a 8 = memLoad s.external a 8 := by
  obtain ⟨t,st,r,e,m⟩ := Ops.advance (i := op) pin p.mapped p.ready pre
  rw [wr] at m
  have mem : t.external = memStore s.external x (1#8) :=
    m.trans (Binary.storeResult s 0 0 (fun _ => x) (fun _ => (1#8)))
  have put : PutByte s t next x 1 := by
    refine ⟨st,r,e.rip.trans dest,funext fun j => ?_,mem,w⟩
    exact e.agrees.agree (.reg j) (by
      cases fl : (op.effect s).flags <;> simp [Effect.components,wr,fl]) rfl
  have delta := Delta.flag put.change flag p.top
  have same : SameTransport s t := by
    apply SameTransport.above put.change
    rcases flag with rfl | rfl | rfl <;> decide
  have edge := ServiceStep.ofStep p.here op pre pin st off lo valid size pos
    (by rw [put.rip]; exact destOK.2.2)
  have step := AppSend.CleanWalk.one edge (by rw [put.rip]; exact clean)
  refine ⟨t,p.after delta r put.rip (congrFun put.regs 4),step,edge,put,same,put.regs,delta,?_,?_⟩
  · rw [mem]; exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ w.mem w.low
  · intro a ne
    apply memLoad_congr
    intro i lt
    have z : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    rw [z,BitVec.add_zero,memByte,memByte,put.change.other]
    have diff : a.toNat ≠ x.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
    omega

theorem markConnected (p : Setup.State s 0x1570) :
    ∃ t, Setup.State t 0x1577 ∧ AppSend.CleanWalk s t ∧
      ServiceStep s t ∧ PutByte s t 0x1577 connectedAddr 1 ∧ SameTransport s t ∧ stackPtr t = stackPtr s ∧
      Delta s t ((stackPtr s).toNat+24) ∧ memLoad t.external connectedAddr 8 = 1 ∧
      memLoad t.external verifiedAddr 8 = memLoad s.external verifiedAddr 8 ∧
      memLoad t.external startedAddr 8 = memLoad s.external startedAddr 8 := by
  obtain ⟨t,pt,wt,edge,put,same,gt,d,yes,other⟩ := setFlag (op := op1570 p.wide) p.toPoint 0x1577
    connectedAddr (pinned1570 p.wide) ⟨p.rip,p.acc.writeConnected⟩ rfl rfl p.acc.writeConnected
    (.inr (.inl rfl))
  have sp : stackPtr t = stackPtr s := congrFun gt 4
  have ch := d.change
  refine ⟨t,⟨pt,p.access.next d.start,by rw [gt,p.bx],by rw [gt,p.mac],
    by rw [gt,sp,p.bp],?_,?_,?_,?_,by rw [sp]; exact p.fit⟩,wt,edge,put,same,sp,d.widen (by omega),yes,
    other _ (by decide),other _ (by decide)⟩
  · rw [sp]; exact p.room.move ch
  · rw [sp]; exact ch.write p.one
  · rw [sp]; exact ch.write p.two
  · rw [sp]; exact ch.write p.three

theorem approve (p : Setup.State s 0x15f4) :
    ∃ t, Point t 0x1604 8 [] ∧ AppSend.CleanWalk s t ∧
      (∃ a, ServiceStep s a ∧ PutByte s a 0x15fb verifiedAddr 1 ∧ AppSend.Unchanged a t) ∧
      SameTransport s t ∧ stackPtr t = stackPtr s ∧
      Delta s t ((stackPtr s).toNat+24) ∧ gpr t 3 = 1 ∧ memLoad t.external verifiedAddr 8 = 1 ∧
      memLoad t.external connectedAddr 8 = memLoad s.external connectedAddr 8 ∧
      memLoad t.external startedAddr 8 = memLoad s.external startedAddr 8 := by
  obtain ⟨a,pa,wa,edge,put,same,ga,d,yes,other⟩ := setFlag (op := op15f4 p.wide) p.toPoint 0x15fb
    verifiedAddr (pinned15f4 p.wide) ⟨p.rip,p.acc.writeVerified⟩ rfl rfl p.acc.writeVerified (.inl rfl)
  obtain ⟨b,pb,gb⟩ := (AppSend.Path.start pa.here).edit (op := op15fb p.wide) 0x1600 3 1
    (pinned15fb p.wide) pa.rip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pb.plain (op := op1600 p.wide) 0x1604
    (pinned1600 p.wide) pb.ip rfl rfl
  have sp : stackPtr t = stackPtr a := by change gpr t 4 = _; rw [gt,gb]; rfl
  exact ⟨t,pa.after (.same pt.mem) pt.ready pt.ip sp,wa.join pt.clean,⟨a,edge,put,pt.unchanged⟩,
    same.trans (by intro x _; rw [pt.mem]),sp.trans (congrFun ga 4),
    (d.join (.same pt.mem)).widen (by omega),by rw [gt,gb]; rfl,by rw [pt.mem,yes],
    by rw [pt.mem,other _ (by decide)],by rw [pt.mem,other _ (by decide)]⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
