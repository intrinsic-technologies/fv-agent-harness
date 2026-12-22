import Harness.Proofs.ServiceSecureTimes
import Harness.Proofs.ProcessTransportAppEntryGuards

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s : Slot.CPU}

theorem writeClockMax (p : Setup.State s 0x1394) :
    ∃ t, Setup.State t 0x13a8 ∧ ProtectedWalk s t ∧ SameTransport s t ∧ stackPtr t = stackPtr s ∧
      StartDelta s t (stackPtr s).toNat ∧ SameFlags s t ∧ gpr t 15 = gpr s 15 ∧
      memLoad t.external finishByAddr 64 = clockMax := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p.here).edit (op := op1394 p.wide) 0x139e 0 999999
    (pinned1394 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op139e p.wide) 0x13a1 0 (~~~gpr a 0)
    (pinned139e p.wide) pa.ip rfl rfl
  have sb : stackPtr b = stackPtr s := by change gpr b 4 = _; rw [gb,ga]; rfl
  have q := p.advance pb.forget sb (by rw [gb,ga]; exact p.bx) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨t,pt,st,gt,ch,val⟩ := storeWord (op := op13a1 p.wide) q.toPoint 0x13a8 finishByAddr
    (gpr b 0) (pinned13a1 p.wide) ⟨q.rip,q.access.finishBy⟩ rfl rfl q.access.finishBy
    (by decide) (Nat.le_trans (by decide) q.top)
  obtain ⟨qt,d,f⟩ := q.recordTime pt gt ch (.inr rfl)
  have step := CertStep.ofStep q.here (op13a1 p.wide) ⟨q.rip,q.access.finishBy⟩
    (pinned13a1 p.wide) (by decide) (by rw [pt.rip]; decide) st
  exact ⟨t,qt,pb.safe.join (.one step ⟨Code.preserve ch (by decide) (by decide),.outside ch (by decide)⟩
    (protectedAt pt.rip)),
    (unchanged pb.mem).trans (SameTransport.above ch (by decide)),(congrFun gt 4).trans sb,
    ((Delta.same pb.mem).start.join (sb ▸ d)),(flags_same pb.mem).then f,
    by rw [gt,gb,ga]; rfl,by rw [val,gb,ga]; rfl⟩

private theorem storeOne {i n : Nat} {vs : List Word} {op : ToolsArgs.Instruction Slot.Mem} (p : Point s i n vs) (next : Nat) (x : Word)
    (pin : Slice ServiceElf.image op.off op.raw)
    (pre : op.pre s) (dest : (op.effect s).rip = pcAt next)
    (wr : (op.effect s).writes = [⟨.mem x,(1 : BitVec 8)⟩])
    (w : DataWritable s x 1) (flag : Flag x) :
    ∃ t, Point t next n vs ∧ stepTo s t ∧ Binary.Change s t x.toNat (x.toNat+1) ∧ gpr t = gpr s ∧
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
  refine ⟨t,p.after delta r put.rip (congrFun put.regs 4),st,put.change,put.regs,delta,?_,?_⟩
  · rw [mem]; exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ w.mem w.low
  · intro a ne
    apply memLoad_congr
    intro i lt
    have z : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    rw [z,BitVec.add_zero,memByte,memByte,put.change.other]
    have diff : a.toNat ≠ x.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
    omega

theorem markStarted (p : Setup.State s 0x13a8) :
    ∃ t, Setup.State t 0x13c3 ∧ ProtectedWalk s t ∧ SameTransport s t ∧ stackPtr t = stackPtr s ∧
      StartDelta s t (stackPtr s).toNat ∧ memLoad t.external verifiedAddr 8 =
        memLoad s.external verifiedAddr 8 ∧ memLoad t.external startedAddr 8 = 1 ∧
      memLoad t.external connectedAddr 8 = memLoad s.external connectedAddr 8 ∧
      memLoad t.external finishByAddr 64 = memLoad s.external finishByAddr 64 ∧
      memLoad t.external deadlineAddr 64 = gpr s 15 + 30000000000 := by
  obtain ⟨a,pa,wa,byte,ga,d,yes,other⟩ := storeOne (op := op13a8 p.wide) p.toPoint 0x13af
    startedAddr (pinned13a8 p.wide) ⟨p.rip,p.acc.writeStarted⟩ rfl rfl p.acc.writeStarted
    (.inr (.inr rfl))
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start pa.here).edit (op := op13af p.wide) 0x13b9 0 30000000000
    (pinned13af p.wide) pa.rip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op13b9 p.wide) 0x13bc 15 (gpr b 15 + gpr b 0)
    (pinned13b9 p.wide) pb.ip rfl rfl
  have sc : stackPtr c = stackPtr s := by change gpr c 4 = _; rw [gc,gb,ga]; rfl
  have delta := d.join (.same pc.mem)
  have ch := delta.change
  have q : Setup.State c 0x13bc := by
    refine ⟨p.toPoint.after delta pc.ready pc.ip sc,p.access.next delta.start,
      by rw [gc,gb,ga]; exact p.bx,by rw [gc,gb,ga]; exact p.mac,
      by rw [gc,gb,ga,sc]; exact p.bp,?_,?_,?_,?_,by rw [sc]; exact p.fit⟩
    · rw [sc]; exact p.room.move ch
    · rw [sc]; exact ch.write p.one
    · rw [sc]; exact ch.write p.two
    · rw [sc]; exact ch.write p.three
  obtain ⟨t,pt,st,gt,write,val⟩ := storeWord (op := op13bc p.wide) q.toPoint 0x13c3 deadlineAddr
    (gpr c 15) (pinned13bc p.wide) ⟨q.rip,q.access.deadline⟩ rfl rfl q.access.deadline
    (by decide) (Nat.le_trans (by decide) q.top)
  obtain ⟨qt,endD,f⟩ := q.recordTime pt gt write (.inl rfl)
  have start := CertStep.ofStep p.here (op13a8 p.wide) ⟨p.rip,p.acc.writeStarted⟩
    (pinned13a8 p.wide) (by decide) (by rw [pa.rip]; decide) wa
  have finish := CertStep.ofStep q.here (op13bc p.wide) ⟨q.rip,q.access.deadline⟩
    (pinned13bc p.wide) (by decide) (by rw [pt.rip]; decide) st
  have same := (SameTransport.above byte (by decide)).trans
    ((unchanged pc.mem).trans (SameTransport.above write (Nat.le_refl _)))
  exact ⟨t,qt,.cons start ⟨Code.preserve byte (by decide) (by decide),.outside byte (by decide)⟩ (protectedAt pa.rip)
    (pc.safe.join (.one finish ⟨Code.preserve write (by decide) (by decide),.outside write (by decide)⟩ (protectedAt pt.rip))),same,(congrFun gt 4).trans sc,
    delta.start.join (sc ▸ endD),by rw [f.byte (.inl rfl),pc.mem,other _ (by decide)],
    by rw [f.byte (.inr (.inr rfl)),pc.mem,yes],
    by rw [f.byte (.inr (.inl rfl)),pc.mem,other _ (by decide)],
    (Secure.loadAbove (x := finishByAddr) (n := 64) write (by decide) (by decide)).trans (delta.time (.inr rfl)),by rw [val,gc,gb,ga]; rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
