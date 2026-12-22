import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTraceTests
import Harness.Proofs.ProcessTransportConnectReturn
import Harness.Proofs.ProcessTransportProtectedStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame

variable {s t root : Slot.CPU} {n : Nat} {vs : List Word}
    {pad bx bp ra r14 r15 : Word} {cfg : FilterConfig} {sock z : Socket}

theorem targetOfOffset {o : Nat} (ip : t.RIP = pcAt o)
    (dst : ProtectedOffset o := by decide) : ProtectedTarget t := by
  unfold ProtectedTarget
  rw [ip]
  exact ⟨dst.1,dst.2.1,fun same => False.elim (dst.2.2 same)⟩

theorem protectedConnectRestore (p : Fr s 0x3e9 n (pad :: bx :: r14 :: r15 :: bp :: ra :: vs)) :
    ∃ e, Fr e 0x3f3 0 (ra :: vs) ∧ Ascent s e 5 ∧ ProtectedWalk s e ∧
      gpr e 3 = bx ∧ gpr e 14 = r14 ∧ gpr e 15 = r15 ∧ gpr e 5 = bp ∧ Keep s e [4,3,14,15,5] := by
  have h : At s 0x3e9 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op3e9 p.wide) 0x3ed 4 (gpr s 4 + 8)
    (pinned3e9 p.wide) p.rip rfl rfl
  have sa : stackPtr a = stackPtr s + 8 := by change gpr a 4 = _; rw [ga]; rfl
  have qa := p.pop pa.ready pa.ip pa.mem sa
  have da : Ascent s a 1 := ⟨pa.walk.forget,pa.mem,sa⟩
  have ha : At a 0x3ed := ⟨qa.mapped,qa.ready,qa.wide,qa.rip⟩
  obtain ⟨b,rb,ib,eb⟩ := (ha.site (pinned3ed p.wide)).popReg qa.bank.used.1
    0x3ee 3 1 (op3ed p.wide).step (op3ed p.wide).writes rfl rfl rfl
  have qb := qa.pop rb ib eb.mem eb.rsp
  have db := da.add eb.toAscent
  have hb : At b 0x3ee := ⟨qb.mapped,qb.ready,qb.wide,qb.rip⟩
  obtain ⟨c,rc,ic,ec⟩ := (hb.site (pinned3ee p.wide)).popReg qb.bank.used.1
    0x3f0 14 2 (op3ee p.wide).step (op3ee p.wide).writes rfl rfl rfl
  have qc := qb.pop rc ic ec.mem ec.rsp
  have dc := db.add ec.toAscent
  have hc : At c 0x3f0 := ⟨qc.mapped,qc.ready,qc.wide,qc.rip⟩
  obtain ⟨d,rd,id,ed⟩ := (hc.site (pinned3f0 p.wide)).popReg qc.bank.used.1
    0x3f2 15 2 (op3f0 p.wide).step (op3f0 p.wide).writes rfl rfl rfl
  have qd := qc.pop rd id ed.mem ed.rsp
  have dd := dc.add ed.toAscent
  have hd : At d 0x3f2 := ⟨qd.mapped,qd.ready,qd.wide,qd.rip⟩
  obtain ⟨e,re,ie,ee⟩ := (hd.site (pinned3f2 p.wide)).popReg qd.bank.used.1
    0x3f3 5 1 (op3f2 p.wide).step (op3f2 p.wide).writes rfl rfl rfl
  have qe := qd.pop re ie ee.mem ee.rsp
  have de := dd.add ee.toAscent
  have cb := CertStep.ofStep ha (op3ed p.wide) ⟨ha.ip,qa.bank.used.1⟩
    (pinned3ed p.wide) (by decide) (by rw [ib]; decide) eb.step
  have cc := CertStep.ofStep hb (op3ee p.wide) ⟨hb.ip,qb.bank.used.1⟩
    (pinned3ee p.wide) (by decide) (by rw [ic]; decide) ec.step
  have cd := CertStep.ofStep hc (op3f0 p.wide) ⟨hc.ip,qc.bank.used.1⟩
    (pinned3f0 p.wide) (by decide) (by rw [id]; decide) ed.step
  have ce := CertStep.ofStep hd (op3f2 p.wide) ⟨hd.ip,qd.bank.used.1⟩
    (pinned3f2 p.wide) (by decide) (by rw [ie]; decide) ee.step
  refine ⟨e,qe,de,pa.safe.join
    (.cons cb (.still eb.mem) (targetOfOffset ib)
    (.cons cc (.still ec.mem) (targetOfOffset ic)
    (.cons cd (.still ed.mem) (targetOfOffset id)
    (.one ce (.still ee.mem) (targetOfOffset ie))))),?_,?_,?_,?_,?_⟩
  · rw [ee.keep 3 (by decide),ed.keep 3 (by decide),ec.keep 3 (by decide),eb.set,qa.bank.top]
  · rw [ee.keep 14 (by decide),ed.keep 14 (by decide),ec.set,qb.bank.top]
  · rw [ee.keep 15 (by decide),ed.set,qc.bank.top]
  · rw [ee.set,qd.bank.top]
  · intro j free
    have clear : ∀ k : Reg, k ∉ ([4,3,14,15,5] : List Reg) →
        k ∉ ([4,3] : List Reg) ∧ k ∉ ([4,14] : List Reg) ∧ k ∉ ([4,15] : List Reg) ∧ k ∉ ([4,5] : List Reg) ∧ k ≠ 4 := by decide
    obtain ⟨kb,kc,kd,ke,ne⟩ := clear j free
    rw [ee.keep j ke,ed.keep j kd,ec.keep j kc,eb.keep j kb,ga,setReg,ite_eq_right ne]

theorem protectedCloseRestore (p : Fr s 0xc11 n (pad :: bx :: bp :: ra :: vs)) :
    ∃ c, Fr c 0xc17 0 (ra :: vs) ∧ Ascent s c 3 ∧ ProtectedWalk s c ∧
      gpr c 3 = bx ∧ gpr c 5 = bp ∧ Keep s c [4,3,5] := by
  have h : At s 0xc11 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := opc11 p.wide) 0xc15 4 (gpr s 4 + 8)
    (pinnedc11 p.wide) p.rip rfl rfl
  have sa : stackPtr a = stackPtr s + 8 := by change gpr a 4 = _; rw [ga]; rfl
  have qa := p.pop pa.ready pa.ip pa.mem sa
  have da : Ascent s a 1 := ⟨pa.walk.forget,pa.mem,sa⟩
  have ha : At a 0xc15 := ⟨qa.mapped,qa.ready,qa.wide,qa.rip⟩
  obtain ⟨b,rb,ib,eb⟩ := (ha.site (pinnedc15 p.wide)).popReg qa.bank.used.1
    0xc16 3 1 (opc15 p.wide).step (opc15 p.wide).writes rfl rfl rfl
  have qb := qa.pop rb ib eb.mem eb.rsp
  have db := da.add eb.toAscent
  have hb : At b 0xc16 := ⟨qb.mapped,qb.ready,qb.wide,qb.rip⟩
  obtain ⟨c,rc,ic,ec⟩ := (hb.site (pinnedc16 p.wide)).popReg qb.bank.used.1
    0xc17 5 1 (opc16 p.wide).step (opc16 p.wide).writes rfl rfl rfl
  have qc := qb.pop rc ic ec.mem ec.rsp
  have dc := db.add ec.toAscent
  have cb := CertStep.ofStep ha (opc15 p.wide) ⟨ha.ip,qa.bank.used.1⟩
    (pinnedc15 p.wide) (by decide) (by rw [ib]; decide) eb.step
  have cc := CertStep.ofStep hb (opc16 p.wide) ⟨hb.ip,qb.bank.used.1⟩
    (pinnedc16 p.wide) (by decide) (by rw [ic]; decide) ec.step
  refine ⟨c,qc,dc,pa.safe.join
    (.cons cb (.still eb.mem) (targetOfOffset ib)
    (.one cc (.still ec.mem) (targetOfOffset ic))),?_,?_,?_⟩
  · rw [ec.keep 3 (by decide),eb.set,qa.bank.top]
  · rw [ec.set,qb.bank.top]
  · intro j free
    have clear : ∀ k : Reg, k ∉ ([4,3,5] : List Reg) →
        k ∉ ([4,3] : List Reg) ∧ k ∉ ([4,5] : List Reg) ∧ k ≠ 4 := by decide
    obtain ⟨kb,kc,ne⟩ := clear j free
    rw [ec.keep j kc,eb.keep j kb,ga,setReg,ite_eq_right ne]

theorem protectedConnectReturn (p : Fr s 0x3e9 n (pad :: bx :: r14 :: r15 :: bp :: ra :: vs))
    (limit : ra.toNat < memoryLimit Slot.Mem) :
    ∃ t, Ascent s t 6 ∧ (ra = pcAt 0x1568 → ProtectedWalk s t) ∧ ReadyToStep t ∧ t.RIP = ra ∧
      gpr t 3 = bx ∧ gpr t 14 = r14 ∧ gpr t 15 = r15 ∧ gpr t 5 = bp ∧
      Keep s t [4,3,14,15,5] := by
  obtain ⟨a,qa,da,ca,x,y,z,bp',ka⟩ := protectedConnectRestore p
  have ha : At a 0x3f3 := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨t,last⟩ := ret (ha.site (pinned3f3 p.wide)) qa.bank.used.1
    (by rw [qa.bank.top]; exact limit) rfl rfl
  have dt : Ascent a t 1 := ⟨walk_one last.step,last.mem,last.rsp⟩
  have cert (r : ra = pcAt 0x1568) : CertStep a t :=
    CertStep.ofStep ha (op3f3 p.wide)
      ⟨⟨ha.ip,qa.bank.used.1⟩,by rw [qa.bank.top]; exact limit⟩
      (pinned3f3 p.wide) (by decide) (by rw [last.rip,qa.bank.top,r]; decide) last.step
  refine ⟨t,da.add dt,fun r => ca.join
    (.one (cert r) (.still last.mem) (targetOfOffset (last.rip.trans (qa.bank.top.trans r)))),last.ready,last.rip.trans qa.bank.top,?_,?_,?_,?_,?_⟩
  · exact (last.keep 3 (by decide)).trans x
  · exact (last.keep 14 (by decide)).trans y
  · exact (last.keep 15 (by decide)).trans z
  · exact (last.keep 5 (by decide)).trans bp'
  · intro j free
    have ne : j ≠ 4 := fun eq => free (List.mem_cons.mpr (.inl eq))
    exact (last.keep j (by simpa only [List.mem_singleton] using ne)).trans (ka j free)

theorem protectedCloseReturn (p : Fr s 0xc17 n (ra :: vs))
    (limit : ra.toNat < memoryLimit Slot.Mem) (w : DataWritable s 0x10002f2c4 4) :
    ∃ t, Walk s t ∧ (ra = pcAt 0x1878 → ProtectedWalk s t) ∧ ReadyToStep t ∧ t.RIP = ra ∧ stackPtr t = stackPtr s + 8 ∧
      Keep s t [4] ∧ Binary.Change s t 0x10002f2c4 0x10002f2c8 ∧
      memLoad t.external 0x10002f2c4 32 = 0 := by
  have h : At s 0xc17 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,wa,z⟩ := closeStore h w
  have sp : stackPtr a = stackPtr s := congrFun wa.regs 4
  have bank := p.bank.next sp wa.change
    (Nat.le_trans (by decide : 0x10002f2c8 ≤ floor) p.bank.free.low)
  obtain ⟨t,last⟩ := ret (pa.site (pinnedc21 p.wide)) bank.used.1
    (by rw [bank.top]; exact limit) rfl rfl
  have store := CertStep.ofStep h (opc17 p.wide) ⟨h.ip,w⟩ (pinnedc17 p.wide)
    (by decide) (by rw [pa.ip]; decide) wa.next
  have cert (r : ra = pcAt 0x1878) : CertStep a t :=
    CertStep.ofStep pa (opc21 p.wide)
      ⟨⟨pa.ip,bank.used.1⟩,by rw [bank.top]; exact limit⟩
      (pinnedc21 p.wide) (by decide) (by rw [last.rip,bank.top,r]; decide) last.step
  have write := PacketStore.mk wa store
  refine ⟨t,(walk_one wa.next).join (walk_one last.step),fun r =>
    (write.network (by decide) (by decide)).join
      (.one (cert r) (.still last.mem) (targetOfOffset (last.rip.trans (bank.top.trans r)))),
    last.ready,last.rip.trans bank.top,
    by rw [last.rsp,sp],?_,wa.change.then (.still last.mem),by rw [last.mem,z]⟩
  intro j free
  rw [last.keep j free,wa.regs]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
