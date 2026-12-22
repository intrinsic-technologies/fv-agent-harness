import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTraceReturn
import Harness.Proofs.ProcessTransportConnectOutcome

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
open Secure

variable {s t root : Slot.CPU} {n : Nat} {vs : List Word}
    {pad bx bp ra r14 r15 : Word} {cfg : FilterConfig} {sock z : Socket}

theorem protectedFailConnect (timeout : Bool)
    (p : Fr s (if timeout then 0x3cc else 0x3b7) n vs)
    (w : DataWritable s 0x10002e000 8) (state : DataWritable s 0x10002f2c4 4) :
    ∃ t, ProtectedWalk s t ∧ FailResult s t timeout n vs := by
  obtain ⟨a,pa,ga⟩ := protectedErrorAddress timeout ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have w' := w.of_external_eq pa.mem
  obtain ⟨b,pb,sb⟩ := packetStore pa.toAt (op := op3d3 p.wide) 0x3da 0x10002e000
    (gpr a 0) w' (by decide) (pinned3d3 p.wide) ⟨pa.ip,w'⟩ rfl rfl
  have ch : Binary.Change s b 0x10002e000 0x10002e008 :=
    (Binary.Change.still pa.mem).then sb.change
  have z := ch.write state
  obtain ⟨t,pt,st⟩ := packetStore pb (op := op3da p.wide) 0x3e4 0x10002f2c4
    (4#32) z (by decide) (pinned3da p.wide) ⟨pb.ip,z⟩ rfl rfl
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [st.regs,sb.regs,ga]; rfl
  have d : Binary.Change s t 0x10002e000 0x10002f2c8 :=
    (ch.expand (by decide) (by decide)).then (st.change.expand (by decide) (by decide))
  have path := pa.safe.join ((sb.beforeTables (by decide)).join (st.network (by decide) (by decide)))
  refine ⟨t,path,CleanProtectedWalk.forgetWalk path.walk,
    ⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.next sp d
      (Nat.le_trans (by decide : 0x10002f2c8 ≤ floor) p.bank.free.low)⟩,?_,
    ⟨b,ch,st.change⟩,readBack st.toPutBlock rfl (by decide),?_⟩
  · intro j free
    rw [st.regs,sb.regs,ga,setReg,ite_eq_right (by simpa only [List.mem_singleton] using free)]
  · rw [loadBefore st.change 0x10002e000 64 (by decide) (by decide),readBack sb.toPutBlock rfl (by decide),ga]
    rfl

theorem protectedExitFailure (p : Fr s 0x3e4 n (pad :: bx :: r14 :: r15 :: bp :: ra :: vs))
    (limit : ra.toNat < memoryLimit Slot.Mem) :
    ∃ t, Ascent s t 6 ∧ (ra = pcAt 0x1568 → ProtectedWalk s t) ∧ ReadyToStep t ∧ t.RIP = ra ∧ gpr t 0 = 0xffffffff ∧
      gpr t 3 = bx ∧ gpr t 14 = r14 ∧ gpr t 15 = r15 ∧ gpr t 5 = bp ∧
      Keep s t [0,4,3,14,15,5] := by
  obtain ⟨a,pa,ga⟩ := protectedFailedCode ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  have qa : Fr a 0x3e9 n (pad :: bx :: r14 :: r15 :: bp :: ra :: vs) :=
    ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sp pa.mem⟩
  obtain ⟨t,dt,ct,r,ip,b,c,d,e,k⟩ := protectedConnectReturn qa limit
  refine ⟨t,⟨pa.walk.forget.join dt.path,dt.mem.trans pa.mem,by rw [dt.rsp,sp]⟩,
    fun a => pa.safe.join (ct a),r,ip,
    by rw [k 0 (by decide),ga]; rfl,b,c,d,e,?_⟩
  intro j free
  have ne : j ≠ 0 := fun eq => free (List.mem_cons.mpr (.inl eq))
  rw [k j (fun mem => free (List.mem_cons.mpr (.inr mem))),ga,setReg,ite_eq_right ne]

theorem failure (h : ConnectContext root s)
    (p : Fr s 0x3e4 n (connectSaved root pad vs)) :
    ∃ t, ProtectedWalk s t ∧ ConnectExit root s t ∧ gpr t 0 = 0xffffffff ∧ t.external = s.external := by
  obtain ⟨t,up,cert,ready,ip,fail,rbx,r14,r15,rbp,kept⟩ :=
    protectedExitFailure p (Nat.lt_of_lt_of_le (by decide) p.wide)
  refine ⟨t,cert rfl,⟨CleanProtectedWalk.forgetWalk (cert rfl).walk,ready,ip,?_,?_,h.writes.join (.same up.mem)⟩,fail,up.mem⟩
  · rw [up.rsp,← h.sp,BitVec.add_assoc]; rfl
  · intro j mem
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rbx
    · exact rbp
    · exact (kept 12 (by decide)).trans h.r12
    · exact (kept 13 (by decide)).trans h.r13
    · exact r14
    · exact r15

theorem timeout (h : ConnectContext root s)
    (room : globalEnd ≤ (stackPtr root).toNat) (access : GlobalAccess s)
    (p : Fr s 0x3cc n (connectSaved root pad vs)) :
    ∃ t, ProtectedWalk s t ∧ ConnectExit root s t ∧ gpr t 0 = 0xffffffff ∧
      memLoad t.external Global.state 32 = 4 ∧
      memLoad t.external 0x10002e000 64 = 0x10002761c := by
  obtain ⟨u,first,f⟩ := protectedFailConnect true p (access.write (by decide)) (access.write (by decide))
  have sp : stackPtr u = stackPtr s := f.keep 4 (by decide)
  have ctx : ConnectContext root u :=
    ⟨by rw [sp,h.sp],(f.keep 12 (by decide)).trans h.r12,(f.keep 13 (by decide)).trans h.r13,
      h.writes.join (f.protect room)⟩
  obtain ⟨t,last,done,fail,mem⟩ := failure ctx f.frame
  exact ⟨t,first.join last,⟨CertWalk.join (zone := SiteScope.all) f.path done.path,done.ready,done.rip,done.sp,done.saved,done.writes⟩,
    fail,by rw [mem]; exact f.dead,by rw [mem]; exact f.reason⟩

theorem established (h : ConnectContext root s)
    (p : Fr s 0x361 n (connectSaved root pad vs)) (online : CloseWait s cfg z) :
    ∃ t, ProtectedWalk s t ∧ ConnectExit root s t ∧ CloseWait t cfg z ∧ t.external = s.external ∧
      gpr t 0 = (if memLoad t.external Global.state 32 == 2 then 0 else 0xffffffff) := by
  obtain ⟨a,pa,ga,rcx⟩ := protectedConnectCheck ⟨p.mapped,p.ready,p.wide,p.rip⟩ (online.access.read (by decide))
  have state := online.socket.state
  rw [online.phase] at state
  have ne : memLoad s.external 0x10002f2c4 32 ≠ 1 := by
    change memLoad s.external 0x10002f2c4 32 = 2 ∨
      memLoad s.external 0x10002f2c4 32 = 3 ∨ memLoad s.external 0x10002f2c4 32 = 4 at state
    rcases state with e|e|e <;> rw [e] <;> decide
  rw [beq_eq_false_iff_ne.mpr ne] at pa
  obtain ⟨b,pb,gb⟩ := protectedConnectOutcome pa.toAt
  have path := pa.join pb
  have sp : stackPtr b = stackPtr s := by change gpr b 4 = _; rw [gb,ga]; rfl
  have q : Fr b 0x3e9 n (connectSaved root pad vs) :=
    ⟨pb.mapped,p.wide,pb.ready,pb.ip,p.bank.same sp path.mem⟩
  obtain ⟨t,up,cert,ready,ip,rbx,r14,r15,rbp,kept⟩ :=
    protectedConnectReturn q (Nat.lt_of_lt_of_le (by decide) p.wide)
  have mem := up.mem.trans path.mem
  refine ⟨t,path.safe.join (cert rfl),⟨CleanProtectedWalk.forgetWalk (path.walk.join (cert rfl).walk),ready,ip,?_,?_,h.writes.join (.same mem)⟩,
    online.same mem,mem,?_⟩
  · rw [up.rsp,sp,← h.sp,BitVec.add_assoc]; rfl
  · intro j member
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rbx
    · exact rbp
    · rw [kept 12 (by decide),gb,ga]; exact h.r12
    · rw [kept 13 (by decide),gb,ga]; exact h.r13
    · exact r14
    · exact r15
  · rw [kept 0 (by decide),gb,rcx,mem]
    rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
