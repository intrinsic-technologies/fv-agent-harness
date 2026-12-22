import Harness.Proofs.ProcessTransportPollTcp

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

theorem Payload.field {base head len : Word} (packet : Payload base head len)
    (access : GlobalAccess s) (i : Word) (n : Nat) (endAt : i.toNat + n ≤ 16) :
    DataReadable s (base+i) n := by
  have low := packet.low
  have high := packet.high
  apply access.read
  unfold NetRange
  rw [BitVec.toNat_add_of_lt] <;> omega

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem PacketAt.keep (h : PacketAt s) {regs : List Reg} (k : Keep s t regs)
    (six : (6 : Reg) ∉ regs := by decide)
    (thirteen : (13 : Reg) ∉ regs := by decide)
    (fifteen : (15 : Reg) ∉ regs := by decide) : PacketAt t := by
  unfold PacketAt
  rw [k 6 six,k 13 thirteen,k 15 fifteen]
  exact h

theorem packetBranch (p : At s 0x8b8) (access : GlobalAccess s) (packet : PacketAt s) :
    ∃ t, (CertPath s t 0xb8e ∨ CertPath s t
      (if memLoad s.external Global.state 32 = 1 then 0x8de else 0x9c3)) ∧
      PacketAt t ∧ Keep s t [1,7,8] := by
  have payload : Payload (gpr s 6) (gpr s 13) (gpr s 15) := packet
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op8b8 p.wide) 0x8bc 1 _
    (pinned8b8 p.wide) ⟨p.ip,payload.field access 13 1 (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb,_⟩ := pa.plain (op := op8bc p.wide) 0x8bf
    (pinned8bc p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op8bf p.wide) 0xb8e 0x8c5 5
    (pinned8bf p.wide) pb.ip rfl rfl
  have kc : Keep s c [1,7,8] := by
    intro r free
    have ne : r ≠ 1 := by intro eq; subst r; exact free (by decide)
    rw [gc,gb,ga,setReg,ite_eq_right ne]
  split at pc
  · exact ⟨c,.inl pc,packet.keep kc,kc⟩
  have seq : DataReadable c (gpr c 6 + 4) 4 := by
    rw [kc 6 (by decide)]
    exact payload.field (access.same pc.mem) 4 4 (by decide)
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op8c5 p.wide) 0x8c9 8 _
    (pinned8c5 p.wide) ⟨pc.ip,seq⟩ rfl rfl
  have ack : DataReadable d (gpr d 6 + 8) 4 := by
    have eq : gpr d 6 = gpr s 6 := by rw [gd]; exact kc 6 (by decide)
    rw [eq]
    exact payload.field (access.same pd.mem) 8 4 (by decide)
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op8c9 p.wide) 0x8cc 7 _
    (pinned8c9 p.wide) ⟨pd.ip,ack⟩ rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op8cc p.wide) 0x8cf 8 _
    (pinned8cc p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op8cf p.wide) 0x8d1 7 _
    (pinned8cf p.wide) pf.ip rfl rfl
  obtain ⟨h,ph,gh,eh⟩ := pg.plain (op := op8d1 p.wide) 0x8d8
    (pinned8d1 p.wide) ⟨pg.ip,(access.same pg.mem).read (x := Global.state) (by decide)⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := ph.branch (op := op8d8 p.wide) 0x9c3 0x8de 5
    (pinned8d8 p.wide) ph.ip rfl rfl
  have flags : CoreTransfer.status h = cmpSpec (memLoad g.external Global.state 32) 1 :=
    sameFlags eh.flags
  rw [CoreTransfer.cond,condHolds_5,flags,cmpSpec_ZF,pg.mem] at pt
  have kt : Keep s t [1,7,8] := by
    intro r free
    have ne : r ≠ 1 ∧ r ≠ 7 ∧ r ≠ 8 := by simpa using free
    rw [gt,gh,gg,gf,ge,gd]
    simp only [setReg,ne.2.1,ne.2.2,ite_false]
    exact kc r free
  refine ⟨t,.inr ?_,packet.keep kt,kt⟩
  by_cases syn : memLoad s.external Global.state 32 = 1
  · rw [ite_eq_left syn]
    rw [syn,beq_self_eq_true] at pt
    exact pt
  · rw [ite_eq_right syn]
    rw [beq_eq_false_iff_ne.mpr syn] at pt
    exact pt

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
