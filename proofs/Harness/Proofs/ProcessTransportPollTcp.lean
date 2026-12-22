import Harness.Proofs.ProcessTransportPollPorts

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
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

structure Payload (base header count : Word) : Prop where
  low : 0x10005f910 ≤ base.toNat
  high : base.toNat ≤ 0x10005f910 + 74
  limit : base.toNat + header.toNat + count.toNat ≤ 0x100070000

def PacketAt (s : X86.State σ) := Payload (gpr s 6) (gpr s 13) (gpr s 15)

theorem tcpLength (p : At s 0x891) (access : GlobalAccess s) (ip : TcpAt s) :
    ∃ t, (CertPath s t 0x9aa ∨ CertPath s t 0x8b8 ∧ PacketAt t) ∧ Keep s t [12,13,15] := by
  have off := ip.offset
  have room := ip.room
  have total := ip.total
  have base := ip.tcp
  have addr := ip.toIpSize.address ip.buf 26 (by decide)
  change (gpr s 1 + (gpr s 3 <<< 0) + 26).toNat = 0x10005f910 + (gpr s 1).toNat + 26 at addr
  have rd : DataReadable s (gpr s 1 + (gpr s 3 <<< 0) + 26) 1 :=
    access.read (by unfold NetRange; omega)
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op891 p.wide) 0x897 13 _
    (pinned891 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op897 p.wide) 0x89b 13 _
    (pinned897 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op89b p.wide) 0x89f 13 _
    (pinned89b p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,_⟩ := pc.plain (op := op89f p.wide) 0x8a3
    (pinned89f p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.branch (op := op8a3 p.wide) 0x9aa 0x8a9 2
    (pinned8a3 p.wide) pd.ip rfl rfl
  have ke : Keep s e [13] := by
    intro r free
    have ne : r ≠ 13 := by simpa using free
    rw [ge,gd,gc,gb,ga]
    simp only [setReg,ne,ite_false]
  split at pe
  · refine ⟨e,.inl pe,?_⟩
    intro r free
    apply ke
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simpa using free.2.1
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op8a9 p.wide) 0x8ac 12
    (gpr e 12 - gpr e 1) (pinned8a9 p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op8ac p.wide) 0x8af 15
    (gpr f 12) (pinned8ac p.wide) pf.ip rfl rfl
  obtain ⟨h,ph,gh,eh⟩ := pg.editEffect (op := op8af p.wide) 0x8b2 15
    (gpr g 15 - gpr g 13) (pinned8af p.wide) pg.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := ph.branch (op := op8b2 p.wide) 0x9aa 0x8b8 2
    (pinned8b2 p.wide) ph.ip rfl rfl
  have kt : Keep s t [12,13,15] := by
    intro r free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gh,gg,gf]
    simp only [setReg,free.1,free.2.2,ite_false]
    exact ke r (by simpa using free.2.1)
  have borrow : cond h 2 = decide ((gpr g 15).toNat < (gpr g 13).toNat) := by
    rw [CoreTransfer.cond,condHolds_2]
    exact eh.flags.1
  rw [borrow] at pt
  by_cases small : (gpr g 15).toNat < (gpr g 13).toNat
  · rw [decide_eq_true small] at pt
    exact ⟨t,.inl pt,kt⟩
  rw [decide_eq_false small] at pt
  have len : (gpr g 15).toNat = (gpr s 12).toNat - (gpr s 1).toNat := by
    rw [gg,gf,ke 12 (by decide),ke 1 (by decide)]
    exact BitVec.toNat_sub_of_le (by change (gpr s 1).toNat ≤ (gpr s 12).toNat; omega)
  have body : (gpr t 15).toNat = (gpr g 15).toNat - (gpr g 13).toNat := by
    rw [gt,gh]
    exact BitVec.toNat_sub_of_le (Nat.le_of_not_lt small)
  have hdr : gpr t 13 = gpr g 13 := by rw [gt,gh]; rfl
  refine ⟨t,.inr ⟨pt,?_⟩,kt⟩
  unfold PacketAt
  rw [kt 6 (by decide),hdr]
  constructor <;> omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
