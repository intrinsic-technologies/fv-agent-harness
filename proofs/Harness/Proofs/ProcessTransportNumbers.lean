import Harness.Proofs.ProcessTransportFour
import Harness.Proofs.ProcessTransportLocals

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

theorem numberBytes (n : Nat) :
    be32 ((BitVec.ofNat 32 n).setWidth 64).toNat = be32 n := by
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,be32,be32]
  simp only [be16,List.cons_append,List.nil_append,List.cons.injEq]
  refine ⟨?_,?_,?_,?_,True.intro⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [Nat.toUInt8,UInt8.toNat_ofNat'] <;> omega

theorem maskedAck (f : UInt8) (x : BitVec 32) :
    ((f.toBitVec.setWidth 32 <<< 27).sshiftRight 31 &&& x) =
      if f &&& 16 = 0 then 0 else x := by
  have table : ∀ y : UInt8, (y.toBitVec.setWidth 32 <<< 27).sshiftRight 31 =
      if y &&& 16 = 0 then 0 else BitVec.allOnes 32 := by decide
  rw [table,BitVec.and_comm]
  split
  · simp
  · exact BitVec.and_allOnes

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t : X86.State σ}
    {cfg : FilterConfig} {h : Stamp}

theorem destinationPort (p : At s 0x563) (r : TxSpace s) (route : SendRoute s cfg)
    (read : DataReadable s (config+20) 2) :
    ∃ t, At t 0x576 ∧ Placed s t (txf+36) (be16 cfg.providerPort.toNat) ∧ Keep s t [1] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op563 p.wide) 0x56a 1
    ((memLoad s.external (config+20) 16).setWidth 64) (pinned563 p.wide) ⟨p.ip,read⟩ rfl rfl
  have ra := r.same pa.mem
  have wb := ra 36 1 (by decide)
  obtain ⟨b,pb,sb⟩ := packetStore (op := op56a p.wide) pa.toAt 0x570 (txf+36)
    ((gpr a 1).extractLsb' 8 8) wb (by decide) (pinned56a p.wide) ⟨pa.ip,wb⟩ rfl rfl
  have wt := sb.change.write (ra 37 1 (by decide))
  obtain ⟨t,pt,st⟩ := packetStore (op := op570 p.wide) pb 0x576 (txf+37)
    ((gpr b 1).setWidth 8) wt (by decide) (pinned570 p.wide) ⟨pb.ip,wt⟩ rfl rfl
  rw [sb.regs] at st
  have v : (gpr a 1).toNat = cfg.providerPort.toNat := by
    simp only [ga,setReg,ite_true,route.port,BitVec.toNat_setWidth,UInt16.toNat_toBitVec]
    have := cfg.providerPort.toBitVec.isLt
    rw [UInt16.toNat_toBitVec] at this
    omega
  have w := (putShort (gpr a 1) sb st (by decide)).before pa
  rw [v] at w
  refine ⟨t,pt,w,?_⟩
  intro j free
  simp only [List.mem_singleton] at free
  rw [st.regs,sb.regs,ga,setReg,ite_eq_right free]

theorem writeSequence (p : At s 0x576) (r : TxSpace s)
    (read : DataReadable s (localAt (gpr s 5) 52) 4)
    (seq : memLoad s.external (localAt (gpr s 5) 52) 32 = BitVec.ofNat 32 h.seq) :
    ∃ t, At t 0x59b ∧ Placed s t (txf+38) (be32 h.seq) ∧ Keep s t [1,2] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op576 p.wide) 0x579 2
    ((memLoad s.external (localAt (gpr s 5) 52) 32).setWidth 64) (pinned576 p.wide)
    ⟨p.ip,read⟩ rfl rfl
  obtain ⟨t,pt,w,k⟩ := sequenceBytes pa.toAt (r.same pa.mem)
  simp only [ga,setReg,ite_true,seq,numberBytes] at w
  refine ⟨t,pt,w.before pa,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [k j (by simpa using free.1),ga,setReg,ite_eq_right free.2]

theorem writeAck (p : At s 0x59b) (r : TxSpace s)
    (read : DataReadable s rcvNext 4)
    (flags : dword s 13 = h.flags.toBitVec.setWidth 32)
    (ack : BitVec.ofNat 32 h.ack =
      if h.flags &&& 16 = 0 then 0 else memLoad s.external rcvNext 32) :
    ∃ t, At t 0x5ce ∧ Placed s t (txf+42) (be32 h.ack) ∧ Keep s t [1,7] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op59b p.wide) 0x59e 1
    ((dword s 13).setWidth 64) (pinned59b p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op59e p.wide) 0x5a1 1
    ((dword a 1 <<< 27).setWidth 64) (pinned59e p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op5a1 p.wide) 0x5a4 1
    (((dword b 1).sshiftRight 31).setWidth 64) (pinned5a1 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op5a4 p.wide) 0x5aa 1
    ((dword c 1 &&& memLoad c.external rcvNext 32).setWidth 64)
    (pinned5a4 p.wide) ⟨pc.ip,(Binary.Change.still (lo := 0) (hi := 0) pc.mem).read read⟩ rfl rfl
  have va : dword a 1 = dword s 13 := by unfold dword; rw [ga]; exact CoreTransfer.low32 _
  have vb : dword b 1 = dword a 1 <<< 27 := by unfold dword; rw [gb]; exact CoreTransfer.low32 _
  have vc : dword c 1 = (dword b 1).sshiftRight 31 := by
    unfold dword; rw [gc]; exact CoreTransfer.low32 _
  obtain ⟨t,pt,w,k⟩ := ackBytes pd.toAt (r.same pd.mem)
  simp only [gd,setReg,ite_true,vc,vb,va,flags,pc.mem,maskedAck,← ack,numberBytes] at w
  refine ⟨t,pt,w.before pd,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [k j (by simpa using free.2),gd,gc,gb,ga]
  simp only [setReg,free.1,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
