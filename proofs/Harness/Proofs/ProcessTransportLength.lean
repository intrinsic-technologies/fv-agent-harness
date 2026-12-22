import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportSendOps
import Harness.Proofs.ServiceHttpCpu
import Harness.Proofs.SpecSupport.Network.TCP.Packet
import X86Proofs.Refine.Lemma.Norm

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

open JobChannel.Network.TCP

omit [Bindings] in
private theorem optionLength (h : Stamp) :
    (((h.flags.toBitVec.setWidth 32 &&& 2#32).setWidth 64) <<< (1 : Nat)) =
      BitVec.ofNat 64 h.options.length := by
  have mask : h.flags.toBitVec.setWidth 32 &&& 2#32 = (h.flags &&& 2).toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,BitVec.toNat_setWidth,UInt8.toNat_toBitVec,
      BitVec.toNat_setWidth,UInt8.toNat_toBitVec,UInt8.toNat_and]
    have hi := h.flags.toNat_lt
    have low := (h.flags &&& 2).toNat_lt
    rw [UInt8.toNat_and] at low
    rw [Nat.mod_eq_of_lt (by omega : h.flags.toNat < 2^32),
      Nat.mod_eq_of_lt (Nat.lt_trans low (by decide))]
    rfl
  have cases : ∀ f : UInt8, f &&& 2 = 0 ∨ f &&& 2 = 2 := by decide
  rw [mask,Stamp.options,Stamp.syn]
  rcases cases h.flags with eq|eq <;> rw [eq] <;> rfl

omit [Bindings] in
theorem tcpLength (h : Stamp) (bs : Bytes) :
    BitVec.ofNat 64 bs.length +
      (((h.flags.toBitVec.setWidth 32 &&& 2#32).setWidth 64) <<< (1 : Nat)) + 20 =
      BitVec.ofNat 64 (h.size bs) := by
  rw [optionLength]
  change _ + _ + BitVec.ofNat 64 20 = _
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  unfold Stamp.size
  omega

theorem sendLength (p : At s 0x401) (h : Stamp) (bs : Bytes)
    (flags : dword s 6 = h.flags.toBitVec.setWidth 32)
    (len : gpr s 1 = BitVec.ofNat 64 bs.length) (fits : h.size bs ≤ 1480) :
    ∃ t, CertPath s t 0x43d ∧
      gpr t 3 = (h.flags.toBitVec.setWidth 32 &&& 2#32).setWidth 64 ∧
      gpr t 12 = BitVec.ofNat 64 (h.size bs) ∧
      stackPtr t = stackPtr s - 40 ∧ Keep s t [3,4,12] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op401 p.wide) 0x405 4 (gpr s 4 - 40)
    (pinned401 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op405 p.wide) 0x407 3 ((dword a 6).setWidth 64)
    (pinned405 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op407 p.wide) 0x40a 3
    ((dword b 3 &&& 2#32).setWidth 64) (pinned407 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op40a p.wide) 0x40e 12
    (gpr c 1 + (gpr c 3 <<< 1) + 0) (pinned40a p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op40e p.wide) 0x412 12 (gpr d 12 + 20)
    (pinned40e p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf,ef⟩ := pe.plain (op := op412 p.wide) 0x419
    (pinned412 p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.branch (op := op419 p.wide) 0x43d 0x41b 2
    (pinned419 p.wide) pf.ip rfl rfl
  have flagB : dword b 3 = h.flags.toBitVec.setWidth 32 := by
    unfold dword
    rw [gb]
    change ((dword a 6).setWidth 64).setWidth 32 = _
    have same : dword a 6 = dword s 6 := by unfold dword; rw [ga]; rfl
    rw [same,flags]
    simp
  have opt : gpr c 3 = (h.flags.toBitVec.setWidth 32 &&& 2#32).setWidth 64 := by
    rw [gc,flagB]; rfl
  have arg : gpr c 1 = BitVec.ofNat 64 bs.length := by rw [gc,gb,ga]; exact len
  have total : gpr e 12 = BitVec.ofNat 64 (h.size bs) := by
    rw [ge,gd]
    change gpr c 1 + (gpr c 3 <<< (1 : Nat)) + (0 : Word) + (20 : Word) = _
    rw [arg,opt]
    simpa using tcpLength h bs
  have test : cond f 2 = true := by
    have cmp : CoreTransfer.status f = cmpSpec (gpr e 12) (1481 : Word) := sameFlags ef.flags
    rw [CoreTransfer.cond,condHolds_2,cmp,Refine.cmpSpec_CF,total,decide_eq_true_eq,
      BitVec.toNat_ofNat]
    change h.size bs % 2^64 < 1481
    omega
  rw [test] at pt
  refine ⟨t,pt,by rw [gt,gf,ge,gd]; exact opt,by rw [gt,gf,total],?_,?_⟩
  · change gpr t 4 = _
    rw [gt,gf,ge,gd,gc,gb,ga]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gf,ge,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
