import Harness.Proofs.ProcessTransportPairs

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

def lastOctet (s : X86.State σ) := gpr s 12 + (gpr s 15 <<< 0) + 33

omit [Bindings] in
private theorem lowBit (x : Word) :
    ((x.setWidth 8 &&& 1#8) == 0) = decide (x.toNat % 2 = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_setWidth]
  change (x.toNat % 256 &&& (2^1 - 1)) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [Bindings] in
private theorem finalShift (a : UInt8) :
    ((a.toBitVec.setWidth 64).setWidth 32 <<< 8) = BitVec.ofNat 32 (total [a]) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,BitVec.toNat_setWidth,UInt8.toNat_toBitVec,
    BitVec.toNat_ofNat,total,two_nat,Nat.shiftLeft_eq]
  have := a.toNat_lt
  change _ = (a.toNat * 256 + 0) % 2^32
  omega

theorem oddGuard (p : At s 0x697) :
    ∃ t, CertPath s t (if (gpr s 2).toNat % 2 = 0 then 0x6a7 else 0x69c) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op697 p.wide) 0x69a
    (pinned697 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op69a p.wide) 0x6a7 0x69c 4
    (pinned69a p.wide) pa.ip rfl rfl
  have flag : cond a 4 = decide ((gpr s 2).toNat % 2 = 0) := by
    have z : (CoreTransfer.status a).ZF = ((octet s 2 &&& 1#8) == 0) := ea.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,octet,lowBit]
  rw [flag] at pt
  refine ⟨t,?_,gt.trans ga⟩
  by_cases even : (gpr s 2).toNat % 2 = 0
  · rw [ite_eq_left even]
    rw [decide_eq_true even] at pt
    exact pt
  · rw [ite_eq_right even]
    rw [decide_eq_false even] at pt
    exact pt

theorem oddByte (p : At s 0x69c) {v : UInt8} (rd : DataReadable s (lastOctet s) 1)
    (stored : PhysicalMemory.read s.external (lastOctet s) = some v) :
    ∃ t, CertPath s t 0x6a7 ∧
      dword t 0 = dword s 0 + BitVec.ofNat 32 (total [v]) ∧ Keep s t [0,1] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op69c p.wide) 0x6a2 1
    ((memLoad s.external (lastOctet s) 8).setWidth 64) (pinned69c p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op6a2 p.wide) 0x6a5 1
    ((dword a 1 <<< 8).setWidth 64) (pinned6a2 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op6a5 p.wide) 0x6a7 0
    ((dword b 0 + dword b 1).setWidth 64) (pinned6a5 p.wide) pb.ip rfl rfl
  have load : memLoad s.external (lastOctet s) 8 = v.toBitVec := by
    change (0#8 ||| BitVec.ofNat 8 (memByte s.external (lastOctet s+0)).toNat <<< (0:Nat)) = _
    rw [show lastOctet s + 0 = lastOctet s by simp,memByte,stored]
    exact (show ∀ x : UInt8, 0#8 ||| BitVec.ofNat 8 (some x |>.getD 0).toNat <<< (0 : Nat) =
      x.toBitVec by decide) v
  have same : dword b 0 = dword s 0 := by unfold dword; rw [gb,ga]; rfl
  have val : dword b 1 = BitVec.ofNat 32 (total [v]) := by
    unfold dword
    rw [gb]
    change ((dword a 1 <<< 8).setWidth 64).setWidth 32 = _
    rw [CoreTransfer.low32,dword,ga,load]
    exact finalShift v
  refine ⟨t,pt,?_,?_⟩
  · unfold dword
    rw [gt]
    change ((dword b 0 + dword b 1).setWidth 64).setWidth 32 = _
    rw [CoreTransfer.low32,same,val]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gb,ga]
    simp only [setReg,free.1,free.2,ite_false]

theorem tcpTail (p : At s 0x697) {rest : Bytes}
    (parity : (gpr s 2).toNat % 2 = rest.length)
    (last : ∀ a, rest = [a] → DataReadable s (lastOctet s) 1 ∧
      PhysicalMemory.read s.external (lastOctet s) = some a) :
    ∃ t, CertPath s t 0x6a7 ∧
      dword t 0 = dword s 0 + BitVec.ofNat 32 (total rest) ∧ Keep s t [0,1] := by
  obtain ⟨b,pb,gb⟩ := oddGuard p
  rw [parity] at pb
  match rest with
  | [] =>
    exact ⟨b,pb,by simp [dword,gb,total],fun j _ => congrFun gb j⟩
  | [a] =>
    have next : At b 0x69c := pb.toAt
    have addr : lastOctet b = lastOctet s := by unfold lastOctet; rw [gb]
    obtain ⟨rd,raw⟩ := last a rfl
    obtain ⟨t,pt,vt,kt⟩ := oddByte next (v := a)
      (by rw [addr]; exact rd.of_external_eq pb.mem) (by rw [addr,pb.mem]; exact raw)
    exact ⟨t,pb.join pt,by rw [vt]; unfold dword; rw [gb],
      fun j free => (kt j free).trans (congrFun gb j)⟩
  | _ :: _ :: tail => simp only [List.length_cons] at parity; omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport
