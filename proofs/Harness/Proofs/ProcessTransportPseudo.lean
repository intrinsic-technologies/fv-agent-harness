import Harness.Proofs.ProcessTransportCarry
import Harness.Proofs.ProcessTransportIpFields
import Harness.Proofs.SpecSupport.Network.TCP.Sum

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

theorem addressSum (x : UInt32) : total (be32 x.toNat) = carry x.toNat := by
  rw [be32,total_append _ _ (by simp [be16]),total_be16,total_be16,carry]
  have := x.toNat_lt
  omega

theorem addressHalves (x : UInt32) :
    BitVec.ofNat 32 (total (be32 x.toNat)) =
      (x.toBitVec &&& 65535#32) + (x.toBitVec >>> 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,addressSum,carry32,UInt32.toNat_toBitVec]
  have := x.toNat_lt
  unfold carry
  omega

def pseudoAcc (src dst len : BitVec 32) :=
  (src >>> 16) + len + (dst >>> 16) + (src &&& 65535#32) + (dst &&& 65535#32) + 6

theorem pseudoAcc_eq (cfg : FilterConfig) (n : Nat) (fits : n ≤ 1480) :
    pseudoAcc cfg.localIpBe.toBitVec cfg.providerIpBe.toBitVec (BitVec.ofNat 32 n) =
      BitVec.ofNat 32 (total (pseudo cfg n)) := by
  rw [pseudo,total_append _ _ (by simp),total_append _ _ (by simp),total_be16,
    Nat.mod_eq_of_lt (by omega : n < 65536),addresses,
    total_append _ _ (by simp [be32,be16]),BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_add,
    addressHalves,addressHalves]
  have proto : BitVec.ofNat 32 (total [0,6]) = 6 := rfl
  rw [proto,pseudoAcc]
  ac_rfl

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig} {n : Nat}

omit [DataModel σ] in
theorem pseudoStart (p : At s 0x65a) (addr : AddressRegs s cfg)
    (size : gpr s 12 = BitVec.ofNat 64 n) (fits : n ≤ 1480) :
    ∃ t, CertPath s t 0x678 ∧
      dword t 0 = BitVec.ofNat 32 (total (pseudo cfg n)) ∧
      gpr t 1 = 35 ∧ Keep s t [0,1,9,10] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op65a p.wide) 0x65f 1 65535
    (pinned65a p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op65f p.wide) 0x662 9
    ((dword a 9 &&& dword a 1).setWidth 64) (pinned65f p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op662 p.wide) 0x665 10
    ((dword b 10 &&& dword b 1).setWidth 64) (pinned662 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op665 p.wide) 0x668 0
    ((dword c 0 + dword c 12).setWidth 64) (pinned665 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op668 p.wide) 0x66a 0
    ((dword d 0 + dword d 6).setWidth 64) (pinned668 p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op66a p.wide) 0x66d 0
    ((dword e 0 + dword e 9).setWidth 64) (pinned66a p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op66d p.wide) 0x670 0
    ((dword f 0 + dword f 10).setWidth 64) (pinned66d p.wide) pf.ip rfl rfl
  obtain ⟨i,pi,gi⟩ := pg.edit (op := op670 p.wide) 0x673 0
    ((dword g 0 + 6).setWidth 64) (pinned670 p.wide) pg.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pi.edit (op := op673 p.wide) 0x678 1 35
    (pinned673 p.wide) pi.ip rfl rfl
  have va : dword a 9 = cfg.localIpBe.toBitVec := by unfold dword; rw [ga]; exact addr.src
  have vb : dword b 10 = cfg.providerIpBe.toBitVec := by unfold dword; rw [gb,ga]; exact addr.dst
  have ma : dword a 1 = 65535#32 := by unfold dword; rw [ga]; rfl
  have mb : dword b 1 = 65535#32 := by unfold dword; rw [gb,ga]; rfl
  have loS : dword e 9 = cfg.localIpBe.toBitVec &&& 65535#32 := by
    unfold dword
    rw [ge,gd,gc,gb,va,ma]
    exact CoreTransfer.low32 _
  have loD : dword f 10 = cfg.providerIpBe.toBitVec &&& 65535#32 := by
    unfold dword
    rw [gf,ge,gd,gc,vb,mb]
    exact CoreTransfer.low32 _
  have hiS : dword c 0 = cfg.localIpBe.toBitVec >>> 16 := by
    unfold dword
    rw [gc,gb,ga]
    exact addr.hiSrc
  have hiD : dword d 6 = cfg.providerIpBe.toBitVec >>> 16 := by
    unfold dword
    rw [gd,gc,gb,ga]
    exact addr.hiDst
  have len : dword c 12 = BitVec.ofNat 32 n := by
    have same : gpr c 12 = BitVec.ofNat 64 n := by rw [gc,gb,ga]; exact size
    unfold dword
    rw [same]
    simp
  have vd : dword d 0 = dword c 0 + dword c 12 := by unfold dword; rw [gd]; exact CoreTransfer.low32 _
  have ve : dword e 0 = dword d 0 + dword d 6 := by unfold dword; rw [ge]; exact CoreTransfer.low32 _
  have vf : dword f 0 = dword e 0 + dword e 9 := by unfold dword; rw [gf]; exact CoreTransfer.low32 _
  have vg : dword g 0 = dword f 0 + dword f 10 := by unfold dword; rw [gg]; exact CoreTransfer.low32 _
  have vt : dword t 0 = dword g 0 + 6 := by unfold dword; rw [gt,gi]; exact CoreTransfer.low32 _
  refine ⟨t,pt,?_,by rw [gt]; rfl,?_⟩
  · rw [vt,vg,vf,ve,vd,hiS,hiD,loS,loD,len]
    exact pseudoAcc_eq cfg n fits
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gi,gg,gf,ge,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
