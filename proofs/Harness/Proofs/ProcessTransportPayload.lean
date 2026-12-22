import Harness.Proofs.ProcessTransportLocals
import Harness.Proofs.ProcessTransportIpFields

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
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
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig}

theorem payloadGuard (p : At s 0x61e) (read : DataReadable s (localAt (gpr s 5) 48) 8) :
    let len := memLoad s.external (localAt (gpr s 5) 48) 64
    ∃ t, CertPath s t (if len = 0 then 0x65a else 0x627) ∧
      gpr t 2 = len ∧ Keep s t [2] := by
  let len := memLoad s.external (localAt (gpr s 5) 48) 64
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op61e p.wide) 0x622 2 len
    (pinned61e p.wide) ⟨p.ip,read⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op622 p.wide) 0x625
    (pinned622 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op625 p.wide) 0x65a 0x627 4
    (pinned625 p.wide) pb.ip rfl rfl
  have z : (CoreTransfer.status b).ZF = ((gpr a 2 &&& gpr a 2) == 0) := eb.flags.2.2.2.1
  have va : gpr a 2 = len := by rw [ga]; rfl
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,va] at pt
  refine ⟨t,by simpa only [beq_iff_eq] using pt,by rw [gt,gb]; exact va,?_⟩
  intro j free
  simp only [List.mem_singleton] at free
  simp only [gt,gb,ga,setReg,free,ite_false]

theorem payloadArgs (p : At s 0x627)
    (opt : DataReadable s (localAt (gpr s 5) 64) 8)
    (src : DataReadable s (localAt (gpr s 5) 72) 8) :
    ∃ t, CertPath s t 0x637 ∧ Keep s t [0,6,7] ∧
      gpr t 7 = gpr s 15 + 54 + memLoad s.external (localAt (gpr s 5) 64) 64 ∧
      gpr t 6 = memLoad s.external (localAt (gpr s 5) 72) 64 := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op627 p.wide) 0x62b 0
    (memLoad s.external (localAt (gpr s 5) 64) 64) (pinned627 p.wide) ⟨p.ip,opt⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op62b p.wide) 0x62f 7
    (gpr a 0 + (gpr a 15 <<< 0) + 0) (pinned62b p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op62f p.wide) 0x633 7 (gpr b 7 + 54)
    (pinned62f p.wide) pb.ip rfl rfl
  have bp : gpr c 5 = gpr s 5 := by rw [gc,gb,ga]; rfl
  have rd : DataReadable c (localAt (gpr c 5) 72) 8 := by
    rw [bp]
    exact src.of_external_eq pc.mem
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op633 p.wide) 0x637 6
    (memLoad c.external (localAt (gpr c 5) 72) 64) (pinned633 p.wide) ⟨pc.ip,rd⟩ rfl rfl
  refine ⟨t,pt,?_,?_,by rw [gt,bp,pc.mem]; rfl⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,gc,gb,ga,setReg,free.1,free.2.1,free.2.2,ite_false]
  · have eq : gpr t 7 = memLoad s.external (localAt (gpr s 5) 64) 64 +
        (gpr s 15 <<< 0) + 0 + 54 := by rw [gt,gc,gb,ga]; rfl
    rw [eq]
    simp only [BitVec.shiftLeft_zero]
    ac_rfl

theorem reloadAddresses (p : At s 0x63c)
    (len : DataReadable s (localAt (gpr s 5) 48) 8)
    (src : DataReadable s (config+12) 4) (dst : DataReadable s (config+16) 4)
    (route : SendRoute s cfg) :
    ∃ t, CertPath s t 0x65a ∧ AddressRegs t cfg ∧ Keep s t [0,2,6,9,10] ∧
      gpr t 2 = memLoad s.external (localAt (gpr s 5) 48) 64 := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op63c p.wide) 0x640 2
    (memLoad s.external (localAt (gpr s 5) 48) 64) (pinned63c p.wide) ⟨p.ip,len⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op640 p.wide) 0x647 9
    ((memLoad a.external (config+12) 32).setWidth 64)
    (pinned640 p.wide) ⟨pa.ip,src.of_external_eq pa.mem⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op647 p.wide) 0x64e 10
    ((memLoad b.external (config+16) 32).setWidth 64)
    (pinned647 p.wide) ⟨pb.ip,dst.of_external_eq pb.mem⟩ rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op64e p.wide) 0x651 0
    ((dword c 9).setWidth 64) (pinned64e p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op651 p.wide) 0x654 0
    ((dword d 0 >>> 16).setWidth 64) (pinned651 p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op654 p.wide) 0x657 6
    ((dword e 10).setWidth 64) (pinned654 p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.edit (op := op657 p.wide) 0x65a 6
    ((dword f 6 >>> 16).setWidth 64) (pinned657 p.wide) pf.ip rfl rfl
  have v : dword c 9 = cfg.localIpBe.toBitVec := by
    unfold dword; rw [gc,gb,pa.mem,route.src]; exact CoreTransfer.low32 _
  have w : dword e 10 = cfg.providerIpBe.toBitVec := by
    unfold dword; rw [ge,gd,gc,pb.mem,route.dst]; exact CoreTransfer.low32 _
  have u : dword d 0 = cfg.localIpBe.toBitVec := by
    unfold dword; rw [gd,v]; exact CoreTransfer.low32 _
  have x : dword f 6 = cfg.providerIpBe.toBitVec := by
    unfold dword; rw [gf,w]; exact CoreTransfer.low32 _
  refine ⟨t,pt,⟨?_,?_,?_,?_⟩,?_,by rw [gt,gf,ge,gd,gc,gb,ga]; rfl⟩
  · unfold dword; rw [gt,gf,ge,gd]; exact v
  · unfold dword; rw [gt,gf]; exact w
  · unfold dword; rw [gt,gf,ge,u]; exact CoreTransfer.low32 _
  · unfold dword; rw [gt,x]; exact CoreTransfer.low32 _
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,gf,ge,gd,gc,gb,ga,setReg,free.1,free.2.1,free.2.2.1,free.2.2.2.1,
      free.2.2.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
