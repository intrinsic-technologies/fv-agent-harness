import Harness.Proofs.ProcessTransportProtectedSum

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

theorem tcpCarry (p : At s 0x6a7) :
    ∃ t, DepthPath 0 s t 0x6c0 ∧
      (dword t 0).toNat = carry (carry (dword s 0).toNat) ∧ Keep s t [0,1,2] := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := op6a7 p.wide) 0x6ac
    (pinned6a7 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op6ac p.wide) 0x6c0 0x6ae 2
    (pinned6ac p.wide) pa.ip rfl rfl
  have branch : cond a 2 = decide ((dword s 0).toNat < 65536) := by
    have spec : CoreTransfer.status a = cmpSpec (dword s 0) (65536 : BitVec 32) :=
      sameFlags ea.flags
    rw [CoreTransfer.cond,condHolds_2,spec,Refine.cmpSpec_CF]
    rfl
  rw [branch] at pb
  by_cases small : (dword s 0).toNat < 65536
  · rw [decide_eq_true small] at pb
    refine ⟨b,pb,?_,fun j _ => congrFun (gb.trans ga) j⟩
    have same : dword b 0 = dword s 0 := by unfold dword; rw [gb,ga]
    rw [same]
    have stable (n : Nat) (lt : n < 65536) : carry n = n := by
      rw [carry,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,Nat.add_zero]
    rw [stable _ small,stable _ small]
  rw [decide_eq_false small] at pb
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op6ae p.wide) 0x6b3 1 65535
    (pinned6ae p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,vt,kt⟩ := finishCarry (s := c) (tcpStep (σ := σ)) pc.toAt (by rw [gc]; rfl)
  have same : dword c 0 = dword s 0 := by unfold dword; rw [gc,gb,ga]; rfl
  refine ⟨t,pc.join pt,by rw [vt,same],?_⟩
  intro j free
  rw [kt j free,gc,gb,ga]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  simp only [setReg,free.2.1,ite_false]

theorem tcpFold (p : At s 0x6a7) (sum : UInt32) (raw : (dword s 0).toNat = sum.toNat) :
    ∃ t, DepthPath 0 s t 0x6c6 ∧
      (gpr t 0).setWidth 16 = (csumFold sum).toBitVec.rotateLeft 8 ∧
      Keep s t [0,1,2] := by
  obtain ⟨a,pa,va,ka⟩ := tcpCarry p
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op6c0 p.wide) 0x6c2 0
    ((~~~(dword a 0)).setWidth 64) (pinned6c0 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op6c2 p.wide) 0x6c6 0
    (mergeGPR 16 (((gpr b 0).setWidth 16).rotateLeft 8) (gpr b 0))
    (pinned6c2 p.wide) pb.ip rfl rfl
  refine ⟨t,pt,?_,?_⟩
  · rw [raw] at va
    exact foldedRegister a b t 0 gb gt sum va
  · intro j free
    have same := ka j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt]
    simp only [setReg,free.1,ite_false]
    rw [gb]
    simp only [setReg,free.1,ite_false,same]

theorem ipCarry (p : At s 0x527) :
    ∃ t, DepthPath 0 s t 0x544 ∧
      (dword t 7).toNat = carry (carry (dword s 7).toNat) ∧ Keep s t [7,1,8] := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := op527 p.wide) 0x52d
    (pinned527 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op52d p.wide) 0x544 0x52f 2
    (pinned52d p.wide) pa.ip rfl rfl
  have branch : cond a 2 = decide ((dword s 7).toNat < 65536) := by
    have spec : CoreTransfer.status a = cmpSpec (dword s 7) (65536 : BitVec 32) :=
      sameFlags ea.flags
    rw [CoreTransfer.cond,condHolds_2,spec,Refine.cmpSpec_CF]
    rfl
  rw [branch] at pb
  by_cases small : (dword s 7).toNat < 65536
  · rw [decide_eq_true small] at pb
    refine ⟨b,pb,?_,fun j _ => congrFun (gb.trans ga) j⟩
    have same : dword b 7 = dword s 7 := by unfold dword; rw [gb,ga]
    rw [same]
    have stable (n : Nat) (lt : n < 65536) : carry n = n := by
      rw [carry,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,Nat.add_zero]
    rw [stable _ small,stable _ small]
  rw [decide_eq_false small] at pb
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op52f p.wide) 0x534 1 65535
    (pinned52f p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,vt,kt⟩ := finishCarry (s := c) (ipStep (σ := σ)) pc.toAt (by rw [gc]; rfl)
  have same : dword c 7 = dword s 7 := by unfold dword; rw [gc,gb,ga]; rfl
  refine ⟨t,pc.join pt,by rw [vt,same],?_⟩
  intro j free
  rw [kt j free,gc,gb,ga]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  simp only [setReg,free.2.1,ite_false]

theorem ipFold (p : At s 0x527) (sum : UInt32) (raw : (dword s 7).toNat = sum.toNat) :
    ∃ t, DepthPath 0 s t 0x54a ∧
      (gpr t 7).setWidth 16 = (csumFold sum).toBitVec.rotateLeft 8 ∧
      Keep s t [7,1,8] := by
  obtain ⟨a,pa,va,ka⟩ := ipCarry p
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op544 p.wide) 0x546 7
    ((~~~(dword a 7)).setWidth 64) (pinned544 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op546 p.wide) 0x54a 7
    (mergeGPR 16 (((gpr b 7).setWidth 16).rotateLeft 8) (gpr b 7))
    (pinned546 p.wide) pb.ip rfl rfl
  refine ⟨t,pt,?_,?_⟩
  · rw [raw] at va
    exact foldedRegister a b t 7 gb gt sum va
  · intro j free
    have same := ka j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt]
    simp only [setReg,free.1,ite_false]
    rw [gb]
    simp only [setReg,free.1,ite_false,same]

open JobChannel.Network.Fixture

theorem tcpCheck {pseudo bs : Bytes} (p : At s 0x678)
    (input : TcpInput s bs) (len : 2 ≤ bs.length)
    (even : pseudo.length % 2 = 0)
    (acc : dword s 0 = BitVec.ofNat 32 (total pseudo)) :
    ∃ t, DepthPath 0 s t 0x6c6 ∧
      (gpr t 0).setWidth 16 = checksumReg (pseudo ++ bs) ∧ Keep s t [0,1,2,6] := by
  obtain ⟨a,pa,va,ka⟩ := tcpSum p input len
  have raw : (dword a 0).toNat = (total (pseudo ++ bs)).toUInt32.toNat := by
    rw [va,acc,total_append _ _ even,← BitVec.ofNat_add]
    rfl
  obtain ⟨t,pt,vt,kt⟩ := tcpFold pa.toAt _ raw
  refine ⟨t,pa.join pt,vt,?_⟩
  intro j free
  have prop : ∀ r : Reg, r ∉ ([0,1,2,6] : List Reg) →
      r ∉ ([0,1,2] : List Reg) ∧ r ∉ ([0,1,6] : List Reg) := by decide
  exact (kt j (prop j free).1).trans (ka j (prop j free).2)

theorem ipCheck {bs : Bytes} (p : At s 0x50e) (input : Suffix s (ipPtr s) bs)
    (len : bs.length = 20) (index : gpr s 8 = -2) (init : dword s 7 = 0) :
    ∃ t, DepthPath 0 s t 0x54a ∧
      (gpr t 7).setWidth 16 = checksumReg bs ∧ Keep s t [7,1,8] := by
  obtain ⟨a,pa,va,ka⟩ := ipSum p input len index init
  have raw : (dword a 7).toNat = (total bs).toUInt32.toNat := by rw [va]; rfl
  obtain ⟨t,pt,vt,kt⟩ := ipFold pa.toAt _ raw
  exact ⟨t,pa.join pt,vt,fun j free => (kt j free).trans (ka j free)⟩

section
variable {cfg : FilterConfig} {n : Nat}

omit [DataModel σ] in
theorem pseudoStart (p : At s 0x65a) (addr : AddressRegs s cfg)
    (size : gpr s 12 = BitVec.ofNat 64 n) (fits : n ≤ 1480) :
    ∃ t, DepthPath 0 s t 0x678 ∧
      dword t 0 = BitVec.ofNat 32 (total (pseudo cfg n)) ∧
      gpr t 1 = 35 ∧ Keep s t [0,1,9,10] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op65a p.wide) 0x65f 1 65535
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

end

variable {cfg : FilterConfig} {h : Stamp} {bs : Bytes}

omit [DataModel σ] in
theorem txReady (p : At s 0x6cd) (fits : h.size bs ≤ 1480)
    (len : gpr s 14 = BitVec.ofNat 64 (34+h.size bs))
    (header : Resident s.external txf (link cfg h (h.size bs)))
    (body : Resident s.external (txf+34) (tcp cfg h bs)) :
    ∃ t, DepthPath 0 s t 0x6d6 ∧ Keep s t [3,15] ∧ gpr t 3 = 0 ∧
      WireReady t (JobChannel.Network.TCP.packet cfg h bs) := by
  obtain ⟨t,pt,kt,count,buf⟩ := txStart p
  refine ⟨t,pt,kt,count,buf,?_,?_,?_⟩
  · rw [kt 14 (by decide),len,BitVec.toNat_ofNat,packet_size,Nat.mod_eq_of_lt (by omega)]
  · rw [packet_size]
    omega
  · rw [pt.mem,JobChannel.Network.TCP.packet,buffer_data]
    apply header.append
    rw [link_len]
    exact body

theorem tcpFinal [Separate σ] (p : At s 0x65a) (access : GlobalAccess s)
    (addr : AddressRegs s cfg) (fits : h.size bs ≤ 1480)
    (buffer : gpr s 15 = txf) (size : gpr s 12 = BitVec.ofNat 64 (h.size bs))
    (length : gpr s 2 = BitVec.ofNat 64 bs.length) (count : gpr s 14 = BitVec.ofNat 64 (34+h.size bs))
    (header : Resident s.external txf (link cfg h (h.size bs)))
    (stored : Resident s.external (txf+34) (tcpBlank cfg h bs)) :
    ∃ t, At t 0x6d6 ∧ FlatTrack 0x100060130 s t ∧ gpr t 3 = 0 ∧
      WireReady t (JobChannel.Network.TCP.packet cfg h bs) ∧ Keep s t [0,1,2,3,6,9,10,15] ∧
      Binary.Change s t (txf+50).toNat ((txf+50).toNat+2) := by
  obtain ⟨a,pa,va,idx,ka⟩ := pseudoStart p addr size fits
  have aa := startTcpSum (access.same pa.mem) fits ((ka 15 (by decide)).trans buffer) idx
    ((ka 12 (by decide)).trans size) ((ka 2 (by decide)).trans length)
    (cfg := cfg) (by rw [pa.mem]; exact stored)
  have bounds : 20 + h.options.length + bs.length ≤ 1480 := fits
  obtain ⟨b,pb,vb,kb⟩ := tcpCheck pa.toAt aa (by rw [blankSize,Stamp.size]; omega)
    (pseudo := pseudo cfg (h.size bs)) (by simp) va
  have path := pa.join pb
  obtain ⟨c,pc,sc⟩ := putTcp pb.toAt ((access.same path.mem).write (by decide))
  have sc' := PacketStore.toPutBlock (zone := SiteScope.all) sc
  rw [vb] at sc'
  have body : Resident c.external (txf+34) (tcp cfg h bs) := by
    unfold tcp
    exact insertChecksum (by rw [path.mem]; exact stored) (by rw [tcp_start_len]; rfl)
      (by rw [tcp_start_len,tcp_end_len]; have : (txf+34).toNat + 1480 < 2^64 := by decide
          omega) sc'
  have d : Binary.Change s c (txf+50).toNat ((txf+50).toNat+2) :=
    (Binary.Change.still path.mem).then sc.change
  have first := d.resident header (by rw [link_len]; decide) (by decide)
  have nc : gpr c 14 = BitVec.ofNat 64 (34+h.size bs) := by
    rw [sc.regs,kb 14 (by decide),ka 14 (by decide),count]
  obtain ⟨t,pt,kt,zero,ready⟩ := txReady pc fits nc first body
  refine ⟨t,pt.toAt,(FlatTrack.read (top := 0x100060130) path).join ((FlatTrack.store (checkedStore sc (by rw [pb.ip]; decide)) ((checkedStore sc (by rw [pb.ip]; decide)).stableNetwork (by decide) (by decide))).join (FlatTrack.read (top := 0x100060130) pt)),zero,ready,?_,d.then (.still pt.mem)⟩
  intro j free
  have ok : ∀ i : Reg, i ∉ ([0,1,2,3,6,9,10,15] : List Reg) →
      i ∉ ([3,15] : List Reg) ∧ i ∉ ([0,1,2,6] : List Reg) ∧ i ∉ ([0,1,9,10] : List Reg) := by decide
  obtain ⟨x,y,z⟩ := ok j free
  rw [kt j x,sc.regs,kb j y,ka j z]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
