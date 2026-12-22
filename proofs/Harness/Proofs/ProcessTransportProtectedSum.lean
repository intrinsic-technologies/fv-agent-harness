import Harness.Proofs.ProcessTransportProtectedPairs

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

theorem ipIteration : PairRule (IpInput (σ := σ)) 0x50e 0x527 7 [7,1,8] := by
  intro s a b tail p h
  obtain ⟨u,pu,vu,ku⟩ := ipPair p h.bytes.pair
  obtain ⟨t,pt,next,kt⟩ := ipNext pu.toAt
  have bound := h.bound
  have even := h.even
  have cursor := h.cursor
  simp only [List.length_cons] at bound even cursor
  have pos : gpr s 8 + 2 + BitVec.ofNat 64 tail.length = 18 := by
    rw [BitVec.add_assoc,BitVec.add_comm (2 : Word)]
    change gpr s 8 + (BitVec.ofNat 64 tail.length + BitVec.ofNat 64 2) = _
    rw [← BitVec.ofNat_add]
    exact cursor
  have test : ((gpr u 8 + 2).toNat < 18) ↔ 2 ≤ tail.length := by
    rw [ku 8 (by decide)]
    have raw : gpr s 8 + 2 = 18 - BitVec.ofNat 64 tail.length := by
      rw [← pos,BitVec.add_sub_cancel]
    have small : (BitVec.ofNat 64 tail.length).toNat = tail.length := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [raw,BitVec.toNat_sub_of_le (by
      change (BitVec.ofNat 64 tail.length).toNat ≤ 18
      omega),small]
    change 18 - tail.length < 18 ↔ _
    omega
  simp only [test] at pt
  rw [ku 8 (by decide)] at next
  have kept : Keep s t [7,1,8] := by
    intro j free
    have prop : ∀ r : Reg, r ∉ ([7,1,8] : List Reg) →
        r ∉ ([8] : List Reg) ∧ r ∉ ([7,1] : List Reg) := by decide
    obtain ⟨x,y⟩ := prop j free
    rw [kt j x,ku j y]
  have jump : ipPtr t = ipPtr s + 2 := by
    rw [ipPtr,ipPtr,next,kept 15 (by decide)]
    exact indexAdvance _ _ _
  refine ⟨t,pu.join pt,?_,⟨h.bytes.next (pt.mem.trans pu.mem) jump,
    by omega,by omega,by rw [next]; exact pos⟩,kept⟩
  have same : dword t 7 = dword u 7 := by unfold dword; rw [kt 7 (by decide)]
  rw [same,vu,packetWord h.bytes.stored]

theorem ipComplete {bs : Bytes} (p : At s 0x527) (h : IpInput s bs) (tiny : bs.length < 2) :
    ∃ t, DepthPath 0 s t 0x527 ∧ dword t 7 = dword s 7 + BitVec.ofNat 32 (total bs) ∧
      Keep s t [7,1,8] := by
  have even := h.even
  have nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact ⟨s,DepthPath.start (top := 0) p,by simp [nil,total],fun _ _ => rfl⟩

theorem ipSum {bs : Bytes} (p : At s 0x50e) (input : Suffix s (ipPtr s) bs)
    (len : bs.length = 20) (index : gpr s 8 = -2) (init : dword s 7 = 0) :
    ∃ t, DepthPath 0 s t 0x527 ∧ dword t 7 = BitVec.ofNat 32 (total bs) ∧
      Keep s t [7,1,8] := by
  have inv : IpInput s bs := ⟨input,by omega,by omega,by rw [len,index]; rfl⟩
  obtain ⟨t,pt,sum,keep⟩ := addPairs ipIteration ipComplete p inv (by omega)
  rw [init] at sum
  exact ⟨t,pt,sum.trans (BitVec.zero_add _),keep⟩

theorem tcpIteration : PairRule (TcpInput (σ := σ)) 0x678 0x697 0 [0,1,6] := by
  intro s a b tail p h
  obtain ⟨u,pu,vu,ku⟩ := tcpPair p h.bytes.pair
  obtain ⟨t,pt,next,kt⟩ := tcpNext pu.toAt
  have start := h.start
  have bound := h.bound
  have cursor := h.cursor
  simp only [List.length_cons] at cursor
  have test : ((gpr u 1 + (-32#64)).toNat < (gpr u 12).toNat) ↔ 2 ≤ tail.length := by
    rw [ku 1 (by decide), ku 12 (by decide),← BitVec.sub_eq_add_neg]
    rw [BitVec.toNat_sub_of_le (by change 32 ≤ (gpr s 1).toNat; omega)]
    change (gpr s 1).toNat - 32 < (gpr s 12).toNat ↔ _
    omega
  simp only [test] at pt
  rw [ku 1 (by decide)] at next
  have kept : Keep s t [0,1,6] := by
    intro j free
    have prop : ∀ r : Reg, r ∉ ([0,1,6] : List Reg) →
        r ∉ ([1,6] : List Reg) ∧ r ∉ ([0,6] : List Reg) := by decide
    obtain ⟨x,y⟩ := prop j free
    rw [kt j x,ku j y]
  have jump : tcpPtr t = tcpPtr s + 2 := by
    rw [tcpPtr,tcpPtr,next,kept 15 (by decide)]
    exact indexAdvance _ _ _
  have amount : (gpr t 1).toNat = (gpr s 1).toNat + 2 := by
    rw [next,BitVec.toNat_add]
    change ((gpr s 1).toNat + 2) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨t,pu.join pt,?_,⟨h.bytes.next (pt.mem.trans pu.mem) jump,
    by rw [kept 12 (by decide)]; exact bound,by omega,?_,?_⟩,kept⟩
  · have same : dword t 0 = dword u 0 := by unfold dword; rw [kt 0 (by decide)]
    rw [same,vu,packetWord h.bytes.stored]
  · rw [kept 12 (by decide)]
    omega
  · rw [kept 2 (by decide),h.parity]
    simp only [List.length_cons]
    omega

theorem tcpComplete {bs : Bytes} (p : At s 0x697) (h : TcpInput s bs) (tiny : bs.length < 2) :
    ∃ t, DepthPath 0 s t 0x6a7 ∧ dword t 0 = dword s 0 + BitVec.ofNat 32 (total bs) ∧
      Keep s t [0,1,6] := by
  have parity := h.parity.trans (Nat.mod_eq_of_lt tiny)
  have data : ∀ a, bs = [a] → DataReadable s (lastOctet s) 1 ∧
      PhysicalMemory.read s.external (lastOctet s) = some a := by
    intro a one
    subst bs
    have cursor := h.cursor
    have bound := h.bound
    have index : gpr s 1 = gpr s 12 + 34 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      change (gpr s 1).toNat = ((gpr s 12).toNat + 34) % 2^64
      simp only [List.length_cons,List.length_nil] at cursor
      omega
    have addr : lastOctet s = tcpPtr s := by
      rw [lastOctet,tcpPtr,index,BitVec.add_assoc (gpr s 12) 34,
        BitVec.add_comm (34 : Word),← BitVec.add_assoc (gpr s 12) _ 34]
      rw [BitVec.add_assoc (gpr s 12 + (gpr s 15 <<< 0)) 34]
      rfl
    have rd := h.bytes.read 0 1 (by simp) (by simp) (by simp)
    have val := h.bytes.stored 0 (by simp)
    rw [bump_zero] at rd val
    rw [addr]
    exact ⟨rd,val⟩
  obtain ⟨t,pt,vt,kt⟩ := tcpTail p parity data
  refine ⟨t,pt,vt,?_⟩
  intro j free
  have prop : ∀ r : Reg, r ∉ ([0,1,6] : List Reg) → r ∉ ([0,1] : List Reg) := by decide
  exact kt j (prop j free)

theorem tcpSum {bs : Bytes} (p : At s 0x678) (h : TcpInput s bs) (len : 2 ≤ bs.length) :
    ∃ t, DepthPath 0 s t 0x6a7 ∧ dword t 0 = dword s 0 + BitVec.ofNat 32 (total bs) ∧
      Keep s t [0,1,6] :=
  addPairs tcpIteration tcpComplete p h len

def FoldStep (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] (top stop : Nat) (acc tmp : Reg) :=
  ∀ {s : X86.State σ}, At s top → gpr s 1 = 65535 →
    ∃ t, DepthPath 0 s t (if 65535 < carry (dword s acc).toNat then top else stop) ∧
      (dword t acc).toNat = carry (dword s acc).toNat ∧
      gpr t 1 = 65535 ∧ Keep s t [acc,1,tmp]

omit [DataModel σ] in
theorem finishCarry {top stop : Nat} {acc tmp : Reg} (next : FoldStep σ top stop acc tmp)
    (p : At s top) (mask : gpr s 1 = 65535) :
    ∃ t, DepthPath 0 s t stop ∧ (dword t acc).toNat = carry (carry (dword s acc).toNat) ∧
      Keep s t [acc,1,tmp] := by
  obtain ⟨a,pa,va,ma,ka⟩ := next p mask
  by_cases more : 65535 < carry (dword s acc).toNat
  · rw [ite_eq_left more] at pa
    obtain ⟨t,pt,vt,_,kt⟩ := next pa.toAt ma
    have small : ¬65535 < carry (carry (dword s acc).toNat) := by
      have := (dword s acc).isLt
      unfold carry
      omega
    rw [va,ite_eq_right small] at pt
    exact ⟨t,pa.join pt,by rw [vt,va],fun j h => (kt j h).trans (ka j h)⟩
  · rw [ite_eq_right more] at pa
    refine ⟨a,pa,?_,ka⟩
    rw [va]
    unfold carry at *
    omega

omit [Bindings] in
private theorem narrow (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by simp

theorem tcpStep : FoldStep σ 0x6b3 0x6c0 0 2 := by
  intro s p mask
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op6b3 p.wide) 0x6b5 2
    ((dword s 0).setWidth 64) (pinned6b3 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op6b5 p.wide) 0x6b8 2
    (((dword a 2) >>> 16).setWidth 64) (pinned6b5 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op6b8 p.wide) 0x6ba 0
    (((dword b 0) &&& dword b 1).setWidth 64) (pinned6b8 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op6ba p.wide) 0x6bc 0
    (((dword c 0) + dword c 2).setWidth 64) (pinned6ba p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op6bc p.wide) 0x6be
    (pinned6bc p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := op6be p.wide) 0x6b3 0x6c0 7
    (pinned6be p.wide) pe.ip rfl rfl
  have val : (dword d 0).toNat = carry (dword s 0).toNat := by
    have ha : dword a 2 = dword s 0 := by
      unfold dword
      rw [ga]
      exact narrow _
    have hb : dword b 0 = dword s 0 := by unfold dword; rw [gb,ga]; rfl
    have mb : dword b 1 = 65535 := by
      unfold dword
      rw [gb,ga]
      change (gpr s 1).setWidth 32 = _
      rw [mask]; rfl
    have hc : dword c 2 = (dword s 0 >>> 16) := by
      rw [← ha]
      unfold dword
      rw [gc,gb]
      exact narrow _
    have mc : dword c 0 = (dword s 0 &&& 65535) := by
      rw [← hb,← mb]
      unfold dword
      rw [gc]
      exact narrow _
    unfold dword
    rw [gd]
    change ((((dword c 0 + dword c 2).setWidth 64).setWidth 32)).toNat = _
    rw [narrow,mc,hc]
    exact carry32 (dword s 0)
  have md : gpr d 1 = 65535 := by rw [gd,gc,gb,ga]; exact mask
  have branch : cond e 7 = !decide ((dword d 0).toNat ≤ (dword d 1).toNat) := by
    have spec : CoreTransfer.status e = cmpSpec (dword d 0) (dword d 1) := sameFlags ee.flags
    rw [CoreTransfer.cond,condHolds_7,spec,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
  have m : (dword d 1).toNat = 65535 := by unfold dword; rw [md]; rfl
  rw [branch,val,m] at pt
  refine ⟨t,?_,?_,by rw [gt,ge]; exact md,?_⟩
  · by_cases more : 65535 < carry (dword s 0).toNat
    · rw [ite_eq_left more]
      rw [decide_eq_false (Nat.not_le.mpr more)] at pt
      exact pt
    · rw [ite_eq_right more]
      rw [decide_eq_true (Nat.le_of_not_lt more)] at pt
      exact pt
  · unfold dword
    rw [gt,ge]
    exact val
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,ge,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.2,ite_false]

theorem ipStep : FoldStep σ 0x534 0x544 7 8 := by
  intro s p mask
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op534 p.wide) 0x537 8
    ((dword s 7).setWidth 64) (pinned534 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op537 p.wide) 0x53b 8
    (((dword a 8) >>> 16).setWidth 64) (pinned537 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op53b p.wide) 0x53d 7
    (((dword b 7) &&& dword b 1).setWidth 64) (pinned53b p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op53d p.wide) 0x540 7
    (((dword c 7) + dword c 8).setWidth 64) (pinned53d p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op540 p.wide) 0x542
    (pinned540 p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := op542 p.wide) 0x534 0x544 7
    (pinned542 p.wide) pe.ip rfl rfl
  have val : (dword d 7).toNat = carry (dword s 7).toNat := by
    have ha : dword a 8 = dword s 7 := by
      unfold dword
      rw [ga]
      exact narrow _
    have hb : dword b 7 = dword s 7 := by unfold dword; rw [gb,ga]; rfl
    have mb : dword b 1 = 65535 := by
      unfold dword
      rw [gb,ga]
      change (gpr s 1).setWidth 32 = _
      rw [mask]; rfl
    have hc : dword c 8 = (dword s 7 >>> 16) := by
      rw [← ha]
      unfold dword
      rw [gc,gb]
      exact narrow _
    have mc : dword c 7 = (dword s 7 &&& 65535) := by
      rw [← hb,← mb]
      unfold dword
      rw [gc]
      exact narrow _
    unfold dword
    rw [gd]
    change ((((dword c 7 + dword c 8).setWidth 64).setWidth 32)).toNat = _
    rw [narrow,mc,hc]
    exact carry32 (dword s 7)
  have md : gpr d 1 = 65535 := by rw [gd,gc,gb,ga]; exact mask
  have branch : cond e 7 = !decide ((dword d 7).toNat ≤ (dword d 1).toNat) := by
    have spec : CoreTransfer.status e = cmpSpec (dword d 7) (dword d 1) := sameFlags ee.flags
    rw [CoreTransfer.cond,condHolds_7,spec,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
  have m : (dword d 1).toNat = 65535 := by unfold dword; rw [md]; rfl
  rw [branch,val,m] at pt
  refine ⟨t,?_,?_,by rw [gt,ge]; exact md,?_⟩
  · by_cases more : 65535 < carry (dword s 7).toNat
    · rw [ite_eq_left more]
      rw [decide_eq_false (Nat.not_le.mpr more)] at pt
      exact pt
    · rw [ite_eq_right more]
      rw [decide_eq_true (Nat.le_of_not_lt more)] at pt
      exact pt
  · unfold dword
    rw [gt,ge]
    exact val
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,ge,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
