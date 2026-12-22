import Harness.Proofs.ProcessTransportCarry

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 400000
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

omit [Bindings] in
theorem complement (x : BitVec 32) (sum : UInt32)
    (v : x.toNat = carry (carry sum.toNat)) :
    (~~~x).setWidth 16 = (csumFold sum).toBitVec := by
  let fold (y : BitVec 32) := (y &&& 65535#32) + (y >>> (16 : Nat))
  have exactFold : x = fold (fold sum.toBitVec) := by
    apply BitVec.eq_of_toNat_eq
    exact v.trans ((carry32 (fold sum.toBitVec)).trans
      (congrArg carry (carry32 sum.toBitVec))).symm
  rw [exactFold,BitVec.setWidth_not (by decide : 16 ≤ 32)]
  rfl

omit [Bindings] in
theorem complementRotate (x : BitVec 32) (sum : UInt32)
    (v : x.toNat = carry (carry sum.toNat)) :
    let word := (~~~x).setWidth 64
    (mergeGPR 16 ((word.setWidth 16).rotateLeft 8) word).setWidth 16 =
      (csumFold sum).toBitVec.rotateLeft 8 := by
  dsimp only
  rw [Refine.setWidth_mergeGPR _ _ (Nat.le_refl _) (by decide), BitVec.setWidth_eq,
    ← complement x sum v]
  simp

omit [Bindings] trans event in
theorem foldedRegister (a b u : X86.State σ) (d : Reg)
    (inv : gpr b = setReg (gpr a) d ((~~~(dword a d)).setWidth 64))
    (rot : gpr u = setReg (gpr b) d
      (mergeGPR 16 (((gpr b d).setWidth 16).rotateLeft 8) (gpr b d)))
    (sum : UInt32) (v : (dword a d).toNat = carry (carry sum.toNat)) :
    (gpr u d).setWidth 16 = (csumFold sum).toBitVec.rotateLeft 8 := by
  have x : gpr b d = (~~~(dword a d)).setWidth 64 := by rw [inv]; simp only [setReg,ite_true]
  have y : gpr u d = mergeGPR 16 (((gpr b d).setWidth 16).rotateLeft 8) (gpr b d) := by
    rw [rot]; simp only [setReg,ite_true]
  rw [y,x]
  exact complementRotate _ sum v

theorem tcpCarry (p : At s 0x6a7) :
    ∃ t, CertPath s t 0x6c0 ∧
      (dword t 0).toNat = carry (carry (dword s 0).toNat) ∧ Keep s t [0,1,2] := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op6a7 p.wide) 0x6ac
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
    ∃ t, CertPath s t 0x6c6 ∧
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
    ∃ t, CertPath s t 0x544 ∧
      (dword t 7).toNat = carry (carry (dword s 7).toNat) ∧ Keep s t [7,1,8] := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op527 p.wide) 0x52d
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
    ∃ t, CertPath s t 0x54a ∧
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport
