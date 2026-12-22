import Harness.Proofs.ProcessTransportProtectedCheck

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

omit [Bindings] in
private theorem extendSwap (w : BitVec 16) :
    let x := w.setWidth 64
    let y := mergeGPR 16 ((x.setWidth 16).rotateLeft 8) x
    ((y.setWidth 16).setWidth 64).setWidth 32 = (w.rotateLeft 8).setWidth 32 := by
  dsimp only
  rw [Refine.setWidth_mergeGPR _ _ (Nat.le_refl _) (by decide),BitVec.setWidth_eq]
  simp

theorem tcpPair (p : At s 0x678) (rd : DataReadable s (tcpPtr s) 2) :
    ∃ t, DepthPath 0 s t 0x687 ∧
      dword t 0 = dword s 0 + networkWord s.external (tcpPtr s) ∧
      Keep s t [0,6] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op678 p.wide) 0x67e 6
    ((memLoad s.external (tcpPtr s) 16).setWidth 64) (pinned678 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op67e p.wide) 0x682 6
    (mergeGPR 16 (((gpr a 6).setWidth 16).rotateLeft 8) (gpr a 6))
    (pinned67e p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op682 p.wide) 0x685 6
    (((gpr b 6).setWidth 16).setWidth 64) (pinned682 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op685 p.wide) 0x687 0
    ((dword c 0 + dword c 6).setWidth 64) (pinned685 p.wide) pc.ip rfl rfl
  have same : dword c 0 = dword s 0 := by unfold dword; rw [gc,gb,ga]; rfl
  have word : dword c 6 = networkWord s.external (tcpPtr s) := by
    unfold dword
    rw [gc,gb,ga]
    exact extendSwap _
  refine ⟨t,pt,?_,?_⟩
  · unfold dword
    rw [gt]
    change ((dword c 0 + dword c 6).setWidth 64).setWidth 32 = _
    rw [same,word]
    simp [dword]
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gc,gb,ga]
    simp only [setReg,free.1,free.2,ite_false]

theorem ipPair (p : At s 0x50e) (rd : DataReadable s (ipPtr s) 2) :
    ∃ t, DepthPath 0 s t 0x51d ∧
      dword t 7 = dword s 7 + networkWord s.external (ipPtr s) ∧
      Keep s t [7,1] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op50e p.wide) 0x514 1
    ((memLoad s.external (ipPtr s) 16).setWidth 64) (pinned50e p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op514 p.wide) 0x518 1
    (mergeGPR 16 (((gpr a 1).setWidth 16).rotateLeft 8) (gpr a 1))
    (pinned514 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op518 p.wide) 0x51b 1
    (((gpr b 1).setWidth 16).setWidth 64) (pinned518 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op51b p.wide) 0x51d 7
    ((dword c 7 + dword c 1).setWidth 64) (pinned51b p.wide) pc.ip rfl rfl
  have same : dword c 7 = dword s 7 := by unfold dword; rw [gc,gb,ga]; rfl
  have word : dword c 1 = networkWord s.external (ipPtr s) := by
    unfold dword
    rw [gc,gb,ga]
    exact extendSwap _
  refine ⟨t,pt,?_,?_⟩
  · unfold dword
    rw [gt]
    change ((dword c 7 + dword c 1).setWidth 64).setWidth 32 = _
    rw [same,word]
    simp [dword]
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gc,gb,ga]
    simp only [setReg,free.1,free.2,ite_false]

theorem tcpNext (p : At s 0x687) :
    ∃ t, DepthPath 0 s t (if (gpr s 1 + (-32#64)).toNat < (gpr s 12).toNat
        then 0x678 else 0x697) ∧
      gpr t 1 = gpr s 1 + 2 ∧ Keep s t [1,6] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op687 p.wide) 0x68b 6 (gpr s 1 + 2)
    (pinned687 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op68b p.wide) 0x68f 1 (gpr a 1 + (-32#64))
    (pinned68b p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op68f p.wide) 0x692
    (pinned68f p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := DepthPath.editEffect (op := op692 p.wide) pc 0x695 1 (gpr c 6)
    (pinned692 p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op695 p.wide) 0x678 0x697 2
    (pinned695 p.wide) pd.ip rfl rfl
  have br : cond d 2 = decide ((gpr s 1 + (-32#64)).toNat < (gpr s 12).toNat) := by
    have same : CoreTransfer.status d = CoreTransfer.status c :=
      ed.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
    have flags : CoreTransfer.status c = cmpSpec (gpr b 1) (gpr b 12) := sameFlags ec.flags
    rw [CoreTransfer.cond,condHolds_2,same,flags,Refine.cmpSpec_CF,gb,ga]; rfl
  simp only [br,decide_eq_true_eq] at pt
  refine ⟨t,pt,by rw [gt,gd,gc,gb,ga]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gd,gc,gb,ga]
  simp only [setReg,free.1,free.2,ite_false]

theorem ipNext (p : At s 0x51d) :
    ∃ t, DepthPath 0 s t (if (gpr s 8 + 2).toNat < 18 then 0x50e else 0x527) ∧
      gpr t 8 = gpr s 8 + 2 ∧ Keep s t [8] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op51d p.wide) 0x521 8 (gpr s 8 + 2)
    (pinned51d p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op521 p.wide) 0x525
    (pinned521 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op525 p.wide) 0x50e 0x527 2
    (pinned525 p.wide) pb.ip rfl rfl
  have br : cond b 2 = decide ((gpr s 8 + 2).toNat < 18) := by
    have flags : CoreTransfer.status b = cmpSpec (gpr a 8) (18 : Word) := sameFlags eb.flags
    rw [CoreTransfer.cond,condHolds_2,flags,Refine.cmpSpec_CF,ga]; rfl
  simp only [br,decide_eq_true_eq] at pt
  refine ⟨t,pt,by rw [gt,gb,ga]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false] at free
  rw [gt,gb,ga]
  simp only [setReg,free,ite_false]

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
    ∃ t, DepthPath 0 s t (if (gpr s 2).toNat % 2 = 0 then 0x6a7 else 0x69c) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := op697 p.wide) 0x69a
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
    ∃ t, DepthPath 0 s t 0x6a7 ∧
      dword t 0 = dword s 0 + BitVec.ofNat 32 (total [v]) ∧ Keep s t [0,1] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op69c p.wide) 0x6a2 1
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
    ∃ t, DepthPath 0 s t 0x6a7 ∧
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

def PairRule {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] (inv : X86.State σ → Bytes → Prop)
    (top exit : Nat) (acc : Reg) (regs : List Reg) :=
  ∀ {s : X86.State σ} {a b : UInt8} {tail : Bytes}, At s top → inv s (a :: b :: tail) →
    ∃ t, DepthPath 0 s t (if 2 ≤ tail.length then top else exit) ∧
      dword t acc = dword s acc + (two a b).toBitVec.setWidth 32 ∧ inv t tail ∧ Keep s t regs

omit [Bindings] in
private theorem extendTwo (v : UInt16) : v.toBitVec.setWidth 32 = BitVec.ofNat 32 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,UInt16.toNat_toBitVec,BitVec.toNat_ofNat]

omit [DataModel σ] in
theorem addPairs {s : X86.State σ} {bs : Bytes} {inv : X86.State σ → Bytes → Prop} {top exit stop : Nat} {acc : Reg}
    {regs : List Reg} (step : PairRule inv top exit acc regs)
    (finish : ∀ {t : X86.State σ} {rest : Bytes}, At t exit → inv t rest → rest.length < 2 →
      ∃ u, DepthPath 0 t u stop ∧ dword u acc = dword t acc + BitVec.ofNat 32 (total rest) ∧
        Keep t u regs)
    (p : At s top) (h : inv s bs) (len : 2 ≤ bs.length) :
    ∃ t, DepthPath 0 s t stop ∧ dword t acc = dword s acc + BitVec.ofNat 32 (total bs) ∧
      Keep s t regs := by
  match bs with
  | [] => contradiction
  | [_] => contradiction
  | a :: b :: tail =>
    obtain ⟨t,pt,vt,ht,kt⟩ := step p h
    have go : ∃ u, DepthPath 0 t u stop ∧
        dword u acc = dword t acc + BitVec.ofNat 32 (total tail) ∧ Keep t u regs := by
      by_cases more : 2 ≤ tail.length
      · rw [ite_eq_left more] at pt
        exact addPairs step finish pt.toAt ht more
      · rw [ite_eq_right more] at pt
        exact finish pt.toAt ht (Nat.lt_of_not_ge more)
    obtain ⟨u,pu,vu,ku⟩ := go
    refine ⟨u,pt.join pu,?_,fun j free => (ku j free).trans (kt j free)⟩
    rw [vu,vt,total,extendTwo,BitVec.ofNat_add,BitVec.add_assoc]
termination_by bs.length
decreasing_by simp <;> omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
