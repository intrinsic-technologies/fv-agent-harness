import Harness.Proofs.ServiceHttpLinePut
import Harness.Proofs.HighLinesGuard

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
attribute [local instance] Transport.SiteScope.noFill
open Transport (ProtectedPath CertStep ProtectedWalk SafeReturn)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

private def switchSite (n : BitVec 32) : Nat :=
  if n == 9 then 0x2230 else if n == 13 then 0x2242 else
    if (n - 127).toNat < 0xffffffa1 then 0x2254 else 0x2230

private theorem charTest (b : Option UInt8) :
    switchSite ((readWord b).setWidth 32) = charSite b := by
  cases b with
  | none => rfl
  | some c => revert c; decide

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {byte : Option UInt8}

theorem lineTest (p : At s 0x221e) (ans : gpr s 0 = readWord byte) :
    ∃ t, ProtectedPath s t (charSite byte) ∧ Keep s t [1] := by
  rw [← charTest,← ans]
  change ∃ t, ProtectedPath s t (switchSite (dword s 0)) ∧ _
  unfold switchSite
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p).plain (op := op221e p.wide) 0x2221
    (pinned221e p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op2221 p.wide) 0x2230 0x2223 4
    (pinned2221 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (dword s 0) 9 := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF] at pb
  by_cases tab : (dword s 0 == 9) = true
  · rw [ite_eq_left tab] at pb ⊢
    exact ⟨b,pb,fun j _ => by rw [gb,ga]⟩
  rw [ite_eq_right tab] at pb ⊢
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op2223 p.wide) 0x2226
    (pinned2223 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.branch (op := op2226 p.wide) 0x2242 0x2228 4
    (pinned2226 p.wide) pc.ip rfl rfl
  have g : CoreTransfer.status c = cmpSpec (dword b 0) 13 := sameFlags ec.flags
  have eax : dword b 0 = dword s 0 := by rw [dword,gb,ga]; rfl
  rw [CoreTransfer.cond,condHolds_4,g,cmpSpec_ZF,eax] at pd
  by_cases cr : (dword s 0 == 13) = true
  · rw [ite_eq_left cr] at pd ⊢
    exact ⟨d,pd,fun j _ => by rw [gd,gc,gb,ga]⟩
  rw [ite_eq_right cr] at pd ⊢
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op2228 p.wide) 0x222b 1
    (((gpr d 0 + (-127#64)).setWidth 32).setWidth 64) (pinned2228 p.wide) pd.ip rfl rfl
  obtain ⟨v,pv,gv,ev⟩ := pe.plain (op := op222b p.wide) 0x222e
    (pinned222b p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pv.branch (op := op222e p.wide) 0x2254 0x2230 2
    (pinned222e p.wide) pv.ip rfl rfl
  have cf : CoreTransfer.status v = cmpSpec (dword e 1) 0xffffffa1 := sameFlags ev.flags
  have ecx : dword e 1 = dword s 0 - 127 := by
    rw [dword,ge,gd,gc,gb,ga]
    change (((gpr s 0 + (-127#64)).setWidth 32).setWidth 64).setWidth 32 = _
    rw [low32,BitVec.setWidth_add _ _ (by decide),BitVec.sub_eq_add_neg]; rfl
  rw [CoreTransfer.cond,condHolds_2,cf,Refine.cmpSpec_CF,ecx] at pt
  simp only [decide_eq_true_eq] at pt
  refine ⟨t,pt,?_⟩
  intro j ne
  simp only [List.mem_singleton] at ne
  rw [gt,gv,ge,gd,gc,gb,ga,setReg,ite_eq_right ne]

omit [DataModel σ] in
theorem lineFeedTest (p : At s 0x224c) (ans : gpr s 0 = readWord byte) :
    ∃ t, ProtectedPath s t 0x2254 ∧ Keep s t [3] ∧ gpr t 3 = if byte = some 10 then 1 else 0 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op224c p.wide) 0x224e 3
    ((dword s 3 ^^^ dword s 3).setWidth 64) (pinned224c p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op224e p.wide) 0x2251
    (pinned224e p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op2251 p.wide) 0x2254 3
    (mergeGPR 8 (if cond b 4 then 1 else 0) (gpr b 3)) (pinned2251 p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (dword a 0) 10 := sameFlags e.flags
  have zero : gpr b 3 = 0 := by rw [gb,ga,BitVec.xor_self]; rfl
  have eax : dword a 0 = (readWord byte).setWidth 32 := by rw [dword,ga,← ans]; rfl
  have lf : ((readWord byte).setWidth 32 == 10) = decide (byte = some 10) := by
    cases byte with
    | none => rfl
    | some c => clear ans eax; revert c; decide
  refine ⟨t,pt,?_,?_⟩
  · intro j ne
    simp only [List.mem_singleton] at ne
    rw [gt,gb,ga,setReg,ite_eq_right ne,setReg,ite_eq_right ne]
  · rw [gt,zero,CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,eax,lf]
    by_cases eq : byte = some 10
    · rw [ite_eq_left eq,decide_eq_true eq]; rfl
    · rw [ite_eq_right eq,decide_eq_false eq]; rfl

variable {n : Nat}

theorem nextLineSlot [StackModel σ] (p : At s 0x2234) (pos : gpr s 15 = BitVec.ofNat 64 n)
    (bound : n < 8193) :
    ∃ t, ProtectedPath s t (if n+1 = 8193 then 0x2254 else 0x2204) ∧
      Keep s t [15] ∧ gpr t 15 = BitVec.ofNat 64 (n+1) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op2234 p.wide) 0x2237 15
    (gpr s 15 + 1) (pinned2234 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op2237 p.wide) 0x223e
    (pinned2237 p.wide) pa.ip rfl rfl
  obtain ⟨u,pu,gu⟩ := pb.branch (op := op223e p.wide) 0x2204 0x2240 5
    (pinned223e p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (gpr a 15) 8193 := sameFlags e.flags
  have inc : gpr a 15 = BitVec.ofNat 64 (n+1) := by rw [ga,pos,BitVec.ofNat_add]; rfl
  have test : (gpr a 15 == 8193) = decide (n+1 = 8193) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,inc,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,test] at pu
  have k : Keep s u [15] := by
    intro r ne
    simp only [List.mem_singleton] at ne
    rw [gu,gb,ga,setReg,ite_eq_right ne]
  have v : gpr u 15 = BitVec.ofNat 64 (n+1) := by rw [gu,gb,inc]
  by_cases full : n+1 = 8193
  · rw [decide_eq_true full] at pu
    rw [ite_eq_left full]
    change ProtectedPath s u 0x2240 at pu
    obtain ⟨t,pt,gt,_⟩ := pu.plain (op := op2240 p.wide) 0x2254 (pinned2240 p.wide) pu.ip rfl rfl
    exact ⟨t,pt,by rw [Keep,gt]; exact k,by rw [gt,v]⟩
  rw [decide_eq_false full] at pu
  rw [ite_eq_right full]
  exact ⟨u,pu,k,v⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
