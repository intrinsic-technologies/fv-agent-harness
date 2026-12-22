import Harness.Proofs.Broker.Calls
import Harness.Proofs.ProcessTransportPollOps
import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportCursor

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t : X86.State σ} {n : Nat}

structure Iteration (s : X86.State σ) (n : Nat) : Prop where
  buf : gpr s 3 = rxf
  count : (dword s 14).toNat = n

omit [Bindings] trans event [MemoryModel σ] in
theorem Iteration.kept (h : Iteration s n) (keep : Kept s t) : Iteration t n :=
  ⟨(keep 3 (by decide)).trans h.buf,by unfold dword; rw [keep 14 (by decide)]; exact h.count⟩

theorem beginLoop (p : At s 0x77b) :
    ∃ t, CertPath s t 0x785 ∧ Iteration t 0 ∧ Keep s t [3,14] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op77b p.wide) 0x77e 14
    ((dword s 14 ^^^ dword s 14).setWidth 64) (pinned77b p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op77e p.wide) 0x785 3 rxf
    (pinned77e p.wide) pa.ip rfl rfl
  refine ⟨t,pt,⟨by rw [gt]; rfl,by rw [dword,gt,ga,BitVec.xor_self]; rfl⟩,?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [gt,ga,setReg,ite_eq_right hj.1,setReg,ite_eq_right hj.2]

theorem arguments (p : At s 0x785) (h : Iteration s n) :
    ∃ t, CertPath s t 0x792 ∧ gpr t 7 = 35 ∧ gpr t 6 = rxf ∧
      gpr t 2 = 2048 ∧ Keep s t [2,6,7] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op785 p.wide) 0x78a 7 35
    (pinned785 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op78a p.wide) 0x78f 2 2048
    (pinned78a p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op78f p.wide) 0x792 6 (gpr b 3)
    (pinned78f p.wide) pb.ip rfl rfl
  refine ⟨t,pt,by rw [gt,gb,ga]; rfl,by rw [gt,gb,ga]; exact h.buf,by rw [gt,gb]; rfl,?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [gt,gb,ga]
  simp only [setReg,hj.1,hj.2.1,hj.2.2,ite_false]

theorem nextIteration [DataModel σ] [StackModel σ] (p : At s 0x9b1)
    (h : Iteration s n) (bound : n < 64) :
    ∃ t, CertPath s t (if n + 1 = 64 then 0xab9 else 0x785) ∧
      Iteration t (n+1) ∧ Keep s t [14] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op9b1 p.wide) 0x9b4 14
    ((dword s 14 + 1).setWidth 64) (pinned9b1 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op9b4 p.wide) 0x9b8
    (pinned9b4 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op9b8 p.wide) 0x785 0x9be 5
    (pinned9b8 p.wide) pb.ip rfl rfl
  have count : (dword a 14).toNat = n + 1 := by
    rw [dword,ga]
    change (((dword s 14 + 1).setWidth 64).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,h.count]
    change (((n+1) % 4294967296) % 18446744073709551616) % 4294967296 = _
    omega
  have flag : cond b 5 = !decide (n+1 = 64) := by
    have f : CoreTransfer.status b = cmpSpec (dword a 14) 64 := sameFlags eb.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
    have test : (dword a 14 == 64) = decide (n+1 = 64) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,← BitVec.toNat_inj,count,decide_eq_true_eq]
      rfl
    rw [test]
  have loop : Iteration c (n+1) := by
    exact ⟨by rw [gc,gb,ga]; exact h.buf,by rw [dword,gc,gb]; exact count⟩
  have keep : Keep s c [14] := by
    intro j hj
    rw [gc,gb,ga,setReg,ite_eq_right (by simpa using hj)]
  rw [flag] at pc
  by_cases done : n+1 = 64
  · rw [decide_eq_true done] at pc
    rw [ite_eq_left done]
    obtain ⟨t,pt,gt,_⟩ := pc.plain (op := op9be p.wide) 0xab9
      (pinned9be p.wide) pc.ip rfl rfl
    exact ⟨t,pt,loop.kept (fun r _ => congrFun gt r),fun r hr => (congrFun gt r).trans (keep r hr)⟩
  · rw [decide_eq_false done] at pc
    rw [ite_eq_right done]
    exact ⟨c,pc,loop,keep⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
