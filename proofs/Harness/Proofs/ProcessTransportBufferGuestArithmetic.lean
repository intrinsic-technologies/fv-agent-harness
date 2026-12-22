import Harness.Proofs.ProcessTransportBufferGuestPaths

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu ServiceElf.Transport
open Launch.Machine (pushFrameStep textEnd srcEnd)
open ToolsArgs (CStringAt)

attribute [local instance] SiteScope.noFill

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root origin : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word}
    {xs : Bytes} {vs : List Word}

open Decimal (num ten amount quotient digit amount_inc)

theorem multiply (p : ProtectedPath root s 0x22c) :
    ∃ t, ProtectedPath root t 0x22f ∧ gpr t 2 = (mulResult (gpr s 0) (gpr s 9)).2 ∧
      Keep s t [0,2] := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op22c p.wide) (pinned22c p.wide)
    p.mapped p.ready p.ip
  have val : gpr t 0 = (mulResult (gpr s 0) (gpr s 9)).1 ∧
      gpr t 2 = (mulResult (gpr s 0) (gpr s 9)).2 := e.writes
  refine ⟨t,p.next (.ofStep p.toAt (op22c p.wide) p.ip (pinned22c p.wide)
    (by decide) (by rw [e.rip]; change SafeEdge 0x22c (pcAt 0x22f); decide) step) r e.rip m,val.2,?_⟩
  intro j free
  exact e.agrees.agree (.reg j) (by
    change _ ∉ [Component.reg 0,.reg 2,.flags,.rip]; simpa using free) rfl

theorem divide (h : At s 0x229) (factor : gpr s 9 = 0xcccccccccccccccd)
    (inc : gpr s 10 = 0x100000000) (count : gpr s 1 = amount i) :
    ∃ t, ProtectedPath s t 0x236 ∧ gpr t 2 = num ((gpr s 8).toNat/10) ∧
      gpr t 1 = amount (i+1) ∧ Keep s t [0,1,2] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op229 h.wide) 0x22c 0 (gpr s 8)
    (pinned229 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,q,kb⟩ := multiply pa
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op22f h.wide) 0x232 1
    (gpr b 1 + gpr b 10) (pinned22f h.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op232 h.wide) 0x236 2 (gpr c 2 >>> 3)
    (pinned232 h.wide) pc.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_⟩
  · rw [gt,gc]
    change gpr b 2 >>> 3 = _
    rw [q,ga]
    change (mulResult (gpr s 8) (gpr s 9)).2 >>> 3 = _
    rw [factor,quotient]
  · rw [gt,gc,kb 1 (by decide),kb 10 (by decide),ga]
    change gpr s 1 + gpr s 10 = _
    rw [count,inc,amount_inc]
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,gc,setReg,ite_eq_right hj.2.2,setReg,ite_eq_right hj.2.1,
      kb j (by simpa using And.intro hj.1 hj.2.2),ga,setReg,ite_eq_right hj.1]

theorem encode (h : At s 0x236) (origin : gpr s 8 = num n)
    (q : gpr s 2 = num (n/10)) :
    ∃ t, ProtectedPath s t 0x246 ∧ octet t 11 = (Decimal.byte n).toBitVec ∧ Keep s t [0,11] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op236 h.wide) 0x239 0
    ((leaSpec 32 (gpr s 2 + (gpr s 2 <<< 0) + 0)).setWidth 64)
    (pinned236 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op239 h.wide) 0x23c 0
    ((leaSpec 32 (gpr a 0 + (gpr a 0 <<< 2) + 0)).setWidth 64)
    (pinned239 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op23c h.wide) 0x23f 11
    ((dword b 8).setWidth 64) (pinned23c h.wide) pb.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pc.edit (op := op23f h.wide) 0x242 11
    ((dword c 11 - dword c 0).setWidth 64) (pinned23f h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op242 h.wide) 0x246 11
    (mergeGPR 8 (octet e 11 ||| 48) (gpr e 11)) (pinned242 h.wide) pe.ip rfl rfl
  have ax : gpr c 0 = ten (num (n/10)) := by rw [gc,gb,ga,q]; rfl
  have orig : dword c 11 = (num n).setWidth 32 := by
    rw [dword,gc]
    change ((dword b 8).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq,dword,gb,ga]
    exact congrArg (BitVec.setWidth 32) origin
  refine ⟨t,pt,?_,?_⟩
  · rw [octet,gt]
    change (mergeGPR 8 _ _).setWidth 8 = _
    rw [narrow,octet,ge]
    change (((dword c 11 - dword c 0).setWidth 64).setWidth 8 ||| 48) = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),orig,dword,ax,digit n]
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,ge,gc,gb,ga]; simp only [setReg,hj.1,hj.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
