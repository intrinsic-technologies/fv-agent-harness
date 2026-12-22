import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportConnectOps
import Harness.Proofs.ServiceElfClockAsk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] [Separate σ]
    {s t u : X86.State σ} {i j n : Nat} {vs : List Word}

structure ControlCall (s t : X86.State σ) (n : Nat) (vs : List Word)
    (ret : Nat) (seq : BitVec 32) (flags : Word) : Prop where
  path : CertWalk s t
  frame : Fr t 0x3f4 n (pcAt ret :: vs)
  sequence : gpr t 7 = seq.setWidth 64
  bits : gpr t 6 = flags
  pointer : gpr t 2 = 0
  length : gpr t 1 = 0
  depth : (stackPtr t).toNat + 8 = (stackPtr s).toNat
  kept : Keep s t [1,2,4,6,7]
  delta : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat

private theorem enterControl (p : Fr s i (n+1) vs) (q : CertPath s t j)
    (ret : Nat) (seq : BitVec 32) (flags : Word) (disp : BitVec 32)
    (pin : Slice image j (encodeCallRel32 disp))
    (target : branchTarget (pcAt j) 5 (disp.signExtend 64) = pcAt 0x3f4)
    (addr : pcAt j + 5 = pcAt ret)
    (cert : DataWritable t (pushAddr t) 8 → ∀ {u}, Pushed t u 0x3f4 (pcAt ret) → CertStep t u)
    (args : gpr t = setReg (setReg (setReg (setReg (gpr s) 7 (seq.setWidth 64))
      6 flags) 2 0) 1 0) :
    ∃ u, ControlCall s u n vs ret seq flags := by
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [args]; rfl
  have r : Fr t j (n+1) vs := ⟨q.mapped,p.wide,q.ready,q.ip,p.bank.same sp q.mem⟩
  obtain ⟨u,e⟩ := q.toAt.call r.bank.room 0x3f4 ret disp pin target addr (by decide)
  obtain ⟨f,d,c⟩ := Clock.pushedFrame r e
  rw [sp] at c
  refine ⟨u,q.walk.join (.one (cert r.bank.room e)),f,?_,?_,?_,?_,?_,?_,(Binary.Change.still q.mem).then c⟩
  · rw [e.keep 7 (by decide),args]; rfl
  · rw [e.keep 6 (by decide),args]; rfl
  · rw [e.keep 2 (by decide),args]; rfl
  · rw [e.keep 1 (by decide),args]; rfl
  · rw [← sp]; exact d.rsp
  · intro k free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [e.keep k (by simpa only [List.mem_singleton] using free.2.2.1),args]
    simp only [setReg,free.1,free.2.1,free.2.2.2.1,free.2.2.2.2,ite_false]

theorem synCall (p : Fr s 0x37e (n+1) vs) (rd : DataReadable s 0x10002f29c 4) :
    ∃ t, ControlCall s t n vs 0x392 (memLoad s.external 0x10002f29c 32) 2 := by
  have h : At s 0x37e := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (CertPath.start h).edit (op := op37e p.wide) 0x384 7
    ((memLoad s.external 0x10002f29c 32).setWidth 64) (pinned37e p.wide) ⟨h.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op384 p.wide) 0x389 6 2
    (pinned384 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op389 p.wide) 0x38b 2
    ((dword b 2 ^^^ dword b 2).setWidth 64) (pinned389 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op38b p.wide) 0x38d 1
    ((dword c 1 ^^^ dword c 1).setWidth 64) (pinned38b p.wide) pc.ip rfl rfl
  apply enterControl p pt 0x392 _ 2 0x62 (pinned38d p.wide) rfl rfl
  · intro room u call
    exact CertStep.ofStep pt.toAt (op38d p.wide) ⟨pt.ip,room⟩
      (pinned38d p.wide) (by decide) (by rw [call.rip]; decide) call.step
  rw [gt,gc,gb,ga,BitVec.xor_self,BitVec.xor_self]; rfl

theorem finCall (p : Fr s 0xbfd (n+1) vs) (rd : DataReadable s 0x10002f2bc 4) :
    ∃ t, ControlCall s t n vs 0xc11 (memLoad s.external 0x10002f2bc 32) 17 := by
  have h : At s 0xbfd := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (CertPath.start h).edit (op := opbfd p.wide) 0xc03 7
    ((memLoad s.external 0x10002f2bc 32).setWidth 64) (pinnedbfd p.wide) ⟨h.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opc03 p.wide) 0xc08 6 17
    (pinnedc03 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opc08 p.wide) 0xc0a 2
    ((dword b 2 ^^^ dword b 2).setWidth 64) (pinnedc08 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := opc0a p.wide) 0xc0c 1
    ((dword c 1 ^^^ dword c 1).setWidth 64) (pinnedc0a p.wide) pc.ip rfl rfl
  apply enterControl p pt 0xc11 _ 17 0xfffff7e3 (pinnedc0c p.wide) rfl rfl
  · intro room u call
    exact CertStep.ofStep pt.toAt (opc0c p.wide) ⟨pt.ip,room⟩
      (pinnedc0c p.wide) (by decide) (by rw [call.rip]; decide) call.step
  rw [gt,gc,gb,ga,BitVec.xor_self,BitVec.xor_self]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport
