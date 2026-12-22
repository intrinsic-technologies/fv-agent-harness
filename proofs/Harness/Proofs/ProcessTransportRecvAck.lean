import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportRecvOps
import Harness.Proofs.ServiceElfClockAsk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {n : Nat} {vs : List Word}

def sndNxt (s : X86.State σ) : Word := (memLoad s.external 0x10002f2bc 32).setWidth 64

theorem windowArguments (p : At s 0xec2) (rd : DataReadable s 0x10002f2bc 4) :
    ∃ t, CertPath s t 0xed1 ∧ gpr t 7 = sndNxt s ∧ gpr t 6 = 16 ∧
      gpr t 2 = 0 ∧ gpr t 1 = 0 ∧ Keep s t [1,2,6,7] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opec2 p.wide) 0xec8 7 (sndNxt s)
    (pinnedec2 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opec8 p.wide) 0xecd 6 16
    (pinnedec8 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opecd p.wide) 0xecf 2
    ((dword b 2 ^^^ dword b 2).setWidth 64) (pinnedecd p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := opecf p.wide) 0xed1 1
    ((dword c 1 ^^^ dword c 1).setWidth 64) (pinnedecf p.wide) pc.ip rfl rfl
  rw [BitVec.xor_self] at gc gt
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · rw [gt,gc,gb,ga]; rfl
  · rw [gt,gc,gb]; rfl
  · rw [gt,gc]; rfl
  · rw [gt]; rfl
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gc,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]

variable [StackModel σ] [Separate σ]

structure WindowCall (s t : X86.State σ) (n : Nat) (vs : List Word) : Prop where
  path : CertWalk s t
  frame : Fr t 0x3f4 n (pcAt 0xed6 :: vs)
  sequence : gpr t 7 = sndNxt s
  flags : gpr t 6 = 16
  data : gpr t 2 = 0
  length : gpr t 1 = 0
  depth : (stackPtr t).toNat + 8 = (stackPtr s).toNat
  kept : Keep s t [1,2,4,6,7]
  delta : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat

theorem windowCall (p : Fr s 0xec2 (n+1) vs) (rd : DataReadable s 0x10002f2bc 4) :
    ∃ t, WindowCall s t n vs := by
  obtain ⟨a,pa,seq,flags,data,len,keep⟩ := windowArguments
    ⟨p.mapped,p.ready,p.wide,p.rip⟩ rd
  have sp : stackPtr a = stackPtr s := keep 4 (by decide)
  have qa : Fr a 0xed1 (n+1) vs := ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sp pa.mem⟩
  obtain ⟨t,et⟩ := pa.toAt.call qa.bank.room 0x3f4 0xed6 0xfffff51e
    (pinneded1 p.wide) rfl rfl (by decide)
  obtain ⟨qt,dt,ct⟩ := Clock.pushedFrame qa et
  have depth : (stackPtr t).toNat + 8 = (stackPtr a).toNat := dt.rsp
  rw [sp] at depth ct
  have edge := CertStep.ofStep pa.toAt (oped1 p.wide)
    ⟨pa.ip,qa.bank.room⟩ (pinneded1 p.wide) (by decide)
    (by rw [et.rip]; decide) et.step
  refine ⟨t,pa.walk.join (.one edge),qt,?_,?_,?_,?_,depth,?_,(Binary.Change.still pa.mem).then ct⟩
  · exact (et.keep 7 (by decide)).trans seq
  · exact (et.keep 6 (by decide)).trans flags
  · exact (et.keep 2 (by decide)).trans data
  · exact (et.keep 1 (by decide)).trans len
  intro j free
  have split : ∀ r : Reg, r ∉ ([1,2,4,6,7] : List Reg) →
      r ∉ ([4] : List Reg) ∧ r ∉ ([1,2,6,7] : List Reg) := by decide
  exact (et.keep j (split j free).1).trans (keep j (split j free).2)

structure Direct (s t : X86.State σ) (dst ret n : Nat) (vs : List Word) : Prop where
  path : CertWalk s t
  frame : Fr t dst n (pcAt ret :: vs)
  depth : (stackPtr t).toNat + 8 = (stackPtr s).toNat
  kept : Keep s t [4]
  delta : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat

theorem callPoll (p : Fr s 0xe2c (n+1) vs) : ∃ t, Direct s t 0x75d 0xe31 n vs := by
  have h : At s 0xe2c := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,et⟩ := h.call p.bank.room 0x75d 0xe31 0xfffff92c
    (pinnede2c p.wide) rfl rfl (by decide)
  obtain ⟨qt,dt,ct⟩ := Clock.pushedFrame p et
  have edge := CertStep.ofStep h (ope2c p.wide)
    ⟨h.ip,p.bank.room⟩ (pinnede2c p.wide) (by decide)
    (by rw [et.rip]; decide) et.step
  exact ⟨t,.one edge,qt,dt.rsp,et.keep,ct⟩

omit [StackModel σ] [Separate σ] in
theorem windowChecks (p : At s 0xea4) :
    ∃ t, (CertPath s t 0xeda ∨ CertPath s t 0xec2) ∧ Keep s t [0,1] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opea4 p.wide) 0xeaa 0
    (gpr s 0 + 0xffffffffffff05b3) (pinnedea4 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,_⟩ := pa.plain (op := opeaa p.wide) 0xeb0 (pinnedeaa p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := opeb0 p.wide) 0xeda 0xeb2 7
    (pinnedeb0 p.wide) pb.ip rfl rfl
  have keep : Keep s c [0,1] := by
    intro j free
    have nz : j ≠ 0 := fun h => free (by simp [h])
    rw [gc,gb,ga]
    simp only [setReg,nz,ite_false]
  split at pc
  · exact ⟨c,.inl pc,keep⟩
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opeb2 p.wide) 0xeb9 1
    (gpr c 1 + 0xfffffffffffeffff) (pinnedeb2 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,_⟩ := pd.plain (op := opeb9 p.wide) 0xec0 (pinnedeb9 p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := opec0 p.wide) 0xeda 0xec2 3
    (pinnedec0 p.wide) pe.ip rfl rfl
  refine ⟨t,?_,?_⟩
  · split at pt
    · exact .inl pt
    · exact .inr pt
  intro j free
  have ne : j ≠ 1 := fun h => free (by simp [h])
  rw [gt,ge,gd]
  simpa only [setReg,ne,ite_false] using keep j free

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
