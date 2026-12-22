import Harness.Proofs.ProcessTransportRecvIdle
import Harness.Proofs.ServiceElfClockAsk
import Harness.Proofs.ProcessTransportPollClockCert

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

omit [DataModel σ] in
theorem saveArguments (p : At s 0xde7) :
    ∃ t, CertPath s t 0xdf0 ∧ gpr t 3 = gpr s 2 ∧
      gpr t 15 = gpr s 6 ∧ gpr t 14 = gpr s 7 ∧ Keep s t [3,14,15] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opde7 p.wide) 0xdea 3 (gpr s 2)
    (pinnedde7 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opdea p.wide) 0xded 15 (gpr a 6)
    (pinneddea p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := opded p.wide) 0xdf0 14 (gpr b 7)
    (pinnedded p.wide) pb.ip rfl rfl
  refine ⟨t,pt,by rw [gt,gb,ga]; rfl,by rw [gt,gb,ga]; rfl,by rw [gt,gb,ga]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

def deadline (timeout now : Word) : Word :=
  BitVec.ofInt 64 (timeout.toInt * (1000000 : Word).toInt) + now

omit [DataModel σ] in
theorem setDeadline (p : At s 0xdf5) :
    ∃ t, CertPath s t 0xe06 ∧ gpr t 12 = deadline (gpr s 3) (gpr s 0) ∧
      gpr t 3 = -1 ∧ Keep s t [3,12] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opdf5 p.wide) 0xdfc 12
    (BitVec.ofInt 64 ((gpr s 3).toInt * (1000000 : Word).toInt))
    (pinneddf5 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opdfc p.wide) 0xdff 12 (gpr a 12 + gpr a 0)
    (pinneddfc p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := opdff p.wide) 0xe06 3 (-1)
    (pinneddff p.wide) pb.ip rfl rfl
  refine ⟨t,pt,by rw [gt,gb,ga]; rfl,by rw [gt]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gb,ga]
  simp only [setReg,free.1,free.2,ite_false]

open Secure

variable [StackModel σ] [Separate σ]
    {a b : X86.State σ} {env : Environment σ} {value : Clock.Reading}

theorem initialSample (p : Fr s 0xdf0 (n+6) vs) :
    ∃ t a, CertClockCall s t a 0xdf5 := by
  have h : At s 0xdf0 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0xdf5 0xfffff36f
    (pinneddf0 p.wide) rfl rfl (by decide)
  have edge := CertStep.ofStep h (opdf0 p.wide)
    ⟨h.ip,p.bank.room⟩ (pinneddf0 p.wide) (by decide)
    (by rw [call.rip]; decide) call.step
  exact ⟨t,certClockCall p call edge⟩

theorem repeatedSample (p : Fr s 0xe39 (n+6) vs) :
    ∃ t a, CertClockCall s t a 0xe3e := by
  have h : At s 0xe39 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0xe3e 0xfffff326
    (pinnede39 p.wide) rfl rfl (by decide)
  have edge := CertStep.ofStep h (ope39 p.wide)
    ⟨h.ip,p.bank.room⟩ (pinnede39 p.wide) (by decide)
    (by rw [call.rip]; decide) call.step
  exact ⟨t,certClockCall p call edge⟩

structure Initialized (env : Environment σ) (s a b t : X86.State σ)
    (n : Nat) (vs : List Word) (value : Clock.Reading) : Prop where
  path : Mixed env s t [.syscall a b]
  after : CertWalk b t
  frame : Fr t 0xe06 n vs
  sp : stackPtr t = stackPtr s
  delta : Binary.Change s t ((stackPtr s).toNat-48) (stackPtr s).toNat
  deadlineReg : gpr t 12 = deadline (gpr s 3) value.ns
  errorReg : gpr t 3 = -1
  dst : gpr t 14 = gpr s 14
  cap : gpr t 15 = gpr s 15
  saved : gpr t 13 = gpr s 13

theorem initialized (p : Fr s 0xdf0 n vs) (q : CertClockCall s t a 0xdf5)
    (edge : env.syscall a b) (reply : Clock.Response a b value) :
    ∃ u, Initialized env s a b u n vs value := by
  obtain ⟨v,back⟩ := q.resume p edge reply
  have f := back.frame
  obtain ⟨u,pu,dl,err,k⟩ := setDeadline ⟨f.mapped,f.ready,f.wide,f.rip⟩
  have su : stackPtr u = stackPtr v := k 4 (by decide)
  refine ⟨u,back.path.append pu.walk.forget,back.cert.join pu.walk,
    ⟨pu.mapped,pu.wide,pu.ready,pu.ip,f.bank.same su pu.mem⟩,su.trans back.sp,
    back.delta.then (.still pu.mem),?_,err,?_,?_,?_⟩
  · rw [dl,back.answer,back.saved 3 (by decide)]
  · exact (k 14 (by decide)).trans (back.saved 14 (by decide))
  · exact (k 15 (by decide)).trans (back.saved 15 (by decide))
  · exact (k 13 (by decide)).trans (back.saved 13 (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
