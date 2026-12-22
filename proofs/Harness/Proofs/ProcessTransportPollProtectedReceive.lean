import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollProtectedIterations
import Harness.Proofs.ProcessTransportProtectedSyscall
import Harness.Proofs.ProcessTransportProtectedLibSpec
import Harness.Proofs.ProcessTransportPollReceive

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t : X86.State σ} {n : Nat} {vs : List Word}

variable [DataModel σ] [StackModel σ] [Separate σ]

theorem protectedRxIssue {k : Nat} (protect : StablePush) (p : Fr s 0x785 (n+2) vs) (h : Iteration s k)
    (room : Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat) :
    ∃ t, PollWalk (stackPtr s).toNat s t ∧ RxIssue s t n vs := by
  obtain ⟨a,pa,nr,buf,len,ka⟩ := protectedArguments ⟨p.mapped,p.ready,p.wide,p.rip⟩ h
  have sa : stackPtr a = stackPtr s := ka 4 (by decide)
  have qa : Fr a 0x792 (n+2) vs := ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sa pa.mem⟩
  obtain ⟨b,eb⟩ := pa.toAt.call qa.bank.room 0xee6 0x797 0x74f
    (pinned792 p.wide) rfl rfl (by decide)
  obtain ⟨qb,db,cb⟩ := Clock.pushedFrame qa eb
  have hb : At b 0xee6 := ⟨qb.mapped,qb.ready,qb.wide,qb.rip⟩
  obtain ⟨c,ec⟩ := (hb.site (pinnedee6 p.wide)).pushReg qb.bank.room 0xee7 5 1
    (opee6 p.wide).step (opee6 p.wide).writes rfl rfl rfl
  obtain ⟨qc,dc,cc⟩ := Clock.pushedFrame qb ec
  obtain ⟨t,pt,num,arg₁,arg₂,bp,kt⟩ := protectedSyscallArguments ⟨qc.mapped,qc.ready,qc.wide,qc.rip⟩
  have st : stackPtr t = stackPtr c := kt 4 (by decide)
  have rb : (stackPtr b).toNat+8 = (stackPtr a).toNat := db.rsp
  have rc : (stackPtr c).toNat+8 = (stackPtr b).toNat := dc.rsp
  rw [sa] at rb cb
  have call := CertStep.ofStep pa.toAt (op792 p.wide) ⟨pa.ip,qa.bank.room⟩
    (pinned792 p.wide) (by decide) (by rw [eb.rip]; decide) eb.step
  have push := CertStep.ofStep hb (opee6 p.wide) ⟨hb.ip,qb.bank.room⟩
    (pinnedee6 p.wide) (by decide) (by rw [ec.rip]; decide) ec.step
  have enter := PollWalk.push protect call eb (by rw [sa]; omega)
  rw [sa] at enter
  have save := PollWalk.push protect push ec (by omega)
  have path := ((((pa.pollAt (stackPtr s).toNat).join enter).join
    (save.mono (by omega))).join (pt.pollAt _))
  refine ⟨t,path,CleanProtectedWalk.forgetWalk path.walk,?_,?_,?_,?_,
    bp.trans st.symm,by rw [st]; omega,?_,?_⟩
  · have bank := qc.bank.same st pt.mem
    rw [eb.keep 5 (by decide),ka 5 (by decide)] at bank
    exact ⟨pt.mapped,p.wide,pt.ready,pt.ip,bank⟩
  · rw [num,ec.keep 7 (by decide),eb.keep 7 (by decide),nr]
  · rw [arg₁,ec.keep 6 (by decide),eb.keep 6 (by decide),buf]
  · rw [arg₂,ec.keep 2 (by decide),eb.keep 2 (by decide),len]
  · intro j free
    have prop : ∀ r : Reg, r ∉ ([0,2,4,5,6,7] : List Reg) →
        r ∉ ([0,5,6,7] : List Reg) ∧ r ∉ ([4] : List Reg) ∧ r ∉ ([2,6,7] : List Reg) := by decide
    obtain ⟨t₀,b₀,a₀⟩ := prop j free
    rw [kt j t₀,ec.keep j b₀,eb.keep j b₀,ka j a₀]
  · exact ((Binary.Change.still pa.mem).then (cb.expand (by omega) (by omega))).then
      ((cc.expand (by omega) (by omega)).then (.still pt.mem))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
