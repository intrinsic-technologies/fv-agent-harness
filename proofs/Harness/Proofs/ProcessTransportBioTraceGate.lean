import Harness.Proofs.ProcessTransportBioTraceFinish
import Harness.Proofs.ProcessTransportBioTraceBranches
import Harness.Proofs.ProcessTransportBioDead

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame

open Secure

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {env : Environment σ}
    {n : Nat} {ra : Word} {reading : Clock.Reading}
variable [StackModel σ]

variable [Separate σ]

theorem Tested.protectDispatch (h : Tested env root s (n+1) ra reading)
    (push : StablePush) (room : Launch.Machine.srcEnd + 72 ≤ (stackPtr root).toNat)
    (onTime : inTime reading.ns (memLoad root.external deadlineAddr 64)
      (memLoad root.external finishByAddr 64) = true) :
    ∃ t, Dispatch env root t n ra reading ∧ SenderWalk (stackPtr root).toNat s t := by
  have a := h.args
  rw [onTime] at a
  have p : Launch.Machine.Frame s 0x1661 (n+1) (saved root ra) := a.point
  obtain ⟨b,pb,gb⟩ := (StablePath.start (top := 0) (atFrame p)).edit (op := op1661 p.wide) 0x1664 7 (gpr s 14)
    (pinned1661 p.wide) p.rip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1664 p.wide) 0x1667 6 (gpr b 3)
    (pinned1664 p.wide) pb.ip rfl rfl
  have sp : stackPtr c = stackPtr s := by change gpr c 4 = _; rw [gc,gb]; rfl
  have q := afterFrame p (callbackPath pc) sp
  obtain ⟨t,call⟩ := pc.toAt.call q.bank.room 0xc22 0x166c 0xfffff5b6
    (pinned1667 p.wide) rfl rfl (by decide)
  obtain ⟨pt,dist,ch⟩ := pushed q call
  have size := a.dist
  rw [sp] at dist ch
  obtain ⟨x,y,go,rest⟩ := h.sample
  have cert := CertStep.ofStep pc.toAt (op1667 p.wide) ⟨pc.ip,q.bank.room⟩
    (pinned1667 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨path,stable⟩ := push cert call (by rw [sp]; omega) (by decide)
  have walk := pc.safe.join path
  refine ⟨t,⟨pt,by rw [call.sp,pushAddr,BitVec.sub_add_cancel,sp,a.sp],by omega,?_,?_,?_,?_,
    (h.delta.then (.still pc.mem)).then (ch.expand (by omega) (by omega)),
    ⟨x,y,go.append walk.walk.forget,rest⟩,onTime⟩,
    ⟨walk,(pc.stable.mono (Nat.zero_le _)).join (stable.mono (by rw [sp]; omega))⟩⟩
  · rw [call.keep 7 (by decide),gc,gb]; exact a.pointer
  · rw [call.keep 6 (by decide),gc,gb]; exact a.length
  · rw [call.keep 3 (by decide),gc,gb]; exact a.length
  · intro j hj
    have disj : ∀ r ∈ ([12,13,15] : List Reg), r ∉ ([4] : List Reg) ∧ r ≠ 6 ∧ r ≠ 7 := by decide
    obtain ⟨h4,h6,h7⟩ := disj j hj
    rw [call.keep j h4,gc,gb,setReg,ite_eq_right h6,setReg,ite_eq_right h7,a.kept j hj]

end

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
