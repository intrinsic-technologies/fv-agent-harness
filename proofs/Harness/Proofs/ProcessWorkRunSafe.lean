import Harness.Proofs.ProcessWorkRunEndpoint
import Harness.Proofs.ProcessWorkRunGuarded
import Harness.Proofs.ProcessToolsGuardSession

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace Harness.Proofs.ProcessWorkRun
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.HTTPS.Agent.ProcessResults.Run
  (PumpSession PumpCall PumpPrefix PartialPump PartialWait GuardedTails)
open JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open ToolsShared Harness.Proofs.ProcessDisclosure Kernel.Spec.Guarantees
open ProcessTools (SafeRequest GuardSession GuardedBody)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {s t : CPU} {r : KernelRun} {k n i j h pc : Nat} {live : Live} {a : Tools.Action}
  {f : Frame} {es : List ResultIO.Event} {e : ResultIO.Event}

theorem StartCall.safe (h : StartCall r a s es t pc) (tool : a.tool = .run)
    (here : ProcessTools.Sample r j 1 t) : SafeRequest r j a := by
  cases h with
  | pipe p =>
    have num : ProcessView.nr r.state j = 27 := by rw [ProcessView.nr,here.rax,p.number]; rfl
    have flags : (r.state j).cpu.GPR[6] = gpr t 6 := (here.equal.regs.gpr 6).symm
    exact ⟨by intro; omega,by intro; omega,fun _ => ⟨tool,flags.trans p.flags⟩,
      by intro; omega,by intro; omega,by intro; omega⟩
  | fork p _ number _ =>
    have num : ProcessView.nr r.state j = 22 := by rw [ProcessView.nr,here.rax,number]; rfl
    exact ⟨by intro; omega,by intro; omega,by intro; omega,fun _ => ⟨tool,here.ip.trans p.ip⟩,
      by intro; omega,by intro; omega⟩
  | shut number fd _ | close number fd _ _ _ =>
    have num : ProcessView.nr r.state j = 5 := by rw [ProcessView.nr,here.rax,number]; rfl
    have ptr : (r.state j).cpu.GPR[7] = gpr t 7 := (here.equal.regs.gpr 7).symm
    exact ⟨by intro; omega,by intro; rw [ptr,fd]; decide,by intro; omega,by intro; omega,
      by intro; omega,by intro; omega⟩

theorem earlier (reply : Resume r k n e s t pc) : e.issue < k+(n-1) := by
  have ne : e.resume ≠ e.issue+1 := by
    intro eq
    have ring := reply.next.stop.1
    rw [eq,reply.call.2.2.1] at ring
    exact (by decide : ¬ (0 : Int) = 3) ring
  have := reply.next.order
  have := reply.hi
  omega

theorem pumpSafe (start : FirstUser r.state k) (retained : Capture.PendingRetention r k n)
    (past : Past r k h i f es) (hi : h ≤ k+n) (here : ProcessTools.Sample r h 1 t)
    (call : PumpCall t)
    (opened : gpr t 0 = 0 ∨ gpr t 0 = 30 ∨ gpr t 0 = 5 → PumpPrefix r k es) :
    SafeRequest r h a := by
  have nums : ProcessView.nr r.state h ∈ [0,5,24,30] := by rw [ProcessView.nr,here.rax]; exact call.number
  simp only [List.mem_cons,List.not_mem_nil,or_false] at nums
  have arg : (r.state h).cpu.GPR[7] = gpr t 7 := (here.equal.regs.gpr 7).symm
  have src : (r.state h).cpu.GPR[6] = gpr t 6 := (here.equal.regs.gpr 6).symm
  refine ⟨by intro; omega,?_,by intro; omega,by intro; omega,?_,?_⟩
  · intro number
    have five : gpr t 0 = 5 := by rw [← here.rax]; exact BitVec.eq_of_toNat_eq number
    rw [arg,call.fd (.inr five)]
    decide
  · intro number
    have poll : gpr t 0 = 30 := by rw [← here.rax]; exact BitVec.eq_of_toNat_eq number
    obtain ⟨one,buf,area⟩ := call.poll poll
    have fd := (pumpEnd retained start past hi here.user (opened (.inr (.inl poll)))).1
    have bytes := (ProcessTools.buffer_iff (s := {t with GPR := (r.state h).cpu.GPR})
      (bs := JobChannel.le32 2) here.project here.maps area).mp buf
    refine ⟨by rw [here.rax,poll]; decide,by rw [here.rax,poll]; decide,
      fun _ => ⟨src.trans one,2,fd,?_⟩⟩
    rw [arg]
    exact bytes
  · intro number
    have zero : gpr t 0 = 0 := by rw [← here.rax]; exact BitVec.eq_of_toNat_eq number
    exact (pumpEnd retained start past hi here.user (opened (.inl zero))).2
      (by rw [arg,call.fd (.inl zero)]; rfl)

end Harness.Proofs.ProcessWorkRun
