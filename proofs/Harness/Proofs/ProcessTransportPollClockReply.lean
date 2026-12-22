import Harness.Proofs.ProcessTransportPollClockCert
import Harness.Proofs.Broker.SlotModel
import Kernel.Spec.Guarantees.ProcessView.Images

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Platform Kernel.Spec.Execution
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {home : Window.Home} {pages : Window.Present}
    {s t a b : Virtual.Cpu home pages} {j : Nat}
    {p : Fin 16} {e : PlatformEnv} {trace : TraceStates} {start k l : Nat}

theorem CertClockCall.span [zone : SiteScope] (call : CertClockCall s t a j) :
    Window.Span pages (gpr a 6).toNat 16 := by
  have first : Window.Span pages (gpr a 6).toNat 8 := call.request.slot₁.safe
  have second : Window.Span pages (bump (gpr a 6) 8).toNat 8 := call.request.slot₂.safe
  rw [Window.advanced first (Nat.le_refl _)] at second
  intro i lt
  by_cases low : i < 8
  · exact first i low
  have h := second (i-8) (by omega)
  rw [show (gpr a 6).toNat + 8 + (i-8) = (gpr a 6).toNat + i by omega] at h
  exact h

theorem clockReply (r : ProcessView.ClockResult e trace p start k l)
    (ready : ReadyToStep b) (ip : b.RIP = pcAt 0x27b)
    (sp : stackPtr b = stackPtr a) (kept : Kept a b)
    (delta : Binary.Change a b (gpr a 6).toNat ((gpr a 6).toNat + 16))
    (result : gpr b 0 = (trace l).cpu.GPR[0]) :
    ∃ value, Clock.Response a b value := by
  rcases r with ⟨err,_⟩ | ⟨_,zero,_⟩
  · refine ⟨.error,ready,ip,sp,kept,delta,?_⟩
    change (gpr b 0).msb = true
    rw [result]
    rcases err with ⟨_,bad⟩ | ⟨_,bad,_⟩ <;> rw [bad] <;> decide
  · exact ⟨.sample (memLoad b.external (gpr a 6) 64)
      (memLoad b.external (gpr a 6 + 8) 64),ready,ip,sp,kept,delta,result.trans zero,rfl,rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
