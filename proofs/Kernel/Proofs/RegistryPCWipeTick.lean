import Kernel.Proofs.KeyWipeBridgePlan
import Kernel.Proofs.BootContinuationDevice
import Kernel.Proofs.BootContinuationNic
import Kernel.Proofs.PortCodecControl
import Kernel.Proofs.Assembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.Wipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct Direct.KeyHandoff
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b a c : PlatformState} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem issue (e : PlatformEnv) (hj : j < 5) (ip : a.cpu.RIP = scrubPc j)
    (back : InterruptFrame.Backed a.cpu.external) :
    BootPair.DeviceIssue w a (record 12 .store (fun _ => false)) := by
  intro _
  refine ⟨scrubEffect j (input e a),?_,?_⟩
  · exact fun n hn => BootPair.nmiDeclared ((scrubInside hj).byte n hn)
  intro inst q h _
  have backed : InterruptFrame.Backed q.external.ram :=
    fun p hp => h.backed p (BootPair.nmiDeclared hp) (back p hp)
  obtain ⟨t,step,book,raw⟩ := scrubCpu hj h.cpu backed (h.viewEq.pc.trans ip)
  have regs : q.GPR = (input e a).GPR := h.viewEq.regs
  have flags : q.RFLAGS = (input e a).RFLAGS := h.viewEq.flags
  have same : scrubEffect j q = scrubEffect j (input e a) := by
    unfold scrubEffect
    rw [regs,flags]
  exact ⟨t,step,book,same ▸ raw⟩

theorem replay (s : ScrubStore w e sig j i a c o) : BootPair.ModelReplay w e sig i a := by
  obtain ⟨_,actual,_⟩ := s.actual
  have pre := s.before.raise (sig i)
  intro state source start model J x ctx
  exact BootPair.ModelReplay.recorded pre.cpu s.clear
    (issue (e := e) actual.slot actual.pc (Nmi.Context.backed pre.context)) ctx

theorem casesOf (h : WipeCheck w e sig i a c o) :
    (∃ j, ScrubStore w e sig j i a c o) ∨ NicExec.Quiet w e sig i a c o := by
  rcases h with check | ret
  · cases check with
    | store s => exact .inl ⟨_,s⟩
    | enter pre trip => exact .inr (.enter pre trip)
    | leave trip => exact .inr (.leave trip)
  · exact .inr (.issue ip208c85 ret)

theorem tick (h : WipeCheck w e sig i a c o) : Assembly.Tick w e sig b i a c o := by
  refine ⟨h.cpu.1,?_,.live h.tracked,?_,.inl h.tracked.uart⟩
  · rcases casesOf h with ⟨_,s⟩ | q
    · obtain ⟨_,actual,_⟩ := s.actual
      exact ⟨fun _ => s.pc.symm ▸ (scrubEncoded actual.slot).1,s.before.cpu.masked⟩
    · exact q.control
  · rcases casesOf h with ⟨_,s⟩ | q
    · exact replay s
    · exact q.modelReplay

end Kernel.Proofs.Registry.Wipe
