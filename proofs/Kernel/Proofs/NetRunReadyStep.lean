import Kernel.Proofs.NetRunTestLive
import Kernel.Proofs.NetRunReady
import Kernel.Proofs.SlotModelTrapPause

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Ready
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunService (cqBase)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i h : Nat}
  {b c : PlatformState} {o : StepObs} {s : Addr} {x y : View}

abbrev phaseOp (h : Nat) := test32 (bump (cqBase h)) (.base 1 (.d32 0x1605000)) 0x1000000

omit [Kernel.Proofs.NetworkConfig] in
theorem operand (h : Nat) : Inside Direct.FlowCert.Dma (bump (cqBase h)) 4 := by
  simpa only [Rx.atZero] using Rx.entry h 0 4 (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem publicRead (h : Nat) : Direct.HighCert.Public w (phaseOp h) :=
  probe_public (bits := 32) (operand h)

theorem access (pre : HighCert.Ready w e b) (rcx : (view b).regs[1] = Rx.index h) :
    (phaseOp h).guard (view b) := by
  change IngressFilter.Low b.cpu.external ((view b).ea (.base 1 (.d32 0x1605000)) 10)
    (bump (cqBase h)) 4
  exact ⟨Rx.pollAddress rcx,(operand h).mono (fun _ hp => .inr (.inr (.inl hp))),
    fun j hj => pre.aperture _ ((operand h).byte j hj)⟩

def PhaseEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => Trap.Interruption w e sig i b c o ∨
    ∃ h, Sampled w e sig 0x2096b2 (phaseOp h) i b c o

namespace PhaseEdge
variable (step : PhaseEdge w e sig i b c o)
include step

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) :=
  step.elim Trap.Interruption.replays fun ⟨_,t⟩ => t.replays

theorem root : c.cpu.CR3 = b.cpu.CR3 :=
  step.elim Trap.Interruption.root fun ⟨_,t⟩ => t.after.2.1.root

theorem priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  step.elim Trap.Interruption.priv fun ⟨_,t⟩ => ⟨t.ready.core.priv,t.after.1.core.priv⟩

theorem backing (edge : Edge e sig i b c o) :
    Direct.HighCert.Backing b.cpu.external c.cpu.external := by
  intro p pre
  obtain ⟨m,ret,hm⟩ := step.replays
  obtain ⟨_,_,eq,_,_,_,journal,_⟩ := cpu_retirement edge
  rw [← journal,Option.some.inj (eq.symm.trans ret),Service.replay_byte]
  cases Service.lastStore o.deviceJournal p with
  | some => rfl
  | none =>
    unfold MacLog.Journal at hm
    rw [hm,(raised_fields (sig i) b).2.2.2.2.1]
    exact HighCert.replayBacking _ _ _ pre

end PhaseEdge

end Kernel.Proofs.Direct.SlotModel.NetRun.Ready
