import Kernel.Proofs.Replay
import Kernel.Proofs.RunSecurityRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open RunSecurity
variable {w : InitialWorld} {e : PlatformEnv} {a b c : PlatformState}
variable {sig : SignalSchedule} {k : Nat} {o : StepObs} {t u : BusCpu}
variable {P : Addr → Prop} {m : Ram}

theorem ProofAt.again (h : ProofAt w e a) (st : UInt8)
    (sep : ∀ p, Support p → ¬ P p) (same : AgreeOutside P m a.cpu.external) :
    letI : Bindings := bindAt e a
    ∃ t u, BusStep e a t ∧
      Uart.instruction {a.cpu with external := m} st = some (.next u) ∧
      Replay P t u ⟨m,st,[],[]⟩ := by
  letI : Bindings := bindAt e a
  obtain ⟨op,site,g⟩ := h.site
  exact Site.replay (s := input e a) site a.tsc rfl h.boundary.vmx (h.boundary.cpuInput h.clear)
    g ⟨m,st,[],[]⟩ sep same rfl rfl

theorem ProofAt.success (h : ProofAt w e a) : ∃ t, BusStep e a t := by
  obtain ⟨op,site,g⟩ := h.site
  obtain ⟨_,t,step,_⟩ := Verified.issue site.checked h.boundary h.clear site.bytes g
  exact ⟨_,step⟩

theorem ProofAt.noMmio (h : ProofAt w e a) : CpuNoMmioReads w e a := by
  letI : Bindings := bindAt e a
  obtain ⟨t,step⟩ := h.success
  have ac : Uart.instruction a.cpu (e.uartStatus a.stepNum) = some (.next t) := step
  refine ⟨{t with external := t.external.ram},t.external.writesRev.reverse,?_,?_⟩
  · unfold Uart.runCpu; rw [ac]
  · intro st m _ same
    obtain ⟨x,u,ht,hu,rel⟩ := h.again st (outside_mmio h.boundary.world) same
    have eq := bus_unique ht step
    subst x
    refine ⟨{u with external := u.external.ram},?_,?_,rel.agree.ram,rel.untouched⟩
    · unfold Uart.runCpu
      rw [hu,rel.agree.uart]
    · exact congrArg (fun y : BusCpu => {y with external := u.external.ram}) rel.agree.cpu

theorem ProofAt.replay (h : ProofAt w e a) (sep : ∀ p, Support p → ¬ P p)
    (same : StatesAgreeOutside P a b) (ht : BusStep e a t) :
    ∃ u, BusStep e b u ∧ BusAgree P t u ∧
      t.external.storesRev = u.external.storesRev ∧ AgreeOn P u.external.ram b.cpu.external := by
  have frame : AgreeOutside P b.cpu.external a.cpu.external :=
    fun p hp => (same.2.2.2.2.2 p hp).symm
  obtain ⟨x,u,hx,hu,rel⟩ := h.again (e.uartStatus b.stepNum) sep frame
  have eq := bus_unique hx ht
  subst x
  refine ⟨u,?_,rel.agree,rel.journal,rel.untouched⟩
  unfold BusStep
  rw [← same.2.2.1,← same.2.2.2.2.1]
  exact hu

end Kernel.Proofs.Direct
