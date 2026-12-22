import Kernel.Proofs.ServiceNoFileTimeSimdPrefix
import Kernel.Proofs.ProcessSwitchReplyFp

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall CodeCheck)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n l : Nat} {ip : Addr}

private theorem timeApproach {P : Check} {cost : Nat}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (plan : Resume.PlanCost e sig P cost (j+1) (traceWith e sig b (j+1))
      (SlotModel.ClockRow.Answered w e sig b j n 0 ip))
    (step : ∀ {k a c o}, P k a c o → a.cpu.CPL = 0 ∧ Simd a c) :
    ∃ m a, j < m ∧ m ≤ l ∧ Approach w e sig b m a ∧ FpHeld 0 (traceWith e sig b j) a := by
  obtain ⟨m,a,lo,hi,path,_,_,_,pos,pick,res,_⟩ :=
    byUser plan (fun hit => (step hit).1) rfl entry.here.covered lt user
  have ready := pick.ready pos res
  have kept := simdSpan path fun _ hit => (step hit).2
  exact ⟨m,a,by omega,hi,approachAnswer ready,
    .inl ⟨ready.waitingScan.owner,(callSimd call).trans kept⟩⟩

theorem clockApproach (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 32)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m a, j < m ∧ m ≤ l ∧ Approach w e sig b m a ∧ FpHeld 0 (traceWith e sig b j) a := by
  obtain ⟨_,_,plan⟩ := SlotModel.ClockRow.clockTyped (handlerEntry entry) call nr
  refine timeApproach entry call lt user plan ?_
  rintro k a c o (pre | ⟨ct,_⟩)
  · exact ⟨(Prefix.passive (b := b) entry.here.boot.1 pre).1.priv,prefixSimd pre⟩
  have secure := NetRun.DenialVisit.ClockCall.Tick.secure ct.1.plain
  exact ⟨secure.kernel.priv.1,secure.kernel.simd⟩

theorem randomApproach (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 33)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m a, j < m ∧ m ≤ l ∧ Approach w e sig b m a ∧ FpHeld 0 (traceWith e sig b j) a := by
  obtain ⟨_,_,plan⟩ := SlotModel.RandomRow.randomTypedLocal (handlerEntry entry) call nr
  refine timeApproach entry call lt user plan ?_
  rintro k a c o (pre | ⟨⟨rt,_⟩,_⟩)
  · exact ⟨(Prefix.passive (b := b) entry.here.boot.1 pre).1.priv,prefixSimd pre⟩
  have chk := CodeCheck.dropRx (CodeCheck.dropSlot rt.1)
  have secure := (CodeCheck.control chk).1
  exact ⟨secure.priv.1,secure.simd⟩

end Kernel.Proofs.Direct.ProcessSwitch
