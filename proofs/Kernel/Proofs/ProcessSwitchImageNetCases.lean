import Kernel.Proofs.ProcessSwitchImageNetSend
import Kernel.Proofs.VisitTokenFiles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (Refused)
open PipeRetry (Bound OtherCut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

theorem ImageNet.casesOf {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n d : Nat} {i : Fin 16} {ip : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : 32 ≤ (regRax (traceWith e sig b j).cpu).toNat ∧
        (regRax (traceWith e sig b j).cpu).toNat ≤ 36)
    (lt : j < d) (bound : Bound e sig b d) :
    ImageNet.Cut w e sig b j i d ∨
      Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j := by
  let r := (regRax (traceWith e sig b j).cpu).toNat
  have group : r = 32 ∨ r = 33 ∨ ((r = 34 ∨ r = 35) ∨ r = 36) := by unfold r; omega
  rcases group with clock | random | service
  · exact .inl (ImageNet.clockCut entry call (BitVec.eq_of_toNat_eq clock) lt bound)
  · exact .inl (ImageNet.randomCut entry call (BitVec.eq_of_toNat_eq random) lt bound)
  by_cases svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j
  · rcases service with (tx | rx) | token
    · exact .inl (ImageNet.txCut entry call (BitVec.eq_of_toNat_eq tx) svc lt bound)
    · exact .inl (ImageNet.rxCut entry call (BitVec.eq_of_toNat_eq rx) svc lt bound)
    obtain rfl := SlotModel.NetRow.serviceSlot entry.src svc
    obtain ⟨_,plan⟩ := ProcessFiles.Token.plan entry call (BitVec.eq_of_toNat_eq token) svc
    exact .inl (ImageNet.ofPlan entry lt bound plan
      (fun _ step => ⟨step.priv,step.files,step.tables,step.slot⟩)
      (fun out => ⟨out.stop,out.held,out.fx⟩))
  exact .inr (.inr ⟨service,svc⟩)

theorem netCalls : NetCalls := by
  intro w e sig b j v n ip d i entry call nr ne lt cov user _
  rcases ImageNet.casesOf entry call nr lt (.user cov user) with cut | refused
  · exact cut.image ne
  exact refusedImage entry call refused ne lt user

theorem netOtherOf
    (refusal : ∀ {w e sig b j i n ip d},
      PhysicalEntry LiveQueueVisits w e sig b j i → IssuedCall w e sig b j i n ip →
      Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j →
      j < d → Bound e sig b d → OtherCut w e sig b i j d) : NetOther := by
  intro w e sig b j i n ip d entry call nr lt _ bound
  rcases ImageNet.casesOf entry call nr lt bound with cut | refused
  · exact cut.other
  exact refusal entry call refused lt bound

end Kernel.Proofs.Direct.ProcessSwitch
