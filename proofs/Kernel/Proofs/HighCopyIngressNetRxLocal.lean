import Kernel.Proofs.HighCopyIngressNetRxServiceHead
import Kernel.Proofs.AssemblyLocalRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (IssuedCall OutsideCall)
open Direct.SlotModel.ProcessRun (fdBytes same_entry)
open Direct.Schedule (OutsideTF)
open Direct.NetRun.DenialVisit (PhysicalEntry PhysicalTick ServiceVisits VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {j l n : Nat} {ip p : Addr}

theorem rxCallCutOfEntry (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (res : RxResident e sig b j (traceWith e sig b j)) :
    RxCallCut e sig b (j+1) (traceWith e sig b (j+1)) :=
  res.issued ent.backedVisit call

omit [Kernel.Proofs.NetworkConfig] in
theorem rxKeepConfig (hp : RxConfig p) : RxKeep p := by
  refine ⟨rxConfigInput p hp,?_,?_⟩ <;> unfold RxConfig Window at hp
  · unfold OutsideCall OutsideTF Window
    rw [tf0]
    omega
  · unfold rxScratch
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem rxKeepFlag (u : Fin 4) : RxKeep (MacLog.flagAddr u) := by
  have word : RunService.DriverWord (MacLog.flagAddr u) := .inr ⟨u,rfl⟩
  have bounds : 0x62a9d8 ≤ (MacLog.flagAddr u).toNat ∧
      (MacLog.flagAddr u).toNat < 0x62a9dc := by
    change 0x62a9d8 ≤ (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 u.val).toNat ∧
      (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 u.val).toNat < 0x62a9dc
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega
  refine ⟨word.input,?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [tf0]
    omega
  · unfold rxScratch
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem rxKeepFds {v : Fin 16} (hp : fdBytes v p) : RxKeep p := by
  have := v.isLt
  unfold fdBytes Window at hp
  refine rxRecord ⟨by omega,by omega⟩ ?_
  unfold OutsideCall OutsideTF Window
  rw [tf0]
  omega

end Kernel.Proofs.Direct.SlotModel.NetRow
