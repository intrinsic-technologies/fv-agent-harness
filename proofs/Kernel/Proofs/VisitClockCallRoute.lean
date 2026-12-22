import Kernel.Proofs.VisitReadFreshEntry
import Kernel.Proofs.VisitClockCallTick
import Kernel.Proofs.NanoTimeDispatchPlan
import Kernel.Proofs.SlotTimeDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
slot_history Safe.tail208470
end Kernel.Proofs.Direct.SlotModel.SysTransition

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.ClockRow.Checked Safe.routeClockGettime
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.ClockRow.Checked Safe.tail208470
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ClockRow.Checked
  Kernel.Proofs.Direct.SlotModel.ClockRow.Framed Safe.routeClockGettime
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ClockRow.Checked
  Kernel.Proofs.Direct.SlotModel.ClockRow.Framed Safe.tail208470

namespace Kernel.Proofs.Direct.SlotModel.ClockRow
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}

theorem routedClockGettime (o : Origin s j i ip x) (nr : regRax (s j).cpu = 32) :
    SysTransition.Driver.Framed.Safe.Proof 183 x (fun u =>
      ∃ y, Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (k := 21) (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x208470 (number y) 10 :=
    num.symm ▸ Framed.Safe.routeClockGettime
  apply AvoidCert.bind (k := 2)
    (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (Framed.Safe.tail208470 h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (t : Nat) (ht : t < 32) (other : t ∉ [4,5]) : u.regs[t] = z.regs[t] := by
    rw [regs]
    exact popped_keep z t ht other
  refine ⟨y,f,?_,?_,keep,mem.trans h.mem,?_⟩
  · rw [nr]
    exact pc
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change number y = 19 at mm
    exact False.elim ((show (32 : Addr) ≠ 19 by decide) (num.symm.trans mm))
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

end Kernel.Proofs.Direct.SlotModel.ClockRow
