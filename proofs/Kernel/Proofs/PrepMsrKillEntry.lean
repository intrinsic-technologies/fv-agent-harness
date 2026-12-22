import Kernel.Proofs.SlotModelHistoryPid
import Kernel.Proofs.SlotModelHistoryPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

slot_history Safe.routeKill
slot_history Safe.tail2084f2

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n : Nat} {b a d : PlatformState} {p : Fin 16} {ip : Addr}
  {s : TraceStates} {x y z u : View}

theorem routed (o : Origin s j p ip x) (nr : regRax (s j).cpu = 26) :
    History.Safe.Proof 185 x (fun u =>
      ∃ y, Fresh p x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (k := 23) (History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : History.Safe.Route 0x2082af 0x2084f2 (number y) 12 :=
    num.symm ▸ History.Safe.routeKill
  apply AvoidCert.bind (k := 2) (History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (History.Safe.tail2084f2 h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (i : Nat) (hi : i < 32) (other : i ∉ [4,5]) : u.regs[i] = z.regs[i] := by
    rw [regs]
    exact popped_keep z i hi other
  refine ⟨y,f,?_,?_,keep,mem.trans h.mem,?_⟩
  · rw [nr]
    exact pc
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change number y = 19 at mm
    exact False.elim ((show (26 : Addr) ≠ 19 by decide) (num.symm.trans mm))
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

end Kernel.Proofs.Direct.SlotModel.Kill
