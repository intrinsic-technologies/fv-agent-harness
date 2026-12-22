import Kernel.Proofs.SlotModelHistoryPid
import Kernel.Proofs.UserAllocRunBounds

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep AtSchedule raxCell)
open Kernel.Proofs.Direct.UserAlloc (kept BrkBounds)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_history Safe.routeBrk
slot_history Safe.tail2082fa

variable {s : Fin 16} {x y : View} {t : TraceStates} {j : Nat} {ip v : Addr}

theorem brkRouted (o : Origin t j s ip x) (nr : regRax (t j).cpu = 18) :
    SysTransition.History.Safe.Proof 183 x (fun u =>
      ∃ y, Fresh s x y ∧ SysTransition.Handler y 18 0x200cae u) := by
  apply AvoidCert.bind (k := 21) (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.History.Safe.Route 0x2082af 0x2082fa (number y) 10 :=
    num.symm ▸ SysTransition.History.Safe.routeBrk
  apply AvoidCert.bind (k := 2)
    (SysTransition.History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (SysTransition.History.Safe.tail2082fa h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (k : Nat) (hk : k < 32) (other : k ∉ [4,5]) : u.regs[k] = z.regs[k] := by
    rw [regs]
    exact popped_keep z k hk other
  refine ⟨y,f,pc,?_,keep,mem.trans h.mem,?_⟩
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change number y = 19 at mm
    exact False.elim ((show (18 : Addr) ≠ 19 by decide) (num.symm.trans mm))
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
