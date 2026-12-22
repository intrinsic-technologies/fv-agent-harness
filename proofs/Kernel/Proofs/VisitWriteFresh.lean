import Kernel.Proofs.VisitReadFreshAccess
import Kernel.Proofs.NicAdminMacWriteSlot
import Kernel.Proofs.VisitWriteFreshAnswer
import Kernel.Proofs.VisitWriteFreshBlock
import Kernel.Proofs.AssemblyVisitUses
import Kernel.Proofs.RunGuardFreshWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {s : TraceStates} {j n : Nat} {i : Fin 16} {ip : Addr} {x : View}

theorem routedWrite (o : SysTransition.Origin s j i ip x) (nr : regRax (s j).cpu = 1) :
    SysTransition.Driver.Framed.Safe.Proof 183 x (fun u =>
      ∃ y, SysTransition.Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (k := 21) (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x2082d4 (SysTransition.number y) 10 :=
    num.symm ▸ VisitRead.Framed.Safe.routeWrite
  apply AvoidCert.bind (k := 2)
    (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (VisitRead.Framed.Safe.tail2082d4 h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (t : Nat) (ht : t < 32) (other : t ∉ [4,5]) : u.regs[t] = z.regs[t] := by
    rw [regs]
    exact SysTransition.popped_keep z t ht other
  refine ⟨y,f,?_,?_,keep,mem.trans h.mem,?_⟩
  · rw [nr]
    exact pc
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change SysTransition.number y = 19 at mm
    exact False.elim ((show (1 : Addr) ≠ 19 by decide) (num.symm.trans mm))
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
