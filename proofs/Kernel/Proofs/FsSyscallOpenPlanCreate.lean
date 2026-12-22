import Kernel.Proofs.FsSyscallOpenPlanAbsent
import Kernel.Proofs.FsSyscallOpenCreated

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k : Nat} {v : View}

structure TailC (v u : View) : Prop where
  pc : u.pc = 0x203e3c
  sp : u.regs[4] = 0x123fed0
  bp : u.regs[5] = 0x123ff10
  proc : u.regs[14] = v.regs[14]
  fd : u.regs[2] = v.regs[12]
  created : u.regs[13] = 1
  ram : u.ram = memStore v.ram 0x123fee4#64 (v.regs[0].setWidth 32)
  ok : v.regs[0].msb = false

section
open X86.Helpers
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

theorem enospcA {K : Addr → Prop} {x : View} (pc : x.pc = 0x203c54) :
    OtherCert K 1 x (fun y => y.pc = 0x203c5b ∧ y.regs[0] = 0xffffffffffffffe4 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203c54 rfl unchanged rfl) with []
  all_goals try exact trivial
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  simp only [Vector.getElem_set,eq_false (show (0:Nat) ≠ j by omega),↓reduceIte]
end

theorem enterFrame (x : View) :
    Frame (fun q : Addr => ¬ Window 0x123fe00 0xe8 q) x.ram (enterRam x) := by
  unfold enterRam spillRam pushRam
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => first | decide | (simp only [BitVec.reduceToNat]; omega)
       case refine_3 =>
         intro q hq lo hi
         simp only [BitVec.reduceToNat] at lo hi
         exact hq ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
