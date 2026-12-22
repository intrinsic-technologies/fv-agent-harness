import Kernel.Proofs.SysCallAdminOpen
import Kernel.Proofs.SysCallAdminPollSlotSites

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {K : Addr → Prop} {x : View} {z : View} {h : Nat} {r : Addr}

structure AdminEpi (r : Addr) (x y : View) : Prop where
  pc : y.pc = r
  sp : y.regs[4] = 0x123fe50
  bx : y.regs[3] = memLoad x.ram 0x123fe18 64
  r12 : y.regs[12] = memLoad x.ram 0x123fe20 64
  r13 : y.regs[13] = memLoad x.ram 0x123fe28 64
  r14 : y.regs[14] = memLoad x.ram 0x123fe30 64
  r15 : y.regs[15] = memLoad x.ram 0x123fe38 64
  bp : y.regs[5] = memLoad x.ram 0x123fe40 64
  keep : KeepsRegs [3,4,5,12,13,14,15] x.regs y.regs
  ram : y.ram = x.ram

theorem epiA (ip : x.pc = 0x209f18) (sp : x.regs[4] = 0x123fe00)
    (ret : memLoad x.ram 0x123fe48 64 = r) (low : r.toNat < 2^30) :
    OtherCert K 8 x (AdminEpi r x) := by
  have src : Inside Inputs (0x123fe00 : Addr) 80 := inputArea (by decide) (by decide)
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ ip209f18 rfl unchanged rfl) with [sp]
  slot_avoid_step (markOther _ _ ip209f1c rfl unchanged rfl) with [BitVec.add_assoc]
  · exact src.sub 24 8 (by decide)
  slot_avoid_step (markOther _ _ ip209f1d rfl unchanged rfl) with [BitVec.add_assoc]
  · exact src.sub 32 8 (by decide)
  slot_avoid_step (markOther _ _ ip209f1f rfl unchanged rfl) with [BitVec.add_assoc]
  · exact src.sub 40 8 (by decide)
  slot_avoid_step (markOther _ _ ip209f21 rfl unchanged rfl) with [BitVec.add_assoc]
  · exact src.sub 48 8 (by decide)
  slot_avoid_step (markOther _ _ ip209f23 rfl unchanged rfl) with [BitVec.add_assoc]
  · exact src.sub 56 8 (by decide)
  slot_avoid_step (markOther _ _ ip209f25 rfl unchanged rfl) with [BitVec.add_assoc]
  · exact src.sub 64 8 (by decide)
  refine AvoidCert.retTo (markOther _ _ ip209f26 rfl unchanged rfl) r low rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact src.sub 72 8 (by decide)
  · exact ret
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals first
    | (simp; done)
    | (intro j hj keep
       simp at keep
       simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,
         Ne.symm keep.2.2.2.2.1,Ne.symm keep.2.2.2.2.2.1,Ne.symm keep.2.2.2.2.2.2])

theorem timeoutA (ip : x.pc = 0x209f16) (sp : x.regs[4] = 0x123fe00)
    (ret : memLoad x.ram 0x123fe48 64 = r) (low : r.toNat < 2^30) :
    OtherCert K 9 x (fun y => ∃ u, AdminEpi r u y ∧ u.ram = x.ram ∧ y.regs[0] = 0) := by
  have xorStep : OtherCert K 1 x (fun y => y.pc = 0x209f18 ∧ y.regs[4] = x.regs[4] ∧
      y.regs[0] = 0 ∧ y.ram = x.ram) := by
    apply AvoidCert.atPc ip
    slot_avoid_step (markOther _ _ NicAdmin.Check.ip209f16 rfl unchanged rfl) with []
    exact .done ⟨rfl,by simp,by simp,rfl⟩
  refine xorStep.bind (k := 8) fun u ⟨up,usp,ux,uram⟩ => ?_
  refine (epiA up (usp.trans sp) (by rw [uram]; exact ret) low).weaken fun y hy => ⟨u,hy,uram,?_⟩
  rw [hy.keep 0 (by decide) (by decide),ux]

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
