import Kernel.Proofs.FsSyscallOpenPlanCreate

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (inoId)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k d : Nat} {y0 : View} {p : Fin 16}

theorem smallBump {i : Nat} (hi : i < 256) : (bump i).msb = false := by
  simp [bump,BitVec.msb_eq_decide]
  omega

theorem enterSpill (x : View) : memLoad (enterRam x) 0x123fe94#64 32 = x.regs[7].setWidth 32 := by
  unfold enterRam spillRam
  simp (disch := first | decide | (unfold Separate; simp only [BitVec.reduceToNat]; omega)) only
    [read_back]

structure LowExit (y0 u : View) : Prop where
  pc : u.pc = 0x203efe
  sp : u.regs[4] = 0x123fed0
  value : u.regs[0] ≠ 0x4000000000000000
  ram : Frame (fun q : Addr => ¬ Window 0x123fe00 0xe8 q) y0.ram u.ram

structure MadeTail (y0 u : View) : Prop where
  pc : u.pc = 0x203e3c
  sp : u.regs[4] = 0x123fed0
  bp : u.regs[5] = 0x123ff10
  proc : u.regs[14] = y0.regs[14]
  fd : u.regs[2] = y0.regs[2]
  created : u.regs[13] = 1
  made : ∃ i m yc n, 1 ≤ i ∧ i < 256 ∧ inoId m i = 0 ∧
    Frame (fun q : Addr => ¬ Window 0x123fe00 0xe8 q) y0.ram m ∧
    (memLoad m 0x123fe94#64 32).toNat < 256 ∧ OpenCleared m i yc ∧
    Frame (Paths.nameOutside i) (openHeadRam yc.ram i) n ∧
    u.ram = memStore n 0x123fee4#64 ((bump i).setWidth 32)

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
