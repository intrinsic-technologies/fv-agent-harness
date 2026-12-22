import Kernel.Proofs.FsSyscallOpenPlanHead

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
  {k : Nat} {y : View} {i : Nat} {p : Fin 16}

structure ExitE (y u : View) : Prop where
  pc : u.pc = 0x203efe
  sp : u.regs[4] = 0x123fed0
  value : u.regs[0] ≠ 0x4000000000000000
  ram : u.ram = y.ram

structure TailE (p : Fin 16) (i : Nat) (y u : View) : Prop where
  pc : u.pc = 0x203e3c
  sp : u.regs[4] = 0x123fed0
  bp : u.regs[5] = 0x123ff10
  proc : u.regs[14] = y.regs[14]
  fd : u.regs[2] = y.regs[2]
  created : u.regs[13] = 0
  ram : u.ram = y.ram
  granted : ∃ want : BitVec 32, want ≠ 0 ∧ KernelObjects.Ramfs.PermOk (KernelObjects.Ramfs.inoMode y.ram i)
    (KernelObjects.Ramfs.inoUid y.ram i) (memLoad y.ram (Direct.ProcessRun.entryAddr p + 700) 32) want

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
