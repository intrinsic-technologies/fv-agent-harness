import Kernel.Proofs.ProcessOutReleaseFrame
import Kernel.Proofs.FamilyExecSlotSweep

namespace Kernel.Proofs.Direct.ProcessOutside.Release
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.Registry.PC
open SlotModel.FsRecovery.Close (Room Valid loopPc UsedAt sweepMemory sweepCost Iteration)
open SlotModel.FaultDispatch (ExitStack Resources)
open SlotModel.ProcessRun (releasedRam releaseCost Released)
open Direct.ProcessRun (entryAddr)
set_option autoImplicit false
set_option maxRecDepth 8192

def ExecSweep : Prop :=
  ∀ {x : View} {i : Fin 16} {s bp : Addr} {words : Nat} {U : Fin 4 → Prop},
    Valid words x.ram → words ≤ 0x40000 → x.regs[4] = s → Room s 48 →
    x.regs[5] = bp → x.pc = loopPc true → x.regs[3] = proc KernelLinkMap.pinned i →
    x.regs[14] = 0 → (∀ q, U q → UsedAt (sweepMemory x.ram true s bp i 32) q) →
    ∀ k, k ≤ 32 → Cert (SlotModel.FsRecovery.Close.Reap.ReleaseP U) Avoid.OtherSite
      (sweepCost x.ram true s bp i k) x (Iteration x true s bp i words k)

def ExitRelease : Prop :=
  ∀ {i : Fin 16} {a ret : Addr} {x : View} {U : Fin 4 → Prop},
    x.pc = 0x200f70 → x.regs[4] = a+40 → x.regs[7] = entryAddr i → ExitStack a →
    memLoad x.ram (a+40) 64 = ret → Resources i x.ram →
    (∀ q, U q → UsedAt (releasedRam x i a) q) →
    Cert (SlotModel.FsRecovery.Close.Reap.ReleaseP U) Avoid.OtherSite
      (releaseCost x i a) x (Released x i a ret)

end Kernel.Proofs.Direct.ProcessOutside.Release
