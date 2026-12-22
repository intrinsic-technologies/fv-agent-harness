import Kernel.Proofs.FamilyExecPreVectorDataKeep
import Kernel.Proofs.FamilyExecPreData
import Kernel.Proofs.FamilyExecPreRefuseKeep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {m0 : Ram}

def ArgvAtD (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (rs : Direct.ProcessRun.Regs)
    (m0 : Ram) (k : Nat) : Resume.Post := fun _ c =>
  SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
  ∃ m z, AtLoop rs m k z ∧ z.regs[13] = rs[1] ∧ Direct.Matches z (view c) ∧
    Frame (Resume.StableByte w) z.ram c.cpu.external ∧ LoopMem i rs m ∧ LoopData false m ∧
    Frame VecKeep m0 m

def ArgvOutD (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (rs : Direct.ProcessRun.Regs)
    (m0 : Ram) : Resume.Post := fun _ c =>
  SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
  ∃ y, ((∃ v, AtRefusal rs v y ∧ v ≠ KernelObjects.Dispatch.kBlock ∧ Frame VecKeep m0 y.ram) ∨
      (∃ m, AtEnvp rs m y ∧ LoopMem i rs m ∧ LoopData true m ∧ Frame VecKeep m0 m)) ∧
    Direct.Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external

def EnvAtD (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (rs : Direct.ProcessRun.Regs)
    (m0 : Ram) (k : Nat) : Resume.Post := fun _ c =>
  SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
  ∃ m z, AtEnvLoop rs m k z ∧ Direct.Matches z (view c) ∧
    Frame (Resume.StableByte w) z.ram c.cpu.external ∧ LoopMem i rs m ∧ LoopData true m ∧
    Frame VecKeep m0 m

def EnvOutD (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (rs : Direct.ProcessRun.Regs)
    (m0 : Ram) : Resume.Post := fun _ c =>
  SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
  ∃ y, ((∃ v, AtRefusal rs v y ∧ v ≠ KernelObjects.Dispatch.kBlock ∧ Frame VecKeep m0 y.ram) ∨
      (∃ m, AtSource rs m y ∧ LoopMem i rs m ∧ ExecArgs m ∧ Frame VecKeep m0 m)) ∧
    Direct.Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external

end Kernel.Proofs.Direct.SlotModel.HighCert
