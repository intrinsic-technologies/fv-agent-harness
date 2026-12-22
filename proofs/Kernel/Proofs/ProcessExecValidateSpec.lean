import Kernel.Proofs.FileExecStages

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec.Validation
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (execStack)
open SlotModel.ProcessRun (ExecRoute)
open SlotModel.ProcessRun.ExecPre (AtValidate ExecArgs PreKept PreCheckS)
set_option autoImplicit false
set_option maxRecDepth 8192

def Preserves (P : Check) : Check := fun t x y o =>
  P t x y o ∧ Frame FsRun.Metadata x.cpu.external y.cpu.external ∧
    Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external

def Source (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (u : View)
    (c : PlatformState) : Prop :=
  SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
    ∃ z, Matches z (view c) ∧ Frame (Resume.StableByte w) z.ram c.cpu.external ∧
      ∃ n m, n < 256 ∧ n ≠ 2 ∧ AtValidate u.regs m n z ∧ ExecArgs m ∧
        Frame PreKept (execStack u.regs u.ram) m

def Vectors : Prop :=
  ∀ {w e sig i a u k} {c : PlatformState}, valid w → EnvValid c6iMetalLayout e →
    SlotModel.KernelHandler w e sig → i ≠ 0 → ExecRoute i (view a) u →
    Arguments w e i u c → ∃ cost, Ordinary.Cost e sig
      (Preserves (SlotModel.HighCert.ExecTickS w e sig)) cost k c
      (fun t d => Decision w e i u t d ∨ Source w e i u d)

def Elf : Prop :=
  ∀ {w e sig i a u k} {c : PlatformState}, valid w → EnvValid c6iMetalLayout e →
    i ≠ 0 → ExecRoute i (view a) u → FsRun.RuntimeTables w u.ram →
    restricted w c.cpu.external → HighCopy.PoolBacked c.cpu.external →
    Source w e i u c → ∃ cost, Ordinary.Cost e sig
      (Preserves (PreCheckS i w e sig)) cost k c (Decision w e i u)

end Kernel.Proofs.Direct.ProcessFiles.Exec.Validation
