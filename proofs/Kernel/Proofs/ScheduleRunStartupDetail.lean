import Kernel.Proofs.ScheduleRunStartup
import Kernel.Proofs.ScheduleRunSegments
import Kernel.Proofs.ScheduleRunFxKeep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepJoin.Seg (DataReg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

inductive StartOp (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  | kernel (step : SlotModel.KernelChecked w e sig k b c o)
  | base {gs : Bool} {v : Addr} (step : Control w e sig k b c o) (loc : BaseAt b gs v)
  | null {d : DataReg} (step : Control w e sig k b c o) (loc : NullAt b d)
  | switched {i : Option (Fin 16)} (act : Switched w e sig k b c o i)
  | restore {i : Fin 16} (ready : SlotModel.Ready w e b)
      (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
      (pc : b.cpu.RIP = 0x2074c0) (src : b.cpu.GPR[7] = FxState.slot i)
      (image : FxState.ValidSlot b.cpu.external i)

structure StartDetail (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) : Prop extends StartCheck w e sig k b c o where
  instruction : StartOp w e sig k b c o

def ChangeCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) : Check :=
  fun k b c o => SaveCheck w e sig i k b c o ∨ StartCheck w e sig k b c o

def ChangeDetail (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) : Check :=
  fun k b c o => SaveCheck w e sig i k b c o ∨ StartDetail w e sig k b c o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b c : PlatformState} {o : StepObs} {i : Fin 16} {R : Resume.Post}

theorem StartDetail.kernel (h : SlotModel.KernelChecked w e sig k b c o) :
    StartDetail w e sig k b c o := ⟨.kernel h,.kernel h⟩

theorem detailed_block
    (p : Resume.PlanCost e sig (Registry.PC.protect (SlotModel.KernelChecked w e sig)) n k b R) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) n k b R :=
  p.map fun _ _ _ _ _ step => ⟨.kernel step.1,step.2⟩

theorem ChangeDetail.check (h : ChangeDetail w e sig i k b c o) : ChangeCheck w e sig i k b c o :=
  h.imp_right StartDetail.toStartCheck

theorem ChangeCheck.live (h : ChangeCheck w e sig i k b c o) : Live.Tracked w e sig k b c o :=
  h.elim SaveCheck.live fun r => r.launch.live

theorem ChangeCheck.run (h : ChangeCheck w e sig i k b c o) : RunEdge w e sig k b c o :=
  .live h.live

theorem ChangeCheck.priv (h : ChangeCheck w e sig i k b c o) : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  h.elim SaveCheck.priv StartCheck.priv

theorem ChangeCheck.modelReplay (h : ChangeCheck w e sig i k b c o) :
    BootPair.ModelReplay w e sig k b :=
  by
    rcases h with save | start
    · exact save.modelReplay
    · exact start.launch.modelReplay

theorem ChangeCheck.replays (h : ChangeCheck w e sig i k b c o) (env : EnvValid c6iMetalLayout e) :
    MacLog.Replays e (raiseSignal (sig k) b) :=
  h.elim (fun r => r.replays env) StartCheck.log

theorem ChangeCheck.descriptors (h : ChangeCheck w e sig i k b c o) :
    UserRun.TableFrame b c :=
  h.elim SaveCheck.descriptors fun r => r.launch.tables

end Kernel.Proofs.Direct.Schedule
