import Kernel.Proofs.AssemblyExecValidated
import Kernel.Proofs.FamilyExecValidatorPool
import Kernel.Proofs.FamilyExecValidatorSource
import Kernel.Proofs.FamilyExecValidatorEdge
import Kernel.Proofs.FamilyExecPreQuiet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.FsRun (Records TableBytes RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs
open Assembly.Slice (ExecClosed)
open SlotModel.HighCert (ExecTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr} {u z : View}

def PreResult (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (a : PlatformState) :
    Resume.Post := fun l c =>
  ∃ u, ExecRoute i (view a) u ∧ RuntimeTables w u.ram ∧ i ≠ 0 ∧ PreDecision w e i u l c

theorem PreCheck.edge {o : StepObs} (b : PlatformState) (hw : valid w)
    (mem : restricted w a.cpu.external) (step : Edge e sig k a c o)
    (hit : PreCheck i w e sig k a c o) :
    ExecEdge w e sig b k a c o ∧ RunService.QuietCpu e sig k a c o := by
  rcases hit with low | ⟨slot,high⟩
  · exact ⟨execEdge b hw mem step low,SlotModel.HighCert.ExecTick.quiet hw low⟩
  exact validatorEdge b hw mem slot step high

theorem preCheckSpan (b : PlatformState) (hw : valid w) (mem : restricted w a.cpu.external)
    (path : Span e sig (PreCheck i w e sig) j a k c) :
    ExecSpan w e sig b j a k c ∧ Span e sig (RunService.QuietCpu e sig) j a k c := by
  refine path.fold (fun l d => ExecSpan w e sig b j a l d ∧
    Span e sig (RunService.QuietCpu e sig) j a l d)
    ⟨⟨.zero _ _,Frame.refl _,.refl _,id,id,fun _ hp => hp,mem⟩,.zero _ _⟩ ?_
  rintro t y z obs ⟨prev,silent⟩ step hit
  obtain ⟨next,cpu⟩ := PreCheck.edge b hw prev.memory step hit
  exact ⟨⟨.snoc prev.fresh step next.fresh,prev.tables.trans next.tables,prev.data.trans next.data,
    fun _ => next.prior,fun old => next.mx (prev.mx old),fun p hp => next.backing p (prev.backing p hp),
    prev.memory.frame ((next.fresh.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))⟩,
    .snoc silent step cpu⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
