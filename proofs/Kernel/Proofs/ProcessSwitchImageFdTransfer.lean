import Kernel.Proofs.ProcessSwitchImageFdCalls
import Kernel.Proofs.ProcessSwitchImageFdBound
import Kernel.Proofs.BlockedOriginBeforeSpec
import Kernel.Proofs.ProcessRingsPipeAllocQuiet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (kernel_keep quiet_of_rows)
open SlotModel.FsRun.FamilyFiles (OutStep)
open SlotModel.FsRun.FamilyFiles.FstatVisit (liftV)
open PipeRetry (BeforeBound OrdinaryKeeps KeepsCount)
open RunGuardCold.Fresh.DescriptorPhysical (PipeAllocQuiet pipeAllocQuiet)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

namespace Fd
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {r : Nat} {o : StepObs}

theorem outRows (hw : valid w) (hit : OutStep w e sig i r a c o) :
    Frame BootRows a.cpu.external c.cpu.external := by
  obtain ⟨⟨⟨trace,⟨⟨live,_⟩,avoid⟩,_,_⟩,_⟩,_⟩ := hit
  have fr := kernel_keep ⟨trace,live⟩ hw fun p x mem hp => avoid p x mem (.inl hp)
  exact fr.mono fun _ row => SlotModel.SysTransition.BootRows.park row

theorem VisitTick.keeps (ord : OrdinaryKeeps) (alloc : PipeAllocQuiet) (hw : valid w)
    (hit : VisitTick w e sig b i r (traceWith e sig b r) (traceWith e sig b (r+1))
      (obsWith e sig b r)) : KeepsCount (traceWith e sig b) r := by
  rcases hit with (normal | stat) | ⟨l,U,cov,used,span,tick⟩
  · exact (ord (b := b) hw normal).2
  · rcases liftV stat with leaf | ⟨out,_⟩
    · exact (ord (b := b) hw (.inr leaf)).2
    intro _ _ _ _ p _
    exact (quiet_of_rows (s := traceWith e sig b) (t := r) (p := p) (outRows hw out.1)).cnt
  intro k n eq user p live
  exact (alloc hw cov used span tick k n eq user p live).cnt

end Fd

theorem fdBoundOf (before : BeforeBound) (ord : OrdinaryKeeps) : FdBound := by
  intro w e sig b j i n ip d entry call num lt _ bound
  obtain ⟨_,path⟩ := Fd.plan entry call num
  have hw := entry.here.boot.1
  obtain ⟨l,c,lo,hi,_,_,quiet,⟨_,ready⟩,peer,_⟩ :=
    before bound entry.here.boot path
      (fun _ _ hit => ⟨Fd.VisitTick.priv hw hit,Fd.VisitTick.keeps ord pipeAllocQuiet hw hit⟩)
      rfl entry.here.covered lt
  refine ⟨l,c,by omega,hi,approachAnswer ready,?_,fun r lo hi => quiet r lo hi⟩
  intro v blocked
  have ne : v ≠ i := by
    rintro rfl
    exact absurd (ready.runnable.symm.trans blocked.1) (by decide)
  exact ⟨ne,peer v ne⟩

end Kernel.Proofs.Direct.ProcessSwitch
