import Kernel.Proofs.VisitDescriptorPipe2PhysicalAnswer
import Kernel.Proofs.VisitDescriptorDispatch
import Kernel.Proofs.FsSyscallPipe2Strong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c h : PlatformState} {j l l2 : Nat} {i : Fin 16} {U : Fin 4 → Prop} {x : View}

theorem segOrig (s : SlotModel.VisitDescriptor.Pipe2Physical.Pipe2Seg U w e sig b l h l2 c) :
    Pipe2Seg U w e sig b l h l2 c :=
  ⟨s.body.map fun _ _ _ _ _ t => t.1,s.ready,s.kernel,s.kept,s.data,s.backing,s.tables,s.memory,
    s.prior,s.mx⟩

theorem doneOrig (d : SlotModel.VisitDescriptor.Pipe2Physical.Pipe2Done U w e sig b i l h x l2 c) :
    Pipe2Done U w e sig b i l h x l2 c :=
  ⟨segOrig d.seg,d.pc,d.sp,d.bx,d.r15,d.keep,d.files,d.rax,d.tab⟩

def BodyTick (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  fun t x y o => SlotModel.VisitDescriptor.Pipe2Physical.Pipe2Tick U w e sig b t x y o ∨
    Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf SlotModel.FsRun.FamilyFiles.VisitStatPath.HistKeptF w e sig t x y o

theorem BodyTick.phys {t : Nat} {a d : PlatformState} {o : StepObs}
    (s : BodyTick U w e sig b t a d o) : SlotModel.VisitDescriptor.Fresh.PhysEv w e sig b t a d o := by
  rcases s with s | s
  · exact s.2.plain
  · exact .inl ⟨_,s⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical
