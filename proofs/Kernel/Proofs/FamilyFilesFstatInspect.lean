import Kernel.Proofs.FamilyFilesFstatInode

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf SegEnd)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def FstatBuffer (rs : Direct.ProcessRun.Regs) (m : Ram) (x : View) :=
  Copy32 rs[7] rs[2] rs[7] 0x202cac x ∧ Frame copy32Keep (fstatStack rs m) x.ram

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b c : PlatformState} {i : Fin 16} {k : Nat} {rs : Direct.ProcessRun.Regs}
    {m : Ram} {x y : View} {n : BitVec 16}

theorem FstatBuilt.call (a : FstatBuilt rs m x) : Framed.Proof 4 x (FstatBuffer rs m) := by
  apply a.1.call.weaken
  rintro z ⟨args,fr⟩
  refine ⟨args,a.2.trans (fr.mono ?_)⟩
  rintro p ⟨inp,out⟩
  refine ⟨inp,?_⟩
  unfold Window at *
  omega

theorem FstatBuffer.transfer (a : FstatBuffer rs m x) (mt : Matches x y) : FstatBuffer rs m y :=
  ⟨a.1.transfer mt,a.2.trans (mt.mem.mono fun _ hp => hp.1)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
