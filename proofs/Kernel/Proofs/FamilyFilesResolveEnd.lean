import Kernel.Proofs.FamilyFilesResolveTicks
import Kernel.Proofs.FamilyPathsResolveTyped
import Kernel.Proofs.NicAdminGetcwdSegEnd
import Kernel.Proofs.RunGuardFreshTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd TickOf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a c : PlatformState} {k l n : Nat} {s ret : Addr} {B : Check} {R : Resume.Post}

theorem resolveSegEnd (base : PlatformState) (hw : valid w) (hm : restricted w a.cpu.external)
    (result : Resolve.CallResult w e sig k a s ret l c) : SegEnd w e sig base k a l c := by
  obtain ⟨j,b,copy,walk⟩ := result.route
  have trace := copy.map (Q := HighCert.KernelTrace (fun _ => False) (fun _ _ => False) w e sig)
    fun _ _ _ _ _ hit => hit.1.1
  have steps := walk.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.kernel
  have tables := (HighCert.KernelTrace.tables trace).trans (UserRun.TableFrame.block steps)
  have front : Direct.HighCert.Backing a.cpu.external b.cpu.external :=
    trace.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev _ hit p hp => hit.trace.present (prev p hp)
  have back : Direct.HighCert.Backing a.cpu.external c.cpu.external :=
    steps.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) front
      fun _ _ _ _ prev edge hit p hp => HighCert.replayPresent edge hit.replays p (prev p hp)
  refine ⟨resolveTicks base hw hm copy walk,result.ready,result.kernel,result.kept,result.data,
    back,tables,?_,?_,?_⟩
  · intro old
    exact ⟨old.holes.slot result.kept.tables,old.installed.frame tables.fields,
      fun p hp => back p (old.trap p hp),fun p hp => back p (old.nmi p hp),
      fun t p hp => back p (old.slots t p hp)⟩
  · intro old
    have prior := trace.fold (UserRun.Prior sig) old fun _ _ _ _ _ _ hit => hit.prior
    exact prior.block steps
  · intro old
    have mx := Trap.MxKeeps.along copy (fun hit => hit.1.2.2.2) old
    exact Trap.MxKeeps.along walk (fun hit => .ofEq hit.1.mxcsr) mx

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
