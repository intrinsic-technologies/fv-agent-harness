import Kernel.Proofs.NicAdminGetcwdSegTrap
import Kernel.Proofs.RunGuardFreshEndAt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {l l2 : Nat}

theorem EndAt.ofSeg (s : SegEnd w e sig b l h l2 c)
    (pc : (view c).pc = 0x200cae) (sp : (view c).regs[4] = 0x123ff20)
    (bx : (view c).regs[3] = (view h).regs[3]) (r15 : (view c).regs[15] = (view h).regs[15])
    (keep : Frame (fun q => (Inputs q ∧ BodyKeep q) ∨ FsRun.Records q)
      h.cpu.external c.cpu.external) :
    EndAt w e sig b l h l2 c :=
  ⟨s.body,s.ready,s.kernel,s.kept,s.data,s.backing,s.tables,s.memory,s.prior,s.mx,pc,sp,bx,r15,
    keep.mono fun _ hq => .inl hq,fun rt => rt.frame (keep.mono fun _ hq => .inr hq),
    FsRun.TableBytes.channels (keep.mono fun _ hq => .inr (FsRun.TableBytes.records hq))⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh
