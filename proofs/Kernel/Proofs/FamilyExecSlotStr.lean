import Kernel.Proofs.FamilyExecPreStrPlan
import Kernel.Proofs.FamilyPathsResolveCallerSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {i : Fin 16}

theorem strPlanS {x : View} {ret L : Addr} (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e b) (seg : KernelState b)
    (same : HighCert.Matches (fun _ => False) x (view b))
    (stable : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (c : UserCopy.Str.Caller i 0x123fe60 ret x) (slot : i ≠ 0)
    (dst : x.regs[6] = L + 0x210b20) (room : x.regs[1] = 0x1000 - L) (len : L.toNat ≤ 0x1000) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (FsRun.Resolve.CopyTickS w e sig) n k b
      (fun _ => HighCert.KernelResult (fun _ => False) w e b
        (Direct.UserCopy.Str.Post i 0x123fe60 ret x)) := by
  obtain ⟨n,pos,cert⟩ := StackCopy.UserCopy.Str.copyTameS (w := w) (C := True)
    (K := StackCopy.PhysKeep) (D := fun _ => False) (J := fun _ _ => False) c (fun _ => slot)
    (fun _ h hs => StackCopy.PhysKeep.stack_off hs h) (str_away dst room len)
  exact ⟨n,pos,FsRun.Resolve.copyFollowS (k := k) handler ready seg same stable cert⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
