import Kernel.Proofs.AssemblySliceAdmin
import Kernel.Proofs.BootContinuationFirstTimed
import Kernel.Proofs.RegistryPCWipeInput
import Kernel.Proofs.UserAccessByte
import Kernel.Proofs.AssemblySliceRequest
import Kernel.Proofs.RunGuardRequest
import Kernel.Proofs.RegistryPCStartUser
import Kernel.Proofs.RunNmiPrefix
import Kernel.Proofs.LoaderBoundaryColdByte
import Kernel.Proofs.RoleLoaderFromElf
import Kernel.Proofs.BootContinuationOutput

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open BootPair (Through)
open RunGuardCold (FirstStop)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b start : PlatformState} {s : GrubBoot.State} {i cut : Nat}

def InstalledAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) : Prop :=
  let x := traceWith e sig b i
  (∃ up j y, Installed w e sig b up j y i x) ∧
    Chosen FirstStop w e sig b i x ∧ KeyHandoff.Entry w e sig b i

theorem installedAtFirst (hb : Booted pin w e b) (admin : AdminPath w e sig b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i) : InstalledAt w e sig b i := by
  have plan : Resume.Plan e sig (Tick w e sig b) 0 b
      (fun l c => ∃ up j y, Installed w e sig b up j y l c) := by
    apply (toInstall hb admin).bind
    rintro _ _ ⟨up,j,y,call⟩
    exact call.launch.weaken fun out => ⟨up,j,y,out⟩
  obtain ⟨l,c,path,_,up,j,y,out⟩ := KeyHandoff.before_user plan.toPrefix (b := b) rfl
    covered_zero (fun step => step.kernel) (Nat.zero_le _) first.1
  have key := out.pairedEntry hb
  obtain rfl := key.first.unique first
  obtain rfl := (path.traced (b₀ := b) rfl covered_zero).2.1
  exact ⟨⟨up,j,y,out⟩,out.chosen hb,key⟩

end Kernel.Proofs.Direct.Assembly.Slice
