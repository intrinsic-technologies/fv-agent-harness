import Kernel.Proofs.HighCertPublic
import Kernel.Proofs.UserImageRunSubpage
import Kernel.Proofs.UserRunFrame

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap Kernel.Spec.World
open HighCert (PublicTrack)
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {world : InitialWorld} {D : Addr → Prop}

theorem journal_protects (hw : valid world) (d : Fin 16) :
    HighCert.Protects world (journal d) :=
  fun _ _ hit fixed => (UserRun.fixed_away (i := d) hw fixed).1 hit

variable {s d : Fin 16} {x y : View} {ret a b : Addr}

end Kernel.Proofs.Direct.UserImage
