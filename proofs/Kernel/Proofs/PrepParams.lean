import Kernel.Proofs.PrepParamsPrefix
import Kernel.Proofs.PrepParamsExit
import Kernel.Proofs.PrepParamsPreserved
import Kernel.Proofs.PortCodecParse

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {l : Loader} {e : PlatformEnv} {x y z : View}

theorem AtHex.input (s : AtHex l e x y) (size : e.bootSeed.size = 32) :
    HexInput e y.regs[14] y :=
  ⟨s.ip,s.active.held.bank,size,s.digits,rfl,s.active.dst,s.idx⟩

theorem AtHex.decoded (s : AtHex l e x y) (t : HexPost e y z) : Decoded l e x z := by
  have a := s.active
  exact ⟨t.pc,⟨a.held.update t.writes,
    (t.keep 4 (by decide) (by decide)).trans a.sp,
    (t.keep 5 (by decide) (by decide)).trans a.bp,
    (t.keep 3 (by decide) (by decide)).trans a.dst,
    (t.keep 13 (by decide) (by decide)).trans a.other⟩,
    (t.keep 12 (by decide) (by decide)).trans s.epoch,t.seed⟩

theorem run (w : InitialWorld) (l : Loader) (e : PlatformEnv) :
    ∃ n, ∀ x, Entry w l e x → PrepCert.Cert w l n x (Post w l e x) := by
  obtain ⟨n,before⟩ := toHex w l e
  obtain ⟨k,decode⟩ := hexLoop_uniform w l e
  refine ⟨n + (k + 12),?_⟩
  intro x h
  refine (before x h).bind ?_
  intro y s
  exact (decode (s.input h.seed)).bind fun _ t => finish h (s.decoded t)

end Kernel.Proofs.Direct.PrepParams
