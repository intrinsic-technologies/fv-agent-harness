import Kernel.Proofs.PrepPciDispatch
import Kernel.Proofs.PrepPciStatus

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {g : Setup} {x : View}

theorem configure (ip : x.pc = 0x20b10b) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x {} (Configured g x.ram) := by
  refine Block.bind (dispatch (g := g) ip sp back) ?_
  rintro y p (fail | ⟨tests,scan,out⟩)
  · exact Block.done fail
  · exact out.finish tests scan

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware} {m : Ram}
variable {s : GrubBoot.State}

theorem run (hw : valid w) (he : EnvValid c6iMetalLayout e) (hc : h.Contract)
    (ready : Ready w e l h m s) (ip : s.cpu.RIP = 0x20ae31) (sp : s.cpu.GPR[4] = 0x123fef0)
    (bp : s.cpu.GPR[5] = 0x123fff0)
    (key : memLoad s.cpu.external 0x123ffa0 64 = bump (bootSecretKeyLen w))
    (ret : memLoad s.cpu.external 0x123fff8 64 = 0x20034b) (pci : s.pci = {}) :
    PrepJoin.Stage e h (PrepPlan.Safe w l m) s (Exit w e l h m s) := by
  let g : Setup := ⟨w,e,l,h,m,he,hc⟩
  refine Block.exit (g := g) ready ret pci ?_
  refine Block.bind (begin_pci (g := g) (x := PrepCert.project s.cpu) ip sp bp ready.back) ?_
  rintro x p ⟨start,rfl⟩
  refine Block.bind (configure (g := g) start.pc start.sp start.kept.back) ?_
  intro y q out
  rw [(key_length hw).1] at key
  exact start.finish out key

end Kernel.Proofs.Direct.PrepPci
