import Kernel.Proofs.PrepMemoryScanNext
import Kernel.Proofs.PrepCertScanBridge
import Kernel.Proofs.PrepMap
import Kernel.Proofs.PrepParams

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y z : View} {m : Ram}

theorem scan_start (post : PrepMap.Post l m x) (parsed : PrepParams.Post w l e x y) :
    PrepCert.Cert w l 20 y (Cursor w l e m 0) := by
  refine (PrepCert.ScanSetup.fromParams parsed post.count post.info post.infoSpan post.mapSpan
    post.modsSpan post.cmdSpan post.ret).present.weaken ?_
  rintro z ⟨⟨p,decode,ret⟩,present⟩
  have cnt := PrepMap.count parsed.valid
  have frame : Frame PrepMap.OutsideStack y.ram z.ram := by
    apply p.frame.mono
    intro q hp
    unfold PrepMap.OutsideStack Window at hp
    unfold Outside
    omega
  refine ⟨?_,⟨p.sp,p.bp,p.cx,p.dx,p.r12,p.r15,p.si⟩,
    PrepMap.valid_stack parsed.valid frame,fun q hq => present q (parsed.bank q hq),
    (post.off.trans parsed.off).trans (p.frame.mono ?_),
    ⟨p.count,p.mods,p.bytes⟩,p.scanned,decode,ret⟩
  · rw [ite_eq_right (show 0 ≠ l.sources.length by omega)]
    exact p.pc
  · intro q hp
    unfold OffStack Outside at hp
    unfold Outside
    omega

theorem to_scan (h : l.Valid w e x.ram) (bank : Bank x.ram) (im : Immutable x.ram)
    (seed : e.bootSeed.size = 32) (ip : x.pc = 0x20a4d0) (sp : x.regs[4] = 0x123fff8)
    (di : x.regs[7] = 0x2badb002) (si : x.regs[6] = l.info)
    (ret : memLoad x.ram 0x123fff8 64 = 0x20034b) :
    ∃ n, PrepCert.Cert w l n x (Cursor w l e x.ram 0) := by
  obtain ⟨k,first⟩ := PrepMap.fromPrepare h bank ip sp di si ret
  obtain ⟨n,parse⟩ := PrepParams.run w l e
  refine ⟨k + (n + 20),first.bind fun y post => ?_⟩
  exact (parse y (post.entry h im seed)).bind fun _ parsed => scan_start post parsed

end Kernel.Proofs.Direct.PrepMemory
