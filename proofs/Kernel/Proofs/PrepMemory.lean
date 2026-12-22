import Kernel.Proofs.PrepMemoryScanStart
import Kernel.Proofs.PrepMemoryScanStep
import Kernel.Proofs.PrepCertPairs
import Kernel.Proofs.PrepMemoryOrderEnd
import Kernel.Proofs.PrepMemoryPci

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m original before : Ram}
variable {device : Hardware} {s : GrubBoot.State} {x : View}

theorem from_scan (hw : valid w) (loader : l.Valid w e m)
    (base : WordAt m 0x20d000 0x100000000) (high : HighBank m) :
    ∃ n, ∀ x, Cursor w l e m 0 x → PrepCert.Cert w l n x (Written w l e m) := by
  obtain ⟨k,scan⟩ := scan_loop (l := l) (i := 0) e hw l.sources.length (Nat.zero_add _)
  obtain ⟨n,pairs⟩ := PrepCert.Pairs.run w l e
  refine ⟨k + (n + indexedCost w l),fun _ start => ?_⟩
  refine (scan start).bind fun y done => ?_
  have pc : y.pc = 0x20aaea := by rw [done.pc,ite_eq_left rfl]
  have data := done.state
  refine (pairs y data.loader data.bank pc done.regs.sp done.regs.bp
    data.table data.slots.count).bind fun z post => ?_
  apply indexed_run hw loader base high post.pc post.sp post.bp
  rw [post.ram]
  exact data.indexed hw

variable [Kernel.Proofs.NetworkConfig]

theorem execute (hw : valid w) (loader : l.Valid w e x.ram)
    (prepare : PrepRam.AtPrepare l before x) (bank : Bank x.ram) (im : Immutable x.ram)
    (seed : e.bootSeed.size = 32) (high : HighBank x.ram)
    (base : WordAt x.ram 0x20d000 0x100000000) :
    ∃ n, PrepCert.Cert w l n x (Written w l e x.ram) := by
  obtain ⟨k,first⟩ := to_scan loader bank im seed prepare.pc prepare.sp prepare.di
    prepare.si prepare.ret.read
  obtain ⟨n,last⟩ := from_scan hw loader base high
  exact ⟨k+n,first.bind last⟩

theorem run (hw : valid w) (he : EnvValid c6iMetalLayout e) (h : l.Valid w e s.cpu.external)
    (prepare : PrepRam.AtPrepare l before (PrepCert.project s.cpu))
    (ready : PrepQuiet.Ready w e l device original s) (pci : s.pci = {})
    (high : Backed s.cpu.external ⟨0x100000000,0x3f00000000⟩)
    (pool : Frame c6iMetalLayout.ramfsPool.contains original s.cpu.external)
    (base : WordAt s.cpu.external 0x20d000 0x100000000) :
    PrepJoin.Stage e device (PrepPlan.Safe w l original) s (fun t =>
      AtPci w l e original s.cpu.external (PrepCert.project t.cpu) ∧
      PrepPci.Ready w e l device original t ∧ t.pci = {}) := by
  obtain ⟨_,cert⟩ := execute hw h prepare ready.bank ready.boundary.code he.2.2.2 high base
  exact Written.toPci cert hw he h ready pci pool

end Kernel.Proofs.Direct.PrepMemory
