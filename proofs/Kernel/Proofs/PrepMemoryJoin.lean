import Kernel.Proofs.PrepMemoryPlaced
import Kernel.Proofs.PrepJoinBacking

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {l : Loader} {e tail : PlatformEnv} {s : GrubBoot.State}
variable {original : Ram} {model : PlatformState}

theorem Placed.memory (k : Placed w l e original s.cpu.external) (hw : valid w)
    (back : Backed original ⟨0x100000000,0x3f00000000⟩) (suffix : Suffix e tail s)
    (hb : Booted pin (entryWorld w original s) tail model) :
    Frame (fun p => low p ∨ c6iMetalLayout.ramfsPool.contains p) model.cpu.external s.cpu.external := by
  obtain ⟨d,reset,_,ram⟩ := (entry hb).memory
  have hf : Frame c6iMetalLayout.ramfsPool.contains d.ram original := by
    intro p hp
    have decl := pool_declared (entryWorld w original s) hp
    have resetVal := PrepJoin.reset_value hb.1 reset decl (pool_not_mmio hb.1 hp)
    exact (resetVal.trans (pool_value w s back hp)).symm
  rw [ram,suffix]
  exact k.installed_frame hw hf

end Kernel.Proofs.Direct.PrepMemory
