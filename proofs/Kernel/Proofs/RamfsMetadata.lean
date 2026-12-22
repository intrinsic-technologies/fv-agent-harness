import Kernel.Proofs.RamfsMetadataBlocks
import Kernel.Proofs.RamfsMetadataNames
import Kernel.Proofs.RegistryEmpty

namespace Kernel.Proofs.Direct.Ramfs
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {m : Ram} {w : InitialWorld}

theorem KeyNode.mode (h : KeyNode m) : inoMode m 2 = 0x8100 :=
  SecretNode.dword h.modeUid 0 0x8100 (by decide) (by decide +kernel)

theorem KeyNode.uid (h : KeyNode m) : inoUid m 2 = 0 :=
  SecretNode.dword h.modeUid 4 0 (by decide) (by decide +kernel)

theorem Installed.protectKey (h : Installed (bootSecretKeyLen w) m) (hw : valid w)
    (empty : Kernel.Proofs.Registry.EmptyFiles m) : FsRun.Protected w m := by
  refine ⟨FsRun.keyPages_bound hw,h.root.uid,h.root.mode,h.secret.id,h.secret.uid,
    h.secret.mode,h.secret.parent,h.secret.nlink,h.secret.packed,h.key.id,h.key.uid,
    h.key.mode,h.key.parent,h.key.nlink,h.size,h.key.packed,h.keyBlock,?_,?_,?_⟩
  · intro b hb
    have used := FsRun.reserved_boot hw h.maps b hb
    rw [Allocation.bitmap_addr] at used
    exact used
  · intro i j hi other hj
    exact .inl (h.holes i j hi other hj)
  · rintro k hk ⟨kind,_⟩
    have initial : ofKind m k = 0 := empty.kind ⟨k,hk⟩
    exact (by decide : (0 : BitVec 32) ≠ 1) (initial.symm.trans kind)

theorem Installed.bootState {w : InitialWorld} {m : Ram}
    (h : Installed (bootSecretKeyLen w) m) (hw : valid w)
    (empty : Kernel.Proofs.Registry.EmptyFiles m)
    (pool : memLoad m 0x20d000 64 = 0x100000000) : FsRun.BootState w m :=
  ⟨h.filesystem (key_length hw).2.1,h.protectKey hw empty,h.published,pool⟩

end Kernel.Proofs.Direct.Ramfs
