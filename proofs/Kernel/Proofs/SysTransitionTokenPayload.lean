import Kernel.Proofs.SysTransitionTokenRun
import Kernel.Proofs.ProcessFilesKey
import Kernel.Proofs.FsRunDirectory

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.PageTable
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Elf Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {m : Ram}

/-- Only the byte count, page tables and current file contents are needed to
identify the result of a successful read at the service boundary. -/
structure Available (m : Ram) (data : ByteArray) : Prop where
  count : (size m).toNat = data.size
  tree : UserState.Tree m 0
  bytes : ∀ j, j < data.size → peek m (0x100000000 + bump j) = some (baByte data j)

theorem Available.boot [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv}
    {b : PlatformState} (hb : Booted pin w e b) (fs : Direct.FsRun.BootState w m)
    (intact : ∀ p, w.inPayload 3 p → peek m p = peek b.cpu.external p)
    (fit : (w.payload 3).size ≤ 1024) (tree : UserState.Tree m 0) : Available m (w.payload 3) := by
  have count := (key_length (w := w) hb.1).1
  refine ⟨?_,tree,?_⟩
  · change (KernelObjects.Ramfs.inoSize m 2).toNat = _
    rw [fs.key.key_size,bump,addr_nat (by omega),count]
  · intro j lt
    have pa : (0x100000000 + bump j).toNat = 0x100000000 + j :=
      addr_sum _ _ (by change 0x100000000 + j < _; omega)
    have key := (payload_iff (w := w) hb.1 3 (0x100000000 + bump j)).mpr ⟨rfl,by omega,by omega⟩
    exact (intact _ key).trans (ProcessFiles.bootByte hb j (by omega))

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
