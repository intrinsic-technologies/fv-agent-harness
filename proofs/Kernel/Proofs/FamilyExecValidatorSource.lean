import Kernel.Proofs.FamilyExecPreSource
import Kernel.Proofs.AssemblyExecLookupPlan
import Kernel.Proofs.ColdGuardPagingNicFiles
import Kernel.Proofs.FsRunReadLoop
import Kernel.Proofs.KernelTables.ImageElf

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {rs : Direct.ProcessRun.Regs} {m r : Ram} {n : Nat} {z : View}

theorem tableBytes_preKept {p : Addr} (hp : Direct.FsRun.TableBytes p) : PreKept p := by
  refine ⟨Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp),?_⟩
  unfold ExecPreScratch Window
  unfold Direct.FsRun.TableBytes Direct.FsRun.Metadata Window at hp
  rcases hp with (h | h) | ⟨i,h⟩ | ⟨j,h⟩ | ⟨q,h⟩
  · omega
  · omega
  · have := i.isLt
    omega
  · have := j.isLt
    omega
  · have := q.isLt
    omega

theorem validatorTables (kept : Frame PreKept (Direct.ProcessRun.execStack rs m) r)
    (h : AtValidate rs r n z) : Frame Direct.FsRun.TableBytes m z.ram := by
  have low (p : Addr) (hp : Direct.FsRun.TableBytes p) : p.toNat < 0x629300 := by
    unfold Direct.FsRun.TableBytes Direct.FsRun.Metadata Window at hp
    rcases hp with (h | h) | ⟨i,h⟩ | ⟨j,h⟩ | ⟨q,h⟩
    · omega
    · omega
    · have := i.isLt
      omega
    · have := j.isLt
      omega
    · have := q.isLt
      omega
  refine ((Direct.ProcessRun.execStack_frame rs m).mono fun p hp => ?_).trans
    ((kept.mono fun p hp => tableBytes_preKept hp).trans (h.frame.mono fun p hp => ?_))
  · have := low p hp
    unfold Window
    omega
  · have := low p hp
    unfold Window
    omega

theorem validatorSource (hw : valid w) (tabs : Direct.FsRun.RuntimeTables w m)
    (pool : Direct.HighCopy.PoolBacked z.ram)
    (kept : Frame PreKept (Direct.ProcessRun.execStack rs m) r)
    (small : n < 256) (other : n ≠ 2) (h : AtValidate rs r n z) :
    (∀ y : View, y.ram = z.ram → SlotModel.FsRun.Read.Source w y n) ∧
      KernelObjects.ElfLoader.elfSrcSize z.ram 0x123fec0 = KernelObjects.Ramfs.inoSize z.ram n := by
  have _ := hw
  have boot := Direct.FsRun.BootState.tableBytes tabs.boot (validatorTables kept h)
  refine ⟨fun y hy => ⟨small,other,?_,?_,?_,?_⟩,?_⟩
  · rw [hy]
    exact boot.fs
  · rw [hy]
    exact boot.key
  · rw [hy]
    exact pool
  · rw [hy]
    exact boot.pool
  have ad : KernelObjects.Ramfs.inodeAddr n + 8 = BitVec.ofNat 64 (0x2068*n) + 0x222ae8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [inode_addr small]
    unfold KernelObjects.Ramfs.inodeAddr
    simp [BitVec.toNat_add]
    omega
  have ins : Inside (fun q => ¬ Window 0x123fe98 0x40 q) (BitVec.ofNat 64 (0x2068*n) + 0x222ae8#64) (64/8) := by
    have := inode_addr small
    refine ⟨by omega,by omega,fun p l u => ?_⟩
    unfold Window
    omega
  unfold KernelObjects.ElfLoader.elfSrcSize KernelObjects.Ramfs.inoSize
  rw [show (0x123fec0 : BitVec 64) + 16 = 0x123fed0 from rfl,h.data,ad,h.frame.load ins]
  rfl

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
