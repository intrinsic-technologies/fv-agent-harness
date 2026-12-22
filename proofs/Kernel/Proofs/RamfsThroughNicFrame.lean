import Kernel.Proofs.RamfsInstalledFrame
import Kernel.Proofs.RamfsCaller
import Kernel.Proofs.RamfsMetadata
import Kernel.Proofs.RegistryNicFrame

namespace Kernel.Proofs.Direct.Ramfs
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Ready (w : InitialWorld) (m : Ram) : Prop where
  installed : Installed (bootSecretKeyLen w) m
  empty : Kernel.Proofs.Registry.EmptyFiles m
  free : Kernel.Proofs.Registry.FreeSlots m
  pool : memLoad m 0x20d000 64 = 0x100000000

variable {w : InitialWorld} {m n : Ram} {len k : Nat} {p : Addr}
  {e : PlatformEnv} {sig : SignalSchedule} {a b c : PlatformState}

theorem Ready.ofPaging [Kernel.Proofs.NetworkConfig] (hb : Booted pin w e b) (q : Paging.Returned e sig b k a)
    (actual : Actual (bootSecretKeyLen w) (view a) c) : Ready w c.cpu.external :=
  ⟨actual.installed,actual.empty (empty_ofPaging hb q),actual.free (free_ofPaging hb q),
    actual.pool (pool_ofPaging hb q)⟩

def readyBytes (p : Addr) : Prop :=
  metadata p ∨ Registry.fileBytes p ∨ Registry.freeBytes p ∨ Window 0x20d000 8 p

theorem readyBelow (hp : readyBytes p) : p.toNat < 0x62a9c0 := by
  rcases hp with data | files | free | pool
  · unfold metadata Allocation.Region Window at data
    omega
  · have := Registry.file_bounds files
    omega
  · have := Registry.free_bounds free
    omega
  · unfold Window at pool
    omega

theorem Ready.frame (h : Ready w m) (fr : Frame readyBytes m n) : Ready w n := by
  refine ⟨h.installed.frame (fr.mono fun _ hp => .inl hp),
    h.empty.frame (fr.mono fun _ hp => .inr (.inl hp)),
    h.free.frame (fr.mono fun _ hp => .inr (.inr (.inl hp))),
    (fr.load (n := 64) ?_).trans h.pool⟩
  exact ⟨by decide,by decide,fun _ lo hi => .inr (.inr (.inr ⟨lo,hi⟩))⟩

theorem Ready.nic (h : Ready w m) (hw : valid w)
    (fr : Frame (Kernel.Proofs.Registry.nicFixed w) m n) : Ready w n :=
  h.frame (fr.mono fun _ hp => Registry.nic_fixed_below hw (readyBelow hp))

theorem Ready.fs (h : Ready w m) (hw : valid w) : FsRun.BootState w m :=
  h.installed.bootState hw h.empty h.pool

theorem Ready.works (h : Ready w m) :
    inoId m 3 = 4 ∧ inoMode m 3 &&& 0xf000 = 0x4000 ∧ inoUid m 3 = 2 ∧
    inoParent m 3 = 0 ∧ inoNlink m 3 = 1 := by
  have work := h.installed.work
  have mode : inoMode m 3 = 0x41ed :=
    SecretNode.dword work.modeUid 0 0x41ed (by decide) (by decide +kernel)
  refine ⟨work.id,?_,?_,work.parent,?_⟩
  · rw [mode]
    decide
  · exact SecretNode.dword work.modeUid 4 2 (by decide) (by decide +kernel)
  · exact SecretNode.dword work.links 4 1 (by decide) (by decide +kernel)

end Kernel.Proofs.Direct.Ramfs
