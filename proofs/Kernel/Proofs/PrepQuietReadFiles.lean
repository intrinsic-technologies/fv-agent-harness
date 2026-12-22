import Kernel.Proofs.PrepQuietReadCost
import Kernel.Proofs.PrepQuietReadKernel
import Kernel.Proofs.FsRunEnds
import Kernel.Proofs.FsRunHandoff
import Kernel.Proofs.FsRunReadSource

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Spec.World
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
local notation "lm" => KernelLinkMap.pinned

structure Files (w : InitialWorld) (m : Ram) : Prop where
  boot : Direct.FsRun.BootState w m
  pool : Direct.HighCopy.PoolBacked m
  tables : FdTables m
  balance : Direct.FsRun.Balanced m
  ends : Direct.FsRun.Ends m

def inode (m : Ram) (j : Fin 128) := (object m j).toNat
def records (p : Addr) := p.toNat < 0x629980

variable {w : InitialWorld} {m r : Ram} {i : Fin 16} {d : Fin 32} {j : Fin 128}
  {x y : View} {k : Nat}

theorem Files.inode_source (fs : Files w x.ram)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1) (kind : tag x.ram j = 1) :
    FsRun.Read.Source w x (inode x.ram j) := by
  have read : slotNumber x.ram i d = j.val+1 := by
    rw [Linked.slotNumber_eq,Direct.FsRun.linked_slot]
    exact slot
  exact FsRun.Read.Source.descriptor fs.boot fs.pool fs.tables fs.balance i d read
    (by omega) kind rfl

theorem record_field (fr : Frame records m r) (j : Fin 128)
    (off bits : Nat) (fit : off + bits/8 ≤ 24) :
    memLoad r (openFileAddr lm j.val + bump off) bits =
    memLoad m (openFileAddr lm j.val + bump off) bits := by
  have addr := Direct.FsRecovery.reference_nat j.isLt
  refine fr.load (Inside.plus (by omega) (by omega) ?_)
  intro a lo hi
  unfold records
  omega

theorem record_metadata (fr : Frame records m r) : Frame Direct.FsRun.Metadata m r := by
  refine fr.mono ?_
  intro p hp
  unfold Direct.FsRun.Metadata Window at hp
  unfold records
  omega

theorem record_agree (fr : Frame records m r) : MetaAgree m r :=
  MetaAgree.of_agreeOn (Direct.FsRun.metadata_agreement (record_metadata fr))
    (by simp [ramfsInvSupport])

theorem source_after (src : FsRun.Read.Source w x k) (fr : Frame records x.ram y.ram)
    (keep : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome) :
    FsRun.Read.Source w y k := by
  have md := record_metadata fr
  have agree := Direct.FsRun.metadata_agreement md
  refine ⟨src.bound,src.ordinary,src.fs.of_agreeOn agree,
    Direct.FsRun.protected_after_files src.key agree ?_,
    fun p hp => keep p (src.pool p hp),?_⟩
  · intro j hj
    have kind : ofKind y.ram j = ofKind x.ram j := record_field fr ⟨j,hj⟩ 4 32 (by decide)
    have obj : ofObj y.ram j = ofObj x.ram j := record_field fr ⟨j,hj⟩ 8 32 (by decide)
    rw [kind,obj]
    exact src.key.no_fd j hj
  · have a : Inside Direct.FsRun.Metadata 0x20d000 8 :=
      ⟨by decide,by decide,fun _ lo hi => .inl ⟨lo,hi⟩⟩
    exact (md.load (n := 64) a).trans src.base

end Kernel.Proofs.Direct.SlotModel.SysRead
