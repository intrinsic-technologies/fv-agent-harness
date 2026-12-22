import Kernel.Proofs.FsRunIsolation
import Kernel.Proofs.KernelObjects.Ramfs.Stores

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def WorkIndex (m : Ram) := memLoad m 0x4292f0 32 = 3

structure BootState (w : InitialWorld) (m : Ram) : Prop where
  fs : RamfsInv poolWords m
  key : Protected w m
  work : WorkIndex m
  pool : poolBase m = 0x100000000

variable {w : InitialWorld} {m r : Ram} {i : Nat} {x : View}

theorem WorkIndex.frame (h : WorkIndex m) (fr : Frame (Window 0x4292f0 4) m r) :
    WorkIndex r := by
  have a : Inside (Window 0x4292f0 4) 0x4292f0 4 :=
    ⟨by decide,by decide,fun _ l u => ⟨l,u⟩⟩
  exact (fr.load (n := 32) a).trans h

theorem BootState.refs (h : BootState w m) (hi : i < 256) (v : BitVec 32) :
    BootState w (memStore m (inodeAddr i+32) v) := by
  have addr : (inodeAddr i+32).toNat = (inodeAddr i).toNat+32 :=
    fieldAddr_toNat hi (c := 32) (by decide)
  have bounds := inodeAddr_bounds hi
  refine ⟨h.fs.store_hdr hi v addr (by decide) (.inr (.inr (by decide))),
    h.key.store_hdr hi v addr (by decide) (.inr (.inl (by decide))),?_,?_⟩
  · unfold WorkIndex
    have bound : (0x4292f0 : Addr).toNat = 0x4292f0 := rfl
    rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact h.work
  · unfold poolBase
    have base : (2150400 : Addr).toNat = 2150400 := rfl
    rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact h.pool

theorem BootState.root (h : BootState w m) (v : BitVec 32) :
    BootState w (memStore m 0x222b00 v) :=
  h.refs (i := 0) (by decide) v

theorem BootState.directory (h : BootState w m) (root work : BitVec 32) :
    BootState w (memStore (memStore (memStore m 0x222b00 root) 0x228c38 work)
      0x20d874 3#32) := by
  let r := memStore (memStore m 0x222b00 root) 0x228c38 work
  have state : BootState w r := (h.root root).refs (i := 3) (by decide) work
  refine ⟨state.fs.store_low _ (by decide),state.key.store_low _ (by decide),?_,?_⟩
  · unfold WorkIndex
    rw [read_past _ _ _ _ _ (by decide)]
    exact state.work
  · unfold poolBase
    rw [read_past _ _ _ _ _ (by decide)]
    exact state.pool

end Kernel.Proofs.Direct.FsRun
