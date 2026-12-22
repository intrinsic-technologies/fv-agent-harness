import Kernel.Proofs.DwordCompareWriteFileCall

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (Metadata RuntimeTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {i : Fin 16} {s ret : Addr} {x y : View} {k : Fin 128}

structure Source (w : InitialWorld) (i : Fin 16) (s ret : Addr) (x : View) : Prop
    extends Input i s ret x where
  deep : 0x1220040 ≤ s.toNat
  tables : RuntimeTables w x.ram
  layout : ColdGuardWrite.LayoutWord x.ram
  pool : Direct.HighCopy.PoolBacked x.ram

theorem FileEntry.meta (h : FileEntry x i s ret k y) (area : CopyArea s) :
    Frame Metadata x.ram y.ram :=
  h.frame.mono fun _ hp =>
    ⟨area.meta x (Direct.FsRun.TableBytes.records (.inl hp)).2,outsideOffset.tables k (.inl hp)⟩

theorem FileEntry.tables (h : FileEntry x i s ret k y) (src : Source w i s ret x) :
    RuntimeTables w y.ram :=
  fileFrame.tables src.area src.tables h.frame h.present

theorem FileEntry.layout (h : FileEntry x i s ret k y) (src : Source w i s ret x) :
    ColdGuardWrite.LayoutWord y.ram :=
  fileFrame.layout src.area src.layout h.frame

theorem FileEntry.pool (h : FileEntry x i s ret k y) (src : Source w i s ret x) :
    Direct.HighCopy.PoolBacked y.ram :=
  src.pool.keep h.present

theorem FileEntry.backed (h : FileEntry x i s ret k y) (src : Source w i s ret x) :
    Direct.Present y.ram :=
  fun p hp => h.present p (src.present p hp)

theorem FileEntry.index (h : FileEntry x i s ret k y) :
    y.regs[7].setWidth 32 = BitVec.ofNat 32 (ofObj x.ram k.val).toNat := by
  simp [h.ino]

theorem FileEntry.caller (h : FileEntry x i s ret k y) (src : Source w i s ret x) :
    ColdGuardWrite.Stack (s-64) ∧ y.regs[4] = s-64+136 ∧
    memLoad y.ram (s-64+136) 64 = 0x20283e ∧ y.regs[1].toNat ≤ 4096 := by
  rw [deepWord,h.len]
  exact ⟨src.area.deep src.deep,h.sp,h.fetch,sizeBound x⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
