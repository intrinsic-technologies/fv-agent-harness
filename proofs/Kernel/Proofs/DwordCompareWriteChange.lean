import Kernel.Proofs.ColdGuardRngWriteOutside
import Kernel.Proofs.DwordCompareWriteChoice

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (RuntimeTables SameChannels)
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {i : Fin 16} {s ret v p : Addr} {x y z u : View}
  {k : Fin 128} {m r : Ram} {j : Nat}

def fileIndex (x : View) (k : Fin 128) := (ofObj x.ram k.val).toNat

theorem FileEntry.state (h : FileEntry x i s ret k y) (src : Source w i s ret x) :
    ColdGuardWrite.State w y.ram :=
  ⟨(h.tables src).boot,h.layout src,h.pool src,h.backed src⟩

theorem FileEntry.channels (h : FileEntry x i s ret k y) (area : CopyArea s) :
    SameChannels x.ram y.ram :=
  Direct.FsRun.TableBytes.channels (h.frame.mono fun _ hp =>
    ⟨area.meta x (Direct.FsRun.TableBytes.records hp).2,outsideOffset.tables k hp⟩)

theorem CopyArea.deepBase (area : CopyArea s) (deep : 0x1220040 ≤ s.toNat) :
    (s-64).toNat + 64 = s.toNat := by
  have := area.lo
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp
  omega

theorem exitRetained (src : Source w i s ret x) (hi : j < 256)
    (h : ColdGuardWrite.Changed w (s-64) j m r) : Frame (retained s k) m r := by
  have stack := src.area.deep src.deep
  apply h.frame.mono
  rintro a (slot|offset)
  · have := src.call.area.hi
    have := src.area.top
    have := src.area.deepBase src.deep
    have := src.deep
    apply ColdGuardWrite.outside.stack hi <;> unfold Window at * <;> omega
  apply ColdGuardWrite.outside.ofile stack hi k
  unfold Window at *
  omega

theorem changeTables (inv : RuntimeTables w m) (st : ColdGuardWrite.Stack s)
    (hi : j < 256) (dir : j ≠ 3) (h : ColdGuardWrite.Changed w s j m r)
    (state : ColdGuardWrite.State w r) :
    RuntimeTables w r ∧ SameChannels m r := by
  have fr : Frame Pipe.tableByte m r :=
    h.frame.mono fun _ ha => ColdGuardWrite.outside.low st hi ha.2
  have rows (p : Fin 16) : Pipe.FixedRows p m r := fr.mono fun _ ha => ha.1
  have directory : Frame (Window 0x228c18 32) m r := by
    apply h.frame.mono
    intro a ha
    have := st.lo
    unfold Window at ha
    unfold ColdGuardWrite.outside ColdGuardWrite.offPool HighCopy.PoolLog Window
    rw [inodeAddr_toNat hi]
    omega
  have fd := (rows 0).tables inv.files h.keep (by
    intro used
    obtain ⟨head,count⟩ := (rows 1).other 0 (by decide)
    rw [head,count]
    have b := inv.files.pipes 0 used
    rw [Pipe.header_read] at b
    exact ⟨b.1,b.2.1⟩)
  exact ⟨⟨state.boot,inv.dir.frame directory,fd,(rows 0).balanced inv.balanced,
    (rows 0).ends inv.ends⟩,(rows 0).same⟩

def fileOutside (w : InitialWorld) (x : View) (s : Addr) (k : Fin 128) (a : Addr) :=
  fileFrame x s k a ∧ ColdGuardWrite.outside w (s-64) (fileIndex x k) a

structure Written (w : InitialWorld) (x : View) (i : Fin 16) (s ret : Addr)
    (k : Fin 128) (v : Addr) (u : View) : Prop where
  reg : Regular x i k
  out : ABI x (s+80) ret v u
  pos : position u.ram k = finalPos x k v
  frame : Frame (fileOutside w x s k) x.ram u.ram
  tables : RuntimeTables w u.ram
  channels : SameChannels x.ram u.ram

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
