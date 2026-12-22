import Kernel.Proofs.DwordCompareWriteSeek
import Kernel.Proofs.DwordCompareWriteRing
import Kernel.Proofs.ColdGuardRngWriteStack

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (Metadata RuntimeTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {s ret : Addr} {x y z u : View} {k : Fin 128}

theorem CopyArea.returnAddr (h : CopyArea s) : (s+72).toNat = s.toNat+72 :=
  addr_sum s 72 (by have := h.hi; omega)

theorem CopyArea.word (h : CopyArea s) : Area (s+72) 8 := by
  have := h.lo
  have := h.hi
  have := h.returnAddr
  exact ⟨by omega,by omega⟩

theorem CopyArea.deep (h : CopyArea s) (lo : 0x1220040 ≤ s.toNat) :
    ColdGuardWrite.Stack (s-64) := by
  have := h.hi
  have eq : (s-64).toNat + 64 = s.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
    omega
  exact ⟨by omega,by omega⟩

theorem deepWord (s : Addr) : s-64+136 = s+72 := by
  rw [show s-64+136 = s-64+(64+72) from rfl,← BitVec.add_assoc,BitVec.sub_add_cancel]

theorem deepTop (s : Addr) : s-64+144 = s+80 := by
  rw [show s-64+144 = s-64+(64+80) from rfl,← BitVec.add_assoc,BitVec.sub_add_cancel]

structure FileEntry (x : View) (i : Fin 16) (s ret : Addr) (k : Fin 128) (u : View) : Prop where
  pc : u.pc = 0x203470
  sp : u.regs[4] = s+72
  fetch : memLoad u.ram (s+72) 64 = 0x20283e
  ino : u.regs[7] = (ofObj x.ram k.val).setWidth 64
  offset : u.regs[6] = filePos x.ram k
  len : u.regs[1] = size x
  buf : u.regs[2] = kbuf
  ptr : u.regs[14] = ofileAddr k.val
  r12 : u.regs[12] = x.regs[12]
  r13 : u.regs[13] = x.regs[13]
  r15 : u.regs[15] = x.regs[15]
  saved : Saved x.regs (s+80) ret u.ram
  present : ∀ p, (peek x.ram p).isSome → (peek u.ram p).isSome
  frame : Frame (fileFrame x s k) x.ram u.ram
  bytes : Direct.UserCopy.Bulk.Bytes false x.ram u.ram i x.regs[2] kbuf (count x.regs[1])
  pos : position u.ram k = filePos x.ram k

theorem Positioned.callFrame (q : Positioned y k (seekRam y.ram k) z)
    (a : AtWrite z k (s+72) u) (area : CopyArea s) :
    Frame (fun p => outsideOffset k p ∧ ¬ Window (s.toNat+72) 8 p) y.ram u.ram := by
  have fr := a.frame
  rw [area.returnAddr] at fr
  exact (q.frame.mono fun _ hp => hp.1).trans (fr.mono fun _ hp => hp.2)

theorem Staged.fileBytes (r : Staged x i s ret (ofileAddr k.val) false y)
    (area : CopyArea s) (fr : Frame (fun p => outsideOffset k p ∧ ¬ Window (s.toNat+72) 8 p)
      y.ram u.ram) :
    Direct.UserCopy.Bulk.Bytes false x.ram u.ram i x.regs[2] kbuf (count x.regs[1]) := by
  intro j hj
  obtain ⟨p,hit,read⟩ := r.bytes j hj
  refine ⟨p,hit,Eq.trans (fr _ ?_) read⟩
  have := countBound x.regs[1]
  have := area.lo
  have := ofileAddr_bounds k.isLt
  change outsideOffset k (kbuf + bump j) ∧ ¬ Window (s.toNat+72) 8 (kbuf + bump j)
  have base : (kbuf + bump j).toNat = 0x629980 + j :=
    PrepCopy.Pipe.buf_nat (by omega)
  unfold outsideOffset Window
  omega

theorem Staged.fileEntry (r : Staged x i s ret (ofileAddr k.val) false y)
    (h : Input i s ret x) (bound : (ofObj x.ram k.val).toNat < 256)
    (q : Positioned y k (seekRam y.ram k) z) (a : AtWrite z k (s+72) u) :
    FileEntry x i s ret k u := by
  have fr := q.callFrame a h.area
  have lowFrame := r.meta h.area
  have inode : ofObj y.ram k.val = ofObj x.ram k.val := rowFrame lowFrame k 8 32 (by decide)
  have pos : position z.ram k = filePos x.ram k := by rw [q.ram,positionSeek lowFrame bound]
  refine ⟨a.pc,a.sp,a.fetch,by rw [a.ino,q.obj,inode],a.offset.trans pos,
    by rw [a.size,q.keep 3 (by decide) (by decide),r.bx],a.buffer,?_,?_,?_,?_,?_,
    fun p hp => a.present p (q.present p (r.held.present p hp)),?_,r.fileBytes h.area fr,?_⟩
  · rw [a.keep 14 (by decide) (by decide),q.keep 14 (by decide) (by decide),r.ptr]
  · rw [a.keep 12 (by decide) (by decide),q.keep 12 (by decide) (by decide),r.held.r12]
  · rw [a.keep 13 (by decide) (by decide),q.keep 13 (by decide) (by decide),r.held.r13]
  · rw [a.keep 15 (by decide) (by decide),q.keep 15 (by decide) (by decide),r.held.r15]
  · apply r.held.saved.frame h.call.area
    apply fr.mono
    intro p hp
    have := h.area.top
    have := h.area.lo
    have := ofileAddr_bounds k.isLt
    unfold Window at hp
    unfold outsideOffset Window
    omega
  · refine (r.frame.mono fun _ hp => hp.1).trans (fr.mono ?_)
    intro p hp
    refine ⟨hp.2,?_⟩
    have := h.area.lower
    have outside := hp.1.1
    unfold spill Window at outside
    unfold Window
    omega
  · refine Eq.trans ?_ pos
    apply a.frame.load
    have := ofileAddr_bounds k.isLt
    have := h.area.word.lo
    exact Inside.plus (k := 16) (by omega) (by omega) (fun _ _ _ => by unfold Window; omega)

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
