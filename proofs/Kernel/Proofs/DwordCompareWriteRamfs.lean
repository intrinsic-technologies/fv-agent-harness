import Kernel.Proofs.DwordCompareWriteFile
import Kernel.Proofs.DwordCompareWriteCopy
import Kernel.Proofs.DwordCompareWriteForms

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {k : Fin 128} {a : Addr}

structure AtWrite (x : View) (k : Fin 128) (a : Addr) (y : View) : Prop where
  pc : y.pc = 0x203470
  sp : y.regs[4] = a
  fetch : memLoad y.ram a 64 = 0x20283e
  ino : y.regs[7] = (ofObj x.ram k.val).setWidth 64
  offset : y.regs[6] = position x.ram k
  buffer : y.regs[2] = kbuf
  size : y.regs[1] = x.regs[3]
  keep : KeepsRegs [1,2,4,6,7] x.regs y.regs
  ram : y.ram = memStore x.ram a 0x20283e#64
  frame : Frame (fun p => ¬ Window a.toNat 8 p) x.ram y.ram
  present : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

def writeEntry (x : View) (k : Fin 128) (a : Addr) : View :=
  let arg := Vector.set x.regs 7 ((ofObj x.ram k.val).setWidth 64)
  let pos := Vector.set arg 6 (position x.ram k)
  let buf := Vector.set pos 2 kbuf
  ⟨0x203470, Vector.set (Vector.set buf 1 x.regs[3]) 4 a, x.flags,
    memStore x.ram a 0x20283e#64⟩

theorem writeArgs (x : View) (k : Fin 128) (area : Area a 8) :
    AtWrite x k a (writeEntry x k a) := by
  simp only [writeEntry]
  refine ⟨rfl,by simp,read_back _ _ _ (by decide) (by decide),by simp,
    by simp,by simp,by simp,?_,rfl,?_,memStore_isSome _ _ _⟩
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,
      Ne.symm keep.2.2.2.2]
  · exact area.store _ (Frame.refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem callWrite (pc : x.pc = 0x202829) (ptr : x.regs[14] = ofileAddr k.val)
    (sp : x.regs[4] = a+8) (area : Area a 8) : Cert 5 x (AtWrite x k a) := by
  refine Cert.weaken (Q := (· = writeEntry x k a)) ?_ (fun y h => h.symm ▸ writeArgs x k area)
  apply Cert.atPc pc
  slot_step ip202829 with [Direct.RandomRun.load32X,ptr]
  · exact ((row k).sub 8 4 (by decide)).mono fun _ => Workspace.input
  slot_step ip20282d with [ptr]
  · exact ((row k).sub 16 8 (by decide)).mono fun _ => Workspace.input
  slot_step ip202831 with []
  slot_step ip202836 with []
  refine Cert.call ip202839 0x203470 0x20283e (by decide) rfl (by decide) rfl ?_ (.done ?_)
  · simpa [View.sp,View.reg,sp,BitVec.add_sub_cancel] using area.inside
  simp [writeEntry,View.sp,View.reg,View.put,sp,BitVec.add_sub_cancel,ofObj,position,kbuf]

def noAdvance (v : Addr) : Bool := v == 0 || v.msb

theorem signedCheck (af : Bool) (v : Addr) :
    condHolds 14 (testSpec af v v) = noAdvance v := by
  change ((v &&& v == 0) || ((v &&& v).msb != false)) = _
  simp [BitVec.and_self,noAdvance]

theorem checkWritten (pc : x.pc = 0x20283e) :
    Cert 2 x (Branch x (if noAdvance x.regs[0] then 0x2028b9 else 0x202843)) := by
  apply Cert.atPc pc
  slot_step ip20283e with []
  refine Cert.jcc ip202841 0x2028b9 0x202843 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,signedCheck]
  rfl

def advanceRam (x : View) (k : Fin 128) :=
  setPosition x.ram k (position x.ram k + x.regs[0])

structure AtExit (x : View) (k : Fin 128) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x2028b9
  regs : y.regs = x.regs
  ram : y.ram = m
  frame : Frame (fun p => ¬ Window ((ofileAddr k.val).toNat+16) 8 p) x.ram y.ram
  present : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

theorem advance (pc : x.pc = 0x202843) (ptr : x.regs[14] = ofileAddr k.val) :
    Cert 2 x (AtExit x k (advanceRam x k)) := by
  apply Cert.atPc pc
  slot_step ip202843 with [addReg64,ptr]
  · exact (row k).sub 16 8 (by decide)
  refine Cert.jump ip202847 0x2028b9 (by decide) (by decide) rfl (.done ?_)
  exact ⟨rfl,rfl,rfl,offsetFrame k _ _,memStore_isSome _ _ _⟩

def afterWrite (x : View) (k : Fin 128) :=
  if noAdvance x.regs[0] then x.ram else advanceRam x k

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
