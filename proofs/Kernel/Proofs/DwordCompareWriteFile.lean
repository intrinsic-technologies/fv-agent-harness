import Kernel.Proofs.DwordCompareWritePipe
import Kernel.Proofs.FsRecoverySlotInode

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {k : Fin 128}

theorem row (k : Fin 128) : Inside Workspace (ofileAddr k.val) 24 := by
  have := ofileAddr_bounds k.isLt
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

def accessBits (m : Ram) (k : Fin 128) : BitVec 8 :=
  memLoad m (ofileAddr k.val + 12) 8 &&& 3

def appendFlag (m : Ram) (k : Fin 128) : BitVec 8 :=
  memLoad m (ofileAddr k.val + 13) 8 &&& 4

def position (m : Ram) (k : Fin 128) : Addr := memLoad m (ofileAddr k.val + 16) 64
def setPosition (m : Ram) (k : Fin 128) (v : Addr) := memStore m (ofileAddr k.val + 16) v

theorem flagZero (af : Bool) (v b : BitVec 8) :
    condHolds 4 (testSpec af v b) = (v &&& b == 0) := rfl

theorem checkMode (pc : x.pc = 0x2027e1) (ptr : x.regs[14] = ofileAddr k.val) :
    Cert 2 x (Branch x (if accessBits x.ram k = 0 then 0x2028b9 else 0x2027ec)) := by
  apply Cert.atPc pc
  slot_step ip2027e1 with [Direct.FsRecovery.Form16.test8,ptr]
  · exact ((row k).sub 12 1 (by decide)).mono fun _ => Workspace.input
  refine Cert.jcc32 ip2027e6 0x2028b9 0x2027ec (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,flagZero,beq_iff_eq]
  rfl

theorem checkAppend (pc : x.pc = 0x20280c) (ptr : x.regs[14] = ofileAddr k.val) :
    Cert 2 x (Branch x (if appendFlag x.ram k = 0 then 0x202829 else 0x202813)) := by
  apply Cert.atPc pc
  slot_step ip20280c with [Direct.FsRecovery.Form16.test8,ptr]
  · exact ((row k).sub 13 1 (by decide)).mono fun _ => Workspace.input
  refine Cert.jcc ip202811 0x202829 0x202813 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,flagZero,beq_iff_eq]
  rfl

theorem offsetFrame (k : Fin 128) (m : Ram) (v : Addr) :
    Frame (fun p => ¬ Window ((ofileAddr k.val).toNat + 16) 8 p) m (setPosition m k v) := by
  have := ofileAddr_bounds k.isLt
  have off : (ofileAddr k.val + 16).toNat = (ofileAddr k.val).toNat + 16 :=
    addr_sum _ 16 (by omega)
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp l u
  exact hp ⟨by omega,by omega⟩

theorem positionSet (m : Ram) (k : Fin 128) (v : Addr) :
    position (setPosition m k v) k = v := read_back _ _ _ (by decide) (by decide)

theorem objectKept (m : Ram) (k : Fin 128) (v : Addr) :
    ofObj (setPosition m k v) k.val = ofObj m k.val := by
  have := ofileAddr_bounds k.isLt
  have off : (ofileAddr k.val + 16).toNat = (ofileAddr k.val).toNat + 16 :=
    addr_sum _ 16 (by omega)
  have obj : (ofileAddr k.val + 8).toNat = (ofileAddr k.val).toNat + 8 :=
    addr_sum _ 8 (by omega)
  exact read_past _ _ _ _ _ (by unfold Separate; omega)

def sizeNow (m : Ram) (k : Fin 128) := inoSize m (ofObj m k.val).toNat

structure Positioned (x : View) (k : Fin 128) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x202829
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = m
  obj : ofObj y.ram k.val = ofObj x.ram k.val
  present : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome
  frame : Frame (fun p => ¬ Window ((ofileAddr k.val).toNat+16) 8 p) x.ram y.ram

theorem sizeAddress (v : BitVec 32) :
    v.setWidth 64 * 8296#64 + 0x222ae8#64 = inodeAddr v.toNat + 8#64 := by
  change v.setWidth 64 * 8296 + 0x222ae8#64 = _
  rw [zext_scale]
  exact size_addr _

theorem seekEnd (pc : x.pc = 0x202813) (ptr : x.regs[14] = ofileAddr k.val)
    (bound : (ofObj x.ram k.val).toNat < 256) :
    Cert 4 x (Positioned x k (setPosition x.ram k (sizeNow x.ram k))) := by
  apply Cert.atPc pc
  slot_step ip202813 with [Direct.RandomRun.load32X,ptr]
  · exact ((row k).sub 8 4 (by decide)).mono fun _ => Workspace.input
  slot_step ip202817 with [sizeAddress]
  slot_step ip20281e with [sizeAddress]
  · exact ((FsRecovery.Inode.inode bound).sub 8 8 (by decide)).mono fun _ => Workspace.input
  slot_step ip202825 with [ptr]
  · exact (row k).sub 16 8 (by decide)
  apply Cert.done
  refine ⟨rfl,?_,rfl,objectKept x.ram k _,memStore_isSome _ _ _,offsetFrame k _ _⟩
  intro j hj keep
  have ne : 0 ≠ j := fun e => keep (by simp [e])
  simp [ne]

def seekRam (m : Ram) (k : Fin 128) :=
  if appendFlag m k = 0 then m else setPosition m k (sizeNow m k)

theorem seek (pc : x.pc = 0x20280c) (ptr : x.regs[14] = ofileAddr k.val)
    (bound : (ofObj x.ram k.val).toNat < 256) :
    ∃ n, Cert n x (Positioned x k (seekRam x.ram k)) := by
  have test := checkAppend pc ptr
  unfold seekRam
  by_cases zero : appendFlag x.ram k = 0
  · rw [ite_eq_left zero] at test ⊢
    refine ⟨2,test.weaken ?_⟩
    intro y h
    refine ⟨h.pc,fun j hj _ => by rw [h.regs],h.ram,by rw [h.ram],?_,?_⟩
    · rw [h.ram]; exact fun _ h => h
    · rw [h.ram]; exact Frame.refl _
  rw [ite_eq_right zero] at test ⊢
  refine ⟨6,test.bind (m := 4) ?_⟩
  intro y h
  refine (seekEnd (k := k) h.pc (by rw [h.regs,ptr]) (by rw [h.ram]; exact bound)).weaken ?_
  intro z q
  refine ⟨q.pc,fun j hj f => by rw [q.keep j hj f,h.regs],?_,?_,?_,?_⟩
  · rw [q.ram,h.ram]
  · rw [q.obj,h.ram]
  · rw [← h.ram]; exact q.present
  · rw [← h.ram]; exact q.frame

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
