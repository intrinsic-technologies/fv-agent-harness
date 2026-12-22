import Kernel.Proofs.ColdGuardSlotFcntlFlags
import Kernel.Proofs.ColdGuardSlotFcntlWord
import Kernel.Proofs.WordComparePairSites
import Kernel.Proofs.KernelTables.RuntimeFdForkTables

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline (small32)

theorem slot_word (p : Fin 16) {fd : Addr} (small : fd.toNat < 32) :
    Inside Workspace (slotAddr (procAddr p) fd) 2 := by
  simpa using (slot_inside p fd small).sub 0 2 (by decide)

def closeFlag (cmd : Addr) : BitVec 8 := if cmd = 0x406 then 1 else 0

theorem close_value (cmd : Addr) :
    setccSpec (condHolds 4 (cmpSpec cmd 0x406)) = closeFlag cmd := by
  rw [Direct.PrepParams.cmp_je]
  by_cases eq : cmd = 0x406
  · rw [eq]; decide
  · rw [beq_eq_false_iff_ne.mpr eq,closeFlag,ite_eq_right eq]; rfl

structure Loaded (x : View) (p : Fin 16) (y : View) : Prop where
  pc : y.pc = 0x202f9a
  clo : y.regs[13].setWidth 8 = closeFlag x.regs[2]
  src : y.regs[14] = (file x.ram p x.regs[6]).setWidth 64
  bits : y.regs[15].setWidth 8 = flags x.ram p x.regs[6]
  regs : KeepsRegs [1,13,14,15] x.regs y.regs
  ram : y.ram = x.ram

variable {x : View} {p : Fin 16} {n : BitVec 16} {dst : Addr}

theorem load (pc : x.pc = 0x202f7b) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) : Cert 5 x (Loaded x p) := by
  have narrow := small32 (Nat.le_of_lt small)
  apply Cert.atPc pc
  slot_step ip202f7b with []
  slot_step ip202f82 with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  slot_step ip202f86 with [narrow]
  slot_step ip202f88 with [Direct.FsRecovery.Form16.read16X,Direct.FsRecovery.Form16.halfword,
    arg,narrow]
  · exact (slot_word p small).mono fun _ => Workspace.input
  slot_step ip202f91 with [read8X,arg,narrow]
  · exact (flag_inside p small).mono fun _ => Workspace.input
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [Direct.PrepParams.low_byte]
    exact close_value _
  · simp [file,slotAddr]
  · simp [flags,flagAddr]
  · intro j hj ne
    simp at ne
    obtain ⟨a,b,c,d⟩ := ne
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

def refAddr (n : BitVec 16) : Addr := ofileAddr (n.toNat-1)

theorem ref_nat (ok : Valid n) : (refAddr n).toNat = 0x211d60 + 24*(n.toNat-1) :=
  ForkTables.ofileAddr_nat _ (by have := ok.2; omega)

theorem ref_inside (ok : Valid n) : Inside Workspace (refAddr n) 4 := by
  have addr := ref_nat ok
  have high := ok.2
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

def counted (m : Ram) (n : BitVec 16) : Ram :=
  memStore m (refAddr n) (memLoad m (refAddr n) 32 + 1)

theorem ref_index (ok : Valid n) :
    let i := ((n.setWidth 32 - 1#32).setWidth 64)
    ((i + (i <<< 1)) <<< 3) + 0x211d60#64 = refAddr n := by
  simpa [refAddr] using (lookup_address n ok.1).trans (ForkTables.pointer_index n ok.1)

theorem countStep (pc : x.pc = 0x202fa3) (ok : Valid n)
    (addr : (x.regs[1] <<< 3) + 0x211d60#64 = refAddr n) :
    Cert 1 x (fun y => y.pc = 0x202faa ∧ y.regs = x.regs ∧ y.ram = counted x.ram n) := by
  apply Cert.atPc pc
  slot_step ip202fa3 with [FsRecovery.Fork.incMem32,addr]
  · exact ref_inside ok
  exact .done ⟨rfl,rfl,rfl⟩

theorem increment (pc : x.pc = 0x202f9a) (ok : Valid n) (src : x.regs[14] = n.setWidth 64) :
    Cert 4 x (fun y => y.pc = 0x202faa ∧ KeepsRegs [1] x.regs y.regs ∧
      y.ram = counted x.ram n) := by
  apply Cert.atPc pc
  slot_step ip202f9a with [Direct.PrepCert.Form.move32X,src]
  slot_step ip202f9d with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value]
  slot_step ip202f9f with []
  refine (countStep rfl ok ?_).weaken ?_
  · simp only [Vector.getElem_set_self]
    exact ref_index ok
  rintro y ⟨ip,regs,ram⟩
  refine ⟨ip,?_,ram⟩
  rw [regs]
  intro j hj ne
  simp at ne
  simp [Ne.symm ne]

theorem checkFree (pc : x.pc = 0x202faa) (arg : x.regs[7] = procAddr p)
    (ax : x.regs[0] = dst) (small : dst.toNat < 32) (empty : file x.ram p dst = 0) :
    Cert 4 x (fun y => y.pc = 0x202fe5 ∧ y.regs[12] = dst ∧
      KeepsRegs [1,12] x.regs y.regs ∧ y.ram = x.ram) := by
  have narrow := small32 (Nat.le_of_lt small)
  apply Cert.atPc pc
  slot_step ip202faa with [Direct.PrepCert.Form.move32X,ax,narrow]
  slot_step ip202fad with [Direct.FsRecovery.Form16.read16X,Direct.FsRecovery.Form16.halfword,arg]
  · exact (slot_word p small).mono fun _ => Workspace.input
  slot_step ip202fb6 with [Direct.PrepMap.test32]
  refine Cert.jcc ip202fb8 0x202fe5 0x202fba (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,by simp,?_,rfl⟩
  · change memLoad x.ram (procAddr p + (dst <<< 2) + 776#64) 16 = 0 at empty
    simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,empty]
    decide
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

def put (m : Ram) (p : Fin 16) (d : Addr) (n : BitVec 16) (b : BitVec 8) :=
  memStore (memStore m (slotAddr (procAddr p) d) n) (flagAddr p d) b

def copiedFlag (b : BitVec 8) (cmd : Addr) := (b &&& 2) ||| closeFlag cmd

theorem install (pc : x.pc = 0x202fe5) (arg : x.regs[7] = procAddr p)
    (idx : x.regs[12] = dst) (small : dst.toNat < 32) :
    Cert 4 x (fun y => y.pc = 0x202ffd ∧ KeepsRegs [15] x.regs y.regs ∧
      y.ram = put x.ram p dst (x.regs[14].setWidth 16)
        ((x.regs[15].setWidth 8 &&& 2) ||| x.regs[13].setWidth 8)) := by
  apply Cert.atPc pc
  slot_step ip202fe5 with [andR15,Direct.PrepParams.byteAlu]
  slot_step ip202fe9 with [Direct.PrepCert.Form.orBytesX,Direct.PrepParams.byteAlu,
    Direct.PrepParams.low_byte]
  slot_step ip202fec with [store16X,arg,idx]
  · exact slot_word p small
  slot_step ip202ff5 with [arg,idx,Direct.PrepParams.low_byte]
  · exact flag_inside p small
  apply Cert.done
  refine ⟨rfl,?_,rfl⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne]

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
