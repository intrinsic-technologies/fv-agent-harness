import Kernel.Proofs.FamilyPathsResolveAhead
import Kernel.Proofs.WordCompareOpenMode
import Kernel.Proofs.FsRunResolveLocals

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def curIsDir (m : Ram) (c : Nat) : Prop := (inoMode m c &&& 0xf000) = 0x4000

def searchBits (m : Ram) (c : Nat) (u : BitVec 32) : BitVec 32 :=
  if inoUid m c = u then ((inoMode m c).setWidth 64 >>> 6).setWidth 32 else inoMode m c

def curSearch (m : Ram) (c : Nat) (u : BitVec 32) : Prop :=
  (searchBits m c u).setWidth 8 &&& 1 ≠ 0

def errNotDir : Addr := 0xffffffffffffffec
def errAccess : Addr := 0xfffffff3#32 |>.signExtend 64

instance (m : Ram) (c : Nat) : Decidable (curIsDir m c) := by unfold curIsDir; infer_instance
instance (m : Ram) (c : Nat) (u : BitVec 32) : Decidable (curSearch m c u) := by
  unfold curSearch; infer_instance

variable {x y z : View} {s : Addr} {c : Nat} {i : Fin 16}

theorem uidEa (i : Nat) :
    BitVec.ofNat 64 (8296*i) + 0x222af4#64 = inodeAddr i + 20#64 := uid_addr i

theorem sil_byte (x : View) : (Direct.Form.ImmMode.rex 0x40).byte 0xc6 x = x.regs[6].setWidth 8 := rfl

theorem frame96 (s : Addr) : s + 176#64 + 18446744073709551536#64 = (s + 96 : Addr) := by
  rw [BitVec.add_assoc]
  rfl

theorem search_cond (q : Bool) (u p mode : BitVec 32) :
    condHolds (4#4) (testSpec q (BitVec.setWidth 8 (if condHolds (5#4) (cmpSpec u p) = true then mode
      else BitVec.setWidth 32 (BitVec.setWidth 64 mode >>> 6))) 1#8) =
    (BitVec.setWidth 8 (if u = p then BitVec.setWidth 32 (BitVec.setWidth 64 mode >>> 6) else mode)
      &&& 1#8 == 0#8) := by
  change ((BitVec.setWidth 8 (if condHolds (5#4) (cmpSpec u p) = true then mode
      else BitVec.setWidth 32 (BitVec.setWidth 64 mode >>> 6)) &&& 1#8) == 0) = _
  rw [show condHolds (5#4) (cmpSpec u p) = !(u == p) from neq_branch u p]
  by_cases h : u = p <;> simp [h]

structure DirLoaded (x : View) (c : Nat) (y : View) : Prop where
  pc : y.pc = 0x2040a6
  ax : y.regs[0] = errNotDir
  cx : y.regs[1] = BitVec.ofNat 64 (8296*c)
  dx : y.regs[2].setWidth 32 = inoMode x.ram c
  r10 : y.regs[10] = 1
  jump : (if condHolds 5 (StatusFlags.ofRFLAGS y.flags) then (0x203f8d : Addr) else 0x2040ac) =
    if curIsDir x.ram c then 0x2040ac else 0x203f8d
  keep : KeepsRegs [0,1,2,6,10] x.regs y.regs
  ram : y.ram = x.ram

theorem dir_load (hc : c < 256) (pc : x.pc = 0x20407b)
    (cur : x.regs[8] = (BitVec.ofNat 32 c).setWidth 64) : Cert 8 x (DirLoaded x c) := by
  have low : ((BitVec.ofNat 32 c).setWidth 64).setWidth 32 = BitVec.ofNat 32 c := zext32_low _
  apply Cert.atPc pc
  slot_step ip20407b with [Direct.Form.move32X,cur,low]
  slot_step ip20407e with [Open.Mode.scale hc]
  slot_step ip204085 with [Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hc).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_step ip20408b with []
  slot_step ip20408d with [Direct.PrepMemory.andImm32,Direct.UserAlloc.and_value]
  slot_step ip204093 with []
  slot_step ip20409a with []
  slot_step ip2040a0 with [Direct.PrepMap.cmpImm32]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [errNotDir]
  · simp
  · simp [inoMode]
  · simp
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch]
    unfold curIsDir
    by_cases d : (inoMode x.ram c &&& 0xf000) = 0x4000
    · simp_all [inoMode]
    · simp_all [inoMode]
  · intro l hl free
    simp at free
    simp (disch := omega)

structure Searched (x : View) (c : Nat) (u : BitVec 32) (z : View) : Prop where
  pc : z.pc = if curSearch x.ram c u then 0x2040d5 else 0x203f8d
  ax : z.regs[0] = errAccess
  cx : z.regs[1] = BitVec.ofNat 64 (8296*c)
  r10 : z.regs[10] = 1
  keep : KeepsRegs [0,1,2,6,7,10] x.regs z.regs
  ram : z.ram = x.ram

theorem search_test (hc : c < 256) (st : Stack s) (h : DirLoaded x c y) (d : curIsDir x.ram c)
    (bp : y.regs[5] = s+176) (procWord : memLoad y.ram (s+96) 64 = proc lm i) :
    Cert 10 y (Searched x c (memLoad x.ram (proc lm i + 0x2bc) 32)) := by
  have jump := h.jump
  have dx := h.dx
  have slot := frame96 s
  rw [ite_eq_left d] at jump
  apply Cert.atPc h.pc
  refine Cert.jcc32 ip2040a6 0x203f8d 0x2040ac (by decide +kernel) rfl (by decide) rfl ?_
  rw [jump]
  slot_step ip2040ac with [h.cx,uidEa]
  · exact ((FsRecovery.Inode.inode hc).sub 20 4 (by decide)).mono fun _ => Workspace.input
  slot_step ip2040b2 with []
  slot_step ip2040b4 with [Direct.Form.shr32,Direct.Form.ShiftKind.fixed,
    Direct.Form.ShiftKind.result,Direct.Form.shr_bits,Direct.Form.shr_zero_flags]
  slot_step ip2040b7 with [bp,slot,procWord]
  · exact (st.area.sub 96 8 (by decide)).mono fun _ => Workspace.input
  slot_step ip2040bb with [Direct.DwordCompare.regMem,Direct.DwordCompare.loadFlags,slot,procWord]
  · have pw : memLoad y.ram (s + 96#64) 64 = proc lm i := procWord
    rw [pw]
    exact ProcessRun.proc_input i (off := 0x2bc) (n := 4) (by decide)
  slot_step ip2040c1 with [Direct.PrepMap.cmov32]
  slot_step ip2040c4 with []
  slot_step ip2040cb with [Direct.Form.testF6,sil_byte]
  refine Cert.jcc32 ip2040cf 0x203f8d 0x2040d5 (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    unfold curSearch searchBits
    by_cases same : inoUid x.ram c = memLoad x.ram (proc lm i + 0x2bc) 32
    · simp_all [inoUid,inoMode,h.ram]
      rw [search_cond]
      simp
    · simp_all [inoUid,inoMode,h.ram]
      rw [search_cond]
      simp_all
  · simp [errAccess]
  · simp [h.cx]
  · simp [h.r10]
  · intro l hl free
    simp at free
    simp (disch := omega) [h.keep l hl (by simp; omega)]
  · simp [h.ram]

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
