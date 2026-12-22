import Kernel.Proofs.WordCompareOpenModeSites
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.UserMapRunMasks

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds fieldAddr_toNat mode_addr
  idx_scale zext32_low inoMode)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {x y z : View} {i : Nat}

def spill (x : View) := memStore x.ram 0x123fed8 x.regs[2]

def bits (m : Ram) (i : Nat) := inoMode m i &&& 0xf000

def kind (w : BitVec 32) : Addr := if w = 0x4000 then 2 else 1

theorem scale (hi : i < 256) :
    (BitVec.ofNat 32 i).setWidth 64 * 8296#64 = BitVec.ofNat 64 (8296*i) := by
  have h := idx_scale (x := (BitVec.ofNat 32 i).setWidth 64) hi (zext32_low _)
  rw [zext32_low] at h
  exact h

theorem modeEa (i : Nat) :
    BitVec.ofNat 64 (8296*i) + 0x222af0#64 = inodeAddr i + 16#64 := mode_addr i

theorem spillMode (x : View) (hi : i < 256) :
    memLoad (spill x) (inodeAddr i + 16#64) 32 = inoMode x.ram i := by
  have := inodeAddr_bounds hi
  have field : (inodeAddr i + 16#64).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  refine read_past x.ram 0x123fed8 x.regs[2] (inodeAddr i + 16#64) 32 ?_
  unfold Separate
  rw [field,show (0x123fed8 : Addr).toNat = 0x123fed8 by decide]
  omega

theorem maskLow (v : BitVec 32) :
    (0xf000#64 &&& v.setWidth 64).setWidth 32 = v &&& 0xf000#32 := by bv_kernel

structure Loaded (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = 0x203e58
  mode : y.regs[0].setWidth 32 = bits x.ram i
  scale : y.regs[12] = BitVec.ofNat 64 (8296*i)
  ino : y.regs[15].setWidth 32 = BitVec.ofNat 32 i
  keep : KeepsRegs [0,12,15] x.regs y.regs
  ram : y.ram = spill x

theorem load (hi : i < 256) (pc : x.pc = 0x203e3c) (bp : x.regs[5] = 0x123ff10)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i) :
    Cert 5 x (Loaded x i) := by
  have word : memLoad x.ram 0x123fee4#64 32 = BitVec.ofNat 32 i := ino
  apply Cert.atPc pc
  slot_step ip203e3c with [bp]
  · slot_guard [bp]
  slot_step ip203e40 with [Direct.RandomRun.load32X,bp,word]
  · slot_guard [bp]
  slot_step ip203e44 with [scale hi]
  slot_step ip203e4b with []
  slot_step ip203e50 with [maskX,modeEa,Direct.UserMap.and_value]
  · exact ((FsRecovery.Inode.inode hi).sub 16 4 (by decide)).mono fun _ => Workspace.input
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self,maskLow]
    change memLoad (spill x) (inodeAddr i + 16#64) 32 &&& 0xf000#32 = _
    rw [spillMode x hi]
    rfl
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem kindValue (w : BitVec 32) :
    let b := mergeGPR 8 (setccSpec (condHolds 4 (cmpSpec w 0x4000))) 0
    (b.setWidth 32 + 1#32).setWidth 64 = kind w := by
  dsimp only
  rw [Direct.PrepParams.cmp_je]
  unfold kind
  by_cases eq : w = 0x4000
  · rw [ite_eq_left eq,beq_iff_eq.mpr eq]
    decide
  · rw [ite_eq_right eq,beq_eq_false_iff_ne.mpr eq]
    decide

theorem select (pc : x.pc = 0x203e58) :
    Cert 4 x (fun y => y.pc = 0x203e65 ∧ y.regs[7] = kind (x.regs[0].setWidth 32) ∧
      KeepsRegs [7] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip203e58 with []
  slot_step ip203e5a with [Direct.PrepPci.cmpEax]
  slot_step ip203e5f with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite,
    StatusFlags.ofRFLAGS_store]
  slot_step ip203e63 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self]
    exact kindValue _
  · intro k hk free
    have ne : 7 ≠ k := fun eq => free (by simp [eq])
    simp [ne]

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode
