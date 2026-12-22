import Kernel.Proofs.UserMapRunPageSites
import Kernel.Proofs.UserMapRunLookup
import Kernel.Proofs.UserMapRunMasks
import Kernel.Proofs.UserRunBacking

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def ValidPage (va : Addr) : Prop := Small va ∧ va.toNat % 4096 = 0

instance (va : Addr) : Decidable (ValidPage va) := by unfold ValidPage; infer_instance

def bottom (sp : Addr) := sp - 56#64

structure MapArgs (s : Fin 16) (va sp ret : Addr) (x : View) : Prop extends Lookup s va sp ret x where
  pc : x.pc = 0x2053e0
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned s
  room : 0x1220038 ≤ sp.toNat
  back : UserRun.SlotBacked x.ram s

structure MapCaller (s : Fin 16) (va sp ret : Addr) (x : View) : Prop
    extends MapArgs s va sp ret x where
  small : Small va
  aligned : va.toNat % 4096 = 0

structure MapChecked (va : Addr) (x y : View) : Prop where
  pc : y.pc = if ValidPage va then 0x205404 else 0x20549e
  invalid : y.regs[0] = 0xffffffffffffffea
  regs : KeepsRegs [0,1,2] x.regs y.regs
  mem : y.ram = x.ram

variable {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem MapCaller.valid (h : MapCaller s va sp ret x) : ValidPage va := ⟨h.small,h.aligned⟩

theorem MapArgs.bottom_nat (h : MapArgs s va sp ret x) : (bottom sp).toNat + 56 = sp.toNat := by
  have := h.room
  rw [bottom,BitVec.toNat_sub_of_le (by apply BitVec.le_def.mpr; simp; omega)]
  simp; omega

theorem MapArgs.area (h : MapArgs s va sp ret x) : Inside Workspace (bottom sp) 64 := by
  have := h.bottom_nat
  have := h.room
  have := h.hi
  exact ⟨by omega,by omega,fun p lo hi => by unfold Workspace; omega⟩

theorem page_mask (va : Addr) :
    va &&& 0xfffffffffc000fff#64 = 0x100000000#64 ↔ ValidPage va := by
  have bits : va &&& 0xfffffffffc000fff#64 = 0x100000000#64 ↔
      va >>> 26 = 64#64 ∧ va.extractLsb' 0 12 = 0 := by bv_kernel
  have high : va >>> 26 = 64#64 ↔ Small va := by
    rw [addr_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    simp only [BitVec.reduceToNat,Small]
    omega
  rw [bits,high,ValidPage]
  apply and_congr_right
  intro _
  constructor
  · intro h
    simpa [BitVec.extractLsb'] using congrArg BitVec.toNat h
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',h]

theorem map_checked (pc : x.pc = 0x2053e0) (arg : x.regs[6] = va) :
    Cert 6 x (MapChecked va x) := by
  apply Cert.atPc pc
  map_check [arg,UserAlloc.and64Imm32,and_value]
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · have neq (a b : Addr) : condHolds 5#4 (cmpSpec a b) = !(a == b) := neq_branch a b
    by_cases h : ValidPage va
    · rw [neq,(page_mask va).mpr h,ite_eq_left h]; rfl
    · rw [neq,beq_eq_false_iff_ne.mpr (mt (page_mask va).mp h),ite_eq_right h]; rfl
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)

end Kernel.Proofs.Direct.UserMap
