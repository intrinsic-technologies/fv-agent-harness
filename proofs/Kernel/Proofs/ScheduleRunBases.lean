import Kernel.Proofs.ScheduleRunBaseSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def baseIndex (gs : Bool) : BitVec 32 := if gs then 0xc0000101 else 0xc0000100

def baseValue (r : Regs) : Addr :=
  Runtime.concatBits (leftSize := 32) (rightSize := 32)
    (r[2].extractLsb' 0 32) (r[0].extractLsb' 0 32)

theorem base_parts (x : Addr) :
    Runtime.concatBits (leftSize := 32) (rightSize := 32)
      ((x >>> 32).extractLsb' 0 32) (((x.setWidth 32).setWidth 64).extractLsb' 0 32) = x := by
  change BitVec.ofNat 64 ((((x >>> 32).extractLsb' 0 32).toNat <<< 32) +
    (((x.setWidth 32).setWidth 64).extractLsb' 0 32).toNat) = x
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_ofNat,BitVec.extractLsb',BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem base_value_of_halves {r : Regs} {x : Addr}
    (hi : r[2] = x >>> 32) (lo : r[0] = (x.setWidth 32).setWidth 64) :
    baseValue r = x := by
  rw [baseValue,hi,lo]
  exact base_parts x

theorem canonical_base {x : Addr} (low : x.toNat < 2^47) : isCanonical48 x = true := by
  have high : x.extractLsb' 47 17 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt low]
  simp [isCanonical48,high]

def withBase (seg : Segment) (v : Addr) : Segment :=
  (Set_Segment_Base v seg).toOption.getD seg

theorem set_base (seg : Segment) (v : Addr) :
    Set_Segment_Base v seg = .ok (withBase seg v) := rfl

def writeBase (gs : Bool) (v : Addr) (s : BusCpu) : BusCpu :=
  if gs then {s with GS := withBase s.GS v} else {s with FS := withBase s.FS v}

theorem base_bindings (sb : StaticPlatformBindings) (tsc : Addr) (s : BusCpu)
    (gs : Bool) (v : Addr) (low : v.toNat < 2^47) :
    letI : Bindings := mkStepBindings sb tsc
    (Is_WRMSR_Allowed (baseIndex gs).toNat v).run s = (.ok true,s) ∧
    (WRMSR_Behavior (baseIndex gs).toNat v).run s = (.ok v,s) ∧
    (MSR_write (baseIndex gs).toNat v).run s = (.ok (),writeBase gs v s) := by
  letI : Bindings := mkStepBindings sb tsc
  cases gs <;> refine ⟨?_,rfl,rfl⟩
  all_goals
    change (Except.ok (isCanonical48 v),s) = _
    rw [canonical_base low]

structure BaseArgs (x : View) (ip : Addr) (gs : Bool) (v : Addr) (y : View) : Prop where
  pc : y.pc = ip
  index : y.regs[1].extractLsb' 0 32 = baseIndex gs
  value : baseValue y.regs = v
  keep : KeepsRegs [0,1,2] x.regs y.regs
  mem : y.ram = x.ram

variable {x : View}

theorem zero_ax (pc : x.pc = 0x2074fa) :
    Cert 1 x (fun y => y.pc = 0x2074fc ∧ y.regs[0] = 0 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  schedule_xor []
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [Form.xor_self]
  · intro j hj free
    simp at free
    simp [Ne.symm free]

theorem fs_args (pc : x.pc = 0x207504) :
    Cert 4 x (BaseArgs x 0x207512 false x.regs[7]) := by
  apply Cert.atPc pc
  schedule_fs [baseValue]
  apply Cert.done
  refine ⟨rfl,?_,base_value_of_halves ?_ ?_,?_,rfl⟩
  · simp [baseIndex]
  · simp
  · simp
  intro j hj free
  simp at free
  simp [Ne.symm free.1, Ne.symm free.2.1, Ne.symm free.2.2]

theorem gs_args (pc : x.pc = 0x207514) :
    Cert 3 x (BaseArgs x 0x20751d true 0) := by
  apply Cert.atPc pc
  schedule_gs []
  apply Cert.done
  refine ⟨rfl,?_,base_value_of_halves ?_ ?_,?_,rfl⟩
  · simp [baseIndex]
  · simp [Form.xor_self]
  · simp [Form.xor_self]
  · intro j hj free
    simp at free
    simp [Ne.symm free.1, Ne.symm free.2.1, Ne.symm free.2.2]

end Kernel.Proofs.Direct.Schedule
