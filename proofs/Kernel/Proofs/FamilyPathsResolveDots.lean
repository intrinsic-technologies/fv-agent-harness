import Kernel.Proofs.FamilyPathsResolveSearch

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def dotKind (m : Ram) (a : Addr) : Nat :=
  if memLoad m a 8 ≠ 0x2e then 0
  else if memLoad m (a+1) 8 = 0 then 1
  else if memLoad m (a+1) 8 ≠ 0x2e then 0
  else if memLoad m (a+2) 8 = 0 then 2 else 0

def dotTarget : Nat → Addr
  | 1 => 0x204200
  | 2 => 0x20420c
  | _ => 0x2040f5

structure Dotted (x : View) (z : View) : Prop where
  pc : z.pc = dotTarget (dotKind x.ram x.regs[3])
  keep : KeepsRegs [0] x.regs z.regs
  ram : z.ram = x.ram

variable {x y z : View}

theorem NameBuf.byteAt {a p : Addr} (h : NameBuf a) (k : Nat) (hk : k < 61)
    (eq : p.toNat = a.toNat + k) : Inside Inputs p 1 := by
  obtain ⟨lo,hi⟩ := h
  exact ⟨by omega,by omega,fun q l u => Workspace.input (.inl ⟨by omega,by omega⟩)⟩

theorem dot_first (pc : x.pc = 0x2040d5) (name : NameBuf x.regs[3]) :
    Cert 2 x (fun y => y.pc = (if memLoad x.ram x.regs[3] 8 = 0x2e then 0x2040da else 0x2040f5) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip2040d5 with [Direct.Form.cmpMem8Imm8,Direct.Form.memCmp,Direct.Form.memCmpByte]
  · exact name.byteAt 0 (by decide) (by simp)
  refine Cert.jcc ip2040d8 0x2040f5 0x2040da (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  by_cases h : memLoad x.ram x.regs[3] 8 = 0x2e <;> simp [h]

theorem dot_second (pc : y.pc = 0x2040da) (name : NameBuf y.regs[3]) :
    Cert 3 y (fun z => z.pc = (if memLoad y.ram (y.regs[3]+1) 8 = 0 then 0x204200 else 0x2040e6) ∧
      z.regs[0] = (memLoad y.ram (y.regs[3]+1) 8).setWidth 64 ∧
      KeepsRegs [0] y.regs z.regs ∧ z.ram = y.ram) := by
  have hi : (y.regs[3]+1#64).toNat = y.regs[3].toNat + 1 :=
    addr_sum _ _ (by have := name.1; have := name.2; omega)
  apply Cert.atPc pc
  slot_step ip2040da with [Direct.Form.read8]
  · exact name.byteAt 1 (by decide) hi
  slot_step ip2040de with [Direct.Form.test32,Direct.PrepMap.test32]
  refine Cert.jcc32 ip2040e0 0x204200 0x2040e6 (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    erw [Direct.PrepParams.test_je]
    by_cases h : memLoad y.ram (y.regs[3]+1) 8 = 0
    · simp_all
    · have ne : ¬ BitVec.setWidth 32 (memLoad y.ram (y.regs[3] + 1#64) 8) = 0#32 := fun e =>
        h (by simpa using congrArg (BitVec.setWidth 8) e)
      simp_all
  · intro l hl free
    simp at free
    simp [Ne.symm free]

theorem dot_third (pc : y.pc = 0x2040e6) {v : BitVec 8} (ax : y.regs[0] = v.setWidth 64) :
    Cert 2 y (fun z => z.pc = (if v = 0x2e then 0x2040eb else 0x2040f5) ∧
      KeepsRegs [] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip2040e6 with [ax]
  refine Cert.jcc ip2040e9 0x2040f5 0x2040eb (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch]
    by_cases h : v = 0x2e
    · simp_all
    · have ne : ¬ BitVec.setWidth 32 v = 46#32 := fun e =>
        h (by simpa using congrArg (BitVec.setWidth 8) e)
      simp_all
  · intro l hl _
    rfl

theorem dot_fourth (pc : y.pc = 0x2040eb) (name : NameBuf y.regs[3]) :
    Cert 2 y (fun z => z.pc = (if memLoad y.ram (y.regs[3]+2) 8 = 0 then 0x20420c else 0x2040f5) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  have hi : (y.regs[3]+2#64).toNat = y.regs[3].toNat + 2 :=
    addr_sum _ _ (by have := name.1; have := name.2; omega)
  apply Cert.atPc pc
  slot_step ip2040eb with [Direct.Form.cmpMem8Imm8,Direct.Form.memCmp,Direct.Form.memCmpByte]
  · exact name.byteAt 2 (by decide) hi
  refine Cert.jcc32 ip2040ef 0x20420c 0x2040f5 (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  erw [Direct.PrepParams.cmp_je]
  by_cases h : memLoad y.ram (y.regs[3]+2) 8 = 0 <;> simp_all

section kinds
variable {m : Ram} {a : Addr}
theorem kind_other (h0 : memLoad m a 8 ≠ 0x2e) : dotKind m a = 0 := by
  unfold dotKind; rw [ite_eq_left h0]
theorem kind_dot (h0 : memLoad m a 8 = 0x2e) (h1 : memLoad m (a+1) 8 = 0) : dotKind m a = 1 := by
  unfold dotKind; rw [ite_eq_right (fun hn => hn h0),ite_eq_left h1]
theorem kind_second (h0 : memLoad m a 8 = 0x2e) (h1 : memLoad m (a+1) 8 ≠ 0)
    (h1d : memLoad m (a+1) 8 ≠ 0x2e) : dotKind m a = 0 := by
  unfold dotKind; rw [ite_eq_right (fun hn => hn h0),ite_eq_right h1,ite_eq_left h1d]
theorem kind_dotdot (h0 : memLoad m a 8 = 0x2e) (h1 : memLoad m (a+1) 8 ≠ 0)
    (h1d : memLoad m (a+1) 8 = 0x2e) (h2 : memLoad m (a+2) 8 = 0) : dotKind m a = 2 := by
  unfold dotKind
  rw [ite_eq_right (fun hn => hn h0),ite_eq_right h1,ite_eq_right (fun hn => hn h1d),ite_eq_left h2]
theorem kind_third (h0 : memLoad m a 8 = 0x2e) (h1 : memLoad m (a+1) 8 ≠ 0)
    (h1d : memLoad m (a+1) 8 = 0x2e) (h2 : memLoad m (a+2) 8 ≠ 0) : dotKind m a = 0 := by
  unfold dotKind
  rw [ite_eq_right (fun hn => hn h0),ite_eq_right h1,ite_eq_right (fun hn => hn h1d),ite_eq_right h2]
end kinds

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
