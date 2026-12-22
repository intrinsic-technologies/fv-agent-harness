import Kernel.Proofs.FsRecoveryPutRefs

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (zext32_low)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {x : View} {j : Fin 128} {o : BitVec 32} {p : Nat}

theorem pipe (hp : p < 16) {off n : Nat} (bound : off + n ≤ 20) :
    Inside Workspace (pipeField p off) n := by
  unfold Inside
  rw [pipeField_toNat (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem used_ea (o : BitVec 32) :
    o.setWidth 64 * 4120#64 + 0x212960#64 = pipeField o.toNat 0 :=
  OfilePut.addr_pipe o 0 (by decide)
theorem readers_ea (o : BitVec 32) :
    o.setWidth 64 * 4120#64 + 0x212964#64 = pipeField o.toNat 4 :=
  OfilePut.addr_pipe o 4 (by decide)
theorem writers_ea (o : BitVec 32) :
    o.setWidth 64 * 4120#64 + 0x212968#64 = pipeField o.toNat 8 :=
  OfilePut.addr_pipe o 8 (by decide)
theorem head_ea (o : BitVec 32) :
    o.setWidth 64 * 4120#64 + 0x21296c#64 = pipeField o.toNat 12 :=
  OfilePut.addr_pipe o 12 (by decide)

def count (m : Ram) (p off : Nat) := memLoad m (pipeField p off) 32

def reduce (m : Ram) (p off : Nat) :=
  memStore m (pipeField p off) (count m p off - 1)

def reset (m : Ram) (p : Nat) :=
  memStore (memStore m (pipeField p 0) 0#32) (pipeField p 12) 0#64

def emptyAfter (m : Ram) (p off : Nat) :=
  count m p off - 1 = 0 ∧ count m p (12-off) = 0

instance (m : Ram) (p off : Nat) : Decidable (emptyAfter m p off) := by
  unfold emptyAfter; infer_instance

def pipeMemory (m : Ram) (p off : Nat) :=
  let n := reduce m p off
  if emptyAfter m p off then reset n p else n

theorem other_count (m : Ram) (hp : p < 16) (off : Nat) (ho : off = 4 ∨ off = 8) :
    count (reduce m p off) p (12-off) = count m p (12-off) := by
  have a := pipeField_toNat (i := p) (off := off) (by omega)
  have b := pipeField_toNat (i := p) (off := 12-off) (by omega)
  exact load_apart _ (by omega) (by omega) (by omega)

theorem pipeIndex (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (arg : memLoad x.ram (fileField j 8) 32 = o) (rd mul : Addr)
    (load : Site x.pc (Form.load32 0 (.abs (some 0) 3 0x211d68)))
    (mulSite : Site rd (Form.mulImm32 0x48 0xc0 0x1018))
    (rdpc : x.pc + 7 = rd) (next : rd + 7 = mul) :
    Cert 2 x (fun y => y.pc = mul ∧ y.regs[0] = o.setWidth 64 * 4120#64 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  slot_step load with [row,obj_ea,arg]
  · exact (file j (by decide : 8 ≤ 8)).mono fun _ => Workspace.input
  refine Cert.issue mulSite rdpc trivial (fun _ => ?_)
  direct_regs [Form.mulImm32,Direct.Form.mul_value]
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · rw [← next,← rdpc]; rfl
  · simp
  · intro k hk free
    have ne : 0 ≠ k := fun e => free (by simp [e])
    simp [ne]

theorem resetWords (hp : o.toNat < 16) (pc : x.pc = 0x2022a2)
    (base : x.regs[0] = o.setWidth 64 * 4120#64) :
    Cert 1 x (fun y => y.pc = 0x2022ad ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (pipeField o.toNat 12) 0#64) := by
  apply Cert.atPc pc
  slot_step ip2022a2 with [base,head_ea]
  · exact pipe hp (by decide)
  apply Cert.done
  exact ⟨rfl,rfl,rfl⟩

structure PipeExit (x : View) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x2022ad
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = m

theorem freeWriter (hp : o.toNat < 16) (pc : x.pc = 0x20224f)
    (base : x.regs[0] = o.setWidth 64 * 4120#64) :
    Cert 3 x (PipeExit x (reset x.ram o.toNat)) := by
  apply Cert.atPc pc
  slot_step ip20224f with [Fork.storeImm32,base,used_ea]
  · exact pipe hp (by decide)
  refine Cert.jump ip202259 0x2022a2 (by decide +kernel) (by decide) rfl ?_
  apply (resetWords hp rfl (by exact base)).weaken
  rintro y ⟨out,regs,ram⟩
  exact ⟨out,by rw [regs]; exact .refl _ _,ram⟩

theorem freeReader (hp : o.toNat < 16) (pc : x.pc = 0x202295)
    (base : x.regs[0] = o.setWidth 64 * 4120#64) :
    Cert 3 x (PipeExit x (reset x.ram o.toNat)) := by
  apply Cert.atPc pc
  slot_step ip202295 with [base,used_ea]
  slot_step ip20229c with [Fork.storeImm32,used_ea]
  · exact pipe hp (by decide)
  apply (resetWords hp rfl (by simp [base])).weaken
  rintro y ⟨out,regs,ram⟩
  refine ⟨out,?_,ram⟩
  intro k hk free
  rw [regs]
  have ne : 1 ≠ k := fun e => free (by simp [e])
  simp [ne]

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
