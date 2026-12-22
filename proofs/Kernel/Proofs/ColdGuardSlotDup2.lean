import Kernel.Proofs.ColdGuardSlotFcntlTransfer

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

private theorem sourceRegs {x a b c : View} {n : BitVec 16}
    (src : x.regs[3] = n.setWidth 64) (ok : Valid n)
    (mov : a.regs = Vector.set x.regs 0 ((x.regs[3].setWidth 32).setWidth 64))
    (dec : b.regs = Vector.set a.regs 0 ((a.regs[0].setWidth 32 - 1#32).setWidth 64))
    (lea : c.regs = Vector.set b.regs 0 ((b.regs[0] + (b.regs[0] <<< 1) + 0#64).setWidth 64)) :
    c.ea (.abs (some 0) 3 0x211d60) 7 = refAddr n ∧ KeepsRegs [0] x.regs c.regs := by
  have copy : a.regs[0].setWidth 32 = n.setWidth 32 := by
    rw [mov,Vector.getElem_set_self,src]
    simp
  have sub : b.regs[0] = (n.setWidth 32 - 1#32).setWidth 64 := by
    rw [dec,Vector.getElem_set_self,copy]
  constructor
  · change (c.regs[0] <<< 3) + 0x211d60#64 = _
    rw [lea,Vector.getElem_set_self,BitVec.setWidth_eq,BitVec.add_zero,sub]
    exact ref_index ok
  · intro j hj ne
    simp at ne
    simp [lea,dec,mov,Ne.symm ne]

theorem acquire {x : View} {p : Fin 16} {n : BitVec 16}
    (pc : x.pc = 0x202e54) (src : x.regs[3] = n.setWidth 64) (ok : Valid n)
    (di : x.regs[7] = procAddr p) (small : x.regs[2].toNat < 32)
    (q₁ q₂ q₃ q₄ : Sample) :
    let a := ((Form.move32 0xd8).eval x q₁).apply x
    let b := ((Direct.RandomRun.dec32 0xc8).eval a q₂).apply a
    let c := ((Form.lea 0x48 0 (.sib 0 (some 0) 1 .none)).eval b q₃).apply b
    let op := FsRecovery.Fork.incMem32 (.abs (some 0) 3 0x211d60)
    let y := (op.eval c q₄).apply c
    op.guard c ∧ y.pc = 0x202e63 ∧ KeepsRegs [0] x.regs y.regs ∧
      y.ram = counted x.ram n ∧
      memLoad y.ram (slotAddr y.regs[7] y.regs[2]) 16 = file x.ram p x.regs[2] := by
  intro a b c op y
  obtain ⟨addr,keep⟩ := sourceRegs (a := a) (b := b) (c := c) src ok rfl rfl rfl
  have regs : KeepsRegs [0] x.regs y.regs := keep
  have mem : y.ram = counted x.ram n := by
    change memStore x.ram (c.ea (.abs (some 0) 3 0x211d60) 7)
      (memLoad x.ram (c.ea (.abs (some 0) 3 0x211d60) 7) 32 + 1) = _
    rw [addr,counted]
  refine ⟨?_,?_,regs,mem,?_⟩
  · change Inside Workspace (c.ea (.abs (some 0) 3 0x211d60) 7) 4
    rw [addr]
    exact ref_inside ok
  · change x.pc + 2 + 2 + 4 + 7 = (0x202e63 : Addr)
    exact congrArg (fun v : Addr => v + 2 + 2 + 4 + 7) pc
  · rw [mem,regs 7 (by decide) (by decide),regs 2 (by decide) (by decide),di]
    exact counted_file x.ram p ok small

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
