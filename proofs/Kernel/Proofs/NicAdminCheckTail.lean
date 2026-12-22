import Kernel.Proofs.NicAdminCheckFields
import Kernel.Proofs.NicAdminAccepted
import Kernel.Proofs.WordCompare

namespace Kernel.Proofs.Direct.NicAdmin.Check
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {a : Addr} {h : Nat}

theorem reject (ip : x.pc = 0x209f16) :
    GuardCert 1 x (fun y => Step 0x209f18 x y ∧ y.regs[0] = 0) := by
  apply GuardCert.atPc ip
  guard_step ip209f16 with [Form.xor32]
  refine GuardCert.done ⟨⟨rfl,?_,rfl⟩,by simp⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne]

theorem extended (ip : x.pc = 0x209f0a) (si : x.regs[6] = a) (buf : Inside Inputs a 64) :
    GuardCert 4 x (fun y => Step 0x209f18 x y ∧
      y.regs[0] = if memLoad x.ram (a+4) 16 = 0 then 1 else 0) := by
  apply GuardCert.atPc ip
  guard_step ip209f0a with [Form.xor32]
  refine GuardCert.issue WordCompare.ip209f0c rfl ?_ (fun _ => .nil) fun _ => ?_
  · direct_regs [WordCompare.imm8,WordCompare.Op.imm8,WordCompare.Op.form,si]
    exact buf.sub 4 2 (by decide)
  guard_step ip209f11 with [WordCompare.imm8,WordCompare.Op.imm8,WordCompare.Op.form,
    Form.setByte,PrepCert.Form.setByte,PrepParams.byteWrite,si]
  refine GuardCert.issue ip209f14 rfl (by change (0x209f18 : Addr).toNat < 2^30; decide)
    (fun _ => .nil) fun _ => ?_
  direct_regs [Form.jmp8,Form.jump]
  refine GuardCert.done ⟨⟨rfl,?_,rfl⟩,?_⟩
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]
  · have low (b : Bool) : mergeGPR 8 (setccSpec b) 0#64 = if b then 1#64 else 0#64 := by
      cases b <;> rfl
    have cc (u v : BitVec 16) : condHolds 4#4 (cmpSpec u v) = (u == v) := cmpSpec_ZF u v
    simp [low,cc]

structure Checked (a : Addr) (h : Nat) (x y : View) : Prop extends Step 0x209f18 x y where
  ok : y.regs[0].setWidth 32 ≠ 0 → Accepted x.ram a h

theorem Checked.pre {z : View} {pc : Addr} (post : Checked a h y z) (prior : Step pc x y) :
    Checked a h x z :=
  ⟨⟨post.pc,prior.regs.trans post.regs,post.ram.trans prior.ram⟩,
    fun ok => by rw [← prior.ram]; exact post.ok ok⟩

theorem checked_zero (a : Addr) (h : Nat) (ip : x.pc = 0x209f16) :
    GuardCert 1 x (Checked a h x) := by
  refine (reject ip).weaken ?_
  rintro y ⟨done,zero⟩
  exact ⟨done,fun nz => False.elim (nz (by rw [zero]; rfl))⟩

end Kernel.Proofs.Direct.NicAdmin.Check
