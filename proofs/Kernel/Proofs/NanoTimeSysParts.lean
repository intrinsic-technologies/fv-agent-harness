import Kernel.Proofs.NanoTimeSysEntry

namespace Kernel.Proofs.Direct.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

variable {s : Addr} {x y z : View}

def ns (x : View) (tick : Addr) := nanos (tick - boot x.ram) (mhz x.ram)

structure Held (s : Addr) (x y : View) : Prop where
  sp : y.regs[4] = s+8
  bp : y.regs[5] = s+56
  bx : y.regs[3] = x.regs[2]
  r14 : y.regs[14] = x.regs[7]
  r15 : y.regs[15] = x.regs[6]
  regs : KeepsRegs [0,1,2,3,4,5,6,14,15] x.regs y.regs
  ram : y.ram = atReadRam s x

structure Parts (s : Addr) (x : View) (tick : Addr) (z : View) : Prop extends Held s x z where
  pc : z.pc = 0x206e10
  cx : z.regs[1] = ns x tick
  dx : z.regs[2] = ns x tick / 1000000000

theorem held (e : Entered s x y) {tick : Addr} (r : ReadPost s 0x206dcc y tick z) :
    Held s x z := by
  refine ⟨r.sp,?_,?_,?_,?_,?_,r.ram.trans e.ram⟩
  · exact (r.regs 5 (by decide) (by decide)).trans e.bp
  · exact (r.regs 3 (by decide) (by decide)).trans e.bx
  · exact (r.regs 14 (by decide) (by decide)).trans e.r14
  · exact (r.regs 15 (by decide) (by decide)).trans e.r15
  · exact (e.regs.mono (by intro i hi; simp at hi ⊢; omega)).trans (r.regs.mono (by intro i hi; simp at hi ⊢; omega))

theorem Held.next (h : Held s x y) (same : KeepsRegs [0,1,2,6] y.regs z.regs)
    (ram : z.ram = y.ram) : Held s x z :=
  ⟨(same 4 (by decide) (by decide)).trans h.sp,(same 5 (by decide) (by decide)).trans h.bp,
   (same 3 (by decide) (by decide)).trans h.bx,(same 14 (by decide) (by decide)).trans h.r14,
   (same 15 (by decide) (by decide)).trans h.r15,
   h.regs.trans (same.mono (by intro i hi; simp at hi ⊢; omega)),ram.trans h.ram⟩

theorem globals (stack : Stack s) (x : View) : boot (atReadRam s x) = boot x.ram ∧
    mhz (atReadRam s x) = mhz x.ram := by
  have lo := stack.lo
  constructor
  · apply (preserved stack x).load
    refine ⟨by decide,by decide,?_⟩
    intro p _ hi
    change p.toNat < 0x629970 at hi
    unfold Window
    omega
  · apply (preserved stack x).load
    refine ⟨by decide,by decide,?_⟩
    intro p _ hi
    change p.toNat < 0x20d208 at hi
    unfold Window
    omega

theorem highPart (u : Nat → Bool) (a b : Addr) :
    (mulSpec u a b).2.1 = (mulResult a b).2 := rfl

theorem splitTime {tick : Addr} (h : Held s x y)
    (c : Converted 0x206dcc y (tick - boot x.ram) (mhz x.ram) z) :
    Cert 7 z (Parts s x tick) := by
  have keep := h.next (z := z) c.regs c.ram
  apply Cert.atPc c.pc
  direct_step ip206df2
  reg_step ip206df5 with [c.ax,c.si]
  direct_step ip206df8
  reg_step ip206dfb with [Form.shr64]
  reg_step ip206dff with [Form.imm64]
  reg_step ip206e09 with [Form.mul64,highPart]
  reg_step ip206e0c with [seconds]
  apply Cert.done
  refine ⟨keep.next ?_ rfl,rfl,?_,?_⟩
  · intro j hj free
    simp at free
    obtain ⟨a,b,d,_⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm d]
  · simp [ns,nanos]
  · simp [ns,nanos]
    exact seconds (ns x tick)

end Kernel.Proofs.Direct.NanoTime.Sys
