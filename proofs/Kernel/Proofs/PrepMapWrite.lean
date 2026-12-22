import Kernel.Proofs.PrepMapRecord
import Kernel.Proofs.PrepMapReservedSites

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {w : InitialWorld} {l : Loader} {m : Ram} {x : View} {rs : Regs}
variable {s : Scan} {e : Entry} {i : Nat} {pc : Addr}

structure RangeRegs (l : Loader) (i : Nat) (e : Entry) (rs : Regs) : Prop where
  regs : ScanRegs l rs
  si : rs[6] = cursor l (i+1)
  base : rs[14] = e.1.base
  last : rs[10] = endAddr e

theorem Classified.range (p : Classified l m i s e x) : RangeRegs l i e x.regs :=
  ⟨p.regs,p.si,p.base,p.last⟩

macro "map_regs " a:term:max : tactic => `(tactic|
  (refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
   all_goals prep_regs [($a).regs.sp,($a).regs.bp,($a).regs.info,($a).regs.stop,
     ($a).regs.high,($a).regs.pci,($a).si,($a).base,($a).last]))

theorem RangeRegs.setDi (r : RangeRegs l i e rs) (v : Addr) :
    RangeRegs l i e (Vector.set rs 7 v) := by map_regs r

structure Chosen (l : Loader) (m : Ram) (i : Nat) (s : Scan) (e : Entry)
    (pc : Addr) (x : View) : Prop where
  ip : x.pc = pc
  range : RangeRegs l i e x.regs
  high : x.regs[1].setWidth 32 = mark (s.advance e).high
  low : x.regs[3].setWidth 32 = mark (s.advance e).low
  cached : Cached l m x.ram
  conv : memLoad x.ram 0x123ffb0 64 = bump (s.advance e).conventional

theorem writeMarks (p : Chosen l m i s e 0x20a92f x) :
    PrepCert.Cert w l 4 x (Applied l m i s e) := by
  have stk := p.cached.stack
  have r := p.range
  apply PrepCert.Cert.atPc p.ip
  prep_step ip20a92f
  prep_step ip20a932 with [r.regs.bp,p.high]
  · exact stk.slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20a935 with [r.regs.bp,p.low]
  · exact (stk.store _ _).slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_jmp_near ip20a938 to 0x20a7f3
  refine .done ⟨rfl,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,p.cached.marked _ p.conv⟩
  · prep_regs [r.regs.sp]
  · prep_regs [r.regs.bp]
  · prep_regs [r.regs.info]
  · prep_regs [r.regs.stop]
  · prep_regs [r.regs.high]
  · prep_regs [r.regs.pci]
  · prep_regs [r.si]
  · prep_regs [r.last]
  · prep_regs []

end Kernel.Proofs.Direct.PrepMap
