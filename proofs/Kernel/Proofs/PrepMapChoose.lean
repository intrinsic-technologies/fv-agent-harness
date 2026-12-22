import Kernel.Proofs.PrepMapWrite
import Kernel.Proofs.PrepMapUsableSites

namespace Kernel.Proofs.Direct.PrepMap.Usable
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {m : Ram} {x : View}
variable {s : Scan} {e : Entry} {i : Nat} {pc : Addr}

structure Measured (l : Loader) (m : Ram) (i : Nat) (s : Scan) (e : Entry) (x : View) : Prop where
  pc : x.pc = 0x20a844
  range : RangeRegs l i e x.regs
  one : x.regs[12] = 1
  cached : Cached l m x.ram
  conv : memLoad x.ram 0x123ffb0 64 = bump (s.advance e).conventional
  low : memLoad x.ram 0x123ffc0 32 = mark s.low
  high : memLoad x.ram 0x123ffb8 32 = mark s.high

theorem measure (kind : e.2 = 1) (p : Classified l m i s e x) :
    PrepCert.Cert w l 4 x (Measured l m i s e) := by
  have ip := p.pc
  rw [ite_eq_left kind] at ip
  have stk := p.locals.stack
  have conv : memLoad x.ram 0x123ffb0#64 64 = bump s.conventional := p.locals.conv
  apply PrepCert.Cert.atPc ip
  prep_step ip20a835 with [p.base]
  prep_step ip20a838 with [p.regs.bp,conv]
  · exact (stk.slot (by decide) (by decide)).1
  prep_step ip20a83c with [StatusFlags.ofRFLAGS_store,p.size]
  prep_step ip20a840 with [p.regs.bp]
  · exact stk.slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  refine .done ⟨rfl,?_,?_,p.locals.toCached.store _ (by decide) (by decide),?_,?_,?_⟩
  · map_regs p.range
  · prep_regs [p.one]
  · prep_regs []
    exact move_conv kind s _
  · prep_regs []
    exact p.locals.low
  · prep_regs []
    exact p.locals.high

structure Checking (l : Loader) (m : Ram) (i : Nat) (s : Scan) (e : Entry)
    (pc : Addr) (x : View) : Prop extends Chosen l m i s e pc x where
  copy : x.regs[11] = 0x100000001

theorem choose (h : l.Valid w env m) (atIndex : l.entries[i]? = some e)
    (kind : e.2 = 1) (p : Measured l m i s e x) :
    PrepCert.Cert w l 14 x (Checking l m i s e 0x20a87d) := by
  have read := record_at h atIndex
  have stk := p.cached.stack
  have r := p.range
  have lo : memLoad x.ram 0x123ffc0#64 32 = mark s.low := p.low
  have hi : memLoad x.ram 0x123ffb8#64 32 = mark s.high := p.high
  apply PrepCert.Cert.atPc p.pc
  prep_step ip20a844 with [r.last]
  prep_step ip20a84b with [r.regs.bp,lo]
  · exact (stk.slot (by decide) (by decide)).1
  prep_step ip20a84e
  prep_step ip20a850 with [cmov32X,StatusFlags.ofRFLAGS_store,p.one]
  prep_step ip20a854 with [r.base]
  prep_step ip20a85b with [cmov32,StatusFlags.ofRFLAGS_store]
  prep_step ip20a85e
  prep_step ip20a868 with [r.last]
  prep_step ip20a86b with [r.regs.bp,hi]
  · exact (stk.slot (by decide) (by decide)).1
  prep_step ip20a86e
  prep_step ip20a870 with [cmov32X,StatusFlags.ofRFLAGS_store,p.one]
  prep_step ip20a874 with [r.regs.high]
  prep_step ip20a877 with [r.base,r.regs.high]
  prep_step ip20a87a with [cmov32,StatusFlags.ofRFLAGS_store]
  refine .done ⟨⟨rfl,?_,?_,?_,p.cached,p.conv⟩,?_⟩
  · map_regs r
  · prep_regs []
    exact read.move_high kind s
  · prep_regs []
    exact read.move_low kind s
  · prep_regs []

end Kernel.Proofs.Direct.PrepMap.Usable
