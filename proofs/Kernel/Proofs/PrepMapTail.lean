import Kernel.Proofs.PrepMapRecord

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {m : Ram} {x : View}
variable {s : Scan} {e : Entry} {i : Nat}

structure Counted (l : Loader) (m : Ram) (i : Nat) (s : Scan) (x : View) : Prop where
  pc : x.pc = 0x20a80a
  regs : ScanRegs l x.regs
  len : x.regs[1].setWidth 32 = remaining l i
  si : x.regs[6] = cursor l i
  last : x.regs[10] = bump s.last
  more : x.regs[9].setWidth 8 = setccSpec (decide (i < l.entries.length))
  locals : Locals l m s x.ram

structure Exhausted (l : Loader) (m : Ram) (s : Scan) (x : View) : Prop where
  pc : x.pc = 0x20a618
  regs : ScanRegs l x.regs
  empty : x.regs[9].setWidth 8 = 0
  locals : Locals l m s x.ram

theorem countTail (h : l.Valid w env m) (atIndex : l.entries[i]? = some e)
    (p : Applied l m i s e x) :
    PrepCert.Cert w l 7 x (Counted l m (i+1) (s.advance e)) := by
  have hi : i+1 ≤ l.entries.length := (List.getElem?_eq_some_iff.mp atIndex).choose
  have diff := remaining_diff h hi
  have more := more_records h hi
  have last := p.last.trans ((record_at h atIndex).next_last s)
  apply PrepCert.Cert.atPc p.pc
  map_flag ip20a7f3 ip20a7f7 false to 0x20a7f9
  · prep_regs [p.ok] <;> rfl
  map_flag_near ip20a7f9 ip20a7fc false to 0x20a802
  · prep_regs [p.ok] <;> rfl
  prep_step ip20a802 with [p.regs.stop]
  prep_step ip20a804 with [sub32,p.si,diff]
  prep_step ip20a806 with [PrepCert.Form.setByteX,PrepParams.byteWrite,StatusFlags.ofRFLAGS_store]
  refine .done ⟨rfl,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,p.locals⟩
  · prep_regs [p.regs.sp]
  · prep_regs [p.regs.bp]
  · prep_regs [p.regs.info]
  · prep_regs [p.regs.stop]
  · prep_regs [p.regs.high]
  · prep_regs [p.regs.pci]
  · prep_regs [diff]
  · prep_regs [p.si]
  · prep_regs [last]
  · prep_regs [PrepParams.low_byte]
    exact congrArg setccSpec more

theorem backEdge (h : l.Valid w env m) (hi : i < l.entries.length)
    (p : Counted l m i s x) : PrepCert.Cert w l 5 x (Head l m i s) := by
  have short := short_tail h (Nat.le_of_lt hi)
  rw [decide_eq_false (Nat.ne_of_lt hi)] at short
  have more := more_records h (Nat.le_of_lt hi)
  rw [decide_eq_true hi] at more
  apply PrepCert.Cert.atPc p.pc
  map_flag_near ip20a80a ip20a80d false to 0x20a813
  · prep_regs [p.len]
    exact short
  prep_step ip20a813 with [p.last]
  map_flag ip20a816 ip20a818 true to 0x20a7b0
  · prep_regs [p.regs.stop,p.si]
    exact more
  refine .done ⟨rfl,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,p.locals⟩
  · prep_regs [p.regs.sp]
  · prep_regs [p.regs.bp]
  · prep_regs [p.regs.info]
  · prep_regs [p.regs.stop]
  · prep_regs [p.regs.high]
  · prep_regs [p.regs.pci]
  · prep_regs [p.len]
  · prep_regs [p.si]
  · prep_regs []

theorem exitEdge (h : l.Valid w env m) (p : Counted l m l.entries.length s x) :
    PrepCert.Cert w l 2 x (Exhausted l m s) := by
  have short := short_tail h (Nat.le_refl _)
  rw [decide_eq_true rfl] at short
  have empty := p.more
  rw [decide_eq_false (Nat.lt_irrefl _)] at empty
  apply PrepCert.Cert.atPc p.pc
  map_flag_near ip20a80a ip20a80d true to 0x20a618
  · prep_regs [p.len]
    exact short
  exact .done ⟨rfl,p.regs,empty,p.locals⟩

end Kernel.Proofs.Direct.PrepMap
