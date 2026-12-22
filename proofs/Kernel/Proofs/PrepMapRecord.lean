import Kernel.Proofs.PrepMapSetup
import Kernel.Proofs.PrepMapRecordSites
import Kernel.Proofs.PrepMapCompareLift

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {m : Ram} {x : View}
variable {s : Scan} {e : Entry} {i : Nat}

structure Fetched (l : Loader) (m : Ram) (i : Nat) (s : Scan) (e : Entry) (x : View) : Prop where
  pc : x.pc = 0x20a82a
  regs : ScanRegs l x.regs
  si : x.regs[6] = cursor l (i+1)
  record : x.regs[11] = cursor l i
  base : x.regs[14] = e.1.base
  size : x.regs[1] = bump e.1.size
  last : x.regs[10] = endAddr e
  one : x.regs[12] = 1
  locals : Locals l m s x.ram

structure Classified (l : Loader) (m : Ram) (i : Nat) (s : Scan) (e : Entry) (x : View) : Prop where
  pc : x.pc = if e.2 = 1 then 0x20a835 else 0x20a8bb
  regs : ScanRegs l x.regs
  si : x.regs[6] = cursor l (i+1)
  base : x.regs[14] = e.1.base
  size : x.regs[1] = bump e.1.size
  last : x.regs[10] = endAddr e
  one : x.regs[12] = 1
  locals : Locals l m s x.ram

structure Applied (l : Loader) (m : Ram) (i : Nat) (s : Scan) (e : Entry) (x : View) : Prop where
  pc : x.pc = 0x20a7f3
  regs : ScanRegs l x.regs
  si : x.regs[6] = cursor l (i+1)
  last : x.regs[10] = endAddr e
  ok : x.regs[12] = 0
  locals : Locals l m (s.advance e) x.ram

theorem fetch (h : l.Valid w env m) (seen : Scan.Seen l i s)
    (atIndex : l.entries[i]? = some e) (p : Head l m i s x) :
    PrepCert.Cert w l 19 x (Fetched l m i s e) := by
  have hi := (List.getElem?_eq_some_iff.mp atIndex).choose
  have read := record_at (valid_stack h p.locals.toCached.outside) atIndex
  have guard := PrepRam.span_read read.safe read.backed
  have wide := cursor_wide h (Nat.le_of_lt hi)
  have base : memLoad x.ram (cursor l i + 4#64) 64 = e.1.base := read.base
  have size : memLoad x.ram (cursor l i + 12#64) 64 = bump e.1.size := read.size
  apply PrepCert.Cert.atPc p.pc
  prep_step ip20a7b0 with [p.si,wide]
  prep_step ip20a7b3 with [read.len]
  · simpa using PrepRam.read_sub guard 0 4 (by decide)
  prep_step ip20a7b6
  map_flag ip20a7bc ip20a7bf false to 0x20a7c1
  · prep_regs [] <;> rfl
  prep_step ip20a7c1 with [add32Imm8,p.len]
  map_flag ip20a7c4 ip20a7c6 false to 0x20a7c8
  · prep_regs []
    exact record_room h hi
  prep_step ip20a7c8 with [base]
  · exact PrepRam.read_sub guard 4 8 (by decide)
  prep_step ip20a7cc with [size]
  · exact PrepRam.read_sub guard 12 8 (by decide)
  prep_step ip20a7d0
  prep_step ip20a7d3
  refine branch ip20a7d6 false 0x20a7d8 rfl ?_ (by decide +kernel)
    (by unfold inText; decide) ?_
  · prep_regs [StatusFlags.ofRFLAGS_store]
    exact read.no_carry
  prep_step ip20a7d8 with [add32,p.si]
  prep_step ip20a7da with [add32Imm8]
  map_flag ip20a7dd ip20a7e0 false to 0x20a7e2
  · rename_i q
    prep_regs []
    exact read.nonzero (oracleBit q)
  map_flag ip20a7e2 ip20a7e5 true to 0x20a82a
  · prep_regs [p.prev]
    exact seen.ordered_test atIndex
  refine .done ⟨rfl,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,p.locals⟩
  · prep_regs [p.regs.sp]
  · prep_regs [p.regs.bp]
  · prep_regs [p.regs.info]
  · prep_regs [p.regs.stop]
  · prep_regs [p.regs.high]
  · prep_regs [p.regs.pci]
  · prep_regs []
    exact cursor_add h hi
  · prep_regs []
  · prep_regs []
  · prep_regs []
  · prep_regs [endAddr]
  · prep_regs []

theorem classify (h : l.Valid w env m) (atIndex : l.entries[i]? = some e)
    (p : Fetched l m i s e x) : PrepCert.Cert w l 2 x (Classified l m i s e) := by
  have read := record_at (valid_stack h p.locals.toCached.outside) atIndex
  have guard := PrepRam.span_read read.safe read.backed
  have tag : memLoad x.ram (cursor l i + 20#64) 32 = e.2.toBitVec := read.kind
  apply PrepCert.Cert.atPc p.pc
  prep_step (Compare.Checked.site Compare.ip20a82a) with [Compare.form,Compare.imm8X,p.record,tag]
  · exact PrepRam.read_sub guard 20 4 (by decide)
  prep_jcc_near ip20a82f to 0x20a8bb else 0x20a835
  refine .done ⟨?_,p.regs,p.si,p.base,p.size,p.last,p.one,p.locals⟩
  change (if condHolds 5 (StatusFlags.ofRFLAGS ((cmpSpec e.2.toBitVec 1).store x.flags))
    then (0x20a8bb : Addr) else 0x20a835) = _
  rw [StatusFlags.ofRFLAGS_store,kind_test]
  by_cases yes : e.2 = 1 <;> simp [yes]

theorem readRange (h : l.Valid w env m) (seen : Scan.Seen l i s)
    (atIndex : l.entries[i]? = some e) (p : Head l m i s x) :
    PrepCert.Cert w l 21 x (Classified l m i s e) :=
  (fetch h seen atIndex p).bind fun _ r => classify h atIndex r

end Kernel.Proofs.Direct.PrepMap
