import Kernel.Proofs.PrepMapWrite

namespace Kernel.Proofs.Direct.PrepMap.Reserved
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {m : Ram} {x : View}
variable {s : Scan} {e : Entry} {i : Nat}

structure Passed (l : Loader) (m : Ram) (i : Nat) (s : Scan) (e : Entry)
    (pc : Addr) (x : View) : Prop where
  ip : x.pc = pc
  range : RangeRegs l i e x.regs
  locals : Locals l m s x.ram

def lowCost (e : Entry) :=
  if condHolds 7 (cmpSpec e.1.base 0x3fffffff) then 2 else 4

theorem low (clear : condHolds 7 (cmpSpec e.1.base 0x3fffffff) = true ∨
      (condHolds 7 (cmpSpec e.1.base 0x3fffffff) = false ∧
       condHolds 7 (cmpSpec (endAddr e) 0x100000) = false))
    (kind : e.2 ≠ 1) (p : Classified l m i s e x) :
    PrepCert.Cert w l (lowCost e) x (Passed l m i s e 0x20a8d1) := by
  have ip := p.pc
  rw [ite_eq_right kind] at ip
  apply PrepCert.Cert.atPc ip
  unfold lowCost
  rcases clear with skip | ⟨lo,hi⟩
  · rw [skip]
    map_flag ip20a8bb ip20a8c2 true to 0x20a8d1
    · prep_regs [p.base]
      exact skip
    exact .done ⟨rfl,p.range,p.locals⟩
  · rw [lo]
    map_flag ip20a8bb ip20a8c2 false to 0x20a8c4
    · prep_regs [p.base]
      exact lo
    map_flag_near ip20a8c4 ip20a8cb false to 0x20a8d1
    · prep_regs [p.last]
      exact hi
    exact .done ⟨rfl,p.range,p.locals⟩

def highCost (e : Entry) :=
  if condHolds 7 (cmpSpec e.1.base 0x3fffffffff) then 3 else 5

theorem high (clear : DeviceClear e 0x3fffffffff 0x100000001 3 false)
    (p : Passed l m i s e 0x20a8d1 x) :
    PrepCert.Cert w l (highCost e) x (Passed l m i s e 0x20a8e9) := by
  apply PrepCert.Cert.atPc p.ip
  unfold highCost
  rcases clear with skip | ⟨lo,hi⟩
  · rw [skip]
    prep_step ip20a8d1
    map_flag ip20a8db ip20a8de true to 0x20a8e9
    · prep_regs [p.range.base]
      exact skip
    refine .done ⟨rfl,?_,p.locals⟩
    map_regs p.range
  · rw [lo]
    prep_step ip20a8d1
    map_flag ip20a8db ip20a8de false to 0x20a8e0
    · prep_regs [p.range.base]
      exact lo
    map_flag_near ip20a8e0 ip20a8e3 false to 0x20a8e9
    · prep_regs [p.range.last,p.range.regs.high]
      exact hi
    refine .done ⟨rfl,?_,p.locals⟩
    map_regs p.range

def mapCost (l : Loader) (e : Entry) :=
  if condHolds 3 (cmpSpec e.1.base (cursor l l.entries.length)) then 2 else 4

theorem mapCheck (clear : MetadataClear e (mapRange l))
    (p : Passed l m i s e 0x20a8e9 x) :
    PrepCert.Cert w l (mapCost l e) x (Passed l m i s e 0x20a8fb) := by
  have mapBase : memLoad x.ram 0x123ff20#64 64 = l.map := p.locals.toCached.mapBase
  change condHolds 3 (cmpSpec e.1.base (cursor l l.entries.length)) = true ∨
    (condHolds 3 (cmpSpec e.1.base (cursor l l.entries.length)) = false ∧
      condHolds 2 (cmpSpec l.map (endAddr e)) = false) at clear
  apply PrepCert.Cert.atPc p.ip
  unfold mapCost
  rcases clear with skip | ⟨lo,hi⟩
  · rw [skip]
    map_flag ip20a8e9 ip20a8ec true to 0x20a8fb
    · prep_regs [p.range.base,p.range.regs.stop]
      exact skip
    exact .done ⟨rfl,p.range,p.locals⟩
  · rw [lo]
    map_flag ip20a8e9 ip20a8ec false to 0x20a8ee
    · prep_regs [p.range.base,p.range.regs.stop]
      exact lo
    prep_step (Compare.Checked.site Compare.ip20a8ee) with
      [Compare.form,Compare.memReg64,p.range.regs.bp,p.range.last,mapBase]
    · exact (p.locals.stack.slot (by decide) (by decide)).1
    refine branchNear ip20a8f5 false 0x20a8fb rfl ?_ (by decide +kernel)
      (by unfold inText; decide) ?_
    · prep_regs [StatusFlags.ofRFLAGS_store,p.range.last]
      exact hi
    exact .done ⟨rfl,p.range,p.locals⟩

end Kernel.Proofs.Direct.PrepMap.Reserved
