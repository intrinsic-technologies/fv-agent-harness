import Kernel.Proofs.PrepMapSkip

namespace Kernel.Proofs.Direct.PrepMap.Reserved
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {m : Ram} {x : View}
variable {s : Scan} {e : Entry} {i : Nat}

def infoCost (l : Loader) (e : Entry) :=
  if condHolds 3 (cmpSpec e.1.base (l.info + 52)) then 4 else 7

theorem infoCheck (clear : MetadataClear e (infoRange l)) (kind : e.2 ≠ 1)
    (p : Passed l m i s e 0x20a8fb x) :
    PrepCert.Cert w l (infoCost l e) x (Chosen l m i s e 0x20a92f) := by
  have data := p.locals.toCached
  have top : memLoad x.ram 0x123ffa0#64 64 = l.info + 52 := data.infoEnd
  have base : memLoad x.ram 0x123ff28#64 64 = l.info := data.infoBase
  have lo : memLoad x.ram 0x123ffc0#64 32 = mark (s.advance e).low := by
    simp only [Scan.advance,ite_eq_right kind]; exact p.locals.low
  have hi : memLoad x.ram 0x123ffb8#64 32 = mark (s.advance e).high := by
    simp only [Scan.advance,ite_eq_right kind]; exact p.locals.high
  have conv : memLoad x.ram 0x123ffb0 64 = bump (s.advance e).conventional := by
    simp only [Scan.advance,ite_eq_right kind]; exact p.locals.conv
  have bp := p.range.regs.bp
  change condHolds 3 (cmpSpec e.1.base (l.info + 52)) = true ∨
    (condHolds 3 (cmpSpec e.1.base (l.info + 52)) = false ∧
      condHolds 2 (cmpSpec l.info (endAddr e)) = false) at clear
  apply PrepCert.Cert.atPc p.ip
  unfold infoCost
  rcases clear with skip | ⟨lower,above⟩
  · rw [skip]
    prep_step (Compare.Checked.site Compare.ip20a8fb) with
      [Compare.form,Compare.regMem64,bp,p.range.base,top]
    · exact (data.stack.slot (by decide) (by decide)).1
    refine branch ip20a8ff true 0x20a929 rfl ?_ (by decide +kernel)
      (by unfold inText; decide) ?_
    · prep_regs [StatusFlags.ofRFLAGS_store,p.range.base]
      exact skip
    prep_step ip20a929 with [bp,hi]
    · exact (data.stack.slot (by decide) (by decide)).1
    prep_step ip20a92c with [bp,lo]
    · exact (data.stack.slot (by decide) (by decide)).1
    refine .done ⟨rfl,?_,?_,?_,data,conv⟩
    · map_regs p.range
    · prep_regs []
    · prep_regs []
  · rw [lower]
    prep_step (Compare.Checked.site Compare.ip20a8fb) with
      [Compare.form,Compare.regMem64,bp,p.range.base,top]
    · exact (data.stack.slot (by decide) (by decide)).1
    refine branch ip20a8ff false 0x20a901 rfl ?_ (by decide +kernel)
      (by unfold inText; decide) ?_
    · prep_regs [StatusFlags.ofRFLAGS_store,p.range.base]
      exact lower
    prep_step ip20a901 with [bp,hi]
    · exact (data.stack.slot (by decide) (by decide)).1
    prep_step ip20a904 with [bp,lo]
    · exact (data.stack.slot (by decide) (by decide)).1
    prep_step (Compare.Checked.site Compare.ip20a907) with
      [Compare.form,Compare.memReg64,bp,p.range.last,base]
    · exact (data.stack.slot (by decide) (by decide)).1
    refine branchNear ip20a90e false 0x20a914 rfl ?_ (by decide +kernel)
      (by unfold inText; decide) ?_
    · prep_regs [StatusFlags.ofRFLAGS_store,p.range.last]
      exact above
    prep_jmp8 ip20a914 to 0x20a92f
    refine .done ⟨rfl,?_,?_,?_,data,conv⟩
    · map_regs p.range
    · prep_regs []
    · prep_regs []

def cost (l : Loader) (e : Entry) :=
  lowCost e + (highCost e + (mapCost l e + (infoCost l e + 4)))

theorem run (h : l.Valid w env m) (atIndex : l.entries[i]? = some e)
    (kind : e.2 ≠ 1) (p : Classified l m i s e x) :
    PrepCert.Cert w l (cost l e) x (Applied l m i s e) := by
  obtain ⟨a,b,c,d⟩ := reserved_checks h atIndex kind
  exact (low a kind p).bind fun _ passed =>
    (high b passed).bind fun _ checked =>
      (mapCheck c checked).bind fun _ next =>
        (infoCheck d kind next).bind fun _ flags => writeMarks flags

end Kernel.Proofs.Direct.PrepMap.Reserved
