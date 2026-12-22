import Kernel.Proofs.PrepMapTail
import Kernel.Proofs.PrepMapStatusSites
import Kernel.Proofs.PrepMapAccept

namespace Kernel.Proofs.Direct.PrepMap.Status
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {m : Ram} {x : View}
variable {s : Scan} {pc : Addr}

structure Tested (l : Loader) (m : Ram) (s : Scan) (x : View) : Prop where
  pc : x.pc = 0x20a62d
  regs : ScanRegs l x.regs
  zero : x.regs[1].setWidth 8 = 0
  locals : Locals l m s x.ram

theorem signals (ok : Scan.Accept l s) (p : Exhausted l m s x) :
    PrepCert.Cert w l 6 x (Tested l m s) := by
  have stk := p.locals.stack
  have lo : memLoad x.ram 0x123ffc0#64 32 = mark s.low := p.locals.low
  have hi : memLoad x.ram 0x123ffb8#64 32 = mark s.high := p.locals.high
  apply PrepCert.Cert.atPc p.pc
  prep_step (Compare.Checked.site Compare.ip20a618) with [Compare.form,Compare.imm8,p.regs.bp,lo]
  · exact (stk.slot (by decide) (by decide)).1
  prep_step ip20a61c with [PrepCert.Form.setByte,PrepParams.byteWrite,StatusFlags.ofRFLAGS_store]
  prep_step (Compare.Checked.site Compare.ip20a61f) with [Compare.form,Compare.imm8,p.regs.bp,hi]
  · exact (stk.slot (by decide) (by decide)).1
  prep_step ip20a623 with [PrepCert.Form.setByteX,PrepParams.byteWrite,StatusFlags.ofRFLAGS_store]
  prep_step ip20a627 with [PrepCert.Form.orBytesX,PrepParams.byteAlu]
  prep_step ip20a62a with [PrepCert.Form.orBytesX,PrepParams.byteAlu]
  refine .done ⟨rfl,⟨?_,?_,?_,?_,?_,?_⟩,?_,p.locals⟩
  · prep_regs [p.regs.sp]
  · prep_regs [p.regs.bp]
  · prep_regs [p.regs.info]
  · prep_regs [p.regs.stop]
  · prep_regs [p.regs.high]
  · prep_regs [p.regs.pci]
  · prep_regs []
    exact ok.status p.empty x.regs[1] x.regs[6] false false

structure Bound (l : Loader) (m : Ram) (s : Scan) (pc : Addr) (x : View) : Prop where
  ip : x.pc = pc
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  info : x.regs[15] = l.info
  si : x.regs[6] = bump s.conventional
  stop : x.regs[2] = (spanHi (mapRange l)).setWidth 64
  infoLo : x.regs[9].setWidth 32 = l.info.setWidth 32
  infoHi : x.regs[8] = l.info + 52
  mapLo : x.regs[10].setWidth 32 = spanLo (mapRange l)
  locals : Locals l m s x.ram

theorem restore (h : l.Valid w env m) (p : Tested l m s x) :
    PrepCert.Cert w l 8 x (Bound l m s 0x20a6a1) := by
  have stk := p.locals.stack
  have data := p.locals.toCached
  have conv : memLoad x.ram 0x123ffb0#64 64 = bump s.conventional := p.locals.conv
  have iw : memLoad x.ram 0x123ff98#64 64 = packed (infoRange l) := data.infoWord
  have it : memLoad x.ram 0x123ffa0#64 64 = l.info + 52 := data.infoEnd
  have mw : memLoad x.ram 0x123ffa8#64 64 = packed (mapRange l) := data.mapWord
  apply PrepCert.Cert.atPc p.pc
  prep_step ip20a62d with [p.regs.bp,conv]
  · exact (stk.slot (by decide) (by decide)).1
  prep_step ip20a631
  prep_step ip20a633 with [p.regs.bp,iw]
  · exact (stk.slot (by decide) (by decide)).1
  prep_step ip20a637 with [p.regs.bp,it]
  · exact (stk.slot (by decide) (by decide)).1
  prep_step ip20a63b with [p.regs.bp,mw]
  · exact (stk.slot (by decide) (by decide)).1
  prep_jmp8 ip20a63f to 0x20a69c
  map_flag ip20a69c ip20a69f false to 0x20a6a1
  · prep_regs [p.zero] <;> rfl
  refine .done ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,p.locals⟩
  · prep_regs [p.regs.sp]
  · prep_regs [p.regs.bp]
  · prep_regs [p.regs.info]
  · prep_regs []
  · prep_regs [p.regs.stop]
    exact (cursor_end h).symm
  · prep_regs [packed_lo,spanLo,infoRange]
  · prep_regs []
  · prep_regs [packed_lo]

def infoCost (l : Loader) :=
  if condHolds 5 (testSpec false (l.info.setWidth 32) 0xfff00000) then 2 else 4

theorem info (h : l.Valid w env m) (seen : Scan.Seen l l.entries.length s)
    (p : Bound l m s 0x20a6a1 x) :
    PrepCert.Cert w l (infoCost l) x (Bound l m s 0x20a6af) := by
  apply PrepCert.Cert.atPc p.ip
  unfold infoCost
  rcases seen.info_check h false with skip | ⟨lo,hi⟩
  · rw [skip]
    map_flag ip20a6a1 ip20a6a8 true to 0x20a6af
    · prep_regs [p.infoLo]
      exact skip
    exact .done ⟨rfl,p.sp,p.bp,p.info,p.si,p.stop,p.infoLo,p.infoHi,p.mapLo,p.locals⟩
  · rw [lo]
    map_flag ip20a6a1 ip20a6a8 false to 0x20a6aa
    · prep_regs [p.infoLo]
      exact lo
    map_flag ip20a6aa ip20a6ad false to 0x20a6af
    · prep_regs [p.infoHi,p.si]
      exact hi
    exact .done ⟨rfl,p.sp,p.bp,p.info,p.si,p.stop,p.infoLo,p.infoHi,p.mapLo,p.locals⟩

structure Ready (l : Loader) (m : Ram) (s : Scan) (x : View) : Prop where
  pc : x.pc = 0x20a6ce
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  info : x.regs[15] = l.info
  si : x.regs[6] = bump s.conventional
  locals : Locals l m s x.ram

theorem finish (ip : x.pc = 0x20a6c6) (di : x.regs[7] = 1)
    (sp : x.regs[4] = 0x123fef0) (bp : x.regs[5] = 0x123fff0)
    (info : x.regs[15] = l.info) (si : x.regs[6] = bump s.conventional)
    (locals : Locals l m s x.ram) :
    PrepCert.Cert w l 2 x (Ready l m s) := by
  apply PrepCert.Cert.atPc ip
  map_flag_near ip20a6c6 ip20a6c8 false to 0x20a6ce
  · prep_regs [di] <;> rfl
  exact .done ⟨rfl,sp,bp,info,si,locals⟩

def mapCost (l : Loader) :=
  if condHolds 7 (cmpSpec (spanLo (mapRange l)) 0xfffff) then 5 else 8

theorem mapCheck (fits : FitsConventional s (mapRange l))
    (p : Bound l m s 0x20a6af x) :
    PrepCert.Cert w l (mapCost l) x (Ready l m s) := by
  apply PrepCert.Cert.atPc p.ip
  unfold mapCost
  rcases fits with skip | ⟨lo,hi⟩
  · rw [skip]
    prep_step ip20a6af
    map_flag ip20a6b4 ip20a6bb true to 0x20a6c6
    · prep_regs [p.mapLo]
      exact skip
    refine finish rfl ?_ ?_ ?_ ?_ ?_ p.locals
    · prep_regs []
    · prep_regs [p.sp]
    · prep_regs [p.bp]
    · prep_regs [p.info]
    · prep_regs [p.si]
  · rw [lo]
    prep_step ip20a6af
    map_flag ip20a6b4 ip20a6bb false to 0x20a6bd
    · prep_regs [p.mapLo]
      exact lo
    prep_step ip20a6bd
    prep_step ip20a6bf with [p.stop,p.si]
    prep_step ip20a6c2 with [PrepCert.Form.setByteX,PrepParams.byteWrite,StatusFlags.ofRFLAGS_store]
    refine finish rfl ?_ ?_ ?_ ?_ ?_ p.locals
    · prep_regs []
      change mergeGPR 8 (setccSpec (condHolds 6
        (cmpSpec ((spanHi (mapRange l)).setWidth 64) (bump s.conventional)))) 0 = 1
      rw [hi]; rfl
    · prep_regs [p.sp]
    · prep_regs [p.bp]
    · prep_regs [p.info]
    · prep_regs [p.si]

def cost (l : Loader) := 6 + (8 + (infoCost l + mapCost l))

theorem run (h : l.Valid w env m) (seen : Scan.Seen l l.entries.length s)
    (p : Exhausted l m s x) : PrepCert.Cert w l (cost l) x (Ready l m s) :=
  (signals (seen.accept h) p).bind fun _ a =>
    (restore h a).bind fun _ b =>
      (info h seen b).bind fun _ c => mapCheck (seen.fits h).1 c

end Kernel.Proofs.Direct.PrepMap.Status
