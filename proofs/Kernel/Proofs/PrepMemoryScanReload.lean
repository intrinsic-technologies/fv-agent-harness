import Kernel.Proofs.PrepMemoryScanCall

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {x : View} {r : PhysRange} {i : Nat}

structure Reloaded (l : Loader) (i : Nat) (r : PhysRange) (x : View) : Prop where
  regs : ScanRegs l i x
  fields : Endpoints r x
  len : x.regs[14].setWidth 32 = spanLen r

def clearsStage (r : PhysRange) := condHolds 7 (cmpSpec (spanLo r) 0x803fff)

theorem scan_reload (h : SpanBack i r x) (slots : ScanSlots l x.ram) (bank : Bank x.ram) :
    PrepCert.Cert w l 8 x (fun y => y.pc = (if clearsStage r then 0x20aa8e else 0x20aa85) ∧
      y.ram = x.ram ∧ Reloaded l i r y) := by
  apply PrepCert.Cert.atPc h.pc
  map_flag ip20aa67 ip20aa69 false to 0x20aa6b
  · prep_regs [h.ax]
    rfl
  prep_step ip20aa6b with [cmpImm32,h.regs.lo]
  prep_step ip20aa71 with [h.regs.bp,slots.mods]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20aa75 with [h.regs.bp,slots.bytes]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20aa79
  prep_step ip20aa7e
  prep_jcc ip20aa83 to 0x20aa8e else 0x20aa85
  refine .done ⟨rfl,rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · simpa using h.regs.sp
  · simpa using h.regs.bp
  · simpa using slots.mods
  · simpa using slots.bytes
  · simpa using h.regs.offset
  · simpa using h.regs.index
  · simp
  · simpa using h.regs.lo
  · simpa using h.regs.hi
  · simpa using h.len

def stageTests (r : PhysRange) : Nat := if clearsStage r then 0 else 2

theorem scan_stage (ok : Checks i r) (pc : x.pc = if clearsStage r then 0x20aa8e else 0x20aa85)
    (h : Reloaded l i r x) :
    PrepCert.Cert w l (stageTests r) x (fun y => y.pc = 0x20aa8e ∧
      y.ram = x.ram ∧ Reloaded l i r y) := by
  unfold stageTests
  cases eq : clearsStage r with
  | true =>
    rw [eq] at pc
    exact .done ⟨pc,rfl,h⟩
  | false =>
    rw [eq] at pc
    have ip : x.pc = 0x20aa85 := pc
    map_flag ip20aa85 ip20aa8c false to 0x20aa8e
    · prep_regs [h.fields.hi]
      exact ok.2.2.2 eq
    exact .done ⟨rfl,rfl,⟨h.regs.sp,h.regs.bp,h.regs.cx,h.regs.dx,h.regs.offset,
      h.regs.index,h.regs.si⟩,⟨h.fields.lo,h.fields.hi⟩,h.len⟩

end Kernel.Proofs.Direct.PrepMemory
