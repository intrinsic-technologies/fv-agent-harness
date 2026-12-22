import Harness.Proofs.IrqCsCore
import Harness.Proofs.TrapSysret

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
open X86 X86.Machine X86.Runtime X86.Helpers
open scoped X86.Machine.Hardware

structure Ready (s : ICpu) : Prop where
  cs : CsMasked s.CS
  flat : X86Proofs.FlatCode64 s.CS
  loaded : X86Proofs.FlatCode64 (initializedCs s.CS)
  pe : s.CR0.extractLsb' 0 1 = 1#1
  lma : s.IA32_EFER.LMA = 1#1

def gate (s : ICpu) : ICpu := {s with CS := initializedCs s.CS}

inductive Aligned : ICpu → ICpu → Prop
  | same (s : ICpu) : Aligned s s
  | live (s : ICpu) (ok : Ready s) : Aligned s (gate s)

variable {s t : ICpu}

theorem Aligned.weak (h : Aligned s t) : Related s t := by
  cases h with
  | same => exact .same _
  | live ok => exact ok.cs.related

theorem Aligned.write (h : Aligned s t) (f : ICpu → ICpu)
    (overwritten : ∀ s c, f {s with CS := c} = f s) :
    Aligned (f s) (f t) := by
  cases h with
  | same => exact .same _
  | live ok =>
    unfold gate
    rw [overwritten s (initializedCs s.CS)]
    exact .same _

theorem Ready.transfer (h : Ready s) (cs : t.CS = s.CS)
    (kept : (t.CR0, t.IA32_EFER.LMA) = (s.CR0, s.IA32_EFER.LMA)) : Ready t := by
  obtain ⟨cr,e⟩ := Prod.mk.inj kept
  exact ⟨cs.symm ▸ h.cs, by rw [cs]; exact h.flat, by rw [cs]; exact h.loaded, by rw [cr]; exact h.pe, e.trans h.lma⟩

theorem Aligned.update (h : Aligned s t) (f : ICpu → ICpu)
    (preserved : ∀ s c, f {s with CS := c} = {f s with CS := c})
    (kept : ∀ s, (f s).CS = s.CS)
    (mode : ∀ s, ((f s).CR0, (f s).IA32_EFER.LMA) = (s.CR0, s.IA32_EFER.LMA)) :
    Aligned (f s) (f t) := by
  cases h with
  | same => exact .same _
  | live ok =>
    have live := Aligned.live (f s) (ok.transfer (kept s) (mode s))
    unfold gate at live ⊢
    rw [preserved s (initializedCs s.CS)]
    rw [kept s] at live
    exact live

private theorem modeEq (s : ICpu) (pe : s.CR0.extractLsb' 0 1 = 1#1)
    (lma : s.IA32_EFER.LMA = 1#1) :
    Current_Mode.run s = (.ok .IA32e_Mode, s) := by
  exact JobChannel.HTTPS.Agent.Low.Trap.currentMode_run_ia32e s pe lma

theorem Ready.current (h : Ready s) :
    Current_Mode.run s = (.ok .IA32e_Mode, s) ∧
    Current_Mode.run (gate s) = (.ok .IA32e_Mode, gate s) :=
  ⟨modeEq _ h.pe h.lma, modeEq _ h.pe h.lma⟩

theorem Ready.long (h : Ready s) :
    In_64Bit_Mode.run s = (.ok true, s) ∧
    In_64Bit_Mode.run (gate s) = (.ok true, gate s) :=
  ⟨h.flat.is64Bit s h.lma, h.loaded.is64Bit (gate s) h.lma⟩

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
