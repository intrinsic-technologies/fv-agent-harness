import Kernel.Spec.Platform

set_option autoImplicit false
set_option Elab.async false

namespace JobChannel.HTTPS.Agent.Low.Irq

open X86 X86.Machine X86.Runtime X86.Helpers

def initialized64 : InitializedBits 64 → InitializedBits 64
  | ⟨v, _⟩ => .ofValue v

def initializedCs (c : Segment) : Segment :=
  { c with
    descriptor := initialized64 c.descriptor
    descriptor_high := initialized64 c.descriptor_high }

namespace CsRefresh

abbrev ICpu := X86.State Kernel.Spec.Uart.Bus

def IrqBindings (L : Kernel.Spec.Layout.LayoutConfig) (sb : Kernel.Spec.Platform.StaticPlatformBindings) :=
  sb.ValidForLayout L ∧ Kernel.Spec.Platform.NumericalPureTotalFor Kernel.Spec.Uart.Bus sb.numerical

def cached (a : Bool) (lo hi : BitVec 64) (c : Segment) : Segment :=
  { c with
    descriptor := ⟨lo, if a then 0x0010000000000000#64 else 0#64⟩
    descriptor_high := ⟨hi, 0xffffffff00000000#64⟩ }

def masked (s : ICpu) (a : Bool) (lo hi : BitVec 64) : ICpu :=
  {s with CS := cached a lo hi s.CS}

def filled (s : ICpu) (lo hi : BitVec 64) : ICpu :=
  {s with CS := initializedCs (cached false lo hi s.CS)}

inductive Related : ICpu → ICpu → Prop
  | same (s : ICpu) : Related s s
  | refresh (s : ICpu) (a : Bool) (lo hi : BitVec 64) :
    Related (masked s a lo hi) (filled s lo hi)

theorem Related.update {s t : ICpu} (h : Related s t) (f : ICpu → ICpu)
    (preserved : ∀ s c, f {s with CS := c} = {f s with CS := c})
    (kept : ∀ s, (f s).CS = s.CS) :
    Related (f s) (f t) := by
  cases h with
  | same => exact .same _
  | refresh s a lo hi =>
    unfold masked filled
    rw [preserved s (cached a lo hi s.CS), preserved s (initializedCs (cached false lo hi s.CS))]
    have e := Related.refresh (f s) a lo hi
    unfold masked filled at e
    rw [kept] at e
    exact e

end CsRefresh

def CsMasked (c : Segment) : Prop :=
  ∃ (a : Bool) (lo hi : BitVec 64), c = CsRefresh.cached a lo hi c

theorem CsMasked.related {s : CsRefresh.ICpu} (h : CsMasked s.CS) :
    CsRefresh.Related s {s with CS := initializedCs s.CS} := by
  obtain ⟨a,lo,hi,e⟩ := h
  have r := CsRefresh.Related.refresh s a lo hi
  have left : CsRefresh.masked s a lo hi = s := by
    unfold CsRefresh.masked
    rw [← e]
  have right : CsRefresh.filled s lo hi = {s with CS := initializedCs s.CS} := by
    change {s with CS := initializedCs (CsRefresh.cached a lo hi s.CS)} = _
    rw [← e]
  rw [left,right] at r
  exact r

end JobChannel.HTTPS.Agent.Low.Irq
