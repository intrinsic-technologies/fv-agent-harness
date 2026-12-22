import Harness.Proofs.ProcessSlotEffect

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86.Machine
open JobChannel.Startup

abbrev FormFamily :=
  ∀ {home : Window.Home} {live : Window.Present},
    Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live →
    List UInt8 → (Nat → Bool) → Prop

def certifiedForm {home : Window.Home} {live : Window.Present} (guest phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8)
    (next : Nat → Bool) : Prop :=
  ∃ (forms : FormFamily) (out : Nat → Bool),
    SlotTransportFor forms ∧ forms guest phys known s bytes out ∧
    ∀ i, next i = true → out i = true

def CertifiedTransport : Prop := SlotTransportFor certifiedForm

theorem SlotTransportFor.certify {forms : FormFamily}
    {home : Window.Home} {live : Window.Present} {guest phys : Bindings}
    {known out next : Nat → Bool} {s : Virtual.Cpu home live} {bytes : List UInt8}
    (proof : SlotTransportFor forms) (site : forms guest phys known s bytes out)
    (le : ∀ i, next i = true → out i = true) :
    certifiedForm guest phys known s bytes next :=
  ⟨forms,out,proof,site,le⟩

theorem certifiedTransport : CertifiedTransport := by
  intro guest w e sig b j p home live boot
  dsimp only
  intro s t bytes known next cov user step event irq clear root mapped ready agree cert
    code gstep ready'
  obtain ⟨forms,out,proof,site,le⟩ := cert
  obtain ⟨user',clear',root',mapped',agree'⟩ :=
    proof guest w e sig b j p home live boot s t bytes known out cov user step event irq
      clear root mapped ready agree site code gstep ready'
  exact ⟨user',clear',root',mapped',agree'.mono le⟩

end Harness.Proofs.ProcessSlotTransport
