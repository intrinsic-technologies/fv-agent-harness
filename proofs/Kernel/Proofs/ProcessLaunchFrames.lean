import Kernel.Proofs.ProcessLaunchKeep

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {i : Fin 16} {p : Addr} {w : InitialWorld} {r : Role}
  {x y z t u q : View}

theorem programHigh (hp : ProgramKeep i p) : 0x1a00000 ≤ p.toNat := by
  rcases hp with table | data
  · exact (UserState.pages_area i _ table).1
  · have low : 47*2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
    unfold ProgramData Window at data
    omega

theorem programOther (hp : ProgramKeep i p) (ne : i ≠ r.slot) : AcrossRole r.slot p := by
  rcases hp with table | data
  · exact AcrossRole.pages ne table
  · apply Or.inr
    apply Or.inr
    apply Registry.outside_bytes ne
    have sizes : ∀ j : Fin 16, 0x2000007 ≤ c6iMetalLayout.slotSize j := by decide
    have enough := sizes i
    change (c6iMetalLayout.slotBase i).toNat ≤ p.toNat ∧
      p.toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i
    unfold ProgramData Window at data
    omega

theorem finishFrame (d : Directory u q) (b : Handoff q t) :
    Frame (ProgramKeep i) u.ram t.ram := by
  refine (d.frame.mono ?_).trans (b.frame.mono ?_)
  · intro p hp
    have := programHigh hp
    unfold DirectoryKeep Window
    omega
  · intro p hp
    have := programHigh hp
    apply PipeKeep.high (by omega)
    unfold Window
    omega

def Images (w : InitialWorld) (m : Ram) : Prop :=
  ∀ r : Role, KeptImage m r.slot (r.bytes w)

variable [Kernel.Proofs.NetworkConfig]

theorem allImages (svc : KeptImage y.ram Role.service.slot (Role.service.bytes w))
    (tools : RoleInstalled w .tools y z) (ti : KeptImage z.ram Role.tools.slot (Role.tools.bytes w))
    (core : RoleInstalled w .core z u) (ci : KeptImage u.ram Role.core.slot (Role.core.bytes w))
    (d : Directory u q) (b : Handoff q t) : Images w t.ram := by
  intro r
  refine KeptImage.frame ?_ (finishFrame d b)
  cases r with
  | service =>
    exact svc.frame ((tools.frame.mono (fun _ hp => programOther hp (r := .tools) (by decide))).trans
      (core.frame.mono fun _ hp => programOther hp (r := .core) (by decide)))
  | tools => exact ti.frame (core.frame.mono fun _ hp => programOther hp (r := .core) (by decide))
  | core => exact ci

end Kernel.Proofs.Direct.ProcessLaunch
