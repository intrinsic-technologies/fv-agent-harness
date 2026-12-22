import Kernel.Proofs.FlowCertAdminCoverage
import Kernel.Proofs.FlowCertAdminPhase
import Kernel.Proofs.NicAdminLoadPlan
import Kernel.Proofs.NicBarRetire
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions NicAdmin
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i j : Nat} {o : StepObs}

theorem AdminInput.dma {p : Addr} (hp : AdminInput p) : Dma p := by
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  unfold AdminInput Window at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem AdminInput.ordinary (edge : Edge e sig i b c o) (pre : AdminQuiet b)
    (q : NicExec.Quiet w e sig i b c o) :
    Frame AdminInput b.cpu.external c.cpu.external := by
  obtain ⟨_,ret,fr⟩ := q.retired
  have kept := (pre.edge edge ret q.tracked.quiet.2.2
    (fr.mono fun _ hp => .inr (hp.bar b.nic.cfg))).2.1
  refine Frame.trans (fr.mono ?_) (kept.mono fun _ hp => .inl hp)
  intro p hp
  left
  rw [pre.dma]
  exact hp.dma

theorem AdminInput.load (edge : Edge e sig i b c o) (pre : AdminQuiet b)
    (q : LoadCheck w e sig i b c o) :
    Frame AdminInput b.cpu.external c.cpu.external := by
  rcases q with irq | ⟨_,_,load⟩
  · exact AdminInput.ordinary edge pre irq.quiet
  · exact (pre.edge edge load.retired load.tracked.quiet.2.2 (.refl _)).2.1.mono
      fun _ hp => .inl hp

theorem AdminInput.through (path : Span e sig (NicExec.Quiet w e sig) i b j c)
    (pre : AdminQuiet b) : Frame AdminInput b.cpu.external c.cpu.external := by
  refine (path.fold (fun _ a => AdminQuiet a ∧
    Frame AdminInput b.cpu.external a.cpu.external) ⟨pre,.refl _⟩ ?_).2
  rintro _ x y obs ⟨h,prev⟩ edge q
  obtain ⟨_,ret,fr⟩ := q.retired
  exact ⟨(h.edge edge ret q.tracked.quiet.2.2 (fr.mono fun _ hp => .inr (hp.bar x.nic.cfg))).1,
    prev.trans (AdminInput.ordinary edge h q)⟩

theorem AdminInput.guarded (path : Span e sig (NicExec.Guarded w e sig) i b j c)
    (pre : AdminQuiet b) : Frame AdminInput b.cpu.external c.cpu.external :=
  AdminInput.through (w := w) (path.map fun _ _ _ _ _ q => q.1) pre

end Kernel.Proofs.Direct.FlowCert
