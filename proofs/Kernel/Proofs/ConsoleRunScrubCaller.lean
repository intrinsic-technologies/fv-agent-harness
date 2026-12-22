import Kernel.Proofs.ConsoleRunInstallFields
import Kernel.Proofs.LoaderBoundaryColdEnter
import Kernel.Proofs.DmaRunBootDevice
import Kernel.Proofs.KeyWipeBridgePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload.AtScrub
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry EntryRestore RunService
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c z b₀ : PlatformState} {k i s j : Nat} {o : StepObs} {up : Bool}
  (h : AtScrub w e sig b₀ s z i b up j c)

omit [Kernel.Proofs.NetworkConfig] in
theorem controller (step : KeyHandoff.HandoffStep e sig k a c o)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) :
    (o.mmioWrites = [] ∧ CpuDma e sig k a) ∧ EgressRun.RegisterStep e sig k a c o := by
  obtain ⟨m,ret,kept⟩ := step.retired
  have quiet := step.quiet.2.2
  refine ⟨⟨quiet,m,ret,kept.mono ?_⟩,?_,m,ret,kept.mono ?_⟩
  · intro p hp
    exact .inl (dma.symm ▸ hp)
  · rw [quiet]
    intro _ mem
    contradiction
  · exact fun _ hp => .inr (EgressRun.config_rest a.nic.cfg hp).1

include h

theorem keep : Frame (consoleKeep w) z.cpu.external c.cpu.external := by
  apply (LoaderBoundary.handoffFrame h.head).trans
  apply h.done.frame.mono
  rintro p ⟨stable,page,boot,_⟩
  exact ⟨boot,page,stable⟩

theorem initial (init : RoleLoader.Initial w z.cpu.external) :
    RoleLoader.Initial w c.cpu.external :=
  init.console h.done.ready.cpu.world h.keep

theorem counters : Frame CounterBytes z.cpu.external c.cpu.external := by
  apply h.keep.mono
  intro p hp
  refine ⟨Inputs.stable h.done.ready.cpu.world (counter_input hp),?_,?_,?_⟩
  · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
    unfold CounterBytes Window at hp
    omega
  all_goals unfold CounterBytes Window at hp; unfold Window; omega

theorem device (hb : Booted pin w e b₀) (pre : DmaRun.BootDevice e sig b₀ up s z) :
    DmaRun.BootDevice e sig b₀ up j c := by
  let P : Check := fun k a c o => KeyHandoff.HandoffStep e sig k a c o ∧
    a.nic.cfg.dma = c6iMetalLayout.nicDma
  have lifted := h.run.path.fold
    (fun t x => x.nic.cfg.dma = c6iMetalLayout.nicDma ∧ Span e sig P s z t x)
    ⟨pre.scheduled.dma,.zero _ _⟩
    (fun _ _ _ _ prev edge step =>
      ⟨by rw [edge.timing.2.2.1]; exact prev.1,prev.2.snoc edge ⟨step,prev.1⟩⟩)
  exact pre.through hb lifted.2 (fun step => (controller step.1 step.2).1)
    (fun step => (controller step.1 step.2).2) h.counters

theorem caller (seg : UserInstr.Segments z.cpu)
    (past : PreUser (traceWith e sig b₀) s)
    (svc : ServiceInput c.cpu.external) (init : RoleLoader.Initial w z.cpu.external)
    (prior : PC.Before (traceWith e sig b₀) s) (logs : KeyHandoff.Journals e sig b₀ s) :
    KeyHandoff.WipeCaller w e sig b₀ up j c :=
  ⟨h.done.ready,h.done.root,h.fields.2.segments seg,h.state,h.preUser past,svc,h.done.pages,h.online,
    h.initial init,h.before prior,h.journals logs,h.done.sp h.head,h.done.ret h.head⟩

end Kernel.Proofs.Direct.Console.Payload.AtScrub
