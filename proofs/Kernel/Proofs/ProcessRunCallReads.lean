import Kernel.Proofs.ProcessRunForkErrors
import Kernel.Proofs.SlotModelHistoryPlan
import Kernel.Proofs.TrapLandingCleanCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.TrapLanding (TablesOrSlot)
open Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug (Physical)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall callSlot callFrame RequestStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n : Nat} {b a c d : PlatformState} {p : Fin 16} {ip : Addr} {o : StepObs}

theorem debug_slots (h : Physical w e sig k c d o) (t : Fin 16) :
    Frame (c6iMetalLayout.slotRange t).contains c.cpu.external d.cpu.external := by
  rcases h with hit | ⟨_,_,db,pre,eq⟩
  · exact hit.step.memory.mono fun _ hp => .inr ⟨t,hp⟩
  let x := raiseSignal (sig k) c
  let u := UserFault.debugResult e x
  have hw := db.landing.1.world
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) x.cpu.external u.external.ram := by
    rw [show x.cpu.external = c.cpu.external from (raised_fields (sig k) c).2.2.2.2.1]
    exact db.retirement.writes.nic
  have svc := (Service.precise (e := e) (t := u) hw (pre.raise (sig k)) cpu).1
  have raw : Frame (fun q => ¬ TrapFrameBytes c6iMetalLayout q) x.cpu.external u.external.ram := by
    unfold u UserFault.debugResult
    rw [UserFault.kernel_external]
    exact (UserFault.kernelFrame (input e x)).frame (input e x).external
  rw [show x.cpu.external = c.cpu.external from (raised_fields (sig k) c).2.2.2.2.1] at raw
  rw [← (show (complete e x u).1 = d from congrArg Prod.fst eq)]
  refine (raw.mono ?_).trans (svc.mono fun _ hp => (TablesOrSlot.stable (.inr ⟨t,hp⟩) hw).2)
  intro q hq
  have := UserState.slot_high (s := t) hq
  change ¬ ((0x123ffd0 ≤ q.toNat ∧ q.toNat < 0x1240000) ∨
    (0x121ffd0 ≤ q.toNat ∧ q.toNat < 0x1220000))
  omega

theorem debug_reads (h : Physical w e sig k c d o) (t : Fin 16) :
    Frame (UserState.Reads t) c.cpu.external d.cpu.external := by
  rintro q (slot | page | tab)
  · exact debug_slots h t q slot
  · exact h.passage.inputs q (Inputs.tables page.1)
  · exact h.descriptors.fields q tab

theorem dispatch_reads (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (pre : Span e sig (Physical w e sig) j a k c)
    (post : Span e sig (SysTransition.History.Step w e sig) k c l d) (t : Fin 16) :
    Frame (UserState.Reads t) a.cpu.external d.cpu.external := by
  have first := pre.fold (fun _ x => Frame (UserState.Reads t) a.cpu.external x.cpu.external)
    (Frame.refl _) fun _ _ _ _ old _ hit => old.trans (debug_reads hit t)
  have steps := SysTransition.History.Step.path post
  exact first.trans (fork_low_reads he hw (RequestStep.path steps) (RequestStep.tables steps) t)

end Kernel.Proofs.Direct.SlotModel.ProcessRun
