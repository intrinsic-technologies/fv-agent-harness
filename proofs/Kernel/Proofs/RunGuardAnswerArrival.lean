import Kernel.Proofs.RunGuardAnswerInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Commons)
open Assembly.Slice (PeerImage PeerStatus PeerReply UserResources)
open Schedule (ChangeDetail)
open SlotModel.Schedule (AtRestore ChangeBytes stateWord)
open SlotModel.SysTransition (current_load slotNum)
open ProcessRun (field_load)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

structure InstalledSurvivor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (v : Fin 16) (q : Nat) (d : PlatformState) : Prop where
  boot : Booted pin w e b
  edges : Span e sig (RunEdge w e sig) 0 b q d
  seen : ∃ j ≤ q, (traceWith e sig b j).cpu.CPL = 3
  selected : SlotModel.Selected w e v d
  start : AtRestore v d.cpu.external (view d)
  outer : memLoad d.cpu.external 0x123ff48 64 = 0x2071d0
  ordinary : UserAccess.OrdinaryData d.cpu
  mxcsr : FxState.ValidMXCSR d.cpu.MXCSR
  prior : UserRun.Prior sig q d
  run : stateWord d.cpu.external v = 1
  peers : ∀ u, Transport.live ProcessRun.lm d u →
    PeerImage d.cpu.external u ∧ PeerStatus d.cpu.external u
  common : Commons w e sig b q d
  registered : RunService.Registration e sig b q d
  resources : UserResources w d

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {l q : Nat} {v : Fin 16}

theorem InstalledSurvivor.owner (p : InstalledSurvivor w e sig b v q d) :
    SlotModel.FaultDispatch.Owner v d := by
  refine ⟨p.selected.root,?_,UInt32.toBitVec_inj.mp
    ((field_load d v (off := 688) (by decide)).symm.trans p.run)⟩
  apply UInt32.toBitVec_inj.mp
  rw [← current_load]
  exact p.start.active.trans ((by decide +kernel : ∀ i : Fin 16,
    (slotNum i).setWidth 32 = i.val.toUInt32.toBitVec) v)

end Kernel.Proofs.Direct.RunGuardCold
