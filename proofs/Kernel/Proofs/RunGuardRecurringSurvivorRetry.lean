import Kernel.Proofs.RunGuardRecurringSurvivorFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerState PeerImage PeerReply PeerStatus CheckedTick)
open Schedule (Logged StartDetail)
open SlotModel.Schedule (roundSlot stateWord RetryStart switchRetry held_words
  RetryAt scanTop scanBP ScanWords)
open SlotModel.SysTransition (RetryWords RestoreRoot procWord savedFrameInside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z c d : PlatformState} {k t l cost total q : Nat} {i v : Fin 16} {ret : Addr}

structure SurvivorRetry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (v : Fin 16) (l : Nat) (c : PlatformState) (q : Nat) (d : PlatformState) :
    Prop where
  history : Span e sig (Logged e sig (StartDetail w e sig)) l c q d
  elapsed : l + (8 + if v == 0 then 4 else 0) ≤ q
  start : RetryStart w e sig false 0 v.val 0x2071d0 (v == 0) q c d
  slot : roundSlot 0 v.val = v
  waiting : stateWord d.cpu.external v = 2
  saved : PeerReply d.cpu.external v
  retry : ∃ old, RetryWords v old c.cpu.external ∧ RetryWords v old d.cpu.external
  number : procWord v d.cpu.external 14 = procWord v c.cpu.external 14
  root : RestoreRoot d.cpu.external none
  image : UserState.Image d.cpu.external
  registered : RunService.Registration e sig b q d
  covered : CoveredPrefix e sig b q
  actual : traceWith e sig b q = d
  edges : Span e sig (RunEdge w e sig) 0 b q d
  available : restricted w d.cpu.external
  earlier : ∀ u : Fin 16, u.val < v.val → SlotModel.Schedule.skipWord c.cpu.external u

end Kernel.Proofs.Direct.RunGuardCold
