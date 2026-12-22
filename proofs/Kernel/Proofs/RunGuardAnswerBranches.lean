import Kernel.Proofs.RunGuardAnswerPick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Commons)
open Assembly.Slice (PeerImage PeerStatus Costed)
open SlotModel (KernelState)
open SlotModel.Schedule (owner)
open SlotModel.SysTransition (RestoreRoot)
open BootPair (VisitAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

structure RetrySource (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (R : PlatformState → Prop) (l : Nat) (c : PlatformState) : Prop where
  boot : Booted pin w e b
  edges : Span e sig (RunEdge w e sig) 0 b l c
  seen : ∃ j ≤ l, (traceWith e sig b j).cpu.CPL = 3
  ready : SlotModel.Ready w e c
  kernel : KernelState c
  system : UserState.System c.cpu
  off : c.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0
  data : UserAccess.OrdinaryData c.cpu
  prior : UserRun.Prior sig l c
  cr3 : c.cpu.CR3 = c6iMetalLayout.kernelPml4
  root : RestoreRoot c.cpu.external none
  unowned : owner c.cpu.external = 0xffffffff
  image : UserState.Image c.cpu.external
  peers : ∀ v, Transport.live ProcessRun.lm c v →
    PeerImage c.cpu.external v ∧ PeerStatus c.cpu.external v
  common : Commons w e sig b l c
  registered : RunService.Registration e sig b l c
  covered : CoveredPrefix e sig b l
  actual : traceWith e sig b l = c
  available : restricted w c.cpu.external
  resources : R c

structure AnswerBranches (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (R : PlatformState → Prop) (poll : Resume.Post) : Prop where
  blocked : ∀ {i r k x v d}, AnswerReady w e sig b R i r k x →
    BlockedPeer i v d x → Costed w e sig b (VisitAt w e sig b poll) k x
  idle : ∀ {l y}, RejectedPoll w e sig b l y → poll l y
  retry : ∀ {v l c q f}, RetrySource w e sig b R l c → SurvivorRetry w e sig b v l c q f →
    Costed w e sig b (VisitAt w e sig b poll) q f

end Kernel.Proofs.Direct.RunGuardCold
