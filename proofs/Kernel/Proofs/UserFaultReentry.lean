import Kernel.Proofs.RoleLoaderFaultFresh
import Kernel.Proofs.RunGuardFaultRestoreFacts
import Kernel.Proofs.RunGuardAnswerLanding
import Kernel.Proofs.RunServiceFaultDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser PeerState UserResources)
open SlotModel.Schedule (AtRestore stateWord)
open RunService (DriverWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f z : PlatformState} {l t : Nat} {v : Fin 16} {ret entry sp : Addr}

theorem FreshTrapVisit.kept (out : FreshTrapVisit w e sig v ret entry sp l f t z) :
    Span e sig (Registry.PC.protect fun _ a c _ =>
      Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external) l f t z := by
  obtain ⟨_,_,_,_,rich,_,_,_,_,_,_,_,iret,_⟩ := out
  exact (rich.map fun _ _ _ _ _ h => ⟨h.1.2.1,h.2⟩).trans
    (iret.map fun _ _ _ _ _ s => ⟨s.kept,s.skip⟩)

theorem FreshTrapVisit.guarded (hw : valid w) (out : FreshTrapVisit w e sig v ret entry sp l f t z) :
    Span e sig (RunService.GuardedCpu w e sig) l f t z := by
  obtain ⟨_,_,_,_,rich,_,_,_,_,_,_,_,iret,_⟩ := out
  exact (rich.map fun _ _ _ _ _ h => RunService.GuardedCpu.cleanup hw
      (SlotModel.FaultDispatch.CleanupStep.trap h.1.1.1) (RunService.FlagSkip.ofBefore h.1.2.2)).trans
    (iret.map fun _ _ _ _ _ s => s.guarded hw)

theorem FreshTrapVisit.edges (out : FreshTrapVisit w e sig v ret entry sp l f t z) :
    Span e sig (RunEdge w e sig) l f t z := by
  obtain ⟨_,_,_,_,rich,_,_,_,_,_,_,_,iret,_⟩ := out
  exact (rich.map fun _ _ _ _ _ h =>
      (SlotModel.FaultDispatch.dispatchCheckedTick (base := f) h.1.1.1 h.1.1.2).1.step).trans
    (iret.map fun _ _ _ _ _ s => (s.checked f).1.step)

theorem FreshTrapVisit.driver (hw : valid w) (out : FreshTrapVisit w e sig v ret entry sp l f t z) :
    Frame DriverWord f.cpu.external z.cpu.external := by
  obtain ⟨_,_,_,_,_,_,_,_,_,restore,pop,mt,_,_,_,_,_,_,stable,_⟩ := out
  exact (DmaRun.Dual.popped_frame (.refl _) restore pop mt.ordinary).trans
    (stable.mono fun _ hp => Inputs.stable hw (DriverWord.input hp))

theorem freshFaultArrival (facts : RestoreFacts w e sig b l f)
    (atR : AtRestore v f.cpu.external (view f)) (run : stateWord f.cpu.external v = 1)
    (out : FreshTrapVisit w e sig v ret entry sp l f t z)
    (frame : UserRun.TableFrame f z) (peers : PeerState v z) (res : UserResources w z) :
    Here w e sig b t z ∧ LaterUser w e sig b t z v := by
  have hb := facts.boot
  have hw : valid w := hb.1
  obtain ⟨cov,atF,_⟩ := facts.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨device,reg⟩ := facts.common.device.guarded hb cov (out.guarded hw) (out.driver hw)
    facts.registered
  obtain ⟨owner,channels⟩ := facts.common.channels
  have old : Registry.ChannelState (traceWith e sig b) l owner :=
    ⟨facts.seen,facts.common.roles,channels⟩
  have next := old.framed atF cov out.kept fun h => ⟨h.mono fun _ hp => .inl hp,h.mono fun _ hp => .inr hp⟩
  have fixN := ProcessDescriptors.Fixed.framed facts.common.fixed facts.seen atF cov out.kept fun h => ⟨h.mono fun _ hp => .inl hp,h.mono fun _ hp => .inr hp⟩
  have tables : UserRun.TableFrame b z := facts.common.tables.trans frame
  have cpu := out.atUser
  have full := facts.edges.trans out.edges
  have runField : ProcessRun.field f v ProcessRun.lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((ProcessRun.field_load f v (off := 688) (by decide)).symm.trans run)
  obtain ⟨_,_,_,_,_,_,_,_,_,restore,pop,_,_,_,entered,_⟩ := out
  have user := FsRun.iret_user facts.common.files facts.common.balanced facts.common.ends
    atR.active runField restore pop entered cpu next.roles next.channels tables device fixN
  have cur := user.cpu.sinceBoot hb full
  exact ⟨⟨hb,cur.covered,cur.atIndex,⟨cur.inv.1,.stop (.user user)⟩,cur.intact,cur.cfg⟩,
    user,reg,peers,res⟩

end Kernel.Proofs.Direct.RunGuardCold
