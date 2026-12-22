import Kernel.Proofs.UserFaultReentry
import Kernel.Proofs.UserFaultSurvivorRestoreReturns
import Kernel.Proofs.FlowCertAssemblyPeerRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser PeerState UserResources)
open SlotModel.Schedule (AtRestore stateWord modeAddr)
open SlotModel.SysTransition (FastResult)
open SlotModel.FaultDispatch (SavedStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f g : PlatformState} {l m : Nat} {v : Fin 16} {fw ret : Addr}

theorem savedFaultArrival (facts : RestoreFacts w e sig b l f)
    (atR : AtRestore v f.cpu.external (view f)) (run : stateWord f.cpu.external v = 1)
    (mode : memLoad f.cpu.external (modeAddr v) 32 = 0)
    (own : SlotModel.FaultDispatch.Owner v f)
    (path : Span e sig (SavedStep w e sig v fw) l f m g)
    (out : FastResult w f v ret (view f) g) (cpu : UserRun.AtUser w sig m v g) :
    Here w e sig b m g ∧ LaterUser w e sig b m g v := by
  have hb := facts.boot
  have hw : valid w := hb.1
  obtain ⟨cov,atF,_⟩ := facts.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨device,reg⟩ := facts.common.device.guarded hb cov
    (path.map fun _ _ _ _ _ h => SavedStep.guarded hw h) (RunService.fast_frame hw (.refl _) out)
    facts.registered
  obtain ⟨owner,channels⟩ := facts.common.channels
  have old : Registry.ChannelState (traceWith e sig b) l owner :=
    ⟨facts.seen,facts.common.roles,channels⟩
  have kept : Span e sig (Registry.PC.protect fun _ a c _ =>
      Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external) l f m g :=
    path.map fun _ _ _ _ _ h => SavedStep.kept h
  have next := old.framed atF cov kept fun h => ⟨h.mono fun _ hp => .inl hp,h.mono fun _ hp => .inr hp⟩
  have fixN := ProcessDescriptors.Fixed.framed facts.common.fixed facts.seen atF cov kept fun h => ⟨h.mono fun _ hp => .inl hp,h.mono fun _ hp => .inr hp⟩
  have frame : UserRun.TableFrame f g :=
    path.fold (fun _ q => UserRun.TableFrame f q) (Frame.refl _)
      fun _ _ _ _ prev _ h => prev.trans (SavedStep.tables h)
  have runField : ProcessRun.field f v ProcessRun.lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((ProcessRun.field_load f v (off := 688) (by decide)).symm.trans run)
  have user := FsRun.sysret_user facts.common.files facts.common.balanced facts.common.ends
    atR.active runField hw out cpu next.roles next.channels (facts.common.tables.trans frame) device fixN
  have full := facts.edges.trans (path.map fun _ _ _ _ _ h => SavedStep.edge h)
  have cur := user.cpu.sinceBoot hb full
  have liveV : Transport.live ProcessRun.lm f v := .inl runField
  have peersF : PeerState v f :=
    ⟨atR.owned,mode,(facts.peers v liveV).1,fun u _ live => facts.peers u live⟩
  exact ⟨⟨hb,cur.covered,cur.atIndex,⟨cur.inv.1,.stop (.user user)⟩,cur.intact,cur.cfg⟩,
    user,reg,peersF.fast hw own out,SavedStep.userResources facts.resources hb path out⟩

end Kernel.Proofs.Direct.RunGuardCold
