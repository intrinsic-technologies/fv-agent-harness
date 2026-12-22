import Kernel.Proofs.ScheduleRunParkChoice
import Kernel.Proofs.ScheduleRunParkPhysical
import Kernel.Proofs.NicAdminMacSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Commons)
open Assembly.Slice (PeerImage PeerStatus PeerReply PeerFrame UserResources CheckedRest)
open Schedule (Logged ChangeDetail)
open SlotModel.Schedule (AtRestore ChangeBytes stateWord PeerChanged held_words)
open SlotModel.SysTransition (current_load slotNum)
open ProcessRun (field_load lm)
open RunIngress (PairedAll PairedAny)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

structure ParkLanding (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (v : Fin 16) (ret : Addr) (q : Nat) (d : PlatformState) : Prop where
  boot : Booted pin w e b
  edges : Span e sig (RunEdge w e sig) 0 b q d
  seen : ∃ j ≤ q, (traceWith e sig b j).cpu.CPL = 3
  selected : SlotModel.Selected w e v d
  start : AtRestore v d.cpu.external (view d)
  outer : memLoad d.cpu.external 0x123ff48 64 = ret
  allowed : ret = 0x2070b2 ∨ ret = 0x2071d0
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
  {b c d : PlatformState} {k l q : Nat} {i v : Fin 16} {ret addr : Addr}
  {u : Option (Fin 16)} {o : StepObs}

theorem parkChangeChecks (env : EnvValid c6iMetalLayout e) (edge : Edge e sig k c d o)
    (hit : Logged e sig (ChangeDetail w e sig i) k c d o) :
    CheckedRest w e sig b k c d o ∧ PairedAll w e sig b k c d o := by
  refine ⟨⟨⟨hit.changeTick b,KeyHandoff.GuardCheck.change hit env edge⟩,
    .inl (NicAdmin.Mac.changing env hit.1.1 hit.1.2)⟩,?_⟩
  exact PairedAll.any (.inr (.inr (.inr (.inl ⟨i,hit.1.1⟩))))

theorem ParkFacts.changedPeers (p : ParkFacts w e sig b (some i) ret false l c)
    (owned : SlotModel.Schedule.owner c.cpu.external = SlotModel.SysTransition.slotWord (some i))
    (ch : PeerChanged w e sig i v ret addr q c d) :
    ∀ t, Transport.live lm d t → PeerImage d.cpu.external t ∧ PeerStatus d.cpu.external t := by
  intro t live
  by_cases own : t = i
  · subst t
    obtain ⟨old,guarded⟩ := p.active i rfl
    have reply := guarded owned
    obtain ⟨img,status⟩ := p.peers i old
    refine ⟨img.change ch,?_⟩
    cases status with
    | saved run _ | fresh run _ _ _ =>
      exact .saved ((ch.state i).trans run) (reply.frame (ch.held i))
    | blocked wait _ retry =>
      exact .blocked ((ch.state i).trans wait) (reply.frame (ch.held i))
        (retry.frame (held_words (ch.held i)))
  have fr := PeerFrame.change ch own
  obtain ⟨img,status⟩ := p.peers t (fr.live live)
  exact ⟨img.carry fr,status.frame fr⟩

theorem ParkFacts.landing (src : ParkFacts w e sig b u ret false l c)
    (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (path : Span e sig (Logged e sig (ChangeDetail w e sig i)) l c q d)
    (len : l ≤ q) (fr : Frame (ChangeBytes i) c.cpu.external d.cpu.external)
    (selected : SlotModel.Selected w e v d) (start : AtRestore v d.cpu.external (view d))
    (word : memLoad d.cpu.external 0x123ff48 64 = ret)
    (data : UserAccess.OrdinaryData d.cpu) (mx : FxState.ValidMXCSR d.cpu.MXCSR)
    (prior : UserRun.Prior sig q d) (run : stateWord d.cpu.external v = 1)
    (peers : ∀ t, Transport.live lm d t → PeerImage d.cpu.external t ∧ PeerStatus d.cpu.external t) :
    ParkLanding w e sig b v ret q d := by
  have res := src.resources.switched src.boot path fr selected.ready.present
  obtain ⟨dev,reg⟩ := src.common.device.guarded src.boot src.covered
    (path.map fun _ _ _ _ _ step => .recordedChange src.boot.1 src.boot.2.1 step)
    (fr.mono fun _ hp => ChangeBytes.driver i hp) src.registered
  obtain ⟨owners,channels⟩ := src.common.channels
  have old : Registry.ChannelState (traceWith e sig b) l owners :=
    ⟨src.seen,src.common.roles,channels⟩
  have mid := old.framed (P := Schedule.Recorded e sig (ChangeDetail w e sig i))
    src.actual src.covered path (fun step => ⟨step.2.roles,step.2.files⟩)
  have fixM := ProcessDescriptors.Fixed.framed src.common.fixed src.seen (P := Schedule.Recorded e sig (ChangeDetail w e sig i))
    src.actual src.covered path (fun step => ⟨step.2.roles,step.2.files⟩)
  have tables := path.fold (fun _ a => UserRun.TableFrame b a) src.common.tables
    fun _ _ _ _ prev _ step => prev.trans step.1.1.check.descriptors
  obtain ⟨j,le,cpl⟩ := src.seen
  exact ⟨src.boot,src.edges.trans (path.map fun _ _ _ _ _ step => (step.changeTick b).step),
    ⟨j,Nat.le_trans le len,cpl⟩,selected,start,word,allowed,data,mx,prior,run,peers,
    ⟨mid.roles,⟨owners,mid.channels⟩,res.tables.files,res.tables.balanced,
      res.tables.ends,tables,selected.memory,dev,fixM⟩,reg,res⟩

theorem ParkLanding.owner (p : ParkLanding w e sig b v ret q d) :
    SlotModel.FaultDispatch.Owner v d := by
  refine ⟨p.selected.root,?_,UInt32.toBitVec_inj.mp
    ((field_load d v (off := 688) (by decide)).symm.trans p.run)⟩
  apply UInt32.toBitVec_inj.mp
  rw [← current_load]
  exact p.start.active.trans ((by decide +kernel : ∀ i : Fin 16,
    (slotNum i).setWidth 32 = i.val.toUInt32.toBitVec) v)

theorem ParkLanding.saved (p : ParkLanding w e sig b v ret q d)
    (reply : PeerReply d.cpu.external v) : AnswerRestore w e sig b v ret q d := by
  have img := (p.peers v (.inl p.owner.runnable)).1
  exact ⟨p.boot,p.edges,p.seen,
    ⟨p.start.pc,p.start.saved.off,p.start.saved.tf,p.start.sp,p.outer,p.allowed,reply.mode⟩,
    p.selected,p.owner,p.start.active,p.ordinary,p.mxcsr,p.prior,p.common,p.registered,
    ⟨p.start.owned,reply.mode,img,fun u _ => p.peers u⟩,reply⟩

end Kernel.Proofs.Direct.RunGuardCold
