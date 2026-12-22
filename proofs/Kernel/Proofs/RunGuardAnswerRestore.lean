import Kernel.Proofs.RunGuardAnswerFrames
import Kernel.Proofs.AssemblySliceCostSplit
import Kernel.Proofs.FlowCertAssemblyPeerSelect
import Kernel.Proofs.FlowCertAssemblyPeerRestore
import Kernel.Proofs.ProcessDescriptorsExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons User)
open Assembly.Slice (CheckedTick PeerState PeerReply restoredSlot)
open Schedule (Logged ChangeDetail)
open SlotModel (KernelChecked)
open SlotModel.Schedule (SameSlot PeerChanged ChangeBytes stateWord)
open SlotModel.SysTransition (FastSelection CanResume ExitRecord FastResult procWord slotNum AnswerWords)
open ProcessRun (field_load)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

structure AnswerRestore (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (ret : Addr) (k : Nat) (x : PlatformState) : Prop where
  boot : Booted pin w e b
  edges : Span e sig (RunEdge w e sig) 0 b k x
  seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3
  start : FastSelection i ret (view x)
  selected : SlotModel.Selected w e i x
  owner : SlotModel.FaultDispatch.Owner i x
  active : SlotModel.Schedule.current x.cpu.external = (slotNum i).setWidth 32
  data : UserAccess.OrdinaryData x.cpu
  mxcsr : FxState.ValidMXCSR x.cpu.MXCSR
  prior : UserRun.Prior sig k x
  common : Commons w e sig b k x
  registered : RunService.Registration e sig b k x
  peers : PeerState i x
  reply : PeerReply x.cpu.external i

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l : Nat} {i v : Fin 16} {ret r addr : Addr}
  {R : PlatformState → Prop}

namespace AnswerReady
variable (p : AnswerReady w e sig b R i r k x)
include p

theorem sameRestore
    (path : Span e sig (Logged e sig (KernelChecked w e sig)) k x l y)
    (len : k ≤ l) (h : SameSlot w e sig i 0x2070b2 l x y) :
    AnswerRestore w e sig b i 0x2070b2 l y := by
  obtain ⟨common,reg,cond⟩ := p.sameCommons h p.boot path
  obtain ⟨peers,owner⟩ := p.samePeers h
  obtain ⟨start,reply⟩ := p.sameFast h
  obtain ⟨j,le,cpl⟩ := p.seen
  exact ⟨p.boot,p.edges.trans (path.map fun _ _ _ _ _ step => scanEdge step),
    ⟨j,Nat.le_trans le len,cpl⟩,start,h.selected,owner,h.atRestore.active,h.data.ordinary p.data,
    cond.mxcsr,cond.prior,common,reg,peers,reply⟩

theorem peerRestore (ne : i ≠ v) (run : stateWord x.cpu.external v = 1)
    (reply : PeerReply x.cpu.external v)
    (path : Span e sig (Logged e sig (ChangeDetail w e sig i)) k x l y)
    (len : k ≤ l) (ch : PeerChanged w e sig i v 0x2070b2 addr l x y) :
    AnswerRestore w e sig b v 0x2070b2 l y := by
  obtain ⟨dev,reg⟩ := p.common.device.guarded p.boot p.covered
    (path.map fun _ _ _ _ _ step => .recordedChange p.boot.1 p.boot.2.1 step)
    (ch.frame.mono fun _ hp => ChangeBytes.driver i hp) p.registered
  obtain ⟨owners,channels⟩ := p.common.channels
  have old : Registry.ChannelState (traceWith e sig b) k owners :=
    ⟨p.seen,p.common.roles,channels⟩
  have mid := old.framed (P := Schedule.Recorded e sig (ChangeDetail w e sig i))
    p.actual p.covered path (fun step => ⟨step.2.roles,step.2.files⟩)
  have fixM := ProcessDescriptors.Fixed.framed p.common.fixed p.seen (P := Schedule.Recorded e sig (ChangeDetail w e sig i))
    p.actual p.covered path (fun step => ⟨step.2.roles,step.2.files⟩)
  have fr := path.fold (fun _ a => Frame Registry.fileBytes x.cpu.external a.cpu.external)
    (.refl _) (fun _ _ _ _ prev _ step => prev.trans step.1.2.files)
  obtain ⟨files,bal,ends,_⟩ := FsRun.file_fields p.common.files p.common.balanced
    p.common.ends fr ch.selected.ready.present
  have tables := path.fold (fun _ a => UserRun.TableFrame b a) p.common.tables
    fun _ _ _ _ prev _ step => prev.trans step.1.1.check.descriptors
  have owner : SlotModel.FaultDispatch.Owner v y :=
    ⟨ch.selected.root,restoredSlot ch,UInt32.toBitVec_inj.mp
      ((field_load y v (off := 688) (by decide)).symm.trans ((ch.state v).trans run))⟩
  obtain ⟨j,le,cpl⟩ := p.seen
  exact ⟨p.boot,p.edges.trans (path.map fun _ _ _ _ _ step => (step.changeTick b).step),
    ⟨j,Nat.le_trans le len,cpl⟩,ch.fast (.inl rfl) reply.mode,ch.selected,owner,ch.atRestore.active,
    ch.ordinary,ch.mxcsr,ch.prior,
    ⟨mid.roles,⟨owners,mid.channels⟩,files,bal,ends,tables,ch.selected.memory,dev,fixM⟩,
    reg,p.switched ne run reply ch,reply.frame (ch.held v)⟩

end AnswerReady

end Kernel.Proofs.Direct.RunGuardCold
