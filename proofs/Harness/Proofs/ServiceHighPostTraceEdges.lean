import Harness.Proofs.ServiceHighPostTraceLink
import Harness.Proofs.ProcessScrubPhysical
import Harness.Proofs.ProcessScrubWrite

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Trace
open _root_.Harness.Proofs.ProcessScrub (ServiceThrough ServiceCallThrough ProtectedThrough certLow)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k i t : Nat} {s u a : Slot.CPU}

private theorem lastStep (walk : ProtectedWalk s u) :
    s = u ∨ ∃ a, ProtectedWalk s a ∧ CertStep a u ∧ ProtectedWrite a u ∧ ProtectedTarget u := by
  induction walk with
  | nil => exact .inl rfl
  | @cons s a u step write target tail ih =>
    rcases ih with rfl | ⟨v,path,last,keep,allowed⟩
    · exact .inr ⟨s,.nil _,step,write,target⟩
    · exact .inr ⟨v,.cons step write target path,last,keep,allowed⟩

private theorem saveBP (single : ServiceThrough) (p : ServiceTrace.Run r k t)
    (lo : k ≤ i) (hi : i ≤ t) (here : Boundary r i s)
    (f : Saved s 0x1a82 6 [pcAt 0x4aed]) (sp : stackPtr s = 0x103feff58)
    (push : Pushed s a 0x1a83 (gpr s 5)) : Prefix r k i t fun l => Boundary r l a := by
  have step := ServiceStep.ofStep (savedAt f) (op1a82 f.wide) ⟨f.rip,f.bank.room⟩
    (pinned1a82 f.wide) push.step (flow := by rw [push.rip]; decide)
  have write := Binary.store push.mem (Nat.le_trans f.bank.room.low MemoryLayout.limit_le)
  have keep : ProtectedWrite s a := .stack write (by rw [pushAddr,sp]; decide)
  have target : ProtectedTarget a := by
    unfold ProtectedTarget
    rw [push.rip]
    exact ⟨by decide,by decide,fun eq => False.elim ((by decide : pcAt 0x1a83 ≠ pcAt 0x18cc) eq)⟩
  apply ServiceTrace.Through.bind (single p.horizon p.view p.forms step target keep
    (by rw [f.rip]; decide) lo hi here
    (fun {_} dest => TlsEntrySp.Observation.offset dest push.rip))
  rintro l _ lt _ ⟨_,after⟩
  exact .inr ⟨l,Nat.le_refl _,lt,.empty,after⟩

theorem endpoints (single : ServiceThrough) (walk : ProtectedThrough)
    (finalStep : ServiceCallThrough) : Endpoints := by
  refine ⟨fun run lo hi here frame sp push => saveBP single run lo hi here frame sp push,?_⟩
  intro r k i t s u run lo hi here path moves ip
  rcases lastStep path with eq | ⟨a,initial,step,write,target⟩
  · exact (moves (congrArg (·.RIP) eq)).elim
  apply ServiceTrace.Through.bind (walk run.horizon run.view run.forms initial lo hi here
    (fun {_} dest => TlsEntrySp.Observation.next dest step))
  intro l il lt _ source
  apply ServiceTrace.Through.bind (finalStep run.horizon run.view run.forms step.service
    target write (certLow step) (Nat.le_trans lo il) lt source
    (fun {_} _ dest => TlsEntrySp.Observation.offset dest ip))
  rintro m _ mt _ ⟨j,lj,eq,before,after⟩
  exact .inr ⟨m,Nat.le_refl _,mt,.empty,j,Nat.le_trans il lj,eq,before.user,after⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Trace
