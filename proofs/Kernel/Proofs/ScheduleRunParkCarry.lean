import Kernel.Proofs.AssemblyPark
import Kernel.Proofs.ScheduleRunParkFrame
import Kernel.Proofs.ScheduleRunWaitingPass
import Kernel.Proofs.RunGuardAnswerPick
import Kernel.Proofs.AssemblySliceLayoutCursors
import Kernel.Proofs.ScheduleRunRetryPlan
import Kernel.Proofs.RunGuardRecurringSelf

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerReply PeerImage ParkedRetry)
open Schedule (Logged StartDetail)
open SlotModel.Schedule (RetryStart RetryFrame roundSlot stateWord retrySp switchRetry)
open SlotModel.SysTransition (Retry slotWord)
open ProcessRun (field field_load lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {u : Option (Fin 16)} {ret : Addr} {k l first n : Nat}
  {flag idle target : Bool}

theorem WaitingScan.parkFacts (h : WaitingScan w e sig b k x u ret)
    (active : ∀ i, u = some i → PeerReply x.cpu.external i) :
    ParkFacts w e sig b u ret false k x := by
  refine ⟨h.boot,h.covered,h.actual,h.edges,h.seen,h.ready,h.common.memory.trap,?_,h.origin,
    h.cr3,h.root,.inl h.owner,fun i hi => ⟨h.active i hi,fun _ => active i hi⟩,h.system,h.image,h.off,
    h.data,h.prior,h.mxcsr,h.registered,h.common,h.resources,?_,h.peers⟩
  · rcases h.origin with ⟨_,ker⟩ | ⟨_,_,ctx⟩
    · exact .inl ker.segments
    exact ctx.segments
  exact h.edges.fold (fun _ a => restricted w a.cpu.external) (boot_restricted h.boot)
    (fun _ _ _ _ prev _ hit => prev.frame (hit.frame.mono fun _ hp => .inr (.inr hp)))

theorem ParkFacts.clearOwner (h : ParkFacts w e sig b none ret flag k x) :
    SlotModel.Schedule.owner x.cpu.external = slotWord none := by
  rcases h.owned with owned | ⟨_,_,eq,_⟩
  · exact owned
  contradiction

theorem ParkFacts.scan (h : ParkFacts w e sig b u ret false k x)
    (owned : SlotModel.Schedule.owner x.cpu.external = slotWord u) :
    WaitingScan w e sig b k x u ret :=
  ⟨h.boot,h.covered,h.actual,h.edges,h.seen,h.ready,h.origin,h.cr3,h.root,owned,
    fun i hi => (h.active i hi).1,h.system,h.image,h.off,h.data,h.prior,h.mxcsr,
    h.registered,h.common,h.resources,h.peers⟩

theorem ParkFacts.blockedFacts {v : Fin 16} (h : ParkFacts w e sig b u ret flag k x)
    (wait : stateWord x.cpu.external v = 2) :
    PeerImage x.cpu.external v ∧ PeerReply x.cpu.external v ∧
    ∃ old, ParkedRetry v old x.cpu.external := by
  have live : field x v lm.procStateOff = 2 :=
    UInt32.toBitVec_inj.mp
      ((field_load x v (off := 688) (by decide)).symm.trans wait)
  obtain ⟨img,status⟩ := h.peers v (.inr live)
  cases status with
  | fresh run _ _ _ | saved run _ => exact absurd (run.symm.trans wait) (by decide)
  | blocked _ reply words => exact ⟨img,reply,_,words⟩

theorem ParkFacts.entry (h : ParkFacts w e sig b u ret flag k x)
    (lt : n < 16) (cursor : RetryFrame idle first n ret (view x))
    (call : Retry (roundSlot first n) (retrySp idle) (view x))
    (bit : x.cpu.GPR[15].setWidth 8 = setccSpec flag)
    (test : switchRetry x.cpu.external (roundSlot first n) = flag)
    (wait : stateWord x.cpu.external (roundSlot first n) = 2) :
    ParkEntry w e sig b u ret idle first n flag k x := by
  obtain ⟨img,reply,words⟩ := h.blockedFacts wait
  exact ⟨h,lt,cursor,call,bit,test,wait,img,reply,words⟩

theorem ParkFacts.carry (h : ParkFacts w e sig b u ret flag k x) {P : Check}
    (path : Span e sig (Registry.PC.protect P) k x l y)
    (step : ∀ {j a c o}, P j a c o → RunEdge w e sig j a c o ∧
      RunService.GuardedCpu w e sig j a c o ∧ Frame Registry.roleBytes a.cpu.external c.cpu.external ∧
      Frame Registry.fileBytes a.cpu.external c.cpu.external)
    (ready : SlotModel.Ready w e y) (seg : SlotModel.Trap.Segments y)
    (origin : ((ret = 0x2070b2 ∨ (u = none ∧ ret = 0x2071d0)) ∧ SlotModel.KernelState y) ∨
      (u = none ∧ (ret = 0x20749b ∨ ret = 0x2071d0) ∧ SlotModel.FaultDispatch.Context w e y))
    (cr3 : y.cpu.CR3 = Schedule.root (if target then some 0 else u))
    (sys : UserState.System y.cpu) (data : SlotModel.DataKept x y)
    (fr : Frame ParkOutside x.cpu.external y.cpu.external)
    (prior : UserRun.Prior sig l y)
    (mx : FxState.ValidMXCSR x.cpu.MXCSR → FxState.ValidMXCSR y.cpu.MXCSR)
    (tables : UserRun.TableFrame x y) (mem : UserRun.UserMemory y.cpu.external)
    (back : SlotModel.DwordCompare.Write.Resources y.cpu.external ∧
      FlowCert.DmaBacked y.cpu.external) :
    ParkFacts w e sig b u ret target l y := by
  obtain ⟨cov,atY,_⟩ := path.traced h.actual h.covered
  obtain ⟨dev,reg⟩ := h.common.device.guarded h.boot h.covered
    (path.map fun _ _ _ _ _ hit => (step hit.1).2.1) (ParkOutside.driver fr) h.registered
  obtain ⟨owners,channels⟩ := h.common.channels
  have old : Registry.ChannelState (traceWith e sig b) k owners := ⟨h.seen,h.common.roles,channels⟩
  have mid := old.framed (P := P) h.actual h.covered path (fun hit => (step hit).2.2)
  have fixM := ProcessDescriptors.Fixed.framed h.common.fixed h.seen (P := P) h.actual h.covered path (fun hit => (step hit).2.2)
  have files := path.fold (fun _ c => Frame Registry.fileBytes x.cpu.external c.cpu.external)
    (.refl _) (fun _ _ _ _ prev _ hit => prev.trans (step hit.1).2.2.2)
  obtain ⟨fds,bal,ends,_⟩ := FsRun.file_fields h.common.files h.common.balanced
    h.common.ends files ready.present
  have records := ParkOutside.records fr
  have image := ready.image h.image ((ParkOutside.peer fr 0).held.mono fun _ hp => .inl hp)
  have edges := path.map (Q := RunEdge w e sig) fun _ _ _ _ _ hit => (step hit.1).1
  refine ⟨h.boot,cov,atY,h.edges.trans edges,mid.seen,ready,mem.trap,seg,origin,cr3,
    ParkOutside.restore fr h.root image,h.ownedAfter y.cpu.external (ParkOutside.ownerWord fr)
      (fun i _ run => (ParkOutside.state fr i).trans run),?_,sys,image,?_,
    h.data.transfer data.ds data.es data.fs data.gs,prior,fun i hi => mx (h.mxcsr i hi),reg,
    ⟨mid.roles,⟨owners,mid.channels⟩,fds,bal,ends,h.common.tables.trans tables,mem,dev,fixM⟩,
    h.resources.keep (h.resources.tables.frame records) back (records.mono fun _ hp => hp.records),
    ?_,?_⟩
  · intro i hi
    have rev : Frame ParkOutside y.cpu.external x.cpu.external := fun p hp => (fr p hp).symm
    obtain ⟨live,reply⟩ := h.active i hi
    exact ⟨(ParkOutside.peer rev i).live live,fun eq =>
      (reply ((ParkOutside.ownerWord fr).symm.trans eq)).frame (ParkOutside.peer fr i).held⟩
  · rw [data.debugctl]
    exact h.off
  · exact edges.fold (fun _ a => restricted w a.cpu.external) h.available
      (fun _ _ _ _ prev _ hit => prev.frame (hit.frame.mono fun _ hp => .inr (.inr hp)))
  intro v live
  have f := ParkOutside.peer fr v
  obtain ⟨img,s⟩ := h.peers v (f.live live)
  exact ⟨img.carry f,s.frame f⟩

end Kernel.Proofs.Direct.RunGuardCold
