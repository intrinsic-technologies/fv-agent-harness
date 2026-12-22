import Kernel.Proofs.HighCopyIngressNetRxBus
import Kernel.Proofs.HighCopyIngressNetRxMask

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall RxReady rxStack)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (ToPoll again)
open RunService (Active GuardedCpu Reading phaseHit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k l n h : Nat} {ip : Addr} {x y z u : View}

open Direct.NetRun.DenialVisit (Widen)

def RxProbeTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :
    Check := fun i x y o => RxLeaf w e sig i x y o ∨ RxLoadTick w e sig b i x y o

theorem rxLeafOrdinary {o : StepObs} (s : RxLeaf w e sig i a c o) : RxOrdinary w e sig i a c o :=
  ⟨s.1.1.mono (fun _ hp => .inl hp),s.1.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem rxToPollLeaf (ip : DwordCompare.RxEntry x) (net : NetCall x)
    (online : memLoad x.ram 0x62a9d8 32 ≠ 0)
    (head : memLoad x.ram 0x62a9e8 16 = BitVec.ofNat 16 h) :
    Registry.PC.PhysicalJournal.Cert (15+3) x (fun z => ∃ y, RxReady x y ∧ ToPoll h y z) := by
  refine (Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.DwordCompare.rxBegin
    ip net online).bind fun y start => ?_
  have eq : memLoad y.ram 0x62a9e8 16 = BitVec.ofNat 16 h := by
    rw [start.frame.load (n := 16) (a := 0x62a9e8) (by simp [Inside,Window]; omega)]
    exact head
  exact (Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.NetRun.Rx.toPoll start.pc eq).weaken
    fun _ done => ⟨y,start,done⟩

theorem rxProbeTyped (handler : KernelHandler w e sig) (sel : SlotModel.Selected w e 0 a)
    (back : FlowCert.DmaBacked a.cpu.external)
    (mt : Matches x (view a)) (pc : DwordCompare.RxEntry x) (net : NetCall x)
    (up : ¬ StackOnly.HighCert.offline x) (cut : RxResident e sig b i a) :
    ∃ h, Resume.PlanCost e sig (RxProbeTick w e sig b) (18+1) i a
      (fun j d => RunService.Counters x.ram h ∧ RxProbe w e sig b h x i a j d) := by
  have on := rxOnline mt up
  obtain ⟨p,res⟩ := cut on
  obtain ⟨counts,active⟩ := res.online on
  have words : RunService.Counters x.ram p :=
    counts.frame fun q hp => (mt.mem q (RunService.counter_input hp)).symm
  have cert := rxToPollLeaf pc net up words.head
  have plan := Registry.PC.Avoid.followOther (i := i)
    (Widen.input (fun _ hp => Registry.PC.Journal.kept_input hp)) handler sel.ready sel.kernel cert mt
  refine ⟨p,(plan.history.map (Q := RxProbeTick w e sig b)
    fun _ _ _ _ _ s => .inl s).bind (m := 1) ?_⟩
  rintro k c ⟨steps,_,rd,kd,kp,dk,_,z,⟨y,start,poll⟩,mz⟩
  have fr : Frame BootPT.area x.ram z.ram := by
    rw [poll.mem]
    apply start.frame.mono
    intro q hp
    unfold BootPT.area at hp
    unfold Window
    omega
  have path : Span e sig (RxOrdinary w e sig) i a k c := steps.map fun _ _ _ _ _ s => rxLeafOrdinary s
  have sc := rxOrdinarySelected sel path rd kd kp dk mt mz fr
  have guarded := rxOrdinaryGuarded sel.ready.world path
  have dma := guarded.fold (fun _ u => FlowCert.DmaBacked u.cpu.external) back
    (fun _ _ _ _ old edge s => RunService.replay_aperture edge s.log old)
  have current := (active.through
    (guarded.map fun _ _ _ _ _ s => s.cpu.preserves s.empty s.register)).1
  have atPc : c.cpu.RIP = 0x20970f := mz.pc.trans poll.pc
  have reg : (view c).regs[1] = NetRun.Rx.index p := by rw [mz.regs,poll.rcx]
  have load := rxPollTyped (i := k) b handler (.ofImage rd sc.image dma) kd atPc reg
  refine (load.history.map (Q := RxProbeTick w e sig b) fun _ _ _ _ _ s => .inr s).weaken ?_
  rintro j d ⟨ticks,_,read⟩
  exact ⟨words,read.selected sc,kp.trans read.kept,dk.trans read.data,
    guarded.trans (ticks.map fun _ _ _ _ _ s => s.passive.guarded),k,c,y,z,path,start,poll,mz,
    current,ticks.map (fun _ _ _ _ _ s => s.passive),read⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
