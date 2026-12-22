import Kernel.Proofs.HighCopyIngressNetRxDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.DwordCompare (rxStack rxFrame rxArea)
open Direct.RunService (GuardedCpu DriverWord Counters CounterBytes phaseHit Resident)
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {i j k h l s : Nat} {x : View} {ip : Addr} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem rxGuardedFlag (tick : GuardedCpu w e sig k a c o) (edge : Edge e sig k a c o)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) :
    ramReadU32 c.cpu.external MacLog.flag = ramReadU32 a.cpu.external MacLog.flag := by
  obtain ⟨t,step,rfl,_⟩ := retired_iff.mp edge
  have cfg : (raiseSignal (sig k) a).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [(raised_fields _ _).1,dma]
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame (D := fun p => ∃ u, p = MacLog.flagAddr u)
    tick.log (by rintro _ v mem ⟨u,rfl⟩; exact tick.skip u v mem)
  refine (DmaRun.online_flag cfg e t).trans ?_
  rw [Option.some.inj (step.ram.symm.trans ret)]
  exact MacLog.flag_frame fun u => fr _ ⟨u,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem rxGuardedOnline (path : Span e sig (GuardedCpu w e sig) i a s f)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (on : ¬ Tx.nicOffline KernelLinkMap.pinned a) :
    ¬ Tx.nicOffline KernelLinkMap.pinned f := by
  have endState := path.fold (fun _ z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    ramReadU32 z.cpu.external MacLog.flag = ramReadU32 a.cpu.external MacLog.flag)
    ⟨dma,rfl⟩ (by
      rintro _ _ _ _ ⟨cfg,prev⟩ edge step
      exact ⟨by rw [edge.timing.2.2.1,cfg],(rxGuardedFlag step edge cfg).trans prev⟩)
  exact fun down => on (endState.2.symm.trans down)

omit [Kernel.Proofs.NetworkConfig] in
theorem rxFlagBody (u : Fin 4) : RxBodyBytes (MacLog.flagAddr u) := by
  have inp : DriverWord (MacLog.flagAddr u) := .inr ⟨u,rfl⟩
  refine ⟨⟨inp.input,?_⟩,?_⟩
  · change ¬ Window 0x62a9e8 4 (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 u.val)
    unfold Window
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega
  · have := inp.range
    unfold Window
    omega

theorem rxBodyOnline (probe : RxProbe w e sig b h x i a l d)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned d)
    (fr : Frame RxBodyBytes (rxStack x 0x123fed0) c.cpu.external) :
    ¬ Tx.nicOffline KernelLinkMap.pinned c := by
  intro off
  apply up
  refine (MacLog.flag_frame ?_).trans off
  intro u
  have flag := rxFlagBody u
  exact (probe.stackFrame _ flag.1.1).trans (fr _ flag).symm

def RxCounts (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j h : Nat) (d : PlatformState) (s : Nat) (f : PlatformState) : Prop :=
  Counters (traceWith e sig b (j+1)).cpu.external h ∧
    ¬ Tx.nicOffline KernelLinkMap.pinned f ∧
    ((¬ phaseHit h ((view d).regs[1].setWidth 32) ∧ Counters f.cpu.external h ∧
      Resident e sig b h s f) ∨
    (phaseHit h ((view d).regs[1].setWidth 32) ∧ Counters f.cpu.external (h+1) ∧
      Resident e sig b (h+1) s f))

theorem RxAfter.counters (post : RxAfter w e sig b j h x l d s f)
    (dispatch : RxDispatch w e sig b j ip i a)
    (mt : Matches x (view a)) (on : ¬ StackOnly.HighCert.offline x)
    (counts : Counters x.ram h) (probe : RxProbe w e sig b h x i a l d) :
    RxCounts e sig b j h d s f := by
  have hw := dispatch.selected.ready.world
  have up := rxGuardedOnline probe.path dispatch.device.scheduled.dma (rxOnline mt on)
  have old : Counters (traceWith e sig b (j+1)).cpu.external h := by
    apply counts.frame
    intro p hp
    exact (Prefix.counters dispatch.prefixPath p hp).symm.trans (mt.mem p (RunService.counter_input hp))
  rcases post with ⟨_,_,_,⟨miss,_,res,tail,_⟩|⟨hit,res,_,_,_,_,_,fin,_,tail,_⟩⟩
  · have last := rxGuardedOnline (rxOrdinaryGuarded hw
      (tail.map fun _ _ _ _ _ tick => rxLeafOrdinary tick)) (probe.resident counts).dma up
    exact ⟨old,last,.inl ⟨miss,(res.online last).1,res⟩⟩
  · have last := rxGuardedOnline (rxOrdinaryGuarded hw
      (tail.map fun _ _ _ _ _ tick => rxLeafOrdinary tick)) fin.resident.dma
      (rxBodyOnline probe up fin.frame)
    exact ⟨old,last,.inr ⟨hit,(res.online last).1,res⟩⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
