import Kernel.Proofs.AssemblyRowPlan
import Kernel.Proofs.ScheduleRunParkProgress
import Kernel.Proofs.ScheduleRunWaitingPass

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (ScanReturn IdleChosen AtPop stateWord slot_low)
open SlotModel.SysTransition (slotNum)
open SlotModel.FaultDispatch (idleReturnCert)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
open Assembly.Slice (ScanStop Costed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k l first n cost : Nat} {idle : Bool} {v : Fin 16}

theorem ParkNext.earlier (h : ParkNext w e sig b z 16 l y) (bound : alive z ≤ alive x) :
    ParkNext w e sig b x n l y := by
  rcases h with visit | ⟨p,r,s,f,d,g,entry,before,rank⟩
  · exact .inl visit
  refine .inr ⟨p,r,s,f,d,g,entry,before,.inl ?_⟩
  have lt := entry.lt
  rcases rank with smaller | ⟨_,later⟩
  · exact Nat.lt_of_lt_of_le smaller bound
  omega

theorem ParkNext.scanStop (h : ParkNext w e sig b x n l y) : ScanStop w e sig b l y := by
  rcases h with visit | ⟨p,r,s,f,d,g,entry,before,_⟩
  · exact .inl visit
  exact .inr ⟨p,r,s,f,d,g,entry,before⟩

theorem WaitingAdvance.liveBound (move : WaitingAdvance w e sig b u ret cost k x l y) :
    alive y ≤ alive x :=
  ParkOutside.alive (move.frame.mono fun _ hp => ParkOutside.idle hp)

def ParkChoice (v : Fin 16) (ret : Addr) (a : View) : Prop :=
  ScanReturn false ret (slotNum v) a ∨ IdleChosen v ret a

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkChoice.matched {a c : View} (h : ParkChoice v ret a) (mt : Matches a c) :
    ParkChoice v ret c :=
  h.imp (fun pick => pick.matched mt) (fun pick => pick.matched mt)

omit [Kernel.Proofs.NetworkConfig] in
theorem parkPopCert {a : View} (pop : AtPop idle first ret (slotNum v) a) :
    Registry.PC.Journal.Cert (9 + if idle then 9 else 0) a
      (fun c => ParkChoice v ret c ∧ Frame Inputs a.ram c.ram) := by
  have start := Registry.PC.Journal.Checked.SlotModel.Schedule.scan_pop pop (slot_low v)
  cases idle
  · exact Registry.PC.Journal.Cert.weaken start fun _ out =>
      ⟨.inl out.1,by rw [out.2]; exact .refl _⟩
  refine Registry.PC.Journal.Cert.bind (m := 9) start ?_
  rintro c ⟨pick,mem⟩
  exact Registry.PC.Journal.Cert.weaken (idleReturnCert pick) fun _ out =>
    ⟨.inr out.1,by rw [out.2,mem]; exact .refl _⟩

end Kernel.Proofs.Direct.RunGuardCold
