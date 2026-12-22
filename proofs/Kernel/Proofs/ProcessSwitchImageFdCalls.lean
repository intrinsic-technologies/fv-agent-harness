import Kernel.Proofs.ProcessSwitchImageFdPipe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

namespace Fd
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem classify {r : Addr} (nr : FdCalls r.toNat) :
    r = 7 ∨ r = 27 ∨ (r = 5 ∨ r = 6 ∨ r = 28 ∨ r = 29) := by
  unfold FdCalls at nr
  have cases : r.toNat = 7 ∨ r.toNat = 27 ∨ r.toNat = 5 ∨ r.toNat = 6 ∨
      r.toNat = 28 ∨ r.toNat = 29 := by omega
  rcases cases with h | h | h | h | h | h
  · exact .inl (BitVec.eq_of_toNat_eq h)
  · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))
  · exact .inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h))))
  · exact .inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))))
  exact .inr (.inr (.inr (.inr (.inr (BitVec.eq_of_toNat_eq h)))))

theorem plan (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : FdCalls (ProcessView.nr (traceWith e sig b) j)) :
    Plan w e sig b j i (VisitTick w e sig b i) := by
  rcases classify (r := regRax (traceWith e sig b j).cpu) nr with h | h | h
  · obtain ⟨m,path⟩ := stat entry call h
    exact ⟨m,path.map (Q := VisitTick w e sig b i) fun _ _ _ _ _ s => .inl s⟩
  · exact pipe entry call h
  obtain ⟨m,path⟩ := ordinary entry call h
  exact ⟨m,path.map (Q := VisitTick w e sig b i) fun _ _ _ _ _ s => .inl (.inl s)⟩

end Fd

theorem fdImages : FdImages := by
  intro w e sig b j i n ip d v entry call nr ne lt _ user _
  exact (Fd.plan entry call nr).image entry (fun s => Fd.VisitTick.priv entry.here.boot.1 s)
    ne lt user

end Kernel.Proofs.Direct.ProcessSwitch
