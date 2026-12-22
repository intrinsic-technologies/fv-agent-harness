import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint
import Kernel.Proofs.RunGuardPhysicalFaultOccupied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick)
open NetRun.DenialVisit (Waiting VisitInvariant NoRunnable PassiveBytes)
open SlotModel.FaultDispatch (Resources ExitStack cleanupCost idle_scan)
open SlotModel.ProcessRun (releaseCost)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d f g : PlatformState} {k l m : Nat} {i : Fin 16} {ret : Addr}
  {v : Int} {hv : Hardware v}

theorem RankedVisitInputs.update (ready : RankedVisitInputs (traceWith e sig b k))
    (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (cpu : RunService.GuardedCpu w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (rest : NicAdmin.Mac.RestTick w e sig b k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (mem : Frame Inputs (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external)
    (h : VisitInvariant w e sig b k (traceWith e sig b k)) :
    VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  have same := mem.mono (Q := ReapStable) fun _ hp => hp.input
  have roles := same.mono (Q := ProcessRun.RoleBytes) fun _ hp => .inr (.inl hp)
  have pass := mem.mono (Q := PassiveBytes) fun _ hp => hp.input
  have pid := pass.mono (Q := Window 0x20d1f4 4) fun _ hp => .inr (.inl hp)
  have clock := pass.mono (Q := SlotModel.NanoTime.Sys.clockBytes)
    fun _ hp => .inr (.inr (.inl hp))
  have endpoint := (ReapMemory.ofFrame same).endpoint hb rfl ((Span.zero _ _).snoc edge cpu)
  have next := ready.after endpoint
  refine ⟨h.calibrated.frame (Nat.le_succ _) clock,h.family.frame roles pid,?_,
    fun _ => next.dormant,?_⟩
  · intro parked
    have before : NoRunnable (traceWith e sig b k) := by
      intro t eq
      exact parked t ((SlotModel.Kill.role_words roles t).1.trans eq)
    obtain ⟨t,z,dev,reg,cv,path⟩ := h.idle before
    exact ⟨t,z,dev,reg,cv,path.snoc edge cpu⟩
  intro up
  obtain ⟨ring,mac,_⟩ := h.posted (endpoint.online up)
  refine ⟨ring.next (o := _) ⟨edge,.inl (cpu.cpu.preserves cpu.empty cpu.register)⟩,?_,fun _ => next.template up⟩
  rcases rest with ⟨s,_⟩ | s
  · exact (mac.step hb.1 s.cpu s.protect s.skip.bytes).2
  · exact (mac.step hb.1 s.cpu s.protect s.untouched).2

theorem TrapExit.reapStable (exit : TrapExit w e sig b k x y i v hv l d) :
    Frame ReapStable y.cpu.external d.cpu.external := by
  obtain ⟨_,_,_,_,dispatched,_,_,ex⟩ := exit.history
  refine (dispatched.arrived.frame.mono (Q := ReapStable) ?_).trans (ex.run.frame.mono ?_)
  · intro p hp
    have := hp.range
    exact ⟨hp.input,by unfold Window; omega⟩
  intro p hp
  have := hp.range
  exact ⟨.inl hp.input,by unfold Window; omega⟩

theorem TrapFailure.badEndpoint (h : TrapFailure w e sig b x i ret l f m g) :
    ParkEndpoint f g := by
  obtain ⟨_,bad,mt⟩ := h.out
  obtain ⟨_,atF,_⟩ := h.src.edges.traced (b₀ := b) rfl covered_zero
  exact (ReapMemory.ofFrame (ReapStable.rejected bad mt.ordinary)).endpoint h.src.boot atF
    (h.path.map fun _ _ _ _ _ hit => RunService.GuardedCpu.cleanup h.src.boot.1
      (.trap hit.1.1.1) (RunService.FlagSkip.ofBefore hit.1.2.2))

end Kernel.Proofs.Direct.RunGuardCold
