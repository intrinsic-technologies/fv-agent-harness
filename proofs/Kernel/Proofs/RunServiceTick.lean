import Kernel.Proofs.RunServiceTargets
import Kernel.Proofs.LiveCertificateStep

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k h : Nat} {live : List RxCompletion} {t : BusCpu}

theorem Scheduled.tick (a : Scheduled e sig b k x)
    (step : BusStep e (raiseSignal (sig k) x) t)
    (ready : Owned (Origin e sig b k) h live (produced e sig b k)
      (handled x.nic.cfg x.nic.dev t.external.ram))
    (programmed : Programmed x.nic.cfg (handled x.nic.cfg x.nic.dev t.external.ram).nic
      (handled x.nic.cfg x.nic.dev t.external.ram).ram) :
    ∃ tail, Running e sig b (k+1) h (live ++ tail)
      (complete e (raiseSignal (sig k) x) t).1 := by
  let i := e.nicInput k
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram i
  let u := Kernel.Proofs.Checked.Ena.deliverAsyncRx x.nic.cfg io.nic io.ram (e.rxFrames k) i
  let y := (complete e (raiseSignal (sig k) x) t).1
  have nxt : Scheduled e sig b (k+1) y := a.next step
  have result : y.nic.dev = u.nic ∧ y.cpu.external = u.ram := by
    dsimp only [y,complete]
    rw [(raised_fields _ _).1,(raised_fields _ _).2.2.1,a.index]
    exact ⟨rfl,rfl⟩
  have post : frontier u.nic = produced e sig b (k+1) := by
    rw [← result.1,nxt.count]
  obtain ⟨first,kept⟩ := ready.io a.dma i (ready.safe i programmed)
  obtain ⟨_,second,ring⟩ := kept.ring.arrival a.dma kept.count i post
  refine ⟨first ++ second,nxt,?_,?_,?_⟩
  · change Enabled y.nic.dev
    rw [result.1]
    exact kept.enabled.asynchronous _ _ _ _
  · change Ring _ _ _ y.nic.dev y.cpu.external
    rw [result.1,result.2,← List.append_assoc]
    exact ring
  · change Programmed y.nic.cfg y.nic.dev y.cpu.external
    have same : y.nic.cfg = x.nic.cfg := by
      change (raiseSignal (sig k) x).nic.cfg = x.nic.cfg
      rw [(raised_fields _ _).1]
    rw [same,result.1,result.2]
    exact ready.service a.dma i (e.rxFrames k) programmed

theorem Running.step (a : Running e sig b k h live x)
    (bus : BusStep e (raiseSignal (sig k) x) t)
    (mem : Frame RxRegion x.cpu.external t.external.ram)
    (events : Ordinary (barEvents x.nic.cfg t.external.ram))
    (programmed : Programmed x.nic.cfg (handled x.nic.cfg x.nic.dev t.external.ram).nic
      (handled x.nic.cfg x.nic.dev t.external.ram).ram) :
    ∃ tail, Running e sig b (k+1) h (live ++ tail)
      (complete e (raiseSignal (sig k) x) t).1 := by
  exact a.toScheduled.tick bus (a.ordinaryOwned mem events) programmed

end Kernel.Proofs.Direct.RunService
