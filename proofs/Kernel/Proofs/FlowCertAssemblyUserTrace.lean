import Kernel.Proofs.FlowCertAssemblyUserFrame
import Kernel.Proofs.UserRunOwner
import Kernel.Proofs.UserRunHistory
import Kernel.Proofs.RunServiceMarked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

theorem User.nextAt (src : User w e sig b k x i)
    (p : Resume.Boundary (RunPrefix P) w e sig b k x)
    (step : UserRun.Transition w e sig b k x i y o) (chk : UserRun.Checked w e sig b k x i)
    (cpu : UserRun.AtUser w sig (k+1) i y) (d : Device w e sig b (k+1) y) :
    User w e sig b (k+1) y i := by
  have fr := userRecords (step.userEdge p chk src.system.device.boundary)
  have old : (traceWith e sig b k).cpu.CPL = 3 := by
    rw [p.atIndex]
    exact src.cpu.ready.slot.user.cpl
  obtain ⟨owner,channels⟩ := src.system.channels
  obtain ⟨roles,channels'⟩ := recordHistory src.system.roles channels
    ⟨k,Nat.le_refl k,old⟩ (fun zero => by rw [old] at zero; contradiction)
    (by rw [p.atIndex,(step.edge.actual p.atIndex p.covered).2.1]; exact fr)
  have fixed := recordFixed src.system.fixed ⟨k,Nat.le_refl k,old⟩
    (by rw [p.atIndex,(step.edge.actual p.atIndex p.covered).2.1]; exact fr)
  exact src.rebuild cpu fr roles ⟨owner,channels'⟩ (step.tables (UserRun.at_prefix p)) d fixed

theorem User.resumeAt (src : User w e sig b k x i)
    (atX : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (irq : RunNmi.UserRoundTrip i w e sig k x y z o r)
    (d : Device w e sig b (k+2) z) : User w e sig b (k+2) z i := by
  obtain ⟨_,_,atY,atZ,_,_⟩ := irq.trip.actual atX cov
  have old : (traceWith e sig b k).cpu.CPL = 3 := by
    rw [atX]
    exact src.cpu.ready.slot.user.cpl
  have middle : (traceWith e sig b (k+1)).cpu.RIP ≠ ProcessRun.lm.execCloexecPc := by
    rw [atY,irq.trip.delivery.rip]
    decide
  have enter : Frame FsRun.Records x.cpu.external y.cpu.external :=
    irq.arrival.stable.mono fun _ hp => hp.stable irq.arrival.world
  have leave := userRecords (UserRun.UserEdge.leave (b := b) irq)
  obtain ⟨owner,channels⟩ := src.system.channels
  obtain ⟨roles₁,channels₁⟩ := recordHistory src.system.roles channels
    ⟨k,Nat.le_refl k,old⟩ (fun zero => by rw [old] at zero; contradiction)
    (by rw [atX,atY]; exact enter)
  obtain ⟨roles₂,channels₂⟩ := recordHistory roles₁ channels₁
    ⟨k,Nat.le_succ _,old⟩ (fun _ => middle) (by rw [atY,atZ]; exact leave)
  have fixed₁ := recordFixed src.system.fixed ⟨k,Nat.le_refl k,old⟩ (by rw [atX,atY]; exact enter)
  have fixed₂ := recordFixed fixed₁ ⟨k,Nat.le_succ _,old⟩ (by rw [atY,atZ]; exact leave)
  exact src.rebuild (irq.atUser src.cpu) (enter.trans leave) roles₂ ⟨owner,channels₂⟩
    ((UserRun.TableFrame.userEnter irq).trans (.userLeave irq)) d fixed₂

theorem User.issuedAt (src : User w e sig b k x i)
    (p : Resume.Boundary (RunPrefix P) w e sig b k x)
    (tr : UserRun.Transition w e sig b k x i y o) {n : Nat} {ip : Addr}
    (call : UserRun.Issued w e sig b k x i n ip y) :
    SlotModel.SysTransition.IssuedCall w e sig b k i n ip :=
  tr.dispatchCall (UserRun.at_prefix p) call src.system.roles
    ⟨src.cpu.ready.slot.root,src.current,src.runnable⟩

theorem User.route (src : User w e sig b k x i)
    (p : Resume.Boundary (RunPrefix P) w e sig b k x)
    (step : UserRun.Transition w e sig b k x i y o) (chk : UserRun.Checked w e sig b k x i) :
    Stop w e sig b (k+1) y ∨
      (UserRun.AtUser w sig (k+1) i y ∧ ¬ Device w e sig b (k+1) y) := by
  rcases step.route with (cpu | trap | ⟨n,ip,call⟩) | ⟨z,r,irq⟩
  · by_cases d : Device w e sig b (k+1) y
    · exact .inl (.user (src.nextAt p step chk cpu d))
    · exact .inr ⟨cpu,d⟩
  · exact .inl (.trap src p.atIndex step trap)
  · have issued := src.issuedAt p step call
    have atY := (step.edge.actual p.atIndex p.covered).2.1
    exact .inl (atY ▸ Stop.syscall src p.atIndex issued)
  · exact .inl (.userNmi src p.atIndex irq)

theorem User.nmiTick (irq : RunNmi.UserRoundTrip i w e sig k x y z o r) :
    Tick w e sig b (k+1) y z r ∧ Edge e sig (k+1) y z r ∧ RunControl z := by
  exact ⟨⟨irq.landing.1,irq.handlerControl,irq.runLeave,irq.modelLeave,
    .inl irq.trip.restore.uart⟩,irq.trip.leave,irq.resumeControl⟩

end Kernel.Proofs.Direct.Assembly
