import Kernel.Proofs.SysTransitionDebug
import Kernel.Proofs.UserRunOrigin
import Kernel.Proofs.TrapLandingHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.TrapLanding (CallClean call_clean)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

open Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug (Passage Reentry)

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j n : Nat} {b c : PlatformState} {i : Fin 16} {ip : Addr}

structure IssuedCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (n : Nat) (ip : Addr) : Prop where
  env : EnvValid c6iMetalLayout e
  covered : CoveredPrefix e sig b (j+1)
  start : IssuedAt w e (traceWith e sig b) j i ip
  call : UserRun.Issued w e sig b j (traceWith e sig b j) i n ip (traceWith e sig b (j+1))

theorem issuedCall (p : Resume.Boundary (RunPrefix I) w e sig b j c)
    (src : UserRun.AtUser w sig j i c)
    (r : UserRun.Retired w e sig j c i
      (UserRun.callResult (input e (raiseSignal (sig j) c)) n ip))
    (roles : Roles (traceWith e sig b) j)
    (runnable : field c i lm.procStateOff = 1)
    (current : ramReadU32 c.cpu.external lm.currentSlotAddr = i.val.toUInt32) :
    IssuedCall w e sig b j i n ip := by
  obtain ⟨cov,eq,_⟩ := Edge.actual r.step.retire p.atIndex p.covered
  have issue := r.issued (n := n) (ip := ip) p src
  refine ⟨p.boot.2.1,cov,issue.observed (UserRun.at_prefix p) r.step.retire roles runnable current,?_⟩
  rw [eq,p.atIndex]
  exact issue

theorem IssuedCall.clean (h : IssuedCall w e sig b j i n ip) :
    CallClean (traceWith e sig b (j+1)) := by
  rw [h.call.result]
  exact call_clean _ _ _ _

structure AtDispatchEntry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (k : Nat) (c : PlatformState) : Prop where
  covered : CoveredPrefix e sig b k
  state : traceWith e sig b k = c
  origin : Origin (traceWith e sig b) j i ip (view c)
  selected : SlotModel.Selected w e i c
  conditions : UserRun.Conditions w sig k c
  data : UserAccess.OrdinaryData c.cpu
  regs : c.cpu.GPR = (traceWith e sig b (j+1)).cpu.GPR
  frame : Frame Inputs (traceWith e sig b j).cpu.external c.cpu.external
  passage : Span e sig (Passage e sig) (j+1) (traceWith e sig b (j+1)) k c
  request : Transport.service lm (traceWith e sig b) j →
    Transport.request lm pin (traceWith e sig b) j k (regRax (traceWith e sig b j).cpu).toNat

theorem IssuedCall.direct (h : IssuedCall w e sig b j i n ip)
    (ready : Ready w e (traceWith e sig b (j+1))) :
    AtDispatchEntry w e sig b j i ip (j+1) (traceWith e sig b (j+1)) :=
  ⟨h.covered,rfl,h.start.origin,h.start.landed.selected ready h.start.off,
    h.call.conditions,h.call.fields.data,rfl,h.call.frame,.zero _ _,h.start.request⟩

theorem IssuedCall.resumed (h : IssuedCall w e sig b j i n ip)
    (r : Reentry w e sig i (j+1) (traceWith e sig b (j+1))
      (debugOutput e sig (j+1) (traceWith e sig b (j+1))) k c) :
    AtDispatchEntry w e sig b j i ip k c := by
  obtain ⟨cov,eq,_⟩ := r.passage.traced (b₀ := b) rfl h.covered
  have old := (h.call.fields.raise (sig (j+1))).kernelDebug e
  exact ⟨cov,eq,r.atLstar.origin h.start.origin,r.selected,r.conditions,
    r.atLstar.data.ordinary (old.complete e (raiseSignal (sig (j+1)) (traceWith e sig b (j+1)))).data,
    r.atLstar.regs,h.call.frame.trans r.atLstar.intact,
    r.passage,fun svc => r.request rfl (h.start.request svc)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
