import Kernel.Proofs.UserCopyDispatchNetwork
import Kernel.Proofs.UserCopyDriverEntry
import Kernel.Proofs.UserCopyDriverPlan
import Kernel.Proofs.AssemblyDriverFramedPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition
open SlotModel.SysTransition.Driver.Framed (Step Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {j k n : Nat} {ip : Addr}

theorem networkPrefix (src : AtDispatchEntry w e sig b j 0 ip k a)
    (he : EnvValid c6iMetalLayout e)
    (svc : Transport.service lm (traceWith e sig b) j)
    (raw : regRax (traceWith e sig b j).cpu = 34 ∨ regRax (traceWith e sig b j).cpu = 35) :
    Resume.PlanCost e sig (WithBoundary e sig b (Step w e sig)) 195 k a (fun l c =>
      Active (traceWith e sig b) 0 l ∧
      Span e sig (Step w e sig) k a l c ∧ k+195 ≤ l ∧
      SlotModel.Selected w e 0 c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
      ∃ z, (∃ y, Fresh 0 (view a) y ∧
        SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae z ∧
        z.regs[7] = 0x20d210 ∧ z.regs[6] = regRdi (traceWith e sig b j).cpu ∧
        z.regs[2] = regRsi (traceWith e sig b j).cpu) ∧ Matches z (view c)) := by
  have plan := Dispatch.dispatch (n := 33) (R := fun y z =>
      SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae z ∧
      z.regs[7] = 0x20d210 ∧ z.regs[6] = regRdi (traceWith e sig b j).cpu ∧
      z.regs[2] = regRsi (traceWith e sig b j).cpu) src he (by
        intro y fresh
        have orig := src.origin
        obtain ⟨nr,di,si,_⟩ := fresh.user _ orig.regs
        exact Dispatch.raw_service fresh.toCaller orig.roles orig.entered svc orig.runnable
          orig.current (orig.guards.trans fresh.guards) raw nr di si)
  apply (plan.history.map (Q := WithBoundary e sig b (Step w e sig))
    (fun _ _ _ _ _ hit => ⟨hit.1.1,hit.2⟩)).weaken
  rintro l c ⟨span,lo,live,out⟩
  exact ⟨live,span.map (fun _ _ _ _ _ hit => hit.1.1),lo,out⟩

theorem networkPlan (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (raw : regRax (traceWith e sig b j).cpu = 34 ∨ regRax (traceWith e sig b j).cpu = 35) :
    ∃ cost, (cost = 195 ∨ cost = 208) ∧
      Resume.PlanCost e sig (WithBoundary e sig b (Prefix w e sig)) cost (j+1) (traceWith e sig b (j+1))
      (fun l c => Active (traceWith e sig b) 0 l ∧
        Frame RunService.CounterBytes (traceWith e sig b (j+1)).cpu.external c.cpu.external ∧
        Span e sig (Prefix w e sig) (j+1) (traceWith e sig b (j+1)) l c ∧
        ∃ k a, AtDispatchEntry w e sig b j 0 ip k a ∧ k+195 ≤ l ∧
        SlotModel.Selected w e 0 c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
        ∃ z, (∃ y, Fresh 0 (view a) y ∧
          SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae z ∧
          z.regs[7] = 0x20d210 ∧ z.regs[6] = regRdi (traceWith e sig b j).cpu ∧
          z.regs[2] = regRsi (traceWith e sig b j).cpu) ∧ Matches z (view c)) := by
  obtain ⟨cost,len,first⟩ := entryDriverChecked call
  refine ⟨cost+195,by omega,?_⟩
  apply (first.history.map (Q := WithBoundary e sig b (Prefix w e sig)) fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩).bind (m := 195)
  rintro k a ⟨before,_,ent⟩
  apply ((networkPrefix ent call.env svc raw).map
    (Q := WithBoundary e sig b (Prefix w e sig)) fun _ _ _ _ _ s => ⟨.inr s.1,s.2⟩).weaken
  rintro l c ⟨active,after,lo,sel,kp,dk,z,run,mt⟩
  have span := (before.map (Q := Prefix w e sig) fun _ _ _ _ _ u => .inl u.1).trans
    (after.map (Q := Prefix w e sig) fun _ _ _ _ _ u => .inr u)
  exact ⟨active,Prefix.counters span,span,k,a,ent,lo,sel,kp,dk,z,run,mt⟩

end Kernel.Proofs.Direct.CopyGuard
