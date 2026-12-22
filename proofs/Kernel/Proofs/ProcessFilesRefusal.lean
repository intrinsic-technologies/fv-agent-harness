import Kernel.Proofs.ProcessFilesDenied
import Kernel.Proofs.ProcessFilesResult
import Kernel.Proofs.AssemblyDriverFramedPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open SlotModel.SysTransition.Driver
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}

def DeniedAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧
    Span e sig (Framed.Step w e sig) k a t c ∧
    SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
    ∃ z, Denial i (view a) z ∧ Matches z (view c)

theorem DeniedAt.result (h : DeniedAt w e sig b j i ip t c) :
    c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae ∧ c.cpu.GPR[0] = 0xfffffffffffffff3 := by
  obtain ⟨_,_,_,_,_,sel,_,_,_,⟨_,_,rej⟩,mt⟩ := h
  refine ⟨sel.ready.core.priv,mt.pc.trans rej.pc,?_⟩
  change (view c).regs[0] = _
  rw [mt.regs]
  exact rej.value

theorem denialPlan (call : IssuedCall w e sig b j i n ip)
    (num : CheckedNumber (regRax (traceWith e sig b j).cpu).toNat)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0) :
    Resume.PrefixPlan e sig (Prior (Framed.Prefix w e sig)) (j+1) (traceWith e sig b (j+1))
      (DeniedAt w e sig b j i ip) := by
  obtain ⟨_,_,first⟩ := entry call
  apply (first.history.toPrefix.map (Q := Prior (Framed.Prefix w e sig))
    (fun _ _ _ _ _ s => ⟨.inl s.1,
      (SlotModel.TrapLanding.Debug.Physical.priv s.1.1.1.1.1.1).1,s.2.2⟩)).bind
  rintro k a ⟨pre,_,ent⟩
  have cert := denied ent.origin num cap
  have plan := Framed.FilePC.follow (k := k) (sig := sig) call.env ent.selected cert (.refl _)
  apply (plan.history.toPrefix.map (Q := Prior (Framed.Prefix w e sig))
    (fun _ _ _ _ _ s => ⟨.inr s.1,s.1.1.1.1.request.kernel.priv.1,s.2.2⟩)).weaken
  rintro t c ⟨steps,_,post⟩
  refine ⟨k,a,?_,ent,steps.map (fun _ _ _ _ _ h => h.1),post⟩
  exact pre.map fun _ _ _ _ _ h => .inl h.1.1.1

theorem denialResult (call : IssuedCall w e sig b j i n ip)
    (num : CheckedNumber (regRax (traceWith e sig b j).cpu).toNat)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧
      DeniedAt w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (denialPlan call num cap) (fun _ _ h => ⟨h.result.1,h.result.2.1⟩) lt seen

end Kernel.Proofs.Direct.ProcessFiles
