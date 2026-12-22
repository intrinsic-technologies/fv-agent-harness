import Kernel.Proofs.ProcessFilesOther
import Kernel.Proofs.ProcessFilesResult
import Kernel.Proofs.AssemblyPhysicalRoute
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.FsSyscallOpenQueueCap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open SlotModel.FsRun.FamilyFiles (leafHistory)
open RunGuardCold.Fresh (HistKept Tick)
open NetRun.DenialVisit (Widen PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n num : Nat} {ip : Addr}

def Arrived (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (num : Nat) : Resume.Post := fun l h =>
  ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧
    Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h ∧
    SlotModel.Ready w e h ∧ SlotModel.KernelState h ∧ SlotModel.Kept a h ∧
    SlotModel.DataKept a h ∧ restricted w h.cpu.external ∧
    ∃ x y, SlotModel.SysTransition.Fresh i (view a) y ∧
      SlotModel.SysTransition.Handler y num 0x200cae x ∧ Matches x (view h)

theorem arrival (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = num) (small : num < 34) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (Arrived w e sig b j i ip num) := by
  obtain ⟨_,_,first⟩ := entry call
  apply (first.history.toPrefix.map (Q := Prior (Tick w e sig b))
    (fun _ _ _ _ _ s => ⟨.inl (.inl s.1.1.1),
      (SlotModel.TrapLanding.Debug.Physical.priv s.1.1.1.1.1.1).1,s.2.2⟩)).bind
  rintro k a ⟨pre0,_,src⟩
  have cert := Ordinary.fileLeaf (SlotModel.SysTransition.Driver.Framed.FilePC.dispatch
    src.origin (by rw [nr]; exact small))
  have route := Ordinary.followOther (i := k) (sig := sig) (Widen.input SlotModel.SysTransition.History.protectedInput)
    (SlotModel.kernelHandler call.env) src.selected.ready src.selected.kernel cert (.refl _)
  apply (route.history.toPrefix.map (Q := Prior (Tick w e sig b))
    (fun _ _ _ _ _ s => ⟨.inr (.inl (leafHistory s.original)),s.1.1.kernel.priv.1,s.2.2⟩)).weaken
  rintro l h ⟨span,_,rd,kc,kp,dk,_,x,⟨y,fresh,hd⟩,mt⟩
  rw [nr] at hd
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ s => Or.inl s.1.1.1
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ s => leafHistory s.original
  have ticks : Span e sig (Tick w e sig b) (j+1) (traceWith e sig b (j+1)) l h :=
    (pre.map (Q := Tick w e sig b) fun _ _ _ _ _ s => Or.inl s).trans
      (hist.map (Q := Tick w e sig b) fun _ _ _ _ _ s => Or.inr (Or.inl s))
  refine ⟨k,a,pre,src,hist,rd,kc,kp,dk,?_,x,y,fresh,hd,mt⟩
  exact ticks.fold (fun _ z => restricted w z.cpu.external) ent.here.restricted
    fun _ _ _ _ prev _ hit =>
      prev.frame ((hit.park rd.world).1.1.step.frame.mono fun _ hp => .inr (.inr hp))

end Kernel.Proofs.Direct.ProcessFiles
