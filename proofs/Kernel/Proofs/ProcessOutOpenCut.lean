import Kernel.Proofs.ProcessOutOpen
import Kernel.Proofs.ProcessOutsideHandler
import Kernel.Proofs.FsSyscallOpenQueueBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open SlotModel.FsRun.FamilyFiles (AllowedEntry allowedEntry)
open RunGuardCold.Fresh (HistKept EndAtW finishAtW)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace OpenVisit

def Step : Check := fun _ x y _ => Update x.cpu.external y.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem span {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat} {x y : PlatformState}
    (h : Span e sig Step k x l y) : Update x.cpu.external y.cpu.external :=
  h.fold (fun _ u => Update x.cpu.external u.cpu.external)
    ⟨fun _ _ _ _ _ => rfl,id⟩ (fun _ _ _ _ prev _ hit => prev.trans hit)

def Body : Prop :=
  ∀ {w e sig b j i n ip k a l h x y},
    Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i →
    IssuedCall w e sig b j i n ip →
    (regRax (traceWith e sig b j).cpu).toNat = 4 →
    Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
    AtDispatchEntry w e sig b j i ip k a →
    Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
    SlotModel.SysTransition.Fresh i (view a) y →
    SlotModel.SysTransition.Handler y 4 0x200cae x →
    Matches x (view h) → AllowedEntry i (view h) →
    SlotModel.Ready w e h → SlotModel.KernelState h → restricted w h.cpu.external →
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Step cost l h (fun t c =>
      EndAtW w e sig b i l h t c ∧ (∃ owner, FsRun.Channels (traceWith e sig b) t owner) ∧
        ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) t ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)

theorem rowOfBody (enter : Enter) (deny : Deny) (reply : WideReply) (body : Body) : OpenRow := by
  intro w e sig b j i n ip t ent call nr cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 4 at nr
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact deny ent call (by rw [nr]; unfold CheckedNumber; decide) cap lt
  rcases enter ent call nr (by decide) lt with early | ⟨l,lo,hi,before,entry⟩
  · exact .inl early
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := entry
  obtain ⟨cost,pos,path⟩ := body ent.src call nr pre src hist fresh hd mt
    (allowedEntry ent.src src fresh hd mt cap) rd kc hm
  rcases path.history.toPrefix t (Nat.le_of_lt hi) with
    ⟨u,c,route,le,_,long,en,ch,fixed,nb⟩ | ⟨c,route⟩
  · have actual := (route.traced rfl (cov.mono (Nat.le_of_lt hi))).2.1
    have result := finishAtW ent.src call pre src hist rd kp dk fresh hd mt en ch fixed
    have keep := Update.trans before (span route)
    subst c
    exact reply ent call result nb (by omega) le keep
  · have actual := (route.traced rfl (cov.mono (Nat.le_of_lt hi))).2.1
    subst c
    exact .inl (Update.trans before (span route))

end OpenVisit
end Kernel.Proofs.Direct.ProcessOutside
