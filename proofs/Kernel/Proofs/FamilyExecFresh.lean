import Kernel.Proofs.AssemblyRowPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (slotNum slotWord)
open SlotModel.Schedule (stateWord owner)
open ProcessRun (field field_load lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b y : PlatformState}
  {i : Fin 16} {l : Nat}

theorem ExecFreshReady.parkFacts (h : ExecFreshReady w e sig b i l y) :
    RunGuardCold.ParkFacts w e sig b (some i) 0x2070b2 false l y := by
  obtain ⟨_,_,_,entry,_,path,_⟩ := h.history
  have boot : Booted pin w e b := entry.boot
  have traced := path.traced entry.atIndex entry.covered
  have edges : Span e sig (RunEdge w e sig) 0 b l y :=
    entry.inv.1.trans (path.map fun _ _ _ _ _ hit => hit.1.step)
  have word := (by decide +kernel : ∀ j : Fin 16,
    (slotNum j).setWidth 32 = slotWord (some j)) i
  have live : field y i lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((field_load y i (off := 688) (by decide)).symm.trans h.runnable)
  have sel := h.selected
  obtain ⟨ip,sp,ctx,ib,sb⟩ := h.fresh
  refine ⟨boot,traced.1,traced.2.1,edges,h.seen,sel.ready,h.common.memory.trap,
    .inl sel.kernel.segments,.inl ⟨.inl rfl,sel.kernel⟩,sel.root,
    ⟨h.active.trans word,h.image.root,Kernel.Proofs.Direct.Schedule.installed_of_image sel.image _⟩,
    .inr ⟨h.unowned,i,rfl,h.runnable⟩,?_,sel.system,sel.image,sel.off,h.data,
    h.conditions.prior,fun _ _ => h.conditions.mxcsr,h.registered,h.common,h.resources,?_,?_⟩
  · intro j eq
    obtain rfl := Option.some.inj eq
    refine ⟨.inl live,fun own => ?_⟩
    exact ((by decide +kernel : ∀ j : Fin 16, (0xffffffff : BitVec 32) ≠ slotWord (some j)) _
      (h.unowned.symm.trans own)).elim
  · exact edges.fold (fun _ a => restricted w a.cpu.external) (boot_restricted boot)
      (fun _ _ _ _ prev _ hit => prev.frame (hit.frame.mono fun _ hp => .inr (.inr hp)))
  · intro v hv
    by_cases eq : v = i
    · subst eq
      exact ⟨h.image,.fresh h.runnable ctx ib sb⟩
    exact h.others v eq hv

end Kernel.Proofs.Direct.Assembly.Slice
