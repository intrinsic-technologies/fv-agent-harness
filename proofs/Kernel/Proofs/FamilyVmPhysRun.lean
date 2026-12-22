import Kernel.Proofs.FamilyVmGrowTail
import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.AssemblyLeafPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {s : Fin 16} {x : View} {n m : Nat} {P Q : View → Prop}

abbrev PLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.Avoid.OtherStep (Widen Registry.PC.Journal.kept) w e sig

theorem leafVm {model : PlatformState} {k : Nat} {a c : PlatformState} {o : StepObs} (h : PLog w e sig k a c o) :
    VmLog w e sig model k a c o :=
  VmLog.ofLogged ⟨h.1.1.kernel,h.1.1.safe,h.1.1.frame.mono fun _ r => .inl (.inl r),
    h.1.1.frame.mono fun _ f => .inl (.inr f),h.1.1.mxcsr,h.1.1.control⟩ h.1.2

structure PRun (s : Fin 16) (n : Nat) (x : View) (Q : View → Prop) : Prop where
  run : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState},
    KernelHandler w e sig → SlotModel.Ready w e b → KernelState b → Matches x (view b) →
    b.cpu.CR3 = c6iMetalLayout.slotPml4 s →
    Resume.PlanCost e sig (PLog w e sig) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        ∃ y, Q y ∧ Matches y (view c))

theorem PRun.cert (s : Fin 16) (p : Registry.PC.PhysicalJournal.Cert n x Q) : PRun s n x Q := by
  constructor
  intro w e sig i b handler ready state mt _
  refine (Registry.PC.Avoid.followOther (i := i) (P := Widen Registry.PC.Journal.kept)
    (Widen.input fun _ => Registry.PC.Journal.kept_input) handler ready state p mt).weaken ?_
  rintro _ c ⟨hc,sc,kc,dc,_,y,q,mc⟩
  exact ⟨hc,sc,kc,dc,y,q,mc⟩

theorem PRun.bind (p : PRun s n x P) (next : ∀ y, P y → PRun s m y Q) : PRun s (n+m) x Q := by
  constructor
  intro w e sig i b handler ready state mt root
  refine (p.run (i := i) handler ready state mt root).bind ?_
  rintro k a ⟨ha,sa,ka,da,y,h,ma⟩
  refine ((next y h).run (i := k) handler ha sa ma (ka.root.trans root)).weaken ?_
  rintro _ c ⟨hc,sc,kc,dc,z,q,mc⟩
  exact ⟨hc,sc,ka.trans kc,da.trans dc,z,q,mc⟩

theorem PRun.weaken (p : PRun s n x P) (f : ∀ y, P y → Q y) : PRun s n x Q :=
  p.bind (m := 0) fun y h => .cert s (.done (f y h))

theorem prestrictedSpan {k l : Nat} {a d : PlatformState}
    (path : Span e sig (PLog w e sig) k a l d) (mem : restricted w a.cpu.external) :
    restricted w d.cpu.external :=
  restrictedSpan (model := a) (path.map fun _ _ _ _ _ h => (leafVm (model := a) h).step.2) mem

theorem pdmaSpan {k l : Nat} {a d : PlatformState}
    (path : Span e sig (PLog w e sig) k a l d) (dma : FlowCert.DmaBacked a.cpu.external) :
    FlowCert.DmaBacked d.cpu.external :=
  dmaSpan (model := a) (path.map fun _ _ _ _ _ h => leafVm (model := a) h) dma

theorem prunSel {k : Nat} {b : PlatformState}
    (he : EnvValid c6iMetalLayout e) (sel : Selected w e s b) (run : PRun s n (view b) Q)
    (img : ∀ z c, Q z → Matches z (view c) → SlotModel.Ready w e c → UserState.Image c.cpu.external) :
    Resume.PlanCost e sig (PLog w e sig) n k b (fun l c =>
      Span e sig (PLog w e sig) k b l c ∧ k + n ≤ l ∧ Selected w e s c ∧ Kept b c ∧
        DataKept b c ∧ ∃ z, Q z ∧ Matches z (view c)) := by
  have plan := run.run (i := k) (sig := sig) (kernelHandler he) sel.ready sel.kernel
    (Matches.refl _) sel.root
  refine plan.history.weaken ?_
  rintro l c ⟨log,len,hc,sc,kc,dc,z,q,mt⟩
  have path := log.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ h => (leafVm (model := b) h).step.1
  exact ⟨log,len,⟨hc,sc,sel.system.transfer kc.regs,img z c q mt hc,kc.root.trans sel.root,
    ReloadEvent.memory path sel.ready hc kc sel.memory,by rw [dc.debugctl]; exact sel.off⟩,kc,dc,z,q,mt⟩

theorem prunKept {k : Nat} {b : PlatformState}
    (he : EnvValid c6iMetalLayout e) (sel : Selected w e s b) (mt : Matches x (view b))
    (run : PRun s n x Q)
    (img : ∀ z c, Q z → Matches z (view c) → SlotModel.Ready w e c → UserState.Image c.cpu.external) :
    Resume.PlanCost e sig (PLog w e sig) n k b (fun l c =>
      Span e sig (PLog w e sig) k b l c ∧ k + n ≤ l ∧ Selected w e s c ∧ Kept b c ∧
        DataKept b c ∧ ∃ z, Q z ∧ Matches z (view c)) := by
  have plan := run.run (i := k) (sig := sig) (kernelHandler he) sel.ready sel.kernel mt sel.root
  refine plan.history.weaken ?_
  rintro l c ⟨log,len,hc,sc,kc,dc,z,q,mc⟩
  have path := log.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ h => (leafVm (model := b) h).step.1
  exact ⟨log,len,⟨hc,sc,sel.system.transfer kc.regs,img z c q mc hc,kc.root.trans sel.root,
    ReloadEvent.memory path sel.ready hc kc sel.memory,by rw [dc.debugctl]; exact sel.off⟩,kc,dc,z,q,mc⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
