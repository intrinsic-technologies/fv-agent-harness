import Kernel.Proofs.NicBarNetProtected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.Schedule (VisitStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

structure Audited (P : Check) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  logged : Registry.PC.protect P k a c o
  other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  budget : Frame BudgetBytes a.cpu.external c.cpu.external

abbrev Audit (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  Audited (Recorded e sig P)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i k l n : Nat} {a b c : PlatformState} {P Q : Check} {R : Resume.Post}
  {x : View} {Z : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem Audit.log (path : Span e sig (Audit e sig P) k b l c) :
    Span e sig (Logged e sig P) k b l c :=
  path.map fun _ _ _ _ _ h => h.logged

omit [Kernel.Proofs.NetworkConfig] in
theorem Audit.span (path : Span e sig (Audit e sig P) k b l c) :
    Span e sig P k b l c :=
  Logged.span (Audit.log path)

omit [Kernel.Proofs.NetworkConfig] in
theorem Audit.mxcsr (path : Span e sig (Audit e sig P) k b l c)
    (ok : FxState.ValidMXCSR b.cpu.MXCSR) : FxState.ValidMXCSR c.cpu.MXCSR :=
  Logged.mxcsr (Audit.log path) ok

omit [Kernel.Proofs.NetworkConfig] in
theorem Audit.lift (plan : Resume.PlanCost e sig (Audit e sig P) n k b R)
    (f : ∀ {j u v r}, P j u v r → Q j u v r) :
    Resume.PlanCost e sig (Audit e sig Q) n k b R :=
  plan.map fun _ _ _ _ _ h => ⟨⟨⟨f h.logged.1.1,h.logged.1.2⟩,h.logged.2⟩,h.other,h.budget⟩

theorem Audit.follow (handler : SlotModel.KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (proof : Pick.Proof n x Z) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (Audit e sig (SlotModel.KernelChecked w e sig)) n i b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ ∃ y, Z y ∧ Matches y (view c)) :=
  (Pick.follow (k := i) handler h s proof mt).map fun _ _ _ _ _ h =>
    ⟨h.logged,h.other,h.budget⟩

theorem start_block_audited
    (p : Resume.PlanCost e sig (Audit e sig (SlotModel.KernelChecked w e sig)) n k b R) :
    Resume.PlanCost e sig (Audit e sig (StartDetail w e sig)) n k b R :=
  Audit.lift p StartDetail.kernel

theorem Uncharged.audited (h : Uncharged e sig b k a) (hb : Booted pin w e b)
    (path : Span e sig (Audit e sig (VisitStep w e sig 0)) k a l c) :
    Uncharged e sig b l c ∧ ∀ u, k ≤ u → u < l → Obligation w e sig b u := by
  refine path.fold (fun t x => Uncharged e sig b t x ∧
    ∀ u, k ≤ u → u < t → Obligation w e sig b u) ⟨h,fun _ lo hi => by omega⟩ ?_
  rintro t u v o ⟨old,seen⟩ edge step
  have visit := step.logged.1.1
  have mmio := visitQuiet visit
  refine ⟨⟨(old.before.edge hb edge (silent mmio)).2,old.budget.trans step.budget⟩,?_⟩
  intro j lo hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact seen j lo lt
  · exact old.quiet_tick hb visit.priv step.other edge mmio step.budget
      (visit_guard hb old.before.state edge visit)

end Kernel.Proofs.Direct.NetRun

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {i : Fin 16} {b : PlatformState} {x : View} {Q : View → Prop}

theorem Selected.followAudited (h : Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (proof : NetRun.Pick.Proof n x Q) (mt : Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (NetRun.Audit e sig (KernelChecked w e sig)) n k b (fun _ c =>
      Selected w e i c ∧ Kept b c ∧ DataKept b c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  apply (NetRun.Audit.follow (i := k) (kernelHandler he) h.ready h.kernel proof mt).history.weaken
  rintro _ c ⟨path,_,hc,sc,kept,data,y,q,mc⟩
  have pt : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro p hp
    have input : Inputs p := Direct.Inputs.tables hp
    exact (mc.mem p input).trans (((tables y q) p hp).trans (mt.mem p input).symm)
  exact ⟨⟨hc,sc,h.system.transfer kept.regs,hc.image h.image pt,kept.root.trans h.root,
    KernelChecked.memory (NetRun.Audit.span path) h.ready hc kept h.memory,
    by rw [data.debugctl]; exact h.off⟩,kept,data,y,q,mc⟩

end Kernel.Proofs.Direct.SlotModel
