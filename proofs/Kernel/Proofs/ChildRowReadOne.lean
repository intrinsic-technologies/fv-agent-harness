import Kernel.Proofs.ChildRowReadFacts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c start : PlatformState} {j t i : Nat} {p : Fin 16} {o : StepObs}
  {x : View} {pc : Addr} {op : Form} {P : Check} {R : Resume.Post}
  {J : Addr → UInt8 → Prop} {C : Prop} {K : Addr → Prop} {test : CopyGuard.Caller.Test}

private def Away (e : PlatformEnv) (sig : SignalSchedule) (t : Nat) (a : PlatformState) : Prop :=
  StackCopy.awayEntries a.cpu.RIP = true ∧
  (a.cpu.Event_Blocked.NMI_BLOCKED = true →
    ∀ y o, Edge e sig t a y o → StackCopy.awayEntries y.cpu.RIP = true)

private theorem Away.pause (before : Away e sig t a) (edge : Edge e sig t a c o)
    (irq : Trap.Interruption w e sig t a c o) : Away e sig (t+1) c := by
  cases irq with
  | enter pause =>
    refine ⟨by rw [pause.trip.delivery.rip]; decide,?_⟩
    intro _ z r next
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (pause.trip.leave.symm.trans next)
    exact (congrArg StackCopy.awayEntries pause.matchesView.pc).trans before.1
  | leave pause =>
    exact ⟨before.2 pause.trip.block.2 _ _ edge,
      fun bad => by rw [pause.trip.restore.unblocked] at bad; contradiction⟩

theorem readOne
    (avoid : ReadAvoid K p) (handler : Trap.Handler w e sig)
    (safe : Direct.HighCert.Protects w J)
    (outside : ∀ {k : Nat} {y : PlatformState}, StackCopy.awayEntries y.cpu.RIP = true →
      test e sig k y)
    (site : SlotModel.Site pc op) (tame : StackCopy.Tame pc op)
    (away : StackCopy.awayEntries pc = true)
    (after : ∀ v, StackCopy.awayEntries ((op.eval x v).apply x).pc = true)
    (initial : AtStore (fun _ => False) w e start x a)
    (ip : x.pc = pc) (guard : op.guard x)
    (st : ∀ v q z, (q,z) ∈ (op.eval x v).write.journal → ¬ K q)
    (pause : ∀ {k d f r}, Trap.Interruption w e sig k d f r → P k d f r)
    (issue : ∀ {k d f r}, Span e sig (Trap.Interruption w e sig) i a k d →
      Edge e sig k d f r →
      SlotModel.HighCert.TrapWitness (fun _ => False) J w e sig k d f r x pc op →
      AtStore (fun _ => False) w e start ((op.eval x (reading e sig op k d)).apply x) f →
      ReadFacts w e sig p j start k d f r ∧ P k d f r ∧ R (k+1) f) :
    CopyGuard.Caller.PlanCost test e sig
      (fun k d f r => CommitCheck C K J w e sig p j start k d f r ∧ P k d f r) 1 i a R := by
  have origin : SlotModel.HighCert.Origin (fun _ => False) J x pc op := .direct site
  have rx : pc ≠ FsRun.lm.rxCopyEntryPc := by
    simp only [StackCopy.awayEntries,Bool.and_eq_true,bne_iff_ne] at away
    exact away.1.1.2
  let extra : Check := fun k d f r =>
    ReadFacts w e sig p j start k d f r ∧ P k d f r ∧
    (Trap.Interruption w e sig k d f r ∨ Away e sig (k+1) f)
  have plan : Resume.PlanCost e sig (fun k d f r =>
      CodeCheck (fun _ => False) J w e sig
        (WithRx (TameKcS C K (fun _ => False) J w e sig)) k d f r ∧ extra k d f r)
      1 i a R := by
    refine followStore (P := extra) (Kc := TameKcS C K (fun _ => False) J w e sig)
      handler safe Direct.HighCert.Policy.none origin
      ((Direct.HighCert.Public.direct site.stable).atView origin.stable)
      ip guard tame.1 rx initial
      (fun irq => ⟨TameKcS.pause irq avoid.nmi,.pause irq,pause irq,.inl irq⟩) ?_
    intro k d f r path edge h post
    obtain ⟨facts,mark,done⟩ := issue path edge h post
    have last : Away e sig (k+1) f := by
      refine ⟨?_,fun bad => by rw [post.ready.free] at bad; contradiction⟩
      exact (congrArg StackCopy.awayEntries post.same.pc).trans (after _)
    refine ⟨⟨⟨⟨?_,h.mxKeeps tame.2⟩,fun _ => trap_readsDirect h site⟩,
      fun _ => .inr (.inl ⟨x,pc,op,h,site⟩)⟩,⟨facts,mark,.inr last⟩,done⟩
    obtain ⟨_,issued,_⟩ := h.bus
    unfold StoresAvoid
    rw [issued.log]
    exact st _
  have first : Away e sig i a := by
    refine ⟨?_,fun bad => by rw [initial.ready.free] at bad; contradiction⟩
    rw [show a.cpu.RIP = pc from initial.same.pc.trans ip]
    exact away
  refine (plan.mapState (H := Away e sig) (Q := fun k d f r =>
    (CommitCheck C K J w e sig p j start k d f r ∧ P k d f r) ∧ test e sig k d)
      first ?_).weaken (fun h => h.1)
  rintro k d f r edge ⟨code,facts,mark,next⟩ before
  refine ⟨⟨⟨facts.commit ⟨⟨code.1.1,code.1.2.1.1,code.1.2.2⟩,code.2⟩ code.1.2.1.2,
    mark⟩,outside before.1⟩,?_⟩
  exact next.elim (before.pause edge) id

end Kernel.Proofs.Direct.ChildRow
