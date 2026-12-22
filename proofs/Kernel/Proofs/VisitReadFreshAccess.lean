import Kernel.Proofs.ProcessRingsBodyCode
import Kernel.Proofs.VisitReadFreshEntry
import Kernel.Proofs.SysTransitionSlotEdgeGuard
import Kernel.Proofs.SysTransitionParkTypedServiceRxCheck
import Kernel.Proofs.SysTransitionParkPhysical
import Kernel.Proofs.SysTransitionSlotReplayPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j k l n m t nr : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}
  {J : Addr → UInt8 → Prop} {R : Resume.Post} {x y : View} {C : Prop}

abbrev BodyCode (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  CodeCheck (fun _ => False) J w e sig (WithRx (TameKcS C K (fun _ => False) J w e sig))

theorem pairedBody (base : PlatformState)
    (path : Resume.PlanCost e sig (ReadRowCheck (i ≠ 0) PhysKeep J w e sig l h) m l h R)
    (hm : restricted w h.cpu.external) (root : h.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (fun t u v o =>
      ReadRowCheck (i ≠ 0) PhysKeep J w e sig l h t u v o ∧ StrongParkTick w e sig base t u v o)
      m l h R := by
  have carry := costCarry (X := fun t u _ _ => ReadsAt e sig t u)
    (H := fun _ u => u.cpu.CR3 = c6iMetalLayout.slotPml4 i) path root (by
      intro t u v obs _ hit cr
      refine ⟨?_,(CodeCheck.control hit).1.kept.root.trans cr⟩
      by_cases z : i = 0
      · apply reads_service
        intro slot active
        rw [(SlotModel.Kept.raise u (sig t)).root,cr,Direct.Schedule.active_slot] at active
        exact (Option.some.inj active).symm.trans z
      exact (CodeCheck.check (ReadRowCheck.body hit)).1.1.2 z)
  have pair := PipeEffects.pairedRows base carry
    (fun hit => ⟨⟨CodeCheck.control hit.1,
      ⟨fun q v mem hp => (CodeCheck.check (ReadRowCheck.body hit.1)).1.1.1.1 q v mem (NonRow.phys hp),
        (CodeCheck.check (ReadRowCheck.body hit.1)).1.1.1.2⟩,
      fun _ => hit.2⟩,CodeCheck.skip hit.1⟩) hm hw dma nic
  exact (pair.map fun _ _ _ _ _ hit => ⟨hit.1.1,hit.2⟩).weaken fun out => out.1.2.2.1

theorem bodyAccess (hb : Booted pin w e b) (cv : CoveredPrefix e sig b l)
    (req : i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l nr)
    (back : UserRun.TrapBacked (traceWith e sig b l).cpu.external)
    (span : Span e sig (BodyCode (i ≠ 0) (NonRow PhysKeep) J w e sig) l (traceWith e sig b l) t
      (traceWith e sig b t))
    (edge : Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t))
    (hit : BodyCode (i ≠ 0) (NonRow PhysKeep) J w e sig t (traceWith e sig b t)
      (traceWith e sig b (t+1)) (obsWith e sig b t)) :
    PassiveAccess e sig b t := by
  by_cases z : i = 0
  · refine PassiveAccess.request (requestSpan cv rfl (req z) span ?_)
    intro k a c o s
    have step := (CodeCheck.control s).1
    have fr := PipeEffects.frame hb.1 step
      (fun p v mem hp => (CodeCheck.check s).1.1.1.1 p v mem (NonRow.ofPassive hp))
    exact ⟨fr.mono fun _ hp => .inl hp,step.kept.root,step.priv.2⟩
  have atT := spanBacked (fun s => (CodeCheck.control s).1) span back
  exact edgeAccess (CodeCheck.control hit).1.priv.1
    (SlotEdge.protected hb rfl edge (CodeCheck.slotEdge hit) z atT)

theorem handlerDevice (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y nr 0x200cae x) (mt : Matches x (view h)) :
    Assembly.Device w e sig b l h ∧ RunService.Registration e sig b l h := by
  have hb := entry.here.boot
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered hb chk call.covered entry.src.registered
  have path := (pre.map (Q := RunService.GuardedCpu w e sig)
      fun _ _ _ _ _ s => s.guarded hb.1).trans
    (hist.map fun _ _ _ _ _ s => (Altered.Step.ofAvoid s kept_roles).guarded hb.1)
  have keep : Frame (FreshKeep i) (traceWith e sig b j).cpu.external h.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans
      ((toEntry fresh hd mt).mono fun _ hp => ⟨hp.1,hp.2.1⟩)
  exact dev.guarded hb call.covered path
    (fun q hq => ((FreshKeep.driver keep) q hq).trans (call.call.frame q hq.input).symm) reg

theorem physicalBody (cut : AtCut VisitInvariant w e sig b j l h)
    (seen : (traceWith e sig b j).cpu.CPL = 3)
    (origin : PipeOrigin e sig b l)
    (dev : Assembly.Device w e sig b l h) (reg : RunService.Registration e sig b l h)
    (req : i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l nr)
    (back : UserRun.TrapBacked h.cpu.external)
    (hm : restricted w h.cpu.external) (root : h.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (path : Resume.PlanCost e sig (ReadRowCheck (i ≠ 0) PhysKeep J w e sig l h) m l h R)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) m l h (fun t c =>
      Span e sig (Tick w e sig b) l h t c ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False) J w e sig) l h t c ∧
      (FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) ∧ R t c) := by
  have atH := cut.actual
  subst h
  have pair := pairedBody b path hm root cut.boot.1 dma nic
  have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
  have phys := parkPhysicalRows cut.boot cut.covered origin dev reg cut.balance cal cut.held pair
    (fun hit => ⟨CodeCheck.dropReadsX (CodeCheck.dropSlot (ReadRowCheck.body hit.1)),hit.2⟩)
    (fun hit => ReadRowCheck.rows hit.1) nic
    (fun _ span edge hit => bodyAccess cut.boot cut.covered req back
      (span.map fun _ _ _ _ _ s => ReadRowCheck.body s.1) edge (ReadRowCheck.body hit.1))
  refine (phys.history.map fun _ _ _ _ _ hit => hit.1).weaken ?_
  rintro t c ⟨body,_,res⟩
  exact ⟨body.map (fun _ _ _ _ _ s => .inr (.inr s.2.2)),
    body.map (fun _ _ _ _ _ s => (CodeCheck.control s.2.1).1),
    mxcsrSpan body (fun s => (CodeCheck.check (ReadRowCheck.body s.2.1)).1.1.1.2),res⟩

theorem bodyPlan (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (io : (regRax (traceWith e sig b j).cpu).toNat < 4)
    (span : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l h)
    (req : i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l
      (regRax (traceWith e sig b j).cpu).toNat)
    (hm : restricted w h.cpu.external)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kp : SlotModel.Kept a h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y nr 0x200cae x) (mt : Matches x (view h))
    (path : Resume.PlanCost e sig (ReadRowCheck (i ≠ 0) PhysKeep J w e sig l h) m l h R)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) m l h (fun t c =>
      Span e sig (Tick w e sig b) l h t c ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False) J w e sig) l h t c ∧
      (FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) ∧ R t c) := by
  obtain ⟨dev,reg⟩ := handlerDevice entry call pre ent hist fresh hd mt
  have mem := SlotModel.KernelChecked.memory (hist.map fun _ _ _ _ _ s => s.1.kernel)
    ent.selected.ready rd kp ent.selected.memory
  exact physicalBody (entry.cut span) entry.src.user.cpu.ready.slot.user.cpl
    (PipeOrigin.fresh call io span) dev reg req mem.trap
    hm (kp.root.trans ent.selected.root) path dma nic

theorem bodyPlan0 (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (io : (regRax (traceWith e sig b j).cpu).toNat < 4)
    (span : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l h)
    (req : i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l
      (regRax (traceWith e sig b j).cpu).toNat)
    (hm : restricted w h.cpu.external)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kp : SlotModel.Kept a h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y nr 0x200cae x) (mt : Matches x (view h))
    (path : Resume.PlanCost e sig (ReadRowCheck (i ≠ 0) PhysKeep0 J w e sig l h) m l h R)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) m l h (fun t c =>
      Span e sig (Tick w e sig b) l h t c ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False) J w e sig) l h t c ∧
      (FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) ∧ R t c) :=
  bodyPlan entry call io span req hm pre ent hist rd kp fresh hd mt
    (path.map fun _ _ _ _ _ hit => ReadRowCheck.narrow hit) dma nic

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
