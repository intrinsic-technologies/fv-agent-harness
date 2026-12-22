import Kernel.Proofs.ProcessOutsideDispatch
import Kernel.Proofs.ProcessOutsideRoute
import Kernel.Proofs.ProcessOutsideFileTick

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall PidStep)
open RunGuardCold.Fresh (HistKept Tick)
open NetRun.DenialVisit (Widen PhysicalEntry LiveQueueVisits)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j t l n num : Nat} {ip : Addr}
  {x : View} {Q : View → Prop} {o : StepObs}

def Keep (p : Addr) : Prop := HistKept p ∨ FsRun.Metadata p

theorem Keep.input (p : Addr) (h : Keep p) : Inputs p :=
  h.elim (SlotModel.SysTransition.History.protectedInput p)
    (fun hp => FsRun.Records.input (FsRun.TableBytes.records (.inl hp)))

theorem fileLeaf (proof : Save.Proof n x Q) : Ordinary.LeafCert Keep n x Q := by
  have sub : ∀ p, Widen Keep p → Save.Protected p := by
    rintro p ((hist|metaBytes)|extra)
    · exact .inl (.inl (.inl hist))
    · exact .inr metaBytes
    left
    rcases SlotModel.SysTransition.Driver.Framed.fromGuard extra with guard | words
    · exact .inl (.inl (.inl (.inl guard)))
    · exact .inr words
  exact SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.1.original,site.1.1.mxcsr⟩,site.1.1.skip⟩,site.2⟩) (proof.mono sub)

variable [Kernel.Proofs.NetworkConfig]

theorem leafHistory (hit : NetRun.DenialVisit.Leaf Keep w e sig j a c o) :
    Registry.PC.Avoid.Step HistKept w e sig j a c o := by
  obtain ⟨⟨log,skip⟩,_⟩ := hit
  exact ⟨log.mono (fun _ h => .inl (.inl h)),skip⟩

theorem arrival (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = num) (small : num < 34) :
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1))
      (ProcessFiles.Arrived w e sig b j i ip num) := by
  obtain ⟨_,_,first⟩ := ProcessFiles.entry call
  apply (first.history.toPrefix.map (Q := FileTick)
    (fun _ _ _ _ _ s => fileTickOfPid ent.here.boot.1 (.inl s.1.1.1)
      ((SlotModel.SysTransition.Driver.Framed.entryFrame s.1).mono
        fun _ h => Keep.input _ (.inr h)))).bind
  rintro k a ⟨pre0,_,src⟩
  have cert := fileLeaf
    (Kernel.Proofs.OutsideFiles.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.dispatch
      src.origin (by rw [nr]; exact small))
  have run := Ordinary.followOther (i := k) (sig := sig) (Widen.input Keep.input)
    (SlotModel.kernelHandler call.env) src.selected.ready src.selected.kernel cert (.refl _)
  apply (run.history.toPrefix.map (Q := FileTick)
    (fun _ _ _ _ _ s => ⟨s.1.1.kernel.priv.1,
      s.1.1.frame.mono fun _ h => .inl ((tableSplit h).elim Or.inr fun f => .inl (.inr f)),
      (SlotModel.ClockRow.checkedOutside s.1.1.kernel).mono fun _ hp =>
        ProcessFiles.poolOutside ent.here.boot.1 hp⟩)).weaken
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

theorem arrivalPlan : ArrivalPlan := by
  intro _ _ _ _ _ _ _ _ _ ent call nr small
  exact arrival ent call nr small

theorem enter : Enter := by
  intro w e sig b j i n ip t num ent call nr small lt
  exact toPoint rfl call.covered lt (arrival ent call nr small)
    (Preserves.of_step fun _ hit => metadata (inodeTick hit).2.1)

end Kernel.Proofs.Direct.ProcessOutside
