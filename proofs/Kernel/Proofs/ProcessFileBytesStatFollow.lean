import Kernel.Proofs.ProcessFileBytesClock
import Kernel.Proofs.ProcessFileBytesPaths
import Kernel.Proofs.ProcessOutRenameBytesPool
import Kernel.Proofs.ProcessOutsideStat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Stat
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel SlotModel.FsRun.FamilyFiles
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open RunGuardCold.Fresh (HistKept SegEnd)
open Direct.LoaderBoundary (AvoidCert)
open Direct.NetRun.DenialVisit (Widen)
open Direct.ProcessOutside (ResolvePrefix InodeTick)
open Direct.ProcessOutside.Stat (resolveAt Raw leaf inputs original)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {i : Fin 16} {l k j n nr : Nat} {ip : Addr} {x y : View}
    {o : StepObs} {Q : View → Prop}

theorem follow (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : KernelState a)
    (proof : ProcessOutside.Save.Safe.Proof n (view a) Q) :
    Resume.PlanCost e sig InodeTick n k a (fun l c =>
      Span e sig (KernelChecked w e sig) k a l c ∧ SegEnd w e sig b k a l c ∧
      ∃ z, Q z ∧ Matches z (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k) (Widen.input inputs)
    handler rd kc (leaf proof) (.refl _)
  refine (path.history.map (Q := InodeTick) (fun _ _ _ _ _ hit =>
    ⟨hit.1.1.kernel.priv.1,hit.1.1.frame.mono (fun _ hp => .inl (.inr hp)),
      (SlotModel.ClockRow.checkedOutside hit.1.1.kernel).mono (fun _ hp =>
        ProcessFiles.poolOutside rd.world hp)⟩)).weaken ?_
  rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => original hit
  exact ⟨hist.map fun _ _ _ _ _ hit => hit.1.kernel,
    SegEnd.ofHistory hist rd post seg keep data,result⟩

theorem frame (hw : valid w) (hit : Raw w e sig i k a c o) : InodeTick k a c o :=
  ⟨hit.1.1.1.priv.1,ProcessOutside.Stat.frame hw hit,
    slotPool (D := fun _ => False) (i := i) (e := e) (sig := sig) (k := k) (o := o) hw
       ⟨hit.1.1.1,hit.1.1.2.1.1.1⟩⟩

theorem front (resolve : ResolvePrefix)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (pc : (view h).pc = 0x204250) (rd : SlotModel.Ready w e h)
    (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig InodeTick cost l h (StatAt w e sig b i l h) := by
  have handler : KernelHandler w e sig := kernelHandler call.env
  have start := follow (b := b) (k := l) handler rd kc (AvoidCert.atPc pc
    (ProcessOutside.Stat.Cert.statCall (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ m, Resume.PlanCost e sig InodeTick (14+m) l h (StatAt w e sig b i l h) by
    obtain ⟨m,path⟩ := this
    exact ⟨14+m,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable start
  rintro t d ⟨steps,first,z,inv,rel⟩
  have out := inv.transfer rel
  have ctx := resolveInputs src call pre ent hist fresh hd mt entry steps out.frame first.ready
  have hc := filesRestricted first rd.world hm
  obtain ⟨p,_,middle⟩ := resolveAt (t := t) resolve handler entry out ctx first.kernel hc
  refine ⟨p,(middle.map (Q := InodeTick) fun _ _ _ _ _ hit =>
    ⟨hit.priv,hit.2,hit.pool rd.world⟩).weaken ?_⟩
  intro u v linked
  have result := linked.original
  have second := resolveSegEnd b rd.world hc result
  obtain ⟨z,post,matchR⟩ := result.result
  have ready := out.resolved entry.ret post matchR
  have fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) (view d).ram (view v).ram :=
    fun p hp => (ready.frame p hp).trans (out.frame p hp).symm
  exact ⟨first.trans second,ctx.context.after second fr,result.memory,ready⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Stat
