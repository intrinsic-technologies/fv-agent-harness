import Kernel.Proofs.FileExecProtect
import Kernel.Proofs.FileExec
import Kernel.Proofs.FamilyExecSlotStart
import Kernel.Proofs.ProcessRunExecDenyPhysical

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.FileExecReplay [
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.Protected,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedConst =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.protectedConst,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.Proof,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedSavedRsp =>
    Kernel.Proofs.Direct.ProcessFiles.Exec.protectedSavedRsp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedFrameWord =>
    Kernel.Proofs.Direct.ProcessFiles.Exec.protectedFrameWord,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.pushLog =>
    Kernel.Proofs.Direct.ProcessFiles.Exec.pushLog
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed.ExecRoute.reject
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.resolveStartS

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep Origin)
open SlotModel.ProcessRun (ExecRoute ExecRefused)
open SlotModel.SysTransition.Driver
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition.Driver.Framed.ExecValidation (metaInput)
open Validation (Preserves)
open SlotModel.TrapLanding.Debug.Visits (Controlled)
open Assembly.Slice (ExecClosed)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.FileExecReplay.Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {s : TraceStates} {i : Fin 16} {j t l n : Nat} {ip : Addr} {x : View}

def Denial (i : Fin 16) (x z : View) : Prop :=
  ∃ u, ExecRoute i x u ∧ ExecRefused u.regs u.ram z

theorem reject (src : Origin s j i ip x) (nr : regRax (s j).cpu = 23)
    (closed : ExecClosed i s j) : Framed.ExecValidation.Proof 203 x (Denial i x) := by
  refine AvoidCert.bind (k := 20) (exec_route src nr) ?_
  intro u route
  exact (Kernel.Proofs.FileExecReplay.Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed.ExecRoute.reject route src closed).weaken fun _ h => ⟨u,route,h⟩

def Front (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (cost : Nat)
    (post : View → View → Prop) : Resume.Post := fun t c =>
  ∃ k a, Span e sig (Controlled (SlotModel.TrapLanding.Debug.Logged.Checked w e sig))
    (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧ j+1 ≤ k ∧ k+cost ≤ t ∧
    Span e sig (Framed.Step w e sig) k a t c ∧
    SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
    ∃ z, post (view a) z ∧ Matches z (view c)

theorem front (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) {cost : Nat} {post : View → View → Prop}
    (proof : ∀ {x}, Origin (traceWith e sig b) j i ip x → Framed.ExecValidation.Proof cost x (post x)) :
    Resume.PrefixPlan e sig (Prior (Preserves (Framed.Prefix w e sig))) (j+1) (traceWith e sig b (j+1))
      (Front w e sig b j i ip cost post) := by
  obtain ⟨_,_,first⟩ := entry call
  apply (first.history.toPrefix.map (Q := Prior (Preserves (Framed.Prefix w e sig)))
    (fun _ _ _ _ _ s => ⟨⟨.inl s.1,(Framed.entryFrame s.1).mono metaInput,
      debugPool s.1.1.1.1.1.1⟩,
      (SlotModel.TrapLanding.Debug.Physical.priv s.1.1.1.1.1.1).1,s.2.2⟩)).bind
  rintro k a ⟨pre,lo,src⟩
  have init := pre.map (Q := Controlled (SlotModel.TrapLanding.Debug.Logged.Checked w e sig))
    fun _ _ _ _ _ h => h.1.1.1
  have res := BootLayout.resourceIssued ent.src.resources.io ent.src.resources.dma call
  have dma := (BootLayout.resourcePidSpan ent.here.boot.1 res.1 res.2
    (init.map (Q := PidStep w e sig) fun _ _ _ _ _ h => .inl h)).2
  have plan := Framed.ExecValidation.followStable (k := k) (sig := sig) call.env src.selected
    dma (proof src.origin) (.refl _) (.refl _)
  apply ((Ordinary.Cost.history plan).toPrefix.map
    (Q := Prior (Preserves (Framed.Prefix w e sig)))
    (fun _ _ _ _ _ s => ⟨⟨.inr s.1.1,s.1.2⟩,s.1.1.1.1.1.request.kernel.priv.1,s.2⟩)).weaken
  rintro t c ⟨steps,len,sel,_,kept,data,z,post,mt,_⟩
  exact ⟨k,a,init,src,by omega,len,steps.map (fun _ _ _ _ _ h => h.1),
    sel,kept,data,z,post,mt⟩

abbrev DeniedAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) :=
  Front w e sig b j i ip 203 (Denial i)

theorem lookup (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 23) (cap : ¬ ExecClosed i (traceWith e sig b) j) :
    Resume.PrefixPlan e sig (Prior (Preserves (Framed.Prefix w e sig))) (j+1) (traceWith e sig b (j+1))
      (Front w e sig b j i ip 210 (SlotModel.ProcessRun.ExecPre.ResolveStart i)) :=
  front ent call fun h =>
    Kernel.Proofs.FileExecReplay.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.resolveStartS h nr cap

end Kernel.Proofs.Direct.ProcessFiles.Exec
