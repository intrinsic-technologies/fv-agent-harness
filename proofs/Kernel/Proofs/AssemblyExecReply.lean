import Kernel.Proofs.AssemblyExecStartLookup
import Kernel.Proofs.ProcessRunExecVisit
import Kernel.Proofs.FamilyExecPreRefuse
import Kernel.Proofs.AssemblyExecLookupPlan

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry AtSchedule ScheduledAnswer
  GuardBytes stateCell state_field rax_nat answer_write Reply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j k l : Nat} {ip v : Addr} {u z : View}

def ReplyKeep (p : Addr) : Prop := PreKept p ∧ ¬ Window 0x123fee8 48 p

theorem returnKept : Inside ReplyKeep 0x123ff48 8 := by
  refine ⟨by decide,by decide,fun p lo hi => ⟨⟨SysTransition.retInside.2.2 p lo hi,?_⟩,?_⟩⟩
  all_goals simp only [BitVec.reduceToNat] at lo hi; first | (unfold ExecPreScratch Window; omega) | (unfold Window; omega)

theorem savedKept (i : Fin 16) : Inside ReplyKeep (procTF i) 176 := by
  have area := SlotModel.Schedule.procTF_inside i
  refine ⟨area.1,area.2.1,fun p lo hi => ⟨⟨(area.2.2 p lo hi).input,?_⟩,?_⟩⟩
  all_goals have tf := procTF_nat i; first | (unfold ExecPreScratch Window; omega) | (unfold Window; omega)

variable [Kernel.Proofs.NetworkConfig]

theorem outsideFromStack (ent : AtDispatchEntry w e sig b j i ip k a)
    (route : ExecRoute i (view a) u) {r : Ram}
    (kept : Frame PreKept (execStack u.regs u.ram) r) :
    Frame (fun p => Inputs p ∧ outsidePre i p) (traceWith e sig b j).cpu.external r := by
  intro p hp
  exact (kept p ⟨hp.1,hp.2.2.2⟩).trans
    (((execStack_frame u.regs u.ram) p hp.2.2.1).trans
      (routeOutside ent route p ⟨hp.1,hp.2.1⟩))

def AnswerModel (s : TraceStates) (j : Nat) (i : Fin 16) (v : Addr) (x : View) : Prop :=
  AtSchedule x ∧ SysTransition.AnswerWords i (view (s (j+1))) v x.ram ∧
    Frame (fun p => Inputs p ∧ outsidePre i p) (s j).cpu.external x.ram

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
