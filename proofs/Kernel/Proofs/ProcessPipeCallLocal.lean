import Kernel.Proofs.ProcessPipeCallObserver
import Kernel.Proofs.ProcessPipeCallEdge

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (Measured)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {K : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View}
  {a b c d start : PlatformState} {o : StepObs} {j n t u : Nat} {p : Fin 16}

def ConsumeLocal (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (j : Nat) (a : PlatformState) : Check := fun t c d o =>
  ReadCheck C K J w e sig t c d o ∧
    ∀ b, traceWith e sig b j = a → CoveredPrefix e sig b j → ReadRows w e sig b p t c d o

theorem ConsumeLocal.prior {P : Check} (h : ConsumeLocal C K J w e sig p j a t c d o)
    (pre : Span e sig P u start j a) : ConsumeLocal C K J w e sig p u start t c d o := by
  refine ⟨h.1,?_⟩
  intro b actual covered
  obtain ⟨cov,atA,_⟩ := pre.traced actual covered
  exact h.2 b atA cov

theorem ConsumeLocal.actual (h : ConsumeLocal C K J w e sig p j a t c d o)
    (atA : traceWith e sig b j = a) (cov : CoveredPrefix e sig b j) :
    ConsumeCheck C K J w e sig b p t c d o :=
  ⟨h.1,h.2 b atA cov⟩

def ConsumeSlot (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (j : Nat) (a : PlatformState) : Check := fun t c d o =>
  ConsumeLocal C K J w e sig p j a t c d o ∧ SlotEdge C (fun _ => False) J w e sig t c d o

theorem consumeLocalU {test : CopyGuard.Caller.Test} (avoid : ReadAvoid K p)
    (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (same : HighCert.Matches (fun _ => False) x (view a))
    (fr : Frame (Resume.StableByte w) x.ram a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (entry : ConsumeEntry p n x)
    (outside : ∀ {k : Nat} {y : PlatformState}, StackCopy.awayEntries y.cpu.RIP = true →
      test e sig k y) :
    CopyGuard.Caller.PlanCost test e sig (ConsumeSlot C K J w e sig p j a) 6 j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (Pipe.ConsumePost p n x) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  have interpret : StackCopy.Certifies test (fun _ => False) Trap.Segments w
      (fun _ => False) e sig := ⟨outside,fun h => h.elim⟩
  have plan := followCodeUK (I := fun _ _ => True) (i := j)
    (guardedReadCode (C := C) (e := e) (sig := sig) avoid entry) handler ready seg same fr
    safe Direct.HighCert.Policy.none trivial
    (fun pause => ⟨TameKcS.pause pause avoid.nmi,.inl pause,Measured.pause pause⟩) kc interpret
  refine CopyGuard.Caller.PlanCost.weaken (CopyGuard.Caller.PlanCost.mapState
    (H := fun t c => Span e sig (InsideRead w e sig) j a t c)
    (Q := ConsumeSlot C K J w e sig p j a) plan (.zero _ _) ?_)
    (fun h => ⟨h.1.1.2,h.1.2⟩)
  intro t c d o edge step path
  obtain ⟨⟨tame,inside,_⟩,rx⟩ := CodeCheck.check step
  exact ⟨⟨⟨⟨⟨step.1.1,tame.1,rx⟩,step.2⟩,fun _ =>
    InsideRead.observe avoid handler safe ready seg same fr kc entry path edge inside⟩,
    tame.2⟩,path.snoc edge inside⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
