import Kernel.Proofs.ProcessPipeCallWriteOrigin
import Kernel.Proofs.NicAdminMacTrapXK

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessPipeCall (WriteInProgress row)
open Kernel.Proofs.Direct.PrepCopy
open DwordCompare.Write (Source RawPost count fits pipeCountEq)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {a : PlatformState} {sp ret : Addr} {j t : Nat} {i : Fin 16} {x : View}
  {s : TraceStates} {o : StepObs} {p : ProcessView.Rings.Pipe}

def WritePhase (C : Prop) (e : PlatformEnv) (sig : SignalSchedule) (x : View)
    (i : Fin 16) (sp ret : Addr) : Check := fun t a c o =>
  TameKcR C PhysKeep e sig t a c o ∨
    TameKcR C (NonRow PhysKeep) e sig t a c o ∧ ∃ q, WriteInProgress x i q sp ret t a c o

theorem writePhaseCode (hw : valid w) (Ci : C → i ≠ 0) (src : Source w i sp ret x) :
    ∃ n, 0 < n ∧ TrapCodeX (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WritePhase C e sig x i sp ret) n x (RawPost w x i sp ret) := by
  rcases sys_writeX hw Ci src with ⟨n,t⟩ | ⟨q,n,path,_,pos,room,_,pre,post⟩
  · have positive := DwordCompare.Write.ATrackTP.pos (HighCert.ATrackX.toP t)
      (DwordCompare.Write.RawPost.not_entry src)
    exact ⟨n,positive,(ATrackX.trapCodeX t).mono fun h => .inl h⟩
  refine ⟨n+((6+(7*count x.regs[1]+3))+4),by omega,
    TrapCodeX.bind ((ATrackX.trapCodeX pre).mono fun h => .inl h) ?_⟩
  intro y staged
  have enough : (Pipe.count y.ram q).toNat + count x.regs[1] ≤ 4096 := by
    unfold fits at room
    rw [pipeCountEq] at room
    rw [(staged.header src.area q).2]
    exact room
  have code := Pipe.writeRowsCode (w := w) (C := C) (D := fun _ => False)
    (J := HighCopy.PoolLog w) (e := e) (sig := sig) (PhysKeep.writeAvoid q)
    pos (by omega) staged.pc staged.bx staged.ptr
  refine TrapCodeX.bind ((WriteCode.asX code).mono
    fun h => .inr ⟨h.1.1,q,path,y,staged,enough,h.2⟩) ?_
  intro z done
  exact (ATrackX.trapCodeX (post y z staged done)).mono fun h => .inl h

abbrev WriteVisit (C : Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (x : View) (i : Fin 16) (sp ret : Addr) : Check :=
  CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
    (WithRx (WritePhase C e sig x i sp ret))

theorem writeVisitPlan (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : Source w i sp ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (WriteVisit C w e sig (view a) i sp ret) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (RawPost w (view a) i sp ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,t⟩ := writePhaseCode (e := e) (sig := sig) hw Ci src
  exact ⟨n,pos,(followCodeXK (i := j) t (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun irq => .inl (TameKcR.pause irq fun _ hp => hp.nmi)) kc).weaken
      fun h => ⟨h.1.2,h.2⟩⟩

theorem WriteVisit.changed (hw : valid w)
    (step : WriteVisit C w e sig x i sp ret t (s t) (s (t+1)) o)
    (change : ProcessView.Rings.count s (t+1) p ≠ ProcessView.Rings.count s t p) :
    WriteInProgress x i (row p) sp ret t (s t) (s (t+1)) o := by
  rcases step.1.2.1 with full | ⟨_,q,h⟩
  · have keep := trap_keep step.1.1.1 hw (fun _ _ mem hp => full.1.1 _ _ mem hp.phys)
    have qt := quiet_of_rows (s := s) (t := t) (p := p)
      (keep.mono fun _ hp => BootRows.park hp)
    exact (change qt.cnt).elim
  have eq := h.selected change
  subst q
  exact h

end Kernel.Proofs.Direct.SlotModel.SysTransition
