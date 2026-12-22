import Kernel.Proofs.ProcessPipeCallMeasuredPlan
import Kernel.Proofs.ProcessPipeCallMeasuredCopy
import Kernel.Proofs.ProcessPipeCallFollow
import Kernel.Proofs.ProcessPipeCallFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessPipeCall (target ReadBytes finishTrack measuredCopy popped row)
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {x : View} {j : Nat} {b a start : PlatformState} {sp ret : Addr} {i p : Fin 16} {o : Fin 128}

private abbrev dest (x : View) (i p : Fin 16) :=
  target x.ram i x.regs[2] (SysRead.amount x p)

def ReadInProgress (C : Prop) (K : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b start : PlatformState) (i p : Fin 16) (sp ret : Addr)
    (j : Nat) (x : View) : Check := fun t d c o =>
  ∃ u a z, j < u ∧ u ≤ t ∧ ReadCursor w e sig b start u z a ∧
    Direct.ProcessPipeCall.Prepared i p sp ret x z ∧
    Frame (ReadSaved p) a.cpu.external d.cpu.external ∧
    MeasuredCheck C K (dest x i p) w e sig p (SysRead.amount x p) z.ram t d c o

def ReadPhase (C : Prop) (K : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b start : PlatformState) (i p : Fin 16) (sp ret : Addr)
    (j : Nat) (x : View) : Check := fun t d c o =>
  ReadCheck C PhysKeep (dest x i p) w e sig t d c o ∨
    ReadInProgress C K w e sig b start i p sp ret j x t d c o

theorem measuredRead (avoid : ReadAvoid K p) (handler : Trap.Handler w e sig) (Ci : C → i ≠ 0)
    (cur : ReadCursor w e sig b start j x a)
    (h : SysRead.Caller sp ret x) (st : SysRead.Stack sp)
    (ctx : SysRead.Resident x.ram i) (arg : x.regs[7] = Transport.proc .pinned i)
    (used : SysRead.Used i x o) (kind : SysRead.tag x.ram o = 3)
    (obj : (SysRead.object x.ram o).toNat = p.val)
    (nz : x.regs[1] ≠ 0) (ne : SysRead.available x.ram p ≠ 0)
    (ok : SysRead.permitted x i (SysRead.amount x p) = 0) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig
      (ReadPhase C K w e sig b start i p sp ret j x) cost j a
      (fun l f => ∃ y, ReadCursor w e sig b start l y f ∧ SysRead.Post i sp ret x y ∧
        SysRead.Piped i p sp ret (SysRead.amount x p) x y ∧
        ReadBytes i p x (SysRead.amount x p) y.ram) := by
  let check := ReadPhase C K w e sig b start i p sp ret j x
  obtain ⟨k,nonzero,pre⟩ := preparePlan handler Ci cur h st ctx arg used kind obj nz ne ok
  refine ⟨k+(6+10),by omega,Resume.PlanCost.bind (m := 6+10)
    (pre.history.map (Q := check) fun _ _ _ _ _ tick => .inl tick) ?_⟩
  rintro u d ⟨_,lo,z,atZ,ready,keep⟩
  have middle := measuredPlan (C := C) (J := dest x i p) avoid handler
    (targetSafe cur.atStore.ready.world) atZ ready.pc ready.reg ready.len ready.enough
  let prior : Resume.Post := fun t f => u ≤ t ∧ Frame (ReadSaved p) d.cpu.external f.cpu.external
  refine Resume.PlanCost.bind (m := 10)
    (middle.mapState (Q := check) (H := prior) ⟨Nat.le_refl _,.refl _⟩ (fun _ tick path =>
      ⟨.inr ⟨u,d,z,by omega,path.1,atZ,ready,path.2,tick⟩,
        Nat.le_succ_of_le path.1,path.2.trans tick.2.2⟩)) ?_
  rintro t c ⟨⟨v,atV,out⟩,_⟩
  have tail := followRead handler atV (finishTrack (w := w) (C := C) h st ready keep used
    kind obj (SysRead.amount_pos nz ne) out)
  refine (tail.map (Q := check) fun _ _ _ _ _ tick => .inl tick).weaken ?_
  rintro l f ⟨y,atY,result,_⟩
  exact ⟨y,atY,result⟩

theorem ReadInProgress.commit {s : TraceStates} {k d l : Nat} {q : ProcessView.Rings.Pipe}
    {obs : StepObs}
    (h : ReadInProgress C K w e sig b start i (row q) sp ret j x
      (k+d) (s (k+d)) (s (k+d+1)) obs)
    (st : SysRead.Stack sp) (tree : UserState.Tree x.ram i)
    (len : x.regs[1] = (s l).cpu.GPR[2]) (va : x.regs[2] = (s l).cpu.GPR[6])
    (tick : ProcessRings.Tick s k d q) (inv : ProcessRings.Inv s k (d+1) q)
    (change : ProcessView.Rings.changed s k d q) :
    let data := Direct.ProcessPipeCall.popped s k d q (SysRead.amount x (row q))
    j < k+d ∧ ProcessView.Commit s k (k+d) q false data ∧
      ProcessView.Copied s i l (k+d) q false data := by
  obtain ⟨u,a,z,lt,le,cur,rdy,fr,_,mark,_⟩ := h
  exact ⟨Nat.lt_of_lt_of_le lt le,
    measuredCopy st rdy cur fr mark tree len va tick inv change.1 (Ne.symm change.2)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
