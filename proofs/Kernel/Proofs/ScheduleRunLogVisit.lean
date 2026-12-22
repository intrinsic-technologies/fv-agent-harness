import Kernel.Proofs.ScheduleRunLogChange

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {i : Fin 16} {v ip sp pc : Addr} {x y : View} {gs : Bool} {pid : BitVec 32}

theorem fresh_plan_logged (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (pc : b.cpu.RIP = 0x201fc1) (r12 : b.cpu.GPR[12] = stride i)
    (tf : b.cpu.GPR[3] = Direct.Schedule.stackTF) (rsp : b.cpu.GPR[4] = 0x123ff20)
    (rd : memLoad b.cpu.external 0x123ff48 64 = 0x2070b2)
    (ctx : RoleLoader.Context b.cpu.external i ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) 156 k b (fun _ c =>
      Selected w e i c ∧ Kept b c ∧ DataKept b c ∧
      ∃ z, FreshFrame i ip sp (view b) z ∧ Matches z (view c)) :=
  sel.followLogged env (Registry.PC.Journal.Checked.SlotModel.Schedule.fresh_return (x := view b) pc r12 tf rsp rd ctx ipLow spLow)
    (.refl _) fun _ h => h.tables

theorem Changed.freshLogged (h : Changed w e i v b a) (env : EnvValid c6iMetalLayout e)
    (ctx : RoleLoader.Context b.cpu.external (successor i) ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (FreshStep w e sig)) 157 k a
      (FreshVisit w e sig (successor i) ip sp k a) := by
  have r := h.atRestore
  have start := fresh_plan_logged (k := k) (sig := sig) env h.selected r.pc r.saved.off r.saved.tf
    r.sp h.outer (h.context ctx) ipLow spLow
  refine (Logged.lift (Q := FreshStep w e sig) start.history (fun s => .inl s)).bind (m := 1) ?_
  rintro j x ⟨path,_,sel,_,data,z,⟨y,rest,pop,stack,zero⟩,mt⟩
  have ordinary : UserAccess.OrdinaryData x.cpu :=
    h.ordinary.transfer data.ds data.es data.fs data.gs
  have final := UserReturn.enter_selected_logged (k := j) (sig := sig) env sel ordinary pop mt stack ipLow
  apply (Logged.lift (Q := FreshStep w e sig) final.history (fun s => .inr s)).weaken
  rintro _ _ ⟨tail,_,out⟩
  exact ⟨j,x,y,z,Logged.span path,sel,rest,pop,mt,Logged.span tail,out,out.entered.rax.trans zero⟩

def LoggedVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (ip sp : Addr) (k : Nat) (b : PlatformState) (l : Nat) (c : PlatformState) : Prop :=
  ∃ j a, k + 83 ≤ j ∧ j + 157 ≤ l ∧
    Span e sig (Logged e sig (ChangeDetail w e sig i)) k b j a ∧ Changed w e i 0 b a ∧
    Span e sig (Logged e sig (FreshStep w e sig)) j a l c ∧
    FreshVisit w e sig (successor i) ip sp j a l c

theorem LoggedVisit.visit {l : Nat} (h : LoggedVisit w e sig i ip sp k b l c) :
    Visit w e sig i ip sp k b l c := by
  obtain ⟨j,a,lo,hi,path,changed,last,out⟩ := h
  exact ⟨j,a,lo,hi,Logged.span path,changed,Logged.span last,out⟩

theorem switch_visit (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1)
    (ctx : RoleLoader.Context b.cpu.external (successor i) ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (VisitStep w e sig i)) 240 k b (LoggedVisit w e sig i ip sp k b) := by
  have first := change_plan_logged (sig := sig) (k := k) (v := 0) env sel atSched cur owned run
    (FxState.valid_loaded (i := successor i) ctx.fx) ctx.root ctx.fs (by decide)
  refine (Logged.lift (Q := VisitStep w e sig i) first.history (fun s => .inl s)).bind
    (m := 157) ?_
  rintro j a ⟨path,lo,changed⟩
  have last := changed.freshLogged (k := j) (sig := sig) env ctx ipLow spLow
  apply (Logged.lift (Q := VisitStep w e sig i) last.history (fun s => .inr s)).weaken
  rintro l c ⟨tail,hi,out⟩
  exact ⟨j,a,lo,hi,path,changed,tail,out⟩

theorem change_to_user_logged (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1)
    (ctx : RoleLoader.Context b.cpu.external (successor i) ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (VisitStep w e sig i)) 240 k b (Visit w e sig i ip sp k b) :=
  (switch_visit env sel atSched cur owned run ctx ipLow spLow).weaken fun h => h.visit

end Kernel.Proofs.Direct.SlotModel.Schedule
