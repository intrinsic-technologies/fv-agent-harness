import Kernel.Proofs.DmaRunAdminView
import Kernel.Proofs.RunServiceFields
import Kernel.Proofs.Device

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {d z : Ena.Device} {c : DestroyCommand}

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat} {t : BusCpu}

theorem events_at (step : BusStep e (steppedWith e sig b k) t) :
    (obsWith e sig b k).mmioWrites = barEvents (traceWith e sig b k).nic.cfg t.external.ram := by
  rw [(next_trace (b₀ := b) (sig := sig) (k := k) step.retire).2.1]
  change barEvents (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg t.external.ram = _
  rw [(raised_fields _ _).1]

def kernelView (d : Ena.Device) : Ena.Device :=
  {adminView d with ctrl := {(adminView d).ctrl with
    readRequest := d.ctrl.readRequest, groups := d.ctrl.groups, credits := d.ctrl.credits
    produced := d.ctrl.produced, pendingEvents := d.ctrl.pendingEvents, link := d.ctrl.link}}

def DataDoor (x : MmioWriteEvent) : Prop :=
  x.offset = Reg.txSqDb ∨ x.offset = Reg.rxSqDb

private theorem receive (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : Nat) :
    kernelView (ioNotify s false v).nic = kernelView s.nic := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  repeat' first
    | with_reducible rfl
    | split
  rfl

theorem data_handle (s : Kernel.Proofs.Checked.Ena.Step cfg m) (x : MmioWriteEvent) (event : DataDoor x) :
    kernelView (handle s x).nic = kernelView s.nic := by
  have reset : (x.offset == Reg.devCtl) = false := by
    rcases event with h|h <;> rw [h] <;> decide
  have read : (x.offset == Reg.mmioRead) = false := by
    rcases event with h|h <;> rw [h] <;> decide
  have admin : (x.offset == Reg.aqDb) = false := by
    rcases event with h|h <;> rw [h] <;> decide
  have credits : (x.offset == Reg.aenqHead) = false := by
    rcases event with h|h <;> rw [h] <;> decide
  let a := setReg s x.offset sentinel.toNat
  have dev : a.nic = s.nic := RunService.field_nic s _ _ _ _
  refine Eq.trans ?_ (congrArg kernelView dev)
  simp only [handle,reset,read,admin,credits,Bool.false_eq_true,ite_false]
  repeat' first
    | with_reducible rfl
    | with_reducible exact receive a _
    | split
  all_goals rfl

theorem data_doors (s : Kernel.Proofs.Checked.Ena.Step cfg m) (xs : List MmioWriteEvent)
    (events : ∀ x ∈ xs, DataDoor x) :
    kernelView (xs.foldl handle s).nic = kernelView s.nic := by
  apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => kernelView t.nic = kernelView s.nic)
    _ _ rfl
  exact fun t eq x hx => (data_handle t x (events x hx)).trans eq

def post (d : Ena.Device) (c : DestroyCommand) : Ena.Device :=
  {d with ctrl := {d.ctrl with adminTail := some (c.index + 1)}}

def bell (c : DestroyCommand) : MmioWriteEvent :=
  ⟨Reg.aqDb,(BitVec.ofNat 32 (c.index + 1)).toNat.toUInt32⟩

theorem admin_handle (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : DestroyCommand)
    (idle : s.nic.resetting = false) (none : s.nic.ctrl.adminTail = none)
    (openAQ : s.nic.ctrl.wedged = false) :
    (handle s (bell cmd)).nic = post s.nic cmd := by
  have val : (bell cmd).value.toNat = cmd.index + 1 := by cases cmd <;> decide
  have noReset : ((bell cmd).offset == Reg.devCtl) = false := by rfl
  have noRead : ((bell cmd).offset == Reg.mmioRead) = false := by rfl
  have yes : ((bell cmd).offset == Reg.aqDb) = true := by rfl
  simp only [handle,noReset,noRead,yes,setReg,RunService.field_nic,idle,none,val,openAQ,
    Bool.false_eq_true,ite_false,ite_true,withCtrl,post]
  rfl

theorem admin_wedged (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : DestroyCommand)
    (wedged : s.nic.ctrl.wedged = true) : (handle s (bell cmd)).nic = s.nic := by
  have noReset : ((bell cmd).offset == Reg.devCtl) = false := by rfl
  have noRead : ((bell cmd).offset == Reg.mmioRead) = false := by rfl
  have yes : ((bell cmd).offset == Reg.aqDb) = true := by rfl
  simp only [handle,noReset,noRead,yes,setReg,RunService.field_nic,wedged,
    Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.false_and]
  split <;> exact RunService.field_nic s _ _ _ _

def Doors (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (z : Ena.Device) : Prop :=
  kernelView ((barEvents cfg m).foldl handle (beginStep cfg d m)).nic = kernelView z

theorem Doors.data (d : Ena.Device) (events : ∀ x ∈ barEvents cfg m, DataDoor x) :
    Doors cfg d m d := data_doors (beginStep cfg d m) _ events

end Kernel.Proofs.Direct.DmaRun
