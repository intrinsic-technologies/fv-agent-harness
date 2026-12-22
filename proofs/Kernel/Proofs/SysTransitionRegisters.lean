import Kernel.Proofs.ScheduleRunCr3
import Kernel.Proofs.SysTransitionEntry
import Kernel.Proofs.UserStateCore

namespace Kernel.Proofs.Direct.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {a b : PlatformState}
  {i : Fin 16} {f ip : Addr} {sig : SignalSchedule} {k : Nat} {v : BusCpu}

def fetchedFlags (flags : Addr) := X86.Runtime.setSlice flags 16 1 0

def savedRegs (old : X86.State Ram) (ip : Addr) :=
  Vector.set (Vector.set old.GPR (gprIndex 1) ip) (gprIndex 11) (fetchedFlags old.RFLAGS)

theorem savedRegs_get (old : X86.State Ram) (ip : Addr) (j : Nat) (hj : j < 32) :
    (savedRegs old ip)[j] =
      if j = 11 then fetchedFlags old.RFLAGS else if j = 1 then ip else old.GPR[j] := by
  simp [savedRegs,Vector.getElem_set,eq_comm]

theorem saved_arguments (x : X86.State Ram) (ip : Addr) :
    let rs := savedRegs x ip
    rs[0] = regRax x ∧ rs[1] = ip ∧ rs[2] = regRdx x ∧ rs[4] = regRsp x ∧
    rs[6] = regRsi x ∧ rs[7] = regRdi x ∧ rs[8] = x.GPR[8] ∧
    rs[10] = x.GPR[10] ∧ rs[11] = fetchedFlags x.RFLAGS := by
  simp [savedRegs,regRax,regRdx,regRsp,regRsi,regRdi]

theorem enter_df (s : BusCpu) (ip : Addr) : (enter s ip).RFLAGS.extractLsb' 10 1 = 0 := by
  change (entryFlags s.RFLAGS).extractLsb' 10 1 = 0
  unfold entryFlags
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have eq : j = 0 := by omega
  subst j
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,BitVec.getLsbD_and]
  cases s.RFLAGS.getLsbD (10+0) <;> rfl

theorem raised_regs (signal : Option AsyncSignal) (a : PlatformState) :
    (raiseSignal signal a).cpu.GPR = a.cpu.GPR := by
  rcases signal with _|(_|_) <;> rfl

variable [Kernel.Proofs.NetworkConfig]

theorem syscall_entered
    (slot : UserState.OnSlot i (traceWith e sig b k))
    (step : BusStep e (steppedWith e sig b k) (enter v ip))
    (regs : v.GPR = (steppedWith e sig b k).cpu.GPR)
    (flags : v.RFLAGS = fetchedFlags (steppedWith e sig b k).cpu.RFLAGS)
    (cr : v.CR3 = (steppedWith e sig b k).cpu.CR3) :
    let s := traceWith e sig b
    Transport.entered pin s k i ∧ (s (k+1)).cpu.GPR = savedRegs (s k).cpu ip ∧
      (s (k+1)).cpu.RFLAGS.extractLsb' 10 1 = 0 ∧
      (s (k+1)).cpu.RFLAGS.extractLsb' 9 1 = 0 := by
  have before : Transport.active (traceWith e sig b k) i := by
    unfold Transport.active
    rw [slot.root]
    exact Schedule.active_slot i
  have raised := raised_fields (sig k) (traceWith e sig b k)
  have next := (next_trace step.retire).1
  dsimp only
  unfold Transport.entered
  rw [next]
  refine ⟨⟨slot.user.cpl,before,rfl,rfl,?_⟩,?_,enter_df v ip,enter_masked v ip⟩
  · change c6iMetalLayout.activeSlotOfCR3 v.CR3 = some i
    rw [cr,show (steppedWith e sig b k).cpu.CR3 = (traceWith e sig b k).cpu.CR3 from
      raised.2.2.2.2.2.2.2.1]
    exact before
  · change Vector.set (Vector.set v.GPR (gprIndex 1) ip) (gprIndex 11) v.RFLAGS = _
    rw [regs,flags,show (steppedWith e sig b k).cpu.GPR = (traceWith e sig b k).cpu.GPR from
      raised_regs (sig k) _,show (steppedWith e sig b k).cpu.RFLAGS =
        (traceWith e sig b k).cpu.RFLAGS from raised.2.2.2.2.2.2.2.2.2]
    rfl

end Kernel.Proofs.Direct.SysTransition
