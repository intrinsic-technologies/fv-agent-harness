import Kernel.Proofs.ProcessOutSchedulePositions
import Kernel.Proofs.ProcessSwitchInstall
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.Schedule (AtCurrent Locals current setOwner AtCall AtRestore ip201f90)
open SlotModel.SysTransition (slotNum)
open ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def High (p : Addr) : Prop := 0x222ae0 ≤ p.toNat ∧ p.toNat < 0x629300
def Bytes (p : Addr) : Prop := Registry.PC.Journal.kept p ∨ High p
abbrev Cert := AvoidCert Bytes RunGuardCold.ScanLog.Mark

theorem highInput {p : Addr} (hp : High p) : Inputs p :=
  FsRun.Records.input (FsRun.TableBytes.records (.inl (.inr hp)))

theorem inputs (p : Addr) (hp : Bytes p) : Inputs p :=
  hp.elim Registry.PC.Journal.kept_input highInput

theorem scan {n : Nat} {x : View} {Q : View → Prop} (h : RunGuardCold.ScanLog.Cert n x Q) :
    Cert n x Q := by
  apply AvoidCert.mono h
  rintro p (old | high)
  · exact .inl old
  unfold High at high
  exact .inr (by omega)

theorem control {a : Addr} {v : BitVec 32} (hi : a.toNat + 4 ≤ 0x20d210) :
    Avoids Bytes (Write.store a v).journal := by
  have old := SlotModel.Schedule.Journal.control (v := v) hi
  refine .store old.1 ?_ (by omega)
  rintro p win (hp | hp)
  · have := SlotModel.Schedule.Journal.bounds hp
    unfold Window at win
    omega
  unfold Window at win
  unfold High at hp
  omega

variable {i : Fin 16} {x : View}

theorem writeOwner (pc : x.pc = 0x201f90) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) : Cert 1 x (AtCurrent i (setOwner x.ram i)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (RunGuardCold.ScanLog.stamp _ _
    (Registry.PC.Mx.mark _ _ ip201f90 rfl SlotModel.SysTransition.History.sameMx) rfl)
    with [SlotModel.Form.store32X,saved.idx]
  · exact SlotModel.fpuOwner
  · exact control (by decide)
  apply AvoidCert.done
  refine ⟨rfl,sp,saved,rfl,?_⟩
  exact read_back _ _ _ rfl (by decide)

theorem ownerCall (pc : x.pc = 0x201f90) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) (ne : current x.ram ≠ (slotNum i).setWidth 32)
    (read : memLoad x.ram (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i) :
    Cert 5 x
      (AtCall i (setOwner x.ram i) 0x2074ec 0x201fad (c6iMetalLayout.slotPml4 i)) := by
  have diff : current (setOwner x.ram i) ≠ (slotNum i).setWidth 32 := by
    unfold current setOwner
    rw [read_past _ _ _ _ _ (by decide)]
    exact ne
  have field : memLoad (setOwner x.ram i) (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i := by
    unfold setOwner
    refine (read_past _ _ _ _ _ ?_).trans read
    unfold Separate
    rw [field_nat i (off := 728) (by decide)]
    simp only [BitVec.reduceToNat]
    omega
  apply AvoidCert.bind (k := 4)
    (writeOwner pc sp saved)
  intro a ha
  apply AvoidCert.bind (k := 2)
    (scan (RunGuardCold.ScanLog.Checked.SlotModel.Schedule.test_current ha))
  intro u hu
  exact scan (RunGuardCold.ScanLog.Checked.SlotModel.Schedule.root_call hu diff field)

theorem selfOwner {a : View} (pc : a.pc = 0x201f90) (sp : a.regs[4] = 0x123ff20)
    (saved : Locals i a.regs) (cur : current a.ram = (slotNum i).setWidth 32) :
    Cert 3 a (AtRestore i (setOwner a.ram i)) := by
  have same : current (setOwner a.ram i) = (slotNum i).setWidth 32 := by
    unfold current setOwner
    rw [read_past _ _ _ _ _ (by decide)]
    exact cur
  apply AvoidCert.bind (k := 2)
    (writeOwner pc sp saved)
  intro y written
  exact AvoidCert.weaken
    (scan (RunGuardCold.ScanLog.Checked.SlotModel.Schedule.test_current written))
    fun _ test => test.hit same

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install
