import Kernel.Proofs.ChildRowScalarSpec
import Kernel.Proofs.ChildRowLocal
import Kernel.Proofs.ChildKeepStores
import Kernel.Proofs.ProcessRingsReadPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.ProcessPipeVector.Rows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {J : Addr → UInt8 → Prop} {a c d start : PlatformState} {o : StepObs}
  {j u t n : Nat} {i p : Fin 16} {P : Check} {x y z : View} {s ret : Addr}
  {Q : View → Prop}

theorem passiveRead (hw : valid w)
    (step : CodeCheck (fun _ => False) J w e sig
      (TameKcR C ChildKeep.ParkKeep e sig) t c d o) :
    Checks true w e sig C J i (view start) false u start t c d o := by
  have tame := step.check
  have old : CodeCheck (fun _ => False) J w e sig (TameKcR C ParkKeep e sig) t c d o :=
    ⟨⟨step.1.1,⟨fun q v mem hq => tame.1.1 q v mem (.inl hq),tame.1.2⟩,tame.2⟩,step.2⟩
  have fr := ChildKeep.AllRows.trap step.1.1.1 hw
    (fun q v mem hq => tame.1.1 q v mem (.inr hq))
  change CheckedRows w e sig C J u start t c d o ∧ ChildVector.ReadSource i (view start) t c d o
  refine ⟨⟨CodeCheck.readRowsR hw .parked old,
    ChildRow.LocalRowEdge.frame (ChildKeep.AllRows.frame fr)⟩,?_⟩
  rintro states rfl rfl q ne
  exact (ne (quietOfFrame (ChildKeep.AllRows.frame fr q)).cnt).elim

theorem activeRead (pre : Span e sig P u start j a)
    (sel : ChildVector.selected16 (view start).ram i (view start).regs[6] p false)
    (step : CommitCheck C (NonRow ParkKeep) J w e sig p j a t c d o) :
    Checks true w e sig C J i (view start) false u start t c d o := by
  change CheckedRows w e sig C J u start t c d o ∧ ChildVector.ReadSource i (view start) t c d o
  refine ⟨⟨ReadRowCheck.toR (step.1.rowCheck pre),step.2.1.prior pre⟩,?_⟩
  intro states before after q ne
  obtain ⟨lt,rfl⟩ := step.2.2 states before after q ne
  exact ⟨lt,sel⟩

omit [Kernel.Proofs.NetworkConfig] in
open Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead in
theorem returnRead {K : Addr → Prop} (stack : ∀ q, K q → ¬ StackCopy.KStack q)
    (h : SysRead.Caller s ret x) (st : SysRead.Stack s)
    (sp : y.regs[4] = s) (words : Direct.UserCopy.Words (s+8) ret x y.ram)
    (bx : y.regs[3] = bump n) (commit : Pipe.ConsumePost p n y z)
    (done : ∀ t, SysRead.Returned s ret (bump n) x t → t.ram = Pipe.consumeRam p n y.ram → Q t) :
    SlotModel.HighCert.ATrackUS (fun _ => False) w C K
      (fun _ => False) J 10 z Q := by
  have saved : Direct.UserCopy.Words (s+8) ret x z.ram := by
    refine SlotModel.UserCopy.Words.frame words h.upper (commit.frame.mono ?_)
    intro q hq
    have lo := st.lo
    have addr := st.words_nat
    have fromPipe := Pipe.head_nat p
    unfold Window at hq ⊢
    omega
  have tail := return_value h ((commit.regs 4 (by decide) (by decide)).trans sp)
    saved (success commit.pc)
  refine (SlotModel.HighCert.ATrackUS.ofStack tail stack).weaken ?_
  rintro t ⟨back,mem⟩
  rw [commit.regs 3 (by decide) (by decide),bx] at back
  exact done t back (mem.trans commit.ram)

end Kernel.Proofs.Direct.ChildRow
