import Kernel.Proofs.ProcessForkReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (IssuedCall AnswerWords)
open SlotModel.ProcessRun (ForkBirth)
open SlotModel.ProcessRun.Family (ForkRunL ForkPoint StageReply SuccessTameTick chosenOtherWords familyUsed)
open NetRun.DenialVisit
open ProcessView (pid)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f : PlatformState} {p c q : Fin 16} {j n k t l : Nat} {ip : Addr} {z : View}

def ForkChildReady (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (p q : Fin 16) (ip : Addr) (j t l : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ m, ∃ y : PlatformState, t < m ∧ m ≤ l ∧
    RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) p (s t).cpu.GPR[0] m y ∧
    ForkBirth (s j) ip p q y ∧ pid s t q = pid s m q ∧
    AnswerWords q (view (s (j+1))) 0 y.cpu.external ∧
    SlotModel.Schedule.stateWord y.cpu.external q = 1 ∧
    Frame Registry.fileBytes (s t).cpu.external y.cpu.external

theorem forkSelectedSlot (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (path : Span e sig (ForkRunL w e sig b p) (j+1) (traceWith e sig b (j+1)) k f)
    (point : ForkPoint w e z (traceWith e sig b t))
    (span : Span e sig (SuccessTameTick w e sig b p c (NetRun.pidCounter f))
      k f t (traceWith e sig b t))
    (post : StageReply (view x).regs p c (view f) z)
    (run : field (traceWith e sig b t) q lm.procStateOff = 1)
    (result : (pid (traceWith e sig b) t q).toNat = (traceWith e sig b t).cpu.GPR[0].toNat) :
    q = c := by
  apply Classical.byContradiction
  intro ne
  have entry := (forkService ent).backedVisit.forgetBacking
  have cut := entry.cut (forkPrefixPhysical entry path).1
  have family := (cut.extra ⟨j,cut.order,ent.src.user.cpu.ready.slot.user.cpl⟩).family
  obtain ⟨state,identity⟩ := chosenOtherWords ent.here.boot.1 ne span
  have st : field (traceWith e sig b t) q lm.procStateOff = field f q lm.procStateOff :=
    UInt32.toBitVec_inj.mp ((field_load _ q (off := 688) (by decide)).symm.trans
      (state.trans (field_load _ q (off := 688) (by decide))))
  have id : field (traceWith e sig b t) q lm.procPidOff = field f q lm.procPidOff :=
    UInt32.toBitVec_inj.mp ((field_load _ q (off := 692) (by decide)).symm.trans
      (identity.trans (field_load _ q (off := 692) (by decide))))
  have smaller := familyUsed (x := f) family q (by rw [← st,run]; decide)
  have ax := (forkChildResult point post).2.2.2
  have count : (traceWith e sig b t).cpu.GPR[0].toNat = NetRun.pidCounter f :=
    (congrArg BitVec.toNat ax).trans (BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64))
  exact (Nat.ne_of_lt smaller) ((congrArg UInt32.toNat id.symm).trans (result.trans count))

end Kernel.Proofs.Direct.ProcessFiles
