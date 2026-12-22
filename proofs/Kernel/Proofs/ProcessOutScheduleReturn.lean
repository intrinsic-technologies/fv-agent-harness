import Kernel.Proofs.ProcessOutSchedulePlan
import Kernel.Proofs.RunGuardPhysicalReturnFiltered

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Registry.PC
open Direct.LoaderBoundary (Avoids AvoidCert)
open Direct.Schedule (stackTF cell)
open RunGuardCold
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

def Extra (p : Addr) : Prop := ReturnJournal.Extra p ∨ FsRun.Metadata p
abbrev kept := ReturnLog.Bytes Extra
abbrev Cert := Avoid.OtherCert kept

theorem input (p : Addr) (hp : Extra p) : Inputs p :=
  hp.elim ReturnJournal.Extra.input fun h => FsRun.Records.input (FsRun.TableBytes.records (.inl h))

theorem table {p : Addr} (hp : FsRun.TableBytes p) : kept p := by
  rcases hp with metadata | fd | ⟨j,file⟩ | ⟨i,pipe⟩
  · exact .inr (.inr metadata)
  · exact .inl (.inr (.inl fd))
  · unfold Window at file
    exact .inl (.inr (.inr (by omega)))
  unfold Window at pipe
  exact .inl (.inr (.inr (by omega)))

theorem addMeta {a : Addr} {n : Nat} {v : BitVec n}
    (h : Avoids ReturnJournal.kept (Write.store a v).journal)
    (bound : a.toNat + n/8 ≤ 2^64)
    (apart : (0x20d008 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x222ae0) ∨ 0x629300 ≤ a.toNat) :
    Avoids kept (Write.store a v).journal := by
  have miss : Avoids FsRun.Metadata (Write.store a v).journal := by
    refine .store h.1 ?_ bound
    intro p hp hit
    unfold FsRun.Metadata Window at hit
    unfold Window at hp
    omega
  refine ⟨h.1,?_⟩
  rintro p b mem (old | extra | metadata)
  · exact h.2 p b mem (.inl old)
  · exact h.2 p b mem (.inr extra)
  exact miss.2 p b mem metadata

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal :=
  addMeta (ReturnJournal.above lo hi) (by omega) (.inr (by omega))

theorem mode (i : Fin 16) (v : BitVec 32) :
    Avoids kept (Write.store (SlotModel.Schedule.modeAddr i) v).journal := by
  have := SlotModel.Schedule.mode_nat i
  exact addMeta (ReturnJournal.mode i v) (by omega) (.inl (by omega))

theorem stackWord {k : Nat} (hk : k < 22) (v : Addr) :
    Avoids kept (Write.store (cell stackTF k) v).journal := by
  have a : (cell stackTF k).toNat = 0x123ff50 + 8*k :=
    addr_sum stackTF (8*k) (by change 0x123ff50 + 8*k < 2^64; omega)
  exact above (by omega) (by omega)

leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return SlotModel.SysTransition.FastSelection.reload
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return SlotModel.SysTransition.bad_sysret
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return SlotModel.Schedule.fresh_return
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return SlotModel.Schedule.restart_return
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return SlotModel.SysTransition.FaultSelection.reload
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return SlotModel.Schedule.fault_fresh_return
leaf_journal_at Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return Kernel.Proofs.Registry.PC.Journal.badSelection

theorem filtered {n : Nat} {a : View} {Q : View → Prop} (h : Cert n a Q) :
    AvoidCert kept ScanLog.Mark n a Q := by
  induction h with
  | done ok => exact .done ok
  | issue site pc guard safe _ ih => exact .issue ⟨site.1,site.2⟩ pc guard safe ih

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {x y : PlatformState} {i : Fin 16} {f : Addr} {o : StepObs}

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Return
