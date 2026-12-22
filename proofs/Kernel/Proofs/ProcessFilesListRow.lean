import Kernel.Proofs.ProcessFilesListWords
import Kernel.Proofs.ProcessFileRegularDispatch
import Kernel.Proofs.ProcessFileRegularFrame
import Kernel.Proofs.ProcessFilesDomainFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.DwordCompare.Write (position)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem listRow {P : Ram → Prop} (denial : DenialRow P) (reply : ScalarRow P)
    (step : AtResult P ListAt) : CallRow P (fun nr => nr = 11) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denial ent call (by rw [nr]; unfold CheckedNumber; decide) cap cov next old
  obtain ⟨t,le,_,stop⟩ := listResult ent call nr cap next.order (.inl next.user)
  have result := step ent call stop old
  exact reply ent call cov next le stop.1 stop.2.1 stop.2.2.1 result

theorem listTables : AtResult Tables ListAt := by
  intro w e sig b j i n ip t c _ _ stop old
  have delta := stop.2.2.2.1
  have fr := delta.tables
  have eq := metaTable fr
  let m := (traceWith e sig b j).cpu.external
  constructor
  · intro v live
    rw [← eq.id v.isLt] at live
    unfold Node
    rw [← eq.mode v.isLt,← eq.size v.isLt]
    exact old.nodes v live
  · intro o busy v obj
    have objEq : ofObj c.cpu.external o.val = ofObj m o.val :=
      fr.load (n := 32) ((FsRun.TableBytes.file o).sub 8 4 (by decide))
    have kind : ofKind c.cpu.external o.val = ofKind m o.val :=
      fr.load (n := 32) ((FsRun.TableBytes.file o).sub 4 4 (by decide))
    rw [FsRun.TableBytes.ofile fr] at busy
    rw [objEq] at obj
    have row := old.rows o busy v obj
    unfold Row
    rw [kind,← eq.mode v.isLt]
    refine ⟨fun regular => ⟨(row.1 regular).1,?_⟩,row.2⟩
    rw [delta.regular o regular]
    exact (row.1 regular).2

theorem listDomain : AtResult Domain ListAt := by
  intro w e sig b j i n ip t c _ _ stop old
  exact old.frame (stop.2.2.2.1.tables.mono fun _ hp => .inl hp)

end Kernel.Proofs.Direct.ProcessFiles.Regular
