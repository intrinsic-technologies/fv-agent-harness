import Kernel.Proofs.ProcessFilesChmodSourceSpec
import Kernel.Proofs.ProcessFilesScalarInput
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.ProcessRunCallReads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.Paths (pathScratch)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h a : PlatformState} {i : Fin 16} {j n num l t va : Nat} {ip : Addr}

theorem Arrived.pathField (arr : Arrived w e sig b j i ip num l h)
    {off : Nat} (lo : 688 ≤ off) (hi : off + 4 ≤ 912) :
    memLoad h.cpu.external (fieldAddr i off) 32 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr i off) 32 := by
  obtain ⟨_,_,_,ent,_,_,_,_,_,_,_,_,fresh,hd,mt⟩ := arr
  have inp := SlotModel.ProcessRun.proc_input i (off := off) (n := 4) hi
  change memLoad (view h).ram (fieldAddr i off) 32 = _
  rw [mt.mem.load (n := 32) inp,hd.mem,
    fresh.afterPush.frame.load (n := 32) (SlotModel.ProcessRun.call_outside_field i lo hi)]
  exact ent.frame.load inp

theorem Arrived.pathSlots (arr : Arrived w e sig b j i ip num l h)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (span : Span e sig (SlotModel.KernelChecked w e sig) l h t a) :
    Frame (c6iMetalLayout.slotRange i).contains (traceWith e sig b j).cpu.external a.cpu.external := by
  obtain ⟨_,d,pre,_,hist,_⟩ := arr
  have hw := ent.here.boot.1
  have first : Frame (c6iMetalLayout.slotRange i).contains
      (traceWith e sig b j).cpu.external d.cpu.external := by
    refine pre.fold (fun _ x => Frame (c6iMetalLayout.slotRange i).contains
      (traceWith e sig b j).cpu.external x.cpu.external) ?_ ?_
    · rw [call.call.result]
      exact SlotModel.SysTransition.callSlot hw ent.src.user.cpu.conditions.precise e (sig j) n ip i
    intro _ _ _ _ prev _ step
    rcases step.dispatch with db | op
    · exact prev.trans (SlotModel.ProcessRun.debug_slots db i)
    exact prev.trans ((SlotModel.ClockRow.checkedOutside op).mono (SlotModel.NanoTime.slot_outside hw i))
  have all := (hist.map (Q := SlotModel.KernelChecked w e sig)
    fun _ _ _ _ _ hit => hit.1.kernel).trans span
  exact all.fold (fun _ x => Frame (c6iMetalLayout.slotRange i).contains
    (traceWith e sig b j).cpu.external x.cpu.external) first fun _ _ _ _ prev _ op =>
      prev.trans ((SlotModel.ClockRow.checkedOutside op).mono (SlotModel.NanoTime.slot_outside hw i))

theorem Arrived.pathTables (arr : Arrived w e sig b j i ip num l h)
    (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) h.cpu.external a.cpu.external) :
    Frame (c6iMetalLayout.slotTables i).contains
      (traceWith e sig b j).cpu.external a.cpu.external := by
  obtain ⟨_,_,_,src,_,_,_,_,_,_,_,_,fresh,hd,mt⟩ := arr
  have first := RunGuardCold.Fresh.toEntry fresh hd mt
  intro p hp
  have tbl := (UserState.PageReads.slot hp).1
  have inp := Inputs.tables tbl
  have safe : ¬ pathScratch p := by
    unfold pathScratch Window
    unfold BootPT.area at tbl
    omega
  exact (fr p ⟨inp,safe⟩).trans ((first p ⟨inp,
    SlotModel.ClockRow.protected_outsideCall (.inl tbl)⟩).trans (src.frame p inp))

theorem arrivedSource : ArrivedSource := by
  intro w e sig b h a i j n num l t va ip ent call arr span fr
  have records : Frame FsRun.Records h.cpu.external a.cpu.external := by
    refine fr.mono ?_
    intro p hp
    refine ⟨hp.input,?_⟩
    unfold pathScratch Window
    unfold FsRun.Records at hp
    omega
  refine ⟨?_,?_,?_⟩
  · have metadata : Frame FsRun.Metadata (traceWith e sig b j).cpu.external a.cpu.external :=
      (arr.scalar.tables.mono fun _ hp => .inl hp).trans
        (records.mono fun _ hp => FsRun.TableBytes.records (.inl hp))
    exact MetaAgree.of_agreeOn (FsRun.metadata_agreement metadata) (by simp [ramfsInvSupport])
  · have area : Inside FsRun.Records (fieldAddr i 724) 4 := by
      unfold Inside
      rw [field_nat i (by decide)]
      exact ⟨by omega,by omega,fun _ _ _ => by unfold FsRun.Records; omega⟩
    exact ((records.load (n := 32) area).trans
      (arr.pathField (off := 724) (by decide) (by decide))).symm
  · have slots := arr.pathSlots ent call span
    have tables := arr.pathTables fr
    have tree := ent.src.user.cpu.ready.slot.focus.tree
    intro data bytes k hk
    obtain ⟨wr,p,hit,value⟩ := bytes k hk
    refine ⟨wr,p,?_,(slots p (userByteAddress_in_slot hit)).trans value⟩
    have walk : walkUserVa a.cpu.external (c6iMetalLayout.slotPml4 i) (va+k) =
        walkUserVa (traceWith e sig b j).cpu.external (c6iMetalLayout.slotPml4 i) (va+k) :=
      tree.holds.walk_frame tables _ _ _ _
    unfold userByteAddress
    rw [walk]
    exact hit

end Kernel.Proofs.Direct.ProcessFiles
