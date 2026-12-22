import Kernel.Proofs.ProcessFilesWriteLeafSplice
import Kernel.Proofs.ProcessFilesWriteResult
import Kernel.Proofs.ProcessFilesScalarInput
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.ProcessRunCallReads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall)
open SlotModel.DwordCompare.Write (Source FileEntry kbuf count)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {i : Fin 16} {j n l len : Nat} {ip : Addr}
  {o : Fin 128} {y : View}

theorem entrySource (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (arr : Arrived w e sig b j i ip 1 l h) :
    Source w i 0x123feb0 0x200cae (view h) ∧
      Frame (c6iMetalLayout.slotRange i).contains (traceWith e sig b j).cpu.external h.cpu.external ∧
      Frame (c6iMetalLayout.slotTables i).contains (traceWith e sig b j).cpu.external h.cpu.external := by
  obtain ⟨k,a,pre,src,hist,rd,kc,_,_,_,_,_,fresh,hd,mt⟩ := arr
  have hw := rd.world
  obtain ⟨_,_,input,_⟩ := RunGuardCold.Fresh.writeEntry call ent.src pre src hist rd kc fresh hd mt
  refine ⟨input,?_,?_⟩
  · have first : Frame (c6iMetalLayout.slotRange i).contains
        (traceWith e sig b j).cpu.external a.cpu.external := by
      refine pre.fold (fun _ x => Frame (c6iMetalLayout.slotRange i).contains
        (traceWith e sig b j).cpu.external x.cpu.external) ?_ ?_
      · rw [call.call.result]
        exact SlotModel.SysTransition.callSlot hw ent.src.user.cpu.conditions.precise e (sig j) n ip i
      intro _ _ _ _ prev _ step
      rcases step.dispatch with db | op
      · exact prev.trans (SlotModel.ProcessRun.debug_slots db i)
      exact prev.trans ((SlotModel.ClockRow.checkedOutside op).mono (SlotModel.NanoTime.slot_outside hw i))
    exact hist.fold (fun _ x => Frame (c6iMetalLayout.slotRange i).contains
      (traceWith e sig b j).cpu.external x.cpu.external) first fun _ _ _ _ prev _ hit =>
        prev.trans ((SlotModel.ClockRow.checkedOutside hit.1.kernel).mono
          (SlotModel.NanoTime.slot_outside hw i))
  intro p hp
  have tbl := (UserState.PageReads.slot hp).1
  have inp := Inputs.tables tbl
  exact ((RunGuardCold.Fresh.toEntry fresh hd mt) p
    ⟨inp,SlotModel.ClockRow.protected_outsideCall (.inl tbl)⟩).trans (src.frame p inp)

theorem payloadAt (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (arr : Arrived w e sig b j i ip 1 l h)
    (entry : FileEntry (view h) i 0x123feb0 0x200cae o y)
    (bound : len ≤ count (view h).regs[1]) :
    ProcessView.BytesAt (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[6].toNat
      (payload y.ram len) := by
  obtain ⟨src,slots,tables⟩ := entrySource ent call arr
  have tree := ent.src.user.cpu.ready.slot.focus.tree
  intro k hk
  have lt : k < len := by simpa only [payload,List.length_ofFn] using hk
  obtain ⟨p,hit,eq⟩ := entry.bytes k (Nat.lt_of_lt_of_le lt bound)
  change peek y.ram (kbuf+bump k) = peek h.cpu.external p at eq
  obtain ⟨v,read⟩ := Option.isSome_iff_exists.mp (src.backing p (userByteAddress_in_slot hit))
  have transfer := eq.trans read
  have initial := (slots p (userByteAddress_in_slot hit)).symm.trans read
  rw [arr.scalar.buf] at hit
  refine ⟨true,p,?_,?_⟩
  · have walk (va : Nat) : walkUserVa h.cpu.external (c6iMetalLayout.slotPml4 i) va =
        walkUserVa (traceWith e sig b j).cpu.external (c6iMetalLayout.slotPml4 i) va :=
      tree.holds.walk_frame tables _ _ _ _
    unfold userByteAddress
    rw [← walk]
    exact hit
  simp only [payload,List.getElem_ofFn,ramReadByte]
  change peek (traceWith e sig b j).cpu.external p = some ((peek y.ram (kbuf + bump k)).getD 0)
  rw [transfer]
  exact initial

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
