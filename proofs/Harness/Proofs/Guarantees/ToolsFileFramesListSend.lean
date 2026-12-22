import Harness.Proofs.Guarantees.ToolsFileFramesCopy
import Harness.Proofs.Guarantees.ToolsFileFramesDirectory
import Kernel.Proofs.ProcessFilesListResult
import Kernel.Proofs.ProcessPipeCallCommit

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Proofs Kernel.Proofs.Direct
open SlotModel.FsRun.FamilyFiles
open SlotModel (KernelHandler)
open ProcessView.Files (Entries Inode)
open ProcessFiles.Listing (Packed length_dirent)
open RunGuardCold.Fresh (SegEnd)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a c h x : PlatformState} {k l start : Nat} {i : Fin 16} {dir : Inode}
    {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {j : Nat}

private theorem listCopyTrack [Kernel.Proofs.NetworkConfig] (a : DentsCopy rs m n j (view c)) (bound : j ≤ 56)
    (caller : rs[7] = Transport.proc KernelLinkMap.pinned i) (ctx : CopyContext w e i c) :
    ∃ cost, SlotModel.HighCert.FileTrack (fun _ => True) w (i ≠ 0) SlotModel.SysTransition.PhysKeep (fun _ => False)
      (ProcessPipeCall.target c.cpu.external i rs[2] (72*j)) (cost+1) (view c) (DentsResult i rs[2] j (view c)) := by
  have hw := ctx.ready.world
  obtain ⟨cost,run⟩ :=
    SlotModel.StackCopy.UserCopy.Bulk.fileOut (P := fun _ => True) hw (view c).ram i rs[2]
      (BitVec.ofNat 64 (72*j))
  refine ⟨cost,?_⟩
  have low := dentsLow bound ctx.resident.tree ctx.resident.backed ctx.resident.present
  have src : Direct.UserCopy.Bulk.user (!true) (view c) = 0x629980 := by
    simp [Direct.UserCopy.Bulk.user,a.src]
  have outside : SlotModel.StackCopy.RxOutAt (view c).regs[2] := by
    rw [a.src]
    unfold SlotModel.StackCopy.RxOutAt
    decide
  refine run (a.request caller ctx.resident.layout) ?_ ?_ id ?_
    SlotModel.SysTransition.phys_kstack (fun _ hp => hp.lt32) ?_ (fun _ _ => low.offKey hw) outside trivial
  · intro _ _
    rw [src]
    exact low.buffers (fun _ => False) true
  · intro _ _
    rintro _ _ ⟨d,hd,hit,_⟩
    rw [addr_nat (by omega)] at hd
    exact ⟨d,hd,hit⟩
  · intro _ t ht hit
    have hi := (dentsByte bound t ht).2
    have lo := (UserState.slot_high hit).1
    omega
  · intro t ht
    obtain ⟨lo,hi⟩ := dentsByte bound t ht
    exact SlotModel.SysTransition.PhysKeep.not_buffer lo hi

private theorem entriesBound {cap pos last : Nat} {bytes : List UInt8}
    (entries : Entries m dir pos cap bytes last) : bytes.length ≤ 72*cap := by
  induction entries with
  | full => exact Nat.zero_le _
  | done => exact Nat.zero_le _
  | more _ _ named _ ih =>
    rw [List.length_append,length_dirent named]
    omega

def Listed (x : PlatformState) (i : Fin 16) (d : PlatformState) : Prop :=
  Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
    ¬ ProcessView.Buffer x i x.cpu.GPR[6].toNat (min x.cpu.GPR[2].toNat 4096) p)
    x.cpu.external d.cpu.external

theorem send [Kernel.Proofs.NetworkConfig] (fd : DentsInput w e i h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external)
    (tree : UserState.Tree x.cpu.external i)
    (input : ProcessFiles.ScalarInput x h)
    (tables : Frame (c6iMetalLayout.slotTables i).contains x.cpu.external h.cpu.external)
    (slots : Frame (c6iMetalLayout.slotRange i).contains x.cpu.external a.cpu.external)
    (batch : Packed w e sig b (fstatNumber h i) l h x.cpu.external dir start
      (min x.cpu.GPR[2].toNat 4096 / 72) k a) :
    ∃ cost, ProcessFiles.Listing.Plan w e sig b cost k a fun t d =>
      ListEnd w e sig b l h t d ∧ Listed x i d := by
  obtain ⟨seg,base,pc,j,bound,count,bytes,length,_,entries⟩ := batch
  have max := entriesBound entries
  have size : 72*j ≤ min x.cpu.GPR[2].toNat 4096 := by omega
  apply ProcessFiles.Listing.continueWith (follow (b := b) (k := k) handler seg.ready seg.kernel
    (count.listCopy base pc))
  rintro u z ⟨⟨front,_,⟨call,_,_⟩,rel⟩,first⟩
  have buf := call.transfer rel
  have before := seg.trans front
  have ctx := fd.ctx.afterDents before buf.base.frame
  obtain ⟨_,track⟩ := listCopyTrack buf bound fd.entry.proc ctx
  have pages : Frame (c6iMetalLayout.slotTables i).contains x.cpu.external z.cpu.external := by
    apply tables.trans
    intro p hp
    have area := (UserState.PageReads.slot hp).1
    have keep : Inputs p ∧ RunGuardCold.Fresh.BodyKeep p :=
      ⟨Inputs.tables area,.inr (.inr (.inl area))⟩
    exact buf.base.frame p (DentsProtected.before (.inl (.inl keep)))
  apply ProcessFiles.Listing.continueWith (toolsCopyOutput (B := DentsVisitStep w e sig)
    (base := b) (k := u) handler ctx.ready front.kernel (filesRestricted before ctx.ready.world hm)
    fd.entry.slot (fun hit => .inr (.inr ⟨i,hit⟩)) track)
  rintro v c ⟨copy,⟨y,res,mt⟩,frame⟩
  obtain ⟨len,last⟩ :=
    Kernel.Proofs.ListReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsCopied.listEnd
      (buf.copied res mt.direct) handler (before.trans copy) bound fd.valid fd.dir
  refine ⟨len,(CopyGuard.Caller.PlanCost.map (Q := DentsVisit w e sig b) last
    (fun _ _ _ _ _ hit => ⟨.inr (.inl hit),dentsPaired ctx.ready.world hit⟩)).weaken ?_⟩
  rintro t d ⟨stop,tail,_⟩
  have finish : Frame (c6iMetalLayout.slotRange i).contains c.cpu.external d.cpu.external :=
    tail.fold (fun _ z => Frame (c6iMetalLayout.slotRange i).contains c.cpu.external z.cpu.external)
      (.refl _) fun _ _ _ _ fr _ hit => fr.trans
        ((SlotModel.ClockRow.checkedOutside hit.1.1.kernel).mono
          (SlotModel.NanoTime.slot_outside ctx.ready.world i))
  refine ⟨stop,?_⟩
  rintro p ⟨hp,miss⟩
  have outside : ¬ ProcessView.Buffer z i (view h).regs[2].toNat (72*j) p := by
    rw [input.buf]
    rintro ⟨q,hq,hit⟩
    exact miss ⟨q,Nat.lt_of_lt_of_le hq size,(ProcessPipeCall.addressKeep tree pages).mpr hit⟩
  exact (finish p hp).trans ((frame p ⟨hp,outside⟩).trans ((first i p hp).trans (slots p hp)))

end Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory
