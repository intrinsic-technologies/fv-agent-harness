import Kernel.Proofs.ProcessFilesListReplay
import Kernel.Proofs.ProcessFilesListDirectory
import Kernel.Proofs.HighCertBulkPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.Ramfs (ofNat_shl3)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open SysTransition.Driver.Framed.FilePC (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {j : Nat} {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem DentsCount.listCopy (h : DentsCount j x) (base : DentsBase rs m n x.ram)
    (pc : x.pc = 0x20459d) : SlotModel.SysTransition.Driver.Framed.FilePC.Proof 7 x (fun y =>
      DentsCopy rs m n j y ∧ y.regs[12] = x.regs[12] ∧
      Frame (Window 0x629980 4096) x.ram y.ram) := by
  have bp := h.bp
  have sp := h.sp
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip20459d rfl sameMx rfl) with
    [Direct.Form.shl64,h.count,Direct.Form.shl_bits,ofNat_shl3]
  slot_avoid_step (stamp _ _ ip2045a1 rfl sameMx rfl) with [ofNat_shl3,dentsLength]
  slot_avoid_step (stamp _ _ ip2045a5 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip2045aa rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ ip2045ae rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ ip2045b2 rfl sameMx rfl) with []
  refine AvoidCert.call (stamp _ _ ip2045b5 rfl sameMx rfl) 0x205b90 0x2045ba
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  all_goals try rw [sp]
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨?_,by simp,?_⟩
  · refine ⟨rfl,by simp,by simpa using h.bp,by simpa using base.proc,by simpa using base.saved.dst,
      by simp,by simp,by simp,word64_at _ _ _,base.after ?_⟩
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hp lo hi
    change 0x123feb8 ≤ p.toNat at lo
    change p.toNat < 0x123fec0 at hi
    exact hp.2.1 ⟨by omega,by omega⟩
  · refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hp lo hi
    change 0x123feb8 ≤ p.toNat at lo
    unfold Window at hp
    omega

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.PageTable
open SlotModel.FsRun.FamilyFiles
open SlotModel (KernelHandler)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open RunGuardCold.Fresh (SegEnd)
open ProcessView.Files (Entries Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d h : PlatformState} {i : Fin 16} {j k l t v : Nat} {n : BitVec 16}
  {m : Ram} {dir : Inode} {bytes : List UInt8} {y : View} {start cap : Nat}

theorem delivered (hw : valid w)
    (buf : DentsCopy (view h).regs (view h).ram n j (view a)) (bound : j ≤ 56)
    (tree : UserState.Tree a.cpu.external i) (stage : Staged (view a).ram bytes)
    (length : bytes.length = 72*j)
    (res : DentsResult i (view h).regs[2] j (view a) y)
    (mt : Direct.HighCert.Matches (fun _ => False) y (view c))
    (ok : (view c).regs[0] = 0) (stop : ListEnd w e sig b l h t d)
    (tail : Span e sig (DentsLeaf w e sig) v c t d) :
    ProcessView.BytesAt d i (view h).regs[2].toNat bytes := by
  have pages : Frame (SlotInit.pages i) a.cpu.external d.cpu.external := by
    intro p hp
    have tables := UserState.pages_area i p hp
    have keep : Inputs p ∧ RunGuardCold.Fresh.BodyKeep p :=
      ⟨Inputs.tables tables,.inr (.inr (.inl tables))⟩
    exact (stop.1.keep p keep).trans
      (buf.base.frame p (DentsProtected.before (.inl (.inl keep)))).symm
  have stable : Frame (c6iMetalLayout.slotRange i).contains c.cpu.external d.cpu.external :=
    tail.fold (fun _ z => Frame (c6iMetalLayout.slotRange i).contains c.cpu.external z.cpu.external)
      (.refl _) fun _ _ _ _ fr _ hit => fr.trans
        ((SlotModel.ClockRow.checkedOutside hit.1.1.kernel).mono (SlotModel.NanoTime.slot_outside hw i))
  rw [mt.regs] at ok
  intro q hq
  obtain ⟨p,addr,eq⟩ := res.bytes ok q (by rw [addr_nat (by omega)]; omega)
  have slot := userByteAddress_in_slot addr
  have high := UserState.slot_high slot
  refine ⟨true,p,(SlotModel.HighCert.address_pages tree pages).mpr addr,?_⟩
  exact (stable _ slot).trans ((mt.mem _ (.inr ⟨by omega,by omega⟩)).trans
    ((show peek y.ram p = peek (view a).ram (0x629980 + bump q) from eq).trans (stage q hq)))

def Sent (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (l : Nat) (h : PlatformState) (i : Fin 16) (m : Ram) (dir : Inode)
    (start cap : Nat) : Resume.Post := fun t d =>
  ListEnd w e sig b l h t d ∧ ((view d).regs[0].toInt < 0 ∨
    ∃ bytes, Entries m dir start cap bytes
        (memLoad (view d).ram (ofilePointer (fstatNumber h i) + 16) 64).toNat ∧
      (view d).regs[0].toNat = bytes.length ∧ ProcessView.BytesAt d i (view h).regs[2].toNat bytes)

theorem send (fd : DentsInput w e i h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external)
    (batchAt : Packed w e sig b (fstatNumber h i) l h m dir start cap k a) :
    ∃ cost, Plan w e sig b cost k a (Sent w e sig b l h i m dir start cap) := by
  obtain ⟨seg,base,pc,j,bound,count,bytes,length,stage,entries⟩ := batchAt
  apply continueWith (follow (b := b) (k := k) handler seg.ready seg.kernel
    (count.listCopy base pc))
  rintro u z ⟨front,x,⟨call,pos,mem⟩,rel⟩
  have staged := (stage.before (by omega) mem).frame (by omega) rel.mem
  have buf := call.transfer rel
  have before := seg.trans front
  have ctx := fd.ctx.afterDents before buf.base.frame
  obtain ⟨_,track⟩ := buf.trackBefore bound fd.entry.proc ctx
  apply continueWith (listOutput (b := b) (k := u) handler ctx.ready front.kernel
    (filesRestricted before ctx.ready.world hm) fd.entry.slot track)
  rintro v c ⟨copy,y,res,mt⟩
  obtain ⟨len,last⟩ :=
    Kernel.Proofs.ListReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsCopied.listEnd
      (buf.copied res mt.direct) handler (before.trans copy) bound fd.valid fd.dir
  refine ⟨len,(CopyGuard.Caller.PlanCost.map (Q := DentsVisit w e sig b) last
    (fun _ _ _ _ _ hit => ⟨.inr (.inl hit),dentsPaired ctx.ready.world hit⟩)).weaken ?_⟩
  rintro t d ⟨stop,tail,result⟩
  refine ⟨stop,?_⟩
  rcases result with neg | ⟨ok,value,final⟩
  · exact .inl neg
  refine .inr ⟨bytes,?_,?_,delivered ctx.ready.world buf bound ctx.resident.tree
    staged length res mt ok stop tail⟩
  · rw [final,mt.regs,res.r12,rel.regs,pos]
    exact entries
  · rw [value,addr_nat (by omega),length]

end Kernel.Proofs.Direct.ProcessFiles.Listing
