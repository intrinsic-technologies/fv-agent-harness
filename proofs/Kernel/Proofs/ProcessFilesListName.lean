import Kernel.Proofs.ProcessFilesListHeader

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open SysTransition.History (sameMx)
open SysTransition.Driver.Framed.FilePC (stamp)
open Direct.ProcessFiles.Listing
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr MetaAgree)
open ProcessView.Files (Inode inode nameAt)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {i j t : Nat} {x : View} {r m : Ram} {u : Inode}
    {bytes name : List UInt8} {v : UInt8}

theorem DentsName.listRead (h : DentsName j u.val t r x) (pc : x.pc = 0x204570)
    (limit : t < 60) (fr : Frame Direct.FsRun.Metadata m r) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 3 x (fun y => DentsName j u.val t r y ∧ y.ram = x.ram ∧
      y.regs[14] = x.regs[14] ∧ y.regs[12] = x.regs[12] ∧
      y.regs[2].setWidth 8 = (ramReadByte m (inode u + BitVec.ofNat 64 (40+t))).toBitVec ∧
      y.pc = if y.regs[2].setWidth 8 = 0 then 0x204450 else 0x204580) := by
  have hdr := MetaAgree.of_agreeOn
    (Direct.FsRun.metadata_agreement (fr.trans (listMetadata h.data.frame)))
    (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])
  have value : memLoad x.ram (inodeAddr u.val + BitVec.ofNat 64 (40+t)) 8 =
      (ramReadByte m (inode u + BitVec.ofNat 64 (40+t))).toBitVec := by
    rw [← hdr.ino _ u.isLt (40+t) 8 (by omega),memLoad_8]
    rfl
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204570 rfl sameMx rfl) with [Direct.Form.read8,h.ax,h.cx,dentsNameEa]
  · exact ((FsRecovery.Inode.inode u.isLt).sub (40+t) 1 (by omega)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip204578 rfl sameMx rfl) with
    [Direct.Form.test8,Direct.Form.legacyByte,Resolve.breg2,Resolve.low8]
  refine AvoidCert.jcc32 (stamp _ _ ip20457a rfl sameMx rfl) 0x204450 0x204580
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx,by simpa using h.ax,
    by simpa using h.idx,h.data⟩,by simpa using h.cx⟩,rfl,by simp,by simp,?_,?_⟩
  · simpa [Resolve.low8] using value
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
      <;> simp

theorem listNameByte (padded : Padded x.ram j bytes) (len : bytes.length = 72*j + 11 + t)
    (val : x.regs[2].setWidth 8 = v.toBitVec) (room : j < 56) (limit : t < 60) :
    Padded (memStore x.ram (BitVec.ofNat 64 (72*j) + BitVec.ofNat 64 t + 0x62998b#64)
      (x.regs[2].setWidth 8)) j (bytes ++ [v]) := by
  rw [val,← encoded8 v]
  apply padded.store _ room
  · rw [← BitVec.ofNat_add,BitVec.add_comm,addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · omega

theorem DentsName.listAppend (h : DentsName j i t r x) (pc : x.pc = 0x204580)
    (room : j < 56) (limit : t < 60) (padded : Padded x.ram j bytes)
    (len : bytes.length = 72*j + 11 + t) (val : x.regs[2].setWidth 8 = v.toBitVec) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 4 x (fun y => DentsName j i (t+1) r y ∧
      y.regs[14] = x.regs[14] ∧ y.regs[12] = x.regs[12] ∧
      Padded y.ram j (bytes ++ [v]) ∧
      y.pc = if t+1 = 60 then 0x204590 else 0x204570) := by
  have byte := DentsRange.name room limit
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204580 rfl sameMx rfl) with [SlotModel.Form.store8,h.bx,h.cx]
  · exact byte.area
  · exact byte.protected _
  slot_avoid_step (stamp _ _ ip204587 rfl sameMx rfl) with [h.cx]
  slot_avoid_step (stamp _ _ ip20458a rfl sameMx rfl) with []
  refine AvoidCert.jcc (stamp _ _ ip20458e rfl sameMx rfl) 0x204570 0x204590
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx,by simpa using h.ax,
    by simpa using h.idx,h.data.after (byte.store _ (.refl _))⟩,?_⟩,by simp,by simp,?_,?_⟩
  · simp [BitVec.ofNat_add]
  · exact listNameByte padded len val room limit
  · simp only [StatusFlags.ofRFLAGS_store]
    have branch := bump_branch (limit := 60) (t+1) (by omega) (by decide) 0x204570#64 0x204590#64
    simp only [bump,BitVec.ofNat_add,show t+1 = 60 ↔ t = 59 by omega] at branch
    exact branch

theorem DentsLine.listFull (h : DentsLine j i r x) (pc : x.pc = 0x204590) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 1 x (fun y => DentsLine j i r y ∧ y.pc = 0x204450 ∧ y.ram = x.ram ∧
      y.regs[14] = x.regs[14] ∧ y.regs[12] = x.regs[12]) := by
  apply AvoidCert.atPc pc
  refine AvoidCert.jump (stamp _ _ ip204590 rfl sameMx rfl) 0x204450
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨⟨h.sp,h.bp,h.bx,h.ax,h.idx,h.data⟩,rfl,rfl,rfl,rfl⟩

variable [Kernel.Proofs.NetworkConfig]

theorem DentsName.listName {t : Nat} {x : View}
    (h : DentsName j u.val t r x) (pc : x.pc = 0x204570)
    (room : j < 56) (limit : t < 60) (fr : Frame Direct.FsRun.Metadata m r)
    (named : nameAt m u name) (le : t ≤ name.length)
    (padded : Padded x.ram j (bytes ++ name.take t)) (len : bytes.length = 72*j + 11) :
    Segment x (fun y => DentsLine j u.val r y ∧ y.pc = 0x204450 ∧
      y.regs[14] = x.regs[14] ∧ y.regs[12] = x.regs[12] ∧ Padded y.ram j (bytes ++ name)) := by
  refine Segment.bind (Segment.leaf (h.listRead (u := u) pc limit fr)) ?_
  rintro y ⟨cur,ram,dir,pos,byte,go⟩
  have prev : Padded y.ram j (bytes ++ name.take t) := by rw [ram]; exact padded
  by_cases last : t = name.length
  · subst t
    rw [named.2.2.1] at byte
    rw [ite_eq_left (show y.regs[2].setWidth 8 = 0 from byte)] at go
    rw [List.take_length] at prev
    exact Segment.done ⟨cur.toDentsLine,go,dir,pos,prev⟩
  have lt : t < name.length := by omega
  rw [named.2.2.2 t lt] at byte
  have nz : y.regs[2].setWidth 8 ≠ 0 := by
    intro eq
    have zero : name[t] = 0 := UInt8.toBitVec_inj.mp (byte.symm.trans eq)
    exact named.2.1 (zero ▸ List.getElem_mem (l := name) lt)
  rw [ite_eq_right nz] at go
  have size : (bytes ++ name.take t).length = 72*j + 11 + t := by
    rw [List.length_append,List.length_take,Nat.min_eq_left le,len]
  refine Segment.bind (Segment.leaf (cur.listAppend go room limit prev size byte)) ?_
  rintro z ⟨next,di,offset,data,step⟩
  have written : Padded z.ram j (bytes ++ name.take (t+1)) := by
    rw [List.take_succ_eq_append_getElem lt,← List.append_assoc]
    exact data
  have bound := named.1
  split at step
  case isTrue full =>
    refine Segment.weaken (Segment.leaf (next.toDentsLine.listFull step)) ?_
    rintro a ⟨line,out,ram',dir',pos'⟩
    refine ⟨line,out,dir'.trans (di.trans dir),pos'.trans (offset.trans pos),?_⟩
    rw [ram']
    rw [show t+1 = name.length by omega,List.take_length] at written
    exact written
  case isFalse more =>
    refine Segment.weaken (DentsName.listName (t := t+1) (x := z) next step room
      (by omega) fr named (by omega) written len) ?_
    rintro a ⟨line,out,dir',pos',complete⟩
    exact ⟨line,out,dir'.trans (di.trans dir),pos'.trans (offset.trans pos),complete⟩
termination_by 60 - t
decreasing_by omega

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
