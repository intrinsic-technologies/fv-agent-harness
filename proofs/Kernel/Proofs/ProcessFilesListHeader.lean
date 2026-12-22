import Kernel.Proofs.ProcessFilesListClear
import Kernel.Proofs.ProcessFilesListSurvey
import Kernel.Proofs.ProcessFilesPermissions

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open SysTransition.History (sameMx)
open SysTransition.Driver.Framed.FilePC (stamp)
open Direct.ProcessFiles.Listing (Padded encoded encodedLength encoded16 encoded8 readId)
open Kernel.Proofs.KernelObjects.Ramfs (inoId inoMode ofNat_shl3 MetaAgree)
open ProcessView.Files (generation Inode mode)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {j i t : Nat} {x : View} {m r s : Ram} {u : Inode} {bytes : List UInt8}

theorem listMetadata (fr : Frame dentsHold r s) : Frame Direct.FsRun.Metadata r s := by
  apply fr.mono
  intro p hp
  obtain ⟨inp,safe,buf⟩ := DentsProtected.before (.inr (.inl hp))
  refine ⟨inp,fun hit => safe (.inl ?_),buf⟩
  unfold Window at hit ⊢
  omega

theorem savedLimit (fr : Frame dentsHold r s) :
    memLoad s 0x123fec8 64 = memLoad r 0x123fec8 64 := by
  apply fr.load
  refine ⟨by decide,by decide,fun p lo hi => ?_⟩
  simp only [BitVec.reduceToNat] at lo hi
  refine ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),?_,?_⟩ <;> unfold Window <;> omega

def listLoc (j : Nat) (base : Addr) :=
  BitVec.ofNat 64 (8*j) + (BitVec.ofNat 64 (8*j) <<< 3) + base

theorem listLocNat (room : j < 56) {a : Addr} (hi : a.toNat ≤ 0x62998a) :
    (listLoc j a).toNat = a.toNat + 72*j := by
  unfold listLoc
  rw [ofNat_shl3,← BitVec.ofNat_add,BitVec.add_comm,addr_sum _ _ (by omega)]
  omega

def listType (m : Ram) (u : Inode) : UInt8 :=
  if mode m u &&& 0o170000 = 0o40000 then 4 else 8

def listHead (m : Ram) (u : Inode) :=
  encoded (generation m u) ++ [72,0,listType m u]

theorem listHeadLength (m : Ram) (u : Inode) : (listHead m u).length = 11 := by
  rw [listHead,List.length_append,encodedLength]; rfl

theorem listShift (f : StatusFlags) (of af : Bool) (c : Nat) (v : BitVec 8) :
    (shlSpec f of af c v).1 = v <<< c := rfl

theorem listMask (af : Bool) (v w : BitVec 32) : (andSpec af v w).1 = v &&& w := rfl

theorem listTypeEq (d : BitVec 32) (hd : d.toNat = mode m u) :
    (setccSpec (condHolds 5 (cmpSpec (d &&& 0xf000) 0x4000)) <<< 2) + 4 =
      (listType m u).toBitVec := by
  have eq : d &&& 0xf000 = 0x4000 ↔ mode m u &&& 0o170000 = 0o40000 := by
    rw [← hd]
    constructor
    · intro h
      have a := congrArg BitVec.toNat h
      rw [BitVec.toNat_and] at a
      exact a
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      exact h
  unfold listType
  rw [neq_branch]
  by_cases h : d &&& 0xf000 = 0x4000
  · rw [beq_iff_eq.mpr h,ite_eq_left (eq.mp h)]; decide
  · rw [beq_eq_false_iff_ne.mpr h,ite_eq_right (mt eq.mpr h)]; decide

theorem listStoreId (data : Padded s j bytes) (length : bytes.length = 72*j)
    (room : j < 56) (v : Addr) :
    Padded (memStore (memStore s (listLoc j 0x629980) v) (listLoc j 0x629988) (72#16))
      j (bytes ++ encoded v ++ [72,0]) := by
  have first := data.store v room (a := listLoc j 0x629980)
    (by rw [listLocNat room (by decide),length]; rfl) (by omega)
  rw [← encoded16]
  apply first.store _ room
  · rw [listLocNat room (by decide),List.length_append,length,encodedLength]
    simp only [BitVec.reduceToNat]
    omega
  · rw [List.length_append,length,encodedLength]
    omega

theorem listStoreType (data : Padded s j (bytes ++ encoded (generation m u) ++ [72,0]))
    (length : bytes.length = 72*j) (room : j < 56) :
    Padded (memStore s (listLoc j 0x62998a) (listType m u).toBitVec)
      j (bytes ++ listHead m u) := by
  have size : (bytes ++ encoded (generation m u) ++ [72,0]).length = 72*j+10 := by
    simp [length,encodedLength]
  have step := data.store (listType m u).toBitVec room (a := listLoc j 0x62998a)
    (by rw [listLocNat room (by decide),size]; simp only [BitVec.reduceToNat]; omega) (by omega)
  simpa only [listHead,encoded8,List.append_assoc,List.cons_append,List.nil_append] using step

theorem DentsCleared.listFields (h : DentsCleared j i r x) (room : j < 56) (hi : i < 256)
    (padded : Padded x.ram j bytes) (length : bytes.length = 72*j) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 6 x (fun y => DentsLine j i r y ∧ y.regs[13] = BitVec.ofNat 64 (8*j) ∧
      y.pc = 0x204542 ∧ y.regs[14] = x.regs[14] ∧ y.regs[12] = inoId x.ram i ∧
      y.regs[1].setWidth 32 = inoMode y.ram i ∧
      Padded y.ram j (bytes ++ encoded (inoId x.ram i) ++ [72,0])) := by
  have id := DentsRange.header (c := 0x629980) (len := 8) room (by decide) (by decide)
  have len := DentsRange.header (c := 0x629988) (len := 2) room (by decide) (by decide)
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ ip204518 rfl sameMx rfl) with [Direct.Form.move32X,h.idx]
  slot_avoid_step (stamp _ _ ip20451b rfl sameMx rfl) with
    [Direct.Form.mulImm32,Direct.Form.mul_value,Open.Mode.scale hi]
  slot_avoid_step (stamp _ _ ip204522 rfl sameMx rfl) with [Direct.FsRecovery.Inode.id_ea]
  · exact (FsRecovery.Inode.first hi).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip204529 rfl sameMx rfl) with [h.scale]
  · exact id.area
  · exact id.protected _
  slot_avoid_step (stamp _ _ ip204531 rfl sameMx rfl) with [FsRecovery.Close.storeImm16X,h.scale]
  · exact len.area
  · exact len.protected _
  slot_avoid_step (stamp _ _ ip20453c rfl sameMx rfl) with [Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hi).sub 16 4 (by decide)).mono fun _ => Workspace.input
  apply AvoidCert.done
  have data : DentsData j r x.ram := ⟨h.saved,h.frame⟩
  refine ⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx,
    by simp,by simpa using h.idx,?_⟩,by simpa using h.scale,rfl,by simp,?_,?_,?_⟩
  · exact data.after (len.store _ (id.store _ (.refl _)))
  · simp [inoId]
  · simp [inoMode]
  · have stored := listStoreId padded length room (inoId x.ram i)
    rw [List.append_assoc] at stored
    exact stored

theorem listStoreTypeAfter (padded : Padded x.ram j (bytes ++ encoded (generation m u) ++ [72,0]))
    (length : bytes.length = 72*j) (room : j < 56)
    (md : (x.regs[1].setWidth 32).toNat = mode m u) :
    Padded (memStore x.ram (listLoc j 0x62998a)
      ((setccSpec (condHolds 5 (cmpSpec (x.regs[1].setWidth 32 &&& 0xf000) 0x4000)) <<< 2) + 4))
      j (bytes ++ listHead m u) := by
  rw [listTypeEq _ md]
  exact listStoreType padded length room

theorem DentsLine.listFileType (h : DentsLine j u.val r x)
    (scale : x.regs[13] = BitVec.ofNat 64 (8*j)) (pc : x.pc = 0x204542) (room : j < 56)
    (padded : Padded x.ram j (bytes ++ encoded (generation m u) ++ [72,0]))
    (length : bytes.length = 72*j) (md : (x.regs[1].setWidth 32).toNat = mode m u) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 9 x (fun y => DentsName j u.val 0 r y ∧ y.pc = 0x204570 ∧
      y.regs[14] = x.regs[14] ∧ y.regs[12] = x.regs[12] ∧
      Padded y.ram j (bytes ++ listHead m u)) := by
  have ty := DentsRange.header (c := 0x62998a) (len := 1) room (by decide) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204542 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204547 rfl sameMx rfl) with [Direct.IngressFilter.and32]
  slot_avoid_step (stamp _ _ ip204549 rfl sameMx rfl) with [Direct.PrepMap.cmpImm32]
  slot_avoid_step (stamp _ _ ip20454f rfl sameMx rfl) with
    [Direct.Form.setByte,Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  slot_avoid_step (stamp _ _ ip204552 rfl sameMx rfl) with
    [Direct.Form.shl8,Direct.PrepParams.byteAlu]
  slot_avoid_step (stamp _ _ ip204555 rfl sameMx rfl) with
    [Direct.PrepCert.Form.addByte,Direct.PrepParams.byteAlu]
  slot_avoid_step (stamp _ _ ip204558 rfl sameMx rfl) with [SlotModel.Form.store8X,scale]
  · exact ty.area
  · exact ty.protected _
  slot_avoid_step (stamp _ _ ip204560 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204562 rfl sameMx rfl) with [Direct.Form.nop]
  apply AvoidCert.done
  refine ⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx,
    by simpa using h.ax,by simpa using h.idx,?_⟩,by simp⟩,rfl,by simp,by simp,?_⟩
  · exact h.data.after (ty.store _ (.refl _))
  · simp only [Direct.PrepParams.low_byte,listShift,listMask]
    exact listStoreTypeAfter padded length room md

theorem DentsCleared.listHeader (h : DentsCleared j u.val r x) (room : j < 56)
    (padded : Padded x.ram j bytes) (length : bytes.length = 72*j)
    (metadata : Frame Direct.FsRun.Metadata m r) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 15 x (fun y => DentsName j u.val 0 r y ∧ y.pc = 0x204570 ∧
      y.regs[14] = x.regs[14] ∧ y.regs[12] = generation m u ∧
      Padded y.ram j (bytes ++ listHead m u)) := by
  apply AvoidCert.bind (k := 9) (h.listFields room u.isLt padded length)
  rintro y ⟨line,scale,pc,dir,id,word,data⟩
  rw [readId (metadata.trans (listMetadata h.frame)) u] at id data
  have hdr := MetaAgree.of_agreeOn
    (Direct.FsRun.metadata_agreement (metadata.trans (listMetadata line.data.frame)))
    (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])
  have md : (y.regs[1].setWidth 32).toNat = mode m u := by
    rw [word,Direct.ProcessFiles.mode_read,hdr.mode u.isLt]
  apply (line.listFileType scale pc room data length md).weaken
  rintro z ⟨name,ip,dx,pos,out⟩
  exact ⟨name,ip,dx.trans dir,pos.trans id,out⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
