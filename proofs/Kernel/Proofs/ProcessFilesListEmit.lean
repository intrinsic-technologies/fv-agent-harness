import Kernel.Proofs.ProcessFilesListName

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open SysTransition.History (sameMx)
open SysTransition.Driver.Framed.FilePC (stamp)
open Direct.ProcessFiles.Listing
open ProcessView.Files (Inode generation nameAt dirent)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {j i : Nat} {x : View} {rs : Direct.ProcessRun.Regs}
    {r m s : Ram} {n : BitVec 16} {u : Inode} {bytes name : List UInt8}

omit [Kernel.Proofs.NetworkConfig] in
theorem DentsLine.listAdvance (h : DentsLine j i r x) (pc : x.pc = 0x204450)
    (base : DentsBase rs s n r) (room : j < 56) (hi : i < 256) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 4 x (fun y => DentsLoop rs s n (j+1) y ∧ y.ram = x.ram ∧
      y.regs[14] = x.regs[14] ∧ y.regs[12] = x.regs[12]) := by
  have bp := h.bp
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204450 rfl sameMx rfl) with [bp,h.data.saved]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ ip204454 rfl sameMx rfl) with [h.data.saved]
  slot_avoid_step (stamp _ _ ip204457 rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X,h.idx]
  refine AvoidCert.jcc32 (stamp _ _ ip20445b rfl sameMx rfl) 0x20459d 0x204461
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hit =>
    simp only [StatusFlags.ofRFLAGS_store] at hit
    have eq := (dentsSentinel (BitVec.ofNat 32 i)).mp hit
    have bad := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,BitVec.reduceToNat] at bad
    omega
  apply AvoidCert.done
  refine ⟨⟨rfl,by simpa using h.sp,by simpa using h.bp,?_,room,base.after h.data.frame⟩,
    rfl,by simp,by simp⟩
  simp [BitVec.ofNat_add]; exact h.data.saved

theorem DentsCleared.listRecord (clear : DentsCleared j u.val r x)
    (room : j < 56) (base : DentsBase rs s n r)
    (fr : Frame Direct.FsRun.Metadata m r) (named : nameAt m u name)
    (padded : Padded x.ram j bytes) (len : bytes.length = 72*j) :
    Segment x (fun y => DentsLoop rs s n (j+1) y ∧ y.regs[14] = x.regs[14] ∧
      y.regs[12] = generation m u ∧ memLoad y.ram 0x123fec8 64 = memLoad r 0x123fec8 64 ∧
      Staged y.ram (bytes ++ dirent m u name)) := by
  refine Segment.bind (Segment.leaf (clear.listHeader (u := u) room padded len fr)) ?_
  rintro y ⟨first,pc,dir,pos,headData⟩
  have hlen : (bytes ++ listHead m u).length = 72*j+11 := by
    rw [List.length_append,len,listHeadLength]
  refine Segment.bind (first.listName pc room (by decide) fr named (Nat.zero_le _)
    (by simpa only [List.take_zero,List.append_nil] using headData) hlen) ?_
  rintro z ⟨line,ip,dx,cursor,record⟩
  have bound := named.1
  have result := record.finish (61-name.length) (by rw [List.length_append,hlen]; omega)
  refine Segment.weaken (Segment.leaf (line.listAdvance ip base room u.isLt)) ?_
  rintro a ⟨loop,ram,dx',cursor'⟩
  refine ⟨loop,dx'.trans (dx.trans dir),cursor'.trans (cursor.trans pos),?_,?_⟩
  · rw [ram,savedLimit line.data.frame]
  · rw [ram]
    simpa only [dirent,listHead,listType,encoded,List.append_assoc] using result

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open SlotModel.FsRun.FamilyFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem emit : Emit := by
  intro w e sig b l h k a j slot n m bytes name u handler fd hm seg base count pc room idx
    metadata named data len
  apply continueWith (clearRecord handler fd hm seg base count pc room idx data len)
  rintro t c ⟨front,clear,dir,padded⟩
  obtain ⟨cost,path⟩ := clear.listRecord room base metadata named padded len
    (b := b) (k := t) handler front.ready front.kernel (.refl _)
  refine ⟨cost,Resume.PlanCost.weaken path ?_⟩
  rintro _ _ ⟨tail,y,⟨loop,d,p,limit,out⟩,mt⟩
  refine ⟨front.trans tail,loop.transfer mt,?_,?_,?_,?_⟩
  · rw [mt.regs,d,dir]
  · rw [mt.regs,p]
  · rw [mt.mem.load (n := 64) (a := 0x123fec8) (by direct_bounds),limit]
  · exact out.frame (by rw [List.length_append,len,length_dirent named]; omega) mt.mem

end Kernel.Proofs.Direct.ProcessFiles.Listing
