import Harness.Proofs.Controller.ReplyFields
import Harness.Proofs.Controller.ReplyReadSites
import Harness.Proofs.Controller.Storage

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
variable {r : ReplyHead} {ed : Edition} {cfg : Harness.Config}

theorem afterRead (f : inputMain.found img) (p : FrameAt img s 0x146 2 vs) :
    ∃ t, Compiled.Cursor inputMain s t (if dword s 0 == 0 then 0x157 else 0x151) ∧
      gpr t = setReg (gpr s) 14 itemsAddr := by
  obtain ⟨a,ha,ea,test⟩ := at146 (Compiled.start (p.site f))
  obtain ⟨b,hb,eb,flag⟩ := at148 ha
  obtain ⟨t,ht,et⟩ := at14f hb
  rw [flag,test] at ht
  exact ⟨t,ht,by rw [et,eb,ea]; rfl⟩

theorem replyFields (f : inputMain.found img) (p : FrameAt img s 0x146 2 vs)
    (ok : gpr s 0 = 0) (space : Storage s) (data : Resident s.external headerAddr r.bytes) :
    ∃ t, Compiled.Cursor inputMain s t 0x164 ∧ FrameAt img t 0x164 2 vs ∧
      gpr t 7 = word r.size ∧ octet t 0 = r.tag.toBitVec ∧
      gpr t 14 = itemsAddr ∧ Keep s t [0,7,14] := by
  obtain ⟨a,ha,ea⟩ := afterRead f p
  rw [dword,ok,ite_eq_left (by decide)] at ha
  have ma := space.move (Binary.Change.still (lo := 0) (hi := 0) ha.mem)
  obtain ⟨b,hb,eb⟩ := at157 ha (ma.read _ _)
  have mb := space.move (Binary.Change.still (lo := 0) (hi := 0) hb.mem)
  obtain ⟨t,ht,et⟩ := at15d hb (mb.read _ _)
  obtain ⟨tag,len⟩ := r.decode data
  rw [ha.mem,len,widen32 r.small] at eb
  rw [hb.mem,tag] at et
  have kept : Keep s t [0,7,14] := by
    intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [et,eb,ea]; simp only [setReg,off.1,off.2.1,off.2.2,↓reduceIte]
  refine ⟨t,ht,p.move ht (kept 4 (by decide)),?_,?_,?_,kept⟩
  · rw [et,eb]; rfl
  · rw [octet,et]; exact octet_wide _
  · rw [et,eb,ea]; rfl

theorem readFailed [StackModel σ] (f : inputMain.found img) (p : FrameAt img s 0x146 2 vs)
    (err : gpr s 0 = 2) (space : Storage s) (bp : gpr s 5 + (-64#64) = stackPtr s)
    (sp : stackPtr s = driveSP) :
    ∃ t, Compiled.Cursor inputMain s t 0x1b0 ∧ FrameAt img t 0x1b0 2 vs ∧
      gpr t 14 = itemsAddr ∧ Keep s t [7,14] := by
  obtain ⟨a,ha,ea⟩ := afterRead f p
  rw [dword,err,ite_eq_right (by decide)] at ha
  have ma := space.move (Binary.Change.still (lo := 0) (hi := 0) ha.mem)
  have base : gpr a 5 + (-64#64) = driveSP := by rw [ea]; exact bp.trans sp
  obtain ⟨b,hb,eb⟩ := at151 ha (by rw [base]; exact ma.stack.read _ _)
  obtain ⟨t,ht,et⟩ := at155 hb
  have kept : Keep s t [7,14] := by
    intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [et,eb,ea]; simp only [setReg,off.1,off.2,↓reduceIte]
  exact ⟨t,ht,p.move ht (kept 4 (by decide)),by rw [et,eb,ea]; rfl,kept⟩

end JobChannel.Controller
