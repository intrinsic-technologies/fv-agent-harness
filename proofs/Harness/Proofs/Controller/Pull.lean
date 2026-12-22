import Harness.Proofs.Controller.HeaderRead
import Harness.Proofs.Controller.ReplyBodySites
import Harness.Proofs.Controller.ReplyStack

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
variable [Separate σ]

structure Pull (img : ByteArray) (s t a : X86.State σ) (data : Bytes) : Prop where
  setup : Compiled.Cursor inputMain s t 0x195
  sp : stackPtr t = stackPtr s
  kept : Keep s t [2,6,7,13,15]
  old : gpr t 13 = gpr s 15
  size : gpr t 15 = word data.length
  call : Invocation img t a 0x195 0x19a [] .reply replyAddr data

theorem pull [StackModel σ] [UniqueCells σ] (f : inputMain.found img)
    (text : Text img ed) (start : Listening img origin d)
    (point : Reading img origin s 0x183) (length : gpr s 7 = word r.size)
    (ok : r.accept) (len : data.length = r.size) :
    ∃ t a, Pull img s t a data := by
  obtain ⟨b,hb,eb⟩ := at183 (Compiled.start (point.point.site f))
  obtain ⟨c,hc,ec⟩ := at186 hb
  obtain ⟨u,hu,eu⟩ := at189 hc
  obtain ⟨w,hw,ew⟩ := at18b hu
  obtain ⟨t,ht,et⟩ := at192 hw
  have same : Keep s t [2,6,7,13,15] := by
    intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [et,ew,eu,ec,eb]
    simp only [setReg,off.1,off.2.1,off.2.2.1,off.2.2.2.1,off.2.2.2.2,↓reduceIte]
  have sp : stackPtr t = stackPtr s := same 4 (by decide)
  have size : gpr w 15 = word data.length := by rw [ew,eu,ec,eb,len]; exact length
  have small : data.length < 2^32 := by
    have bound := ok.2.2
    unfold replyMax at bound
    omega
  have before : gpr s 15 = word d.length := (point.keep 15 (by decide) (by decide)).trans start.size
  have width : d.length < 2^32 := by
    have := start.buf.size
    unfold maxRequest at this
    omega
  have orig : (dword s 15).setWidth 64 = gpr s 15 := by
    rw [dword,before,shrink32 width,widen32 width]
  have p := point.point.move ht sp
  obtain ⟨a,pa,call⟩ := invoke195 f p
  refine ⟨t,a,ht,sp,same,?_,by rw [et]; exact size,invoke text.transfer p pa call
    (by decide) (by unfold TrapPc; decide) ?_ (by intro h; contradiction)⟩
  · rw [et,ew,eu,ec,eb]; exact orig
  · refine ⟨?_,?_,?_,small⟩
    · rw [dword,et,ew,eu,BitVec.xor_self]; rfl
    · rw [et,ew]; rfl
    · have count : dword w 15 = word32 data.length := by rw [dword,size,shrink32 small]
      rw [dword,et,count]; exact low32 _

end JobChannel.Controller
