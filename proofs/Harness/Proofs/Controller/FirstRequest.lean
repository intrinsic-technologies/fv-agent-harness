import Harness.Proofs.Controller.Opening
import Harness.Proofs.Controller.Prologue
import Harness.Proofs.Controller.Suffix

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
variable {ed : Edition}
variable [DataModel σ] [StackModel σ] [Separate σ] {cfg : Harness.Config}

structure FirstRequest (img : ByteArray) (s t : X86.State σ) (ed : Edition)
    (cfg : Harness.Config) (vs : List Word) : Prop where
  path : Walk s t
  point : FrameAt img t 0xab 2 []
  buffer : Buffer t (Harness.request cfg [])
  count : gpr t 14 = word (Harness.request cfg []).length
  keep : gpr t 15 = word cfg.start.length
  turn : gpr t 3 = word (Harness.requestAllowance - 5)
  seen : memLoad t.external seenAddr 32 = 0
  prompt : Prompt t ed cfg
  header : Span t headerAddr 5
  depth : (stackPtr t).toNat + 72 = (stackPtr s).toNat
  bp : gpr t 5 + (-64#64) = stackPtr t
  localRead : DataReadable t (stackPtr t) 8
  localWord : memLoad t.external (stackPtr t) 64 = 1
  saved : Upper t (stackPtr t + 24) (savedMain s vs)
  delta : Binary.Change s t seenAddr.toNat (stackPtr s).toNat

theorem firstRequestChecked (f : Text img ed) (p : FrameAt img s 0x20 11 vs)
    (prompt : Prompt s ed cfg) (room : Space s) :
    ∃ t, FirstRequest img s t ed cfg vs ∧
      Compiled.Sequence s t := by
  obtain ⟨a,init,setup⟩ := startMainChecked (n := 2) f.first p
  obtain ⟨b,beg,openPath⟩ := openingChecked f init.point init.bp init.localWord
    (prompt.later init.delta (by decide)) (room.later init.delta)
  obtain ⟨c,pc,call,sp,ch,buf,val,old,turn,bp⟩ :=
    suffix f beg.point beg.prompt beg.buffer prompt.fits
  have arg : Harness.request cfg [] = cfg.start ++ cfg.last := by simp [Harness.request]
  rw [← arg] at buf
  obtain ⟨t,pt,last,e,regs⟩ := readyToSend f.send pc val buf
  have small := (stackPtr b).isLt
  have delta := ch.then (Binary.Change.still last.mem)
  have depth := init.depth
  have endSp := e.trans sp
  have same := endSp.trans beg.sp
  have both : Binary.Change a t seenAddr.toNat ((stackPtr a).toNat+8) := by
    rw [beg.sp] at delta
    exact beg.delta.then (delta.expand (by decide) (by omega))
  have hi := (stackPtr s).isLt
  have read : DataReadable b (stackPtr b) 8 := by rw [beg.sp]; exact beg.delta.read init.localRead
  have checked := ((setup.join openPath).join call).join last.sequence
  refine ⟨t,⟨checked.walk,pt,?_,?_,?_,?_,?_,
    beg.prompt.later delta (by decide),beg.header.move delta,?_,?_,?_,?_,?_,?_⟩,checked⟩
  · exact buf.later (Binary.Change.still (lo := floor) (hi := floor) last.mem)
      (by decide) (by decide)
  · rw [regs]; rfl
  · rw [regs]; exact old
  · rw [regs]; exact turn.trans beg.round
  · rw [load32Below delta (by decide) (by decide),beg.seen]
  · rw [same,depth]
  · rw [regs,same]
    change gpr c 5 + (-64#64) = _
    rw [bp,beg.bp,init.bp]
  · rw [endSp]; exact delta.read read
  · rw [endSp,delta.above (Nat.le_refl _) read,beg.localValue]
  · rw [same]
    apply init.saved.move both
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (24 : Word).toNat = 24 by rfl] <;> omega
  · exact (init.delta.expand (by decide) (Nat.le_refl _)).then
      (both.expand (Nat.le_refl _) (by omega))

theorem firstRequest (f : Text img ed) (p : FrameAt img s 0x20 11 vs)
    (prompt : Prompt s ed cfg) (room : Space s) :
    ∃ t, FirstRequest img s t ed cfg vs := by
  obtain ⟨t,h,_⟩ := firstRequestChecked f p prompt room
  exact ⟨t,h⟩

end JobChannel.Controller
