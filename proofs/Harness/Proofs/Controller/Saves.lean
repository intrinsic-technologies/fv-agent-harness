import Harness.Proofs.ProcessCoreLaunchSequence
import Harness.Proofs.Controller.MainStack
import Harness.Proofs.Controller.PrologueSites
import Harness.Proofs.Controller.Index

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
variable [DataModel σ] [Separate σ]

theorem pushedOne (p : FrameAt img s i (n+1) vs) (d : Compiled.Pushed s t j v) :
    Descent s t 1 :=
  ⟨.cons d.step (.nil _),d.keep,saved_change p.bank d.mem,(down p d).1⟩

def savedFive (s : X86.State σ) : List Word :=
  [gpr s 3,gpr s 12,gpr s 13,gpr s 14,gpr s 15]

theorem checkedFiveSaves [StackModel σ] (f : prologue.found img)
    (p : FrameAt img s 0x24 (n+5) vs) :
    ∃ t, FrameAt img t 0x2d n (savedFive s ++ vs) ∧ Descent s t 5 ∧ Compiled.Sequence s t := by
  obtain ⟨a,pa,ea⟩ := save24 f p
  obtain ⟨b,pb,eb⟩ := save26 f pa
  obtain ⟨c,pc,ec⟩ := save28 f pb
  obtain ⟨d,pd,ed⟩ := save2a f pc
  obtain ⟨t,pt,et⟩ := save2c f pd
  have one := pushedOne p ea
  have two := one.add (pushedOne pa eb)
  have three := two.add (pushedOne pb ec)
  have four := three.add (pushedOne pc ed)
  have five := four.add (pushedOne pd et)
  rw [one.saved 14 (by decide),two.saved 13 (by decide),three.saved 12 (by decide),
    four.saved 3 (by decide)] at pt
  exact ⟨t,pt,five,.cons ea.checked (.cons eb.checked (.cons ec.checked
    (.cons ed.checked (.cons et.checked (.nil _)))))⟩

omit [Separate σ] in
theorem descentOffset (d : Descent s t n) : stackPtr t + word (8*n) = stackPtr s := by
  have l := (stackPtr s).isLt
  have eq := d.rsp
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add_of_lt] <;> simp only [natWord (show 8*n < 2^64 by omega)] <;> omega

omit [Separate σ] in
theorem threeSlots (room : Bank s (n+3) vs) (f : prologue.found img)
    (p : Placed img s 0x2d) :
    ∃ t, Compiled.Cursor prologue s t 0x31 ∧ FrameAt img t 0x31 n [] ∧
      (stackPtr t).toNat + 24 = (stackPtr s).toNat ∧
      stackPtr t + 24 = stackPtr s ∧ gpr t 5 = gpr s 5 ∧
      DataWritable t (stackPtr t) 8 ∧ DataReadable t (stackPtr t) 8 ∧
      Upper t (stackPtr t + 24) vs := by
  obtain ⟨t,h,e⟩ := at2d (Compiled.start (p.site f))
  have sp : stackPtr t = stackPtr s - 24 := by change gpr t 4 = _; rw [e]; rfl
  have wordEq : stackPtr t + 24 = stackPtr s := by rw [sp,BitVec.sub_add_cancel]
  have sub : stackPtr t = stackPtr s - 8 - 8 - 8 := by
    rw [sp,BitVec.sub_sub,BitVec.sub_sub]
    rfl
  have free := room.free
  have remaining : Lower s (stackPtr s - 8 - 8 - 8) n := free.2.2.2.2.2.2.2.2.2
  have canWrite : DataWritable s (stackPtr s - 8 - 8 - 8) 8 := free.2.2.2.2.2.2.2.1
  have low : floor+8 ≤ (stackPtr s).toNat := free.1
  have le : (24 : Word) ≤ stackPtr s := by
    change 24 ≤ (stackPtr s).toNat
    unfold floor at low
    omega
  have ch := Binary.Change.still (lo := 0) (hi := 0) h.mem
  refine ⟨t,h,⟨p.advance h,⟨?_,trivial⟩⟩,?_,wordEq,by rw [e]; rfl,?_,?_,?_⟩
  · rw [sub]; exact remaining.move ch
  · rw [sp,BitVec.toNat_sub_of_le le]
    change (stackPtr s).toNat - 24 + 24 = _
    unfold floor at low
    omega
  · rw [sub]; exact ch.write canWrite
  · rw [sub]; exact ch.read free.2.2.2.2.2.2.2.2.1
  · rw [wordEq]; exact room.used.move ch (Nat.zero_le _)

end JobChannel.Controller
