import Harness.Proofs.Controller.Saves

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
variable [DataModel σ] [StackModel σ] [Separate σ]

def savedMain (s : X86.State σ) (vs : List Word) := savedFive s ++ gpr s 5::vs

structure Started (img : ByteArray) (s t : X86.State σ) (n : Nat) (vs : List Word) : Prop where
  path : Walk s t
  point : FrameAt img t 0x31 n []
  delta : Binary.Change s t floor (stackPtr s).toNat
  depth : (stackPtr t).toNat + 72 = (stackPtr s).toNat
  localWord : DataWritable t (stackPtr t) 8
  localRead : DataReadable t (stackPtr t) 8
  bp : gpr t 5 + (-64#64) = stackPtr t
  saved : Upper t (stackPtr t + 24) (savedMain s vs)

theorem startMainChecked (f : prologue.found img) (p : FrameAt img s 0x20 (n+9) vs) :
    ∃ t, Started img s t n vs ∧
      Compiled.Sequence s t := by
  obtain ⟨a,pa,ea⟩ := save20 f p
  obtain ⟨b,hb,eb⟩ := at21 (Compiled.start (pa.site f))
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [eb]; rfl
  have pb := pa.move hb sp
  obtain ⟨c,pc,save,steps⟩ := checkedFiveSaves f pb
  have regs : savedFive b = savedFive s := by
    rw [savedFive,savedFive,eb]
    change [gpr a 3,gpr a 12,gpr a 13,gpr a 14,gpr a 15] = _
    rw [ea.keep 3 (by decide),ea.keep 12 (by decide),ea.keep 13 (by decide),
      ea.keep 14 (by decide),ea.keep 15 (by decide)]
  rw [regs] at pc
  obtain ⟨t,ht,pt,size,offset,bp,slot,read,upper⟩ := threeSlots pc.bank f pc.toPlaced
  have head := pushedOne p ea
  have da : (stackPtr b).toNat + 8 = (stackPtr s).toNat := by rw [sp]; exact head.rsp
  have db : (stackPtr c).toNat + 40 = (stackPtr b).toNat := save.rsp
  have checked := Compiled.Sequence.cons ea.checked ((hb.sequence.join steps).join ht.sequence)
  refine ⟨t,⟨checked.walk,pt,?_,by omega,slot,read,?_,upper⟩,checked⟩
  · exact (((head.delta.then (.still hb.mem)).then
      (save.delta.expand (Nat.le_refl _) (by omega))).then (.still ht.mem))
  · rw [bp,save.saved 5 (by decide),eb]
    change stackPtr a + (-64#64) = _
    rw [← sp,← descentOffset save,← offset,BitVec.add_assoc,BitVec.add_assoc]
    change stackPtr t + 0#64 = _
    exact BitVec.add_zero _

end JobChannel.Controller
