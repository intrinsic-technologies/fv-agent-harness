import Harness.Proofs.Controller.FirstBranch
import Harness.Proofs.Controller.Clear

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

structure Opened (img : ByteArray) (s t : X86.State σ) (ed : Edition)
    (cfg : Harness.Config) : Prop where
  point : FrameAt img t 0x88 2 []
  path : Walk s t
  sp : stackPtr t = stackPtr s
  bp : gpr t 5 = gpr s 5
  round : gpr t 3 = word (Harness.requestAllowance - 5)
  localValue : memLoad t.external (stackPtr t) 64 = 1
  delta : Binary.Change s t seenAddr.toNat ((stackPtr s).toNat+8)
  prompt : Prompt t ed cfg
  header : Span t headerAddr 5
  seen : memLoad t.external seenAddr 32 = 0
  buffer : Buffer t cfg.start

theorem openingChecked (f : Text img ed) (p : FrameAt img s 0x31 2 [])
    (bp : gpr s 5 + (-64#64) = stackPtr s)
    (slot : DataWritable s (stackPtr s) 8)
    (prompt : Prompt s ed cfg) (room : Space s) :
    ∃ t, Opened img s t ed cfg ∧
      Compiled.Sequence s t := by
  obtain ⟨a,pa,first,ea,reset,zero,buf⟩ := clear p f.first room
  obtain ⟨b,pb,second,sp,bpB,filled,before,ok⟩ :=
    initial f pa (prompt.later reset (Nat.le_refl _)) buf
  have eq : stackPtr b = stackPtr s := by rw [sp]; change gpr a 4 = _; rw [ea]; rfl
  have base : gpr b 5 + (-64#64) = stackPtr b := by rw [bpB,ea,eq,bp]
  have free : DataWritable b (stackPtr b) 8 := by rw [eq]; exact filled.write (reset.write slot)
  obtain ⟨t,pt,third,esp,ch,turn,frame,value⟩ := firstBranch f.before pb ok base free
  have high := p.bank.free.low
  have up : (stackPtr a).toNat = (stackPtr s).toNat := by rw [← sp,eq]
  have both : Binary.Change a t usedAddr.toNat ((stackPtr s).toNat+8) := by
    rw [eq] at ch
    have le : usedAddr.toNat ≤ floor := by decide
    exact (filled.expand (Nat.le_refl _) (by omega)).then
      (ch.expand (by omega) (Nat.le_refl _))
  have low : usedAddr.toNat+4 ≤ floor := by decide
  have total : Binary.Change s t seenAddr.toNat ((stackPtr s).toNat+8) :=
    (reset.expand (Nat.le_refl _) (by omega)).then
      (both.expand (by decide) (Nat.le_refl _))
  have checked := (first.join second).join third
  refine ⟨t,⟨pt,checked.walk,esp.trans eq,by rw [frame,bpB,ea],turn,
    by rw [esp,value],total,prompt.later total (Nat.le_refl _),room.header.move total,
    ?_,before.later ch (Nat.le_trans (by decide : bufferEnd ≤ floor) pb.bank.free.low)
      (Nat.le_of_lt (stackPtr b).isLt)⟩,checked⟩
  rw [load32Below both (by decide) (by decide),zero]

end JobChannel.Controller
