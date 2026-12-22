import Harness.Proofs.Controller.FirstRequest
import Harness.Proofs.Controller.WriteTrace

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

def Dispatch.initialLeft (cfg : Harness.Config) :=
  Harness.requestAllowance - Harness.requestCost (Harness.request cfg [])

structure FirstSend (img : ByteArray) (s t : X86.State σ) (ed : Edition)
    (cfg : Harness.Config) (vs : List Word) : Prop where
  path : Walk s t
  ready : AtSend img t [] (Harness.request cfg [])
  keep : gpr t 15 = word cfg.start.length
  shift : gpr t 1 = 32
  turn : gpr t 3 = word (Dispatch.initialLeft cfg)
  seen : memLoad t.external seenAddr 32 = 0
  prompt : Prompt t ed cfg
  header : Span t headerAddr 5
  depth : (stackPtr t).toNat + 72 = (stackPtr s).toNat
  bp : gpr t 5 + (-64#64) = stackPtr t
  localRead : DataReadable t (stackPtr t) 8
  localWord : memLoad t.external (stackPtr t) 64 = 1
  saved : Upper t (stackPtr t + 24) (savedMain s vs)
  delta : Binary.Change s t seenAddr.toNat (stackPtr s).toNat

theorem firstSendChecked (f : Text img ed) (p : FrameAt img s 0x20 11 vs)
    (high : headerEnd + 88 ≤ (stackPtr s).toNat)
    (prompt : Prompt s ed cfg) (room : Space s) :
    ∃ t, FirstSend img s t ed cfg vs ∧ Compiled.Sequence s t := by
  obtain ⟨a,body,setup⟩ := firstRequestChecked f p prompt room
  have depth := body.depth
  have paid : Harness.requestCost (Harness.request cfg []) ≤ Harness.requestAllowance := by
    have len := body.buffer.size
    unfold maxRequest at len
    unfold Harness.requestCost Harness.requestAllowance
    omega
  obtain ⟨t,pt,path,keep,ch,buf,left,addr,head,cx⟩ :=
    localEnvelope f.send body.point body.header (by omega) body.buffer body.count
      body.turn (by decide) paid
  have sp : stackPtr t = stackPtr a := keep 4 (by decide)
  have hi := (stackPtr s).isLt
  have checked := setup.join path.sequence
  refine ⟨t,⟨checked.walk,⟨pt,by rw [sp]; omega,buf,
    (keep 14 (by decide)).trans body.count,addr,head⟩,
    (keep 15 (by decide)).trans body.keep,cx,left,?_,
    body.prompt.later ch (by decide),body.header.move ch,by rw [sp,depth],?_,?_,?_,?_,?_⟩,checked⟩
  · rw [load32Below ch (by decide) (by decide),body.seen]
  · rw [keep 5 (by decide),body.bp,sp]
  · rw [sp]; exact ch.read body.localRead
  · rw [sp,ch.above (by omega) body.localRead,body.localWord]
  · rw [sp]
    apply body.saved.move ch
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (24 : Word).toNat = 24 by rfl] <;> omega
  · exact body.delta.then (ch.expand (by decide) (by omega))

omit [DataModel σ] [Separate σ] [StackModel σ] [MemoryModel σ] in
theorem fixedSteps {s t u : X86.State σ} (p : Steps s t n) (q : Steps s u n) : t = u := by
  induction p generalizing u with
  | nil => cases q; rfl
  | cons a _ ih =>
    cases q with
    | cons b next => exact ih (deterministic b a ▸ next)

end JobChannel.Controller
