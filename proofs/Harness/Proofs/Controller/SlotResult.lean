import Harness.Proofs.Controller.Loaded
import Harness.Proofs.Controller.SlotWrite

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u origin : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b d : Bytes}

variable {ed : Edition} {cfg : Harness.Config} {z : Cpu a pages}

def Sends (a : Home) (img : ByteArray) (ed : Edition) (cfg : Harness.Config) (seed : Ram) : Prop :=
  ∃ n, (∃ t, Steps (start a img ed seed) t n) ∧
    ∀ t, Steps (start a img ed seed) t n →
      (∃ m, Main img (start a img ed seed) m ed cfg ∧ FirstSend img m t ed cfg [returnPc]) ∧
      ∀ rs, (∃ r x d raw z, WriteTrace t (Harness.request cfg []) rs r x d raw z) ∧
        ∀ r x d raw z, WriteTrace t (Harness.request cfg []) rs r x d raw z →
          WriteResult img t [] r x d raw z
            (Harness.send (Harness.Frame.request (Harness.request cfg [])) (rs.map Signal.outcome)) ∧
          (d ++ z.sent) ++ (z.pending ++ raw) = (Harness.Frame.request (Harness.request cfg [])).bytes

theorem sends (a : Home) (seed : Ram) (f : File img ed cfg) : Sends a img ed cfg seed := by
  obtain ⟨m,t,main,send,n,run⟩ := (ready a seed f).toSend
  refine ⟨n,⟨t,run⟩,?_⟩
  intro u other
  obtain rfl := fixedSteps run other
  refine ⟨⟨_,main,send⟩,fun rs => ⟨writes f.code send.ready headerSpan
    (bodySpan send.ready.buf.size) rs,?_⟩⟩
  intro r x d raw z trace
  have result := trace.correct f.code send.ready
  exact ⟨result,(result.bytes _ _).1⟩

def allAtOnce (cfg : Harness.Config) : List Signal :=
  [.reply 5,.reply (word (Harness.request cfg []).length)]

theorem smallRequest (cfg : Harness.Config) (h : cfg.start.length + cfg.last.length ≤ 4096)
    (pos : 0 < cfg.last.length) :
    0 < (Harness.request cfg []).length ∧ (Harness.request cfg []).length ≤ 4096 := by
  simp only [Harness.request,List.flatMap_nil,List.append_nil,List.length_append]
  omega

theorem single (b : Bytes) (rs : List Harness.Outcome)
    (size : 0 < b.length ∧ b.length ≤ 4096) :
    Harness.transfer b ((Signal.reply (word b.length)).outcome :: rs) = ⟨b,[],.complete,rs⟩ := by
  have signed : (word b.length).toInt = (b.length : Int) := by
    rw [BitVec.toInt_eq_toNat_cond,natWord (by omega),ite_eq_left (by omega)]
  have count : Harness.count b = b.length := Nat.min_eq_left size.2
  have live : b ≠ [] := List.ne_nil_of_length_pos size.1
  rw [Signal.outcome,Harness.transfer,signed,ite_eq_right (by simpa using live),count,
    ite_eq_left (by omega)]
  simp only [Int.toNat_natCast,List.drop_length,List.take_length,Harness.transfer_empty,
    List.append_nil]

theorem entire (f : File img ed cfg) :
    Harness.send (Harness.Frame.request (Harness.request cfg []))
      ((allAtOnce cfg).map Signal.outcome) =
      ⟨(Harness.Frame.request (Harness.request cfg [])).bytes,[],.complete,[]⟩ := by
  have bounds := smallRequest cfg (by rw [f.firstLen,f.lastLen]; cases ed <;> dsimp only [Edition.length] <;> decide)
    (by rw [f.lastLen]; decide)
  let frame := Harness.Frame.request (Harness.request cfg [])
  have header : Harness.transfer frame.header ((allAtOnce cfg).map Signal.outcome) =
      ⟨frame.header,[],.complete,[(Signal.reply (word frame.body.length)).outcome]⟩ :=
    single frame.header _ (by exact (by decide : 0 < 5 ∧ 5 ≤ 4096))
  have body := single frame.body [] bounds
  change Harness.send frame _ = _
  simp only [Harness.send,header,body,↓reduceIte]
  rfl

end JobChannel.Controller.Slot2
