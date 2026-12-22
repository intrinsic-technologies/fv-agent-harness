import Harness.Proofs.ProcessResultsRunSteps
import Harness.Proofs.ProcessResultsRunFrame
import Harness.Proofs.ProcessResultsStringReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure
open ResultIO (Event Row)
open ToolsEffects (body1c35 body1c35Found body1e7f body1e7fFound body2000 body2000Found)
variable {check : Prop} {s t u origin : CPU} {a : Tools.Action} {f : Frame}

structure Printing (check : Prop) (s origin t : CPU) (v : Nat) (out xs : Bytes) (pc : Nat) : Prop where
  route : Steps check origin t
  ready : ReadyToStep t
  ip : t.RIP = pcAt pc
  space : StackRoom s
  saved : SavedSlots s t
  room : ToolsShared.Room t
  buf : PartialReply t xs
  addr : (gpr t 5 + (-128#64)).toNat = (stackPtr t).toNat + 64
  load : memLoad t.external (gpr t 5 + (-128#64)) 32 = BitVec.ofNat 32 v
  small : v < 2^32
  bound : out.length ≤ 16256
  count : (gpr t 3).toNat = out.length
  data : Resident t.external 0x100042350 out

variable {v pc next : Nat} {out xs bs : Bytes} {c : Region}

theorem Printing.site (p : Printing check s origin t v out xs pc) (found : c.found ToolsElf.image) :
    Binary.Site c t pc := ⟨p.ready,p.ip,wide,p.buf.image.code found⟩

theorem Printing.stack (p : Printing check s origin t v out xs pc) : StackRoom t := by
  rw [StackRoom,p.saved.sp]
  exact p.space

theorem Printing.step (p : Printing check s origin t v out xs pc)
    (trace : ToolsTrace.Cursor c t u next)
    (sp : stackPtr u = stackPtr t) (bp : gpr u 5 = gpr t 5) (count : gpr u 3 = gpr t 3)
    (high : 0x1000018e1 < (pcAt c.base).toNat := by decide) :
    Printing check s origin u v out xs next := by
  refine ⟨p.route.join (.late trace.route high),trace.ready,trace.rip,p.space,
    p.saved.trans (.same sp trace.mem),
    ?_,p.buf.same trace.mem,?_,?_,p.small,p.bound,?_,?_⟩
  · rw [ToolsShared.Room,sp]; exact p.room
  · rw [bp,sp]; exact p.addr
  · rw [trace.mem,bp]; exact p.load
  · rw [count]; exact p.count
  · rw [trace.mem]; exact p.data

private theorem Printing.advance (p : Printing check s origin t v out xs pc)
    (route : Steps check t u) (ready : ReadyToStep u) (ip : u.RIP = pcAt next)
    (sp : stackPtr u = stackPtr t) (bp : gpr u 5 = gpr t 5) (count : gpr u 3 = gpr t 3)
    (buf : PartialReply u bs) (delta : Changed t.external u.external (errorFootprint t)) :
    Printing check s origin u v out bs next := by
  have low := footprintBelow p.room
  have stack := p.stack
  unfold StackRoom at stack
  have addr := p.addr
  have limit := p.bound
  refine ⟨p.route.join route,ready,ip,p.space,saveAcross p.space p.saved sp delta,?_,
    buf,?_,?_,p.small,limit,?_,?_⟩
  · rw [ToolsShared.Room,sp]; exact p.room
  · rw [bp,sp]; exact p.addr
  · rw [bp,delta.load (gpr t 5 + (-128#64)) 32 (by omega)
      (by intro j start _ hit; have := low j hit; omega)]
    exact p.load
  · rw [count]; exact p.count
  · have base : replyBufferAddr.toNat = 0x10002c200 := rfl
    have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
    have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    have src : (0x100042350 : Word).toNat = 0x100042350 := rfl
    exact delta.bytes p.data (by omega)
      (by unfold errorFootprint resetFields Spills SpanAt; intros; omega)

private theorem putWrites (s : CPU) (j : Nat) (h : putFootprint s j) : errorFootprint s j := by
  rcases h with spill | buffer | count
  · exact .inl ⟨by have := spill.1; omega,spill.2⟩
  · exact .inr (.inl buffer)
  · exact .inr (.inr (.inl count))

theorem Printing.message {b : CPU} {src : Word}
    (p : Printing check s origin t v out xs pc) (tag : Message src bs)
    (dst : gpr t 7 = 0x10000c000) (read : gpr t 6 = src)
    (small : xs.length < 16384) (fits : xs.length + bs.length ≤ 16384)
    (call : ToolsTrace.Pushed t b 0x1190 (pcAt next))
    (low : (pcAt next).toNat < memoryLimit Mem)
    (high : 0x1000018e1 < (pcAt pc).toNat := by decide) :
    ∃ u, Printing check s origin u v out (xs ++ bs) next ∧
      gpr u 14 = gpr t 14 ∧ gpr u 15 = gpr t 15 := by
  obtain ⟨u,done⟩ := tag.invoke p.buf p.room dst read small fits call low
  exact ⟨u,p.advance (.library done.path call.trace (offAt p.ip high)) done.ready done.rip
    (done.keep 4 (by decide)) (done.keep 5 (by decide)) (done.keep 3 (by decide)) done.buf
    (done.frame.widen (putWrites _)),done.keep 14 (by decide),done.keep 15 (by decide)⟩

theorem Printing.decimal {b : CPU} {n : Nat}
    (p : Printing check s origin t v out xs pc) (signed : Signing check)
    (dst : gpr t 7 = 0x10000c000) (value : (gpr t 6).toInt = Int.ofNat n)
    (fits : xs.length + (literal (toString n)).length ≤ 16384)
    (call : ToolsTrace.Pushed t b 0x1330 (pcAt next))
    (low : (pcAt next).toNat < memoryLimit Mem)
    (high : 0x1000018e1 < (pcAt pc).toNat := by decide) :
    ∃ u, Printing check s origin u v out (xs ++ literal (toString n)) next ∧ gpr u 14 = gpr t 14 := by
  obtain ⟨u,done,guard⟩ := signed (.fit p.buf) p.room dst call low
  rw [value,show toString (Int.ofNat n) = toString n from rfl] at done
  have partialBuf := done.buf.partial (by rw [List.length_append]; exact fits)
  have path : Steps check t u :=
    ⟨done.route,fun on => .cons (offAt p.ip high) call.trace (guard on)⟩
  refine ⟨u,p.advance path done.ready done.rip (done.keep 4 (by decide))
    (done.keep 5 (by decide)) (done.keep 3 (by decide)) partialBuf
    (done.frame.widen ?_),done.keep 14 (by decide)⟩
  intro j h
  rcases h with spill | rest
  · exact .inl ⟨by have := spill.1; omega,spill.2⟩
  · exact .inr rest

theorem Printing.capture {b : CPU} (p : Printing check s origin t v out xs pc)
    (dst : gpr t 7 = 0x10000c000) (read : gpr t 6 = 0x100042350) (count : gpr t 2 = gpr t 3)
    (small : xs.length ≤ 128)
    (call : ToolsTrace.Pushed t b 0x1130 (pcAt next))
    (low : (pcAt next).toNat < memoryLimit Mem)
    (high : 0x1000018e1 < (pcAt pc).toNat := by decide) :
    ∃ u, Printing check s origin u v out (xs ++ out) next := by
  have limit := p.bound
  have src : (0x100042350 : Word).toNat = 0x100042350 := rfl
  have len : gpr t 2 = Controller.word out.length := by
    rw [count,← p.count,Controller.word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have input : PutCall t 0x100042350 xs out :=
    ⟨p.buf,p.room,by omega,.inl (by decide),p.data,dst,read,len,by omega,by omega⟩
  obtain ⟨u,done⟩ := input.finish call low
  exact ⟨u,p.advance (.library done.path call.trace (offAt p.ip high)) done.ready done.rip
    (done.keep 4 (by decide)) (done.keep 5 (by decide)) (done.keep 3 (by decide)) done.buf
    (done.frame.widen (putWrites _))⟩

end JobChannel.HTTPS.Agent.ProcessResults.Run
