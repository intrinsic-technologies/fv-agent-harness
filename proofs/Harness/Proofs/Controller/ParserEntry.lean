import Harness.Proofs.Controller.Pulled
import Harness.Proofs.Controller.ReadExit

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
variable [StackModel σ]

structure ParserEntry (img : ByteArray) (origin s : X86.State σ) (d data : Bytes) : Prop where
  point : FrameAt img s 0x4c0 32 [pcAt 0x1c6]
  sp : stackPtr s = driveSP - 8
  space : Storage s
  fits : JobChannel.fits replyMax data.length
  body : Resident s.external replyAddr data
  arg : gpr s 7 = word data.length
  copy : memLoad s.external driveSP 64 = word data.length
  items : gpr s 14 = itemsAddr
  buf : Buffer s d
  size : gpr s 15 = word d.length
  status : gpr s 13 = 0
  saved : ∀ j ∈ ([3,5,12] : List Reg), gpr s j = gpr origin j
  change : Binary.Change origin s replyAddr.toNat (driveSP.toNat+8)

theorem enterParser (file : inputMain.found img) (start : Listening img origin d)
    (p : Reading img origin s 0x1b0) (ok : gpr s 13 = 0)
    (len : gpr s 7 = word data.length) (items : gpr s 14 = itemsAddr)
    (fits : JobChannel.fits replyMax data.length) (body : Resident s.external replyAddr data) :
    ∃ a, Compiled.Route inputMain s a ∧ Binary.Change s a (driveSP-8).toNat (driveSP.toNat+8) ∧
      ParserEntry img origin a d data := by
  obtain ⟨t,path,pt,eq,ch,size⟩ := readExit file start p
  rw [afterReadPc,dword,ok,ite_eq_left (by decide)] at pt
  obtain ⟨a,pa,call⟩ := invoke1c1 file pt
  have sp : stackPtr t = driveSP := (congrFun eq 4).trans p.sp
  have slot : stackPtr a = driveSP-8 := by rw [call.sp,pushAddr,sp]
  have push := (down pt call).2
  rw [slot,sp] at push
  have delta : Binary.Change origin a replyAddr.toNat (driveSP.toNat+8) :=
    ((p.delta.expand (Nat.le_refl _) (by decide)).then
      (ch.expand (by decide) (Nat.le_refl _))).then (push.expand (by decide) (by decide))
  have space := start.space.move delta
  have tmp := (start.space.move p.delta).move ch
  have atT := ch.resident body (Nat.le_trans (Nat.add_le_add_left fits.2 _) (by decide)) (by decide)
  have atA := push.resident atT (Nat.le_trans (Nat.add_le_add_left fits.2 _) (by decide)) (by decide)
  refine ⟨a,path.join (.cons (by rw [Member,pt.rip]; decide) call.checked (.nil _)),
    (ch.expand (by decide) (Nat.le_refl _)).then (push.expand (Nat.le_refl _) (by decide)),
    ⟨pa.toPlaced,⟨by rw [slot]; exact space.stack.lower _ _,pa.bank.used⟩⟩,slot,space,
    fits,atA,?_,?_,?_,start.buf.later delta (by decide) (by decide),?_,?_,?_,delta⟩
  · rw [call.keep 7 (by decide),eq,len]
  · rw [push.above (Nat.le_refl _) (tmp.stack.read driveSP 8),size,len]
  · rw [call.keep 14 (by decide),eq,items]
  · rw [call.keep 15 (by decide),eq,p.keep 15 (by decide) (by decide),start.size]
  · rw [call.keep 13 (by decide),eq,ok]
  · intro j m
    have free := (show ∀ j ∈ ([3,5,12] : List Reg), j ∉ ([4] : List Reg) ∧
      j ∈ persistent ∧ j ≠ 14 by decide) j m
    rw [call.keep j free.1,eq,p.keep j free.2.1 free.2.2]

theorem Pull.toParser (h : Pull img u t a data)
    (file : inputMain.found img) (start : Listening img origin d)
    (point : Reading img origin u 0x183) (items : gpr u 14 = itemsAddr)
    (e : Session a .reply replyAddr a [] data rs z) (fits : JobChannel.fits replyMax data.length)
    (ok : (Harness.transfer data (rs.map Signal.outcome)).status = .complete) :
    ∃ b, Compiled.Route inputMain z.state b ∧ ParserEntry img origin b d data := by
  have agrees := h.call.admits e
  have fin := agrees.endState
  rw [ok] at fin
  obtain ⟨y,hy,py,status,len,table⟩ := h.restore file start point items e fits.2 fin.2 (Or.inl rfl)
  have body := agrees.bytes
  rw [agrees.sent,List.nil_append,(Harness.transfer_prefix ..).2 ok] at body
  obtain ⟨b,path,_,dest⟩ := enterParser file start py status len table fits (by rw [hy.mem]; exact body)
  exact ⟨b,hy.encoded.join path,dest⟩

end JobChannel.Controller
