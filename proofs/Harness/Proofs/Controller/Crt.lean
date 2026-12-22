import Harness.Proofs.Controller.FirstSend
import Harness.Proofs.ProcessCoreLaunchCrt
import Harness.Proofs.Broker.CrtEntry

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

structure Ready (img : ByteArray) (s : X86.State σ) (ed : Edition)
    (cfg : Harness.Config) : Prop where
  file : Text img ed
  entry : Placed img s 0
  sp : stackPtr s = bootSP
  access : Arena s
  prompt : Prompt s ed cfg
  space : Space s

structure Main (img : ByteArray) (s t : X86.State σ) (ed : Edition)
    (cfg : Harness.Config) : Prop where
  steps : Steps s t 5
  clear : dfBit t.RFLAGS = 0
  point : FrameAt img t 0x20 11 [returnPc]
  sp : stackPtr t = mainSP
  prompt : Prompt t ed cfg
  space : Space t
  change : Binary.Change s t mainSP.toNat (mainSP.toNat+8)

theorem enterChecked (h : Ready img s ed cfg) :
    ∃ t, Main img s t ed cfg ∧ Compiled.Sequence s t := by
  obtain ⟨code,target⟩ := entry_code h.entry.image h.entry.mapped
  obtain ⟨a,b,c,d,t,one,two,three,four,five,ready,ip,flag,sp,ret,_,_,mem⟩ :=
    enter_main_store s h.entry.ready h.entry.rip code (by rw [h.sp]; exact h.access.read _ _)
      (by rw [h.sp]; exact h.access.write _ _) target
  have checked := Compiled.crtSequence h.entry.ready h.entry.rip h.entry.wide code
    (by rw [h.sp]; exact h.access.read _ _) (by rw [h.sp]; exact h.access.write _ _)
    one two three four five ip
  rw [h.sp] at mem sp
  have ch : Binary.Change s t mainSP.toNat (mainSP.toNat+8) := Binary.store
    (show t.external = memStore s.external mainSP returnPc from mem) (by decide)
  have arena := h.access.move ch
  have usable : Bank t 11 [returnPc] :=
    ⟨by rw [sp]; exact arena.lower _ _,by
      exact ⟨by rw [sp]; exact arena.read _ _,ret,trivial⟩⟩
  exact ⟨t,⟨.cons one (.cons two (.cons three (.cons four (.cons five (.nil _))))),flag,
    ⟨h.entry.modified ch (by decide) ready ip,usable⟩,sp,
    h.prompt.later ch (by decide),h.space.later ch,ch⟩,checked⟩

theorem enter (h : Ready img s ed cfg) :
    ∃ t, Main img s t ed cfg := by
  obtain ⟨t,main,_⟩ := enterChecked h
  exact ⟨t,main⟩

theorem Ready.toSendChecked (h : Ready img s ed cfg) :
    ∃ m t, Main img s m ed cfg ∧ FirstSend img m t ed cfg [returnPc] ∧
      Compiled.Sequence s t := by
  obtain ⟨m,main,entry⟩ := enterChecked h
  obtain ⟨t,send,body⟩ := firstSendChecked h.file main.point (by rw [main.sp]; decide)
    main.prompt main.space
  exact ⟨m,t,main,send,entry.join body⟩

theorem Ready.toSend (h : Ready img s ed cfg) :
    ∃ m t, Main img s m ed cfg ∧ FirstSend img m t ed cfg [returnPc] ∧ Walk s t := by
  obtain ⟨m,t,main,send,checked⟩ := h.toSendChecked
  exact ⟨m,t,main,send,checked.walk⟩

end JobChannel.Controller
