import Harness.Proofs.ToolsSharedSlot
import Harness.Proofs.ToolsElfInvoke

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs

variable {m m' m'' : Mem} {s t a u : CPU} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}
variable {tool : Tool} {d : ObjData} {st pc : Nat} {v second value : Bool}

open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Platform Harness.Proofs.KernelSupport.LifterPaging
open ToolsElf (dispatchCode dispatchFound ParserReturn Selection)

variable {r : KernelRun} {f : Frame}

structure Invoke (s : CPU) (f : Frame) : Prop where
  ready : ReadyToStep s
  ip : s.RIP = pcAt 0x18b4
  image : SlotImage s.external.ram
  low : 0x103ef0408 ≤ (stackPtr s).toNat
  high : (stackPtr s).toNat ≤ 0x103ff0000
  tag : (dword s 7).toNat = f.tag.toNat
  len : (dword s 6).toNat = f.body.length
  size : f.body.length ≤ argsMax
  input : KernelRamfs.UserBytes s.external.ram 1 0x10001c0d0 f.body

theorem Invoke.setup (p : Invoke s f) :
    ∃ t a, Cursor dispatchCode s t 0x18d4 ∧ Pushed t a 0x440 (pcAt 0x18d9) ∧
      Call a f ∧ dword a 3 = BitVec.ofNat 32 f.tag.toNat := by
  have l : Loaded s.external := p.image.loaded
  obtain ⟨t,steps,tag,ptr,len,first,second,val,saved,sp⟩ :=
    ToolsElf.parserCallRegs ⟨p.ready,p.ip,by decide,l.code dispatchFound⟩
  have lo := p.low
  have hi := p.high
  have addr : (pushAddr t).toNat = (stackPtr s).toNat - 8 := by
    have eight : (8 : Word).toNat = 8 := rfl
    rw [pushAddr,sp,sub_nat (by omega),eight]
  have mem : Loaded t.external := steps.mem.symm ▸ l
  obtain ⟨a,call⟩ := ToolsElf.call18d4 steps.toSite (mem.write (.inr (by omega)))
  have c : Changed t.external a.external (SpanAt (pushAddr t) 8) := by
    rw [call.mem]; exact change _ _ _ (by omega)
  have ptr' := (call.keep 6 (by decide)).trans ptr
  refine ⟨t,a,steps,call,⟨c.live mem,by rw [call.sp]; omega,by rw [call.sp]; omega,
    ?_,?_,?_,p.size,?_,ptr',(call.keep 1 (by decide)).trans first,
    (call.keep 8 (by decide)).trans second,(call.keep 9 (by decide)).trans val⟩,?_⟩
  · change (memLoad a.external (stackPtr a) 64).toNat < _
    rw [call.sp,call.slot]; decide
  · rw [dword,call.keep 7 (by decide),tag]; exact p.tag
  · rw [dword,call.keep 2 (by decide),len,BitVec.toNat_setWidth,BitVec.toNat_setWidth,p.len]
    have small : f.body.length ≤ 65536 := p.size
    omega
  · have data := commandBytes (m := s.external) p.input p.size
    rw [← steps.mem] at data
    rw [ptr']
    have small : f.body.length ≤ 65536 := p.size
    have base : (0x10001c0d0 : Word).toNat = 0x10001c0d0 := rfl
    exact c.bytes data (by omega) (by unfold SpanAt; intros; omega)
  · rw [dword,call.keep 3 (by decide),saved]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofNat,p.tag]
    have := f.tag.toNat_lt
    omega

structure Decoded (s u : CPU) (f : Frame) : Prop where
  call : ∃ t a, Cursor dispatchCode s t 0x18d4 ∧ Pushed t a 0x440 (pcAt 0x18d9) ∧
    ArgsLayout a f ∧ ObjectRet a u u.external (if (prepare f).isSome then 1 else 0) ∧
    ∀ act, ValidAction f act → OutputAt a u (ToolsArgs.outputs act)
  ready : ReadyToStep u
  ip : u.RIP = pcAt 0x18d9
  saved : dword u 3 = BitVec.ofNat 32 f.tag.toNat
  contract : dword u 0 = 0 ↔ prepare f = none

theorem Decoded.select (h : Decoded s u f) (img : SlotImage u.external.ram) :
    ParserReturn u f ∧ Selection u f := by
  have mapped : Loaded u.external := img.loaded
  have ret : ParserReturn u f :=
    ⟨⟨h.ready,h.ip,by decide,mapped.code dispatchFound⟩,h.saved,h.contract⟩
  exact ⟨ret,ToolsElf.selected ret⟩

theorem Invoke.finish (p : Invoke s f) : ∃ n u, Steps s u n ∧ Decoded s u f := by
  obtain ⟨t,a,steps,push,call,saved⟩ := p.setup
  have site : Binary.Site toolArgsCode a 0x440 :=
    ⟨push.ready,push.rip,by decide,call.mem.code toolArgsFound⟩
  obtain ⟨n,⟨u,path⟩,res⟩ := call.decode site
  obtain ⟨ret,_,output⟩ := res u path
  obtain ⟨j,run⟩ := steps.path.join ((walk_one push.step).join ret.path)
  refine ⟨j,u,run,⟨t,a,steps,push,argsLayout call,ret,fun act ok => (output act ok).2⟩,ret.ready,
    ?_,?_,?_⟩
  · rw [ret.rip]
    change memLoad a.external (stackPtr a) 64 = _
    rw [push.sp,push.slot]
  · rw [dword,ret.saved 3 (by decide)]; exact saved
  · rw [dword,ret.value]
    cases prepare f <;> simp

noncomputable def Invoke.ticks (p : Invoke s f) : Nat := Classical.choose p.finish

theorem Invoke.replay (p : Invoke s f) (path : Steps s u p.ticks) : Decoded s u f := by
  obtain ⟨t,actual,result⟩ := Classical.choose_spec p.finish
  have unique : ∀ {s u t : CPU} {n : Nat}, Steps s u n → Steps s t n → u = t := by
    intro s u t n h
    induction h generalizing t with
    | nil => intro h; cases h; rfl
    | cons step _ ih =>
      intro h
      cases h with
      | cons step' tail => cases CoreTransfer.deterministic step step'; exact ih tail
  exact (unique actual path) ▸ result

end JobChannel.HTTPS.Agent.ToolsShared
