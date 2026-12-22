import Harness.Proofs.Controller.EscapeFinish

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

def InvokeEscape (img : ByteArray) (s : X86.State σ) (i j : Nat) : Prop :=
  FrameAt img s i 8 [] → ∃ a, FrameAt img a 0xb80 7 [pcAt j] ∧ Compiled.Pushed s a 0xb80 (pcAt j)

variable [StackModel σ] [Separate σ]

theorem writeEscape (p : At img s i recordSP) (f : Routines img ed) (r : Constants s ed)
    (enter : InvokeEscape img s i j) (buf : Buffer s d) (arg : gpr s 7 = x)
    (len : dword s 6 = word32 raw.length) (small : raw.length < 2^32) (src : Stable s x raw)
    (inside : internal (pcAt i).toNat := by decide) (low : (pcAt j).toNat < 0x100100000 := by decide)
    (dead : Compiled.incoming (pcAt j) = 0 := by kernel_rfl) :
    ∃ t, Written img s t j d (Harness.escape raw) := by
  have frame := p.frame 8
  obtain ⟨a,pa,call⟩ := enter frame
  have sp : stackPtr a = escapeSP+56 := by rw [call.sp,pushAddr,p.depth]; rfl
  have ch := (down frame call).2
  have delta := Delta.stack ch (by rw [sp]; decide)
  obtain ⟨b,start⟩ := enterEscape pa f.escape (p.space.move ch) sp
  have before := delta.then (start.delta.widen (by rw [p.depth,sp]; decide))
  have here := buf.later ch (by rw [sp]; decide) (Nat.le_of_lt (stackPtr a).isLt)
  have ptr : gpr b 7 = x := start.rdi.trans ((call.keep 7 (by decide)).trans arg)
  have size : dword b 6 = word32 raw.length := by
    rw [dword,start.rsi]; exact (call.keep.dword 6 (by decide)).trans len
  obtain ⟨c,body⟩ := encode start.here f (r.move before) start.bp
    (by rw [ptr]; exact src.move before) (start.buf here) size small
  have old := start.previous.move body.flow.delta.change (by decide)
  obtain ⟨t,end_⟩ := finishEscape body f old low
  have path := ((CheckedTravel.step frame.rip call.checked inside).join start.route).join
    (body.flow.route.join (end_.route dead))
  have change := before.then ((body.flow.delta.widen (by rw [p.depth]; decide)).then
    (.still end_.eq))
  exact ⟨t,⟨end_.point,path,change,end_.depth.trans p.depth.symm,
    thenKept (singleKept call.keep) end_.regs⟩,end_.value,fun fit => unchanged (body.buf fit) end_.eq⟩

end Writing

end JobChannel.Controller
