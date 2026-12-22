import Harness.Proofs.Controller.CopyStep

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

structure Invocation (img : ByteArray) (s a : X86.State σ) (i j : Nat)
    (vs : List Word) (pipe : Harness.Pipe) (x : Word) (data : Bytes) : Prop where
  start : FrameAt img s i 2 vs
  enter : FrameAt img a 0xb00 1 (pcAt j::vs)
  call : Compiled.Pushed s a 0xb00 (pcAt j)
  caller : CoreTransfer.Caller a
  args : Inputs pipe a x data
  checked : ∀ rs : List Signal, CoreTransfer.Checked a pipe x a [] data rs
    (Harness.transfer data (rs.map Signal.outcome))

theorem Invocation.depth (h : Invocation img s a i j vs pipe x data) :
    (stackPtr a).toNat + 8 = (stackPtr s).toNat ∧
    (pushAddr a).toNat + 16 = (stackPtr s).toNat := by
  have one := (pushRange h.start.bank).2
  rw [← h.call.sp] at one
  have two := (pushRange h.enter.bank).2
  exact ⟨one,by omega⟩

theorem Invocation.admits (h : Invocation img s a i j vs pipe x data)
    (e : Session a pipe x a [] data rs z) :
    Agrees a pipe x [] (Harness.transfer data (rs.map Signal.outcome)) z :=
  (h.checked rs).plain.sound h.caller (sessionBase e)

variable [Separate σ]

theorem Invocation.effect (h : Invocation img s a i j vs pipe x data)
    (e : Session a pipe x a [] data rs z)
    (low : lo + 16 ≤ (stackPtr s).toNat)
    (buf : pipe.writes = false → lo ≤ x.toNat ∧ x.toNat + data.length ≤ (stackPtr s).toNat) :
    Binary.Change s z.state lo (stackPtr s).toNat := by
  obtain ⟨one,two⟩ := h.depth
  have push := (down h.start h.call).2
  apply (push.expand (by omega : lo ≤ (stackPtr a).toNat) (Nat.le_refl _)).then
  apply sessionChange (h.checked rs) h.caller h.enter.bank (by constructor <;> omega) _ e
  simpa only [List.length_nil,Nat.add_zero] using buf

theorem invoke [UniqueCells σ] [StackModel σ] (installed : CoreTransfer.installed img)
    (p : FrameAt img s i 2 vs) (entry : FrameAt img a 0xb00 1 (pcAt j::vs))
    (call : Compiled.Pushed s a 0xb00 (pcAt j)) (small : j < 4096)
    (outside : (∀ k ∈ internalSites, CoreTransfer.pc k ≠ pcAt j) ∧ ¬ TrapPc (pcAt j))
    (args : Inputs pipe s x data)
    (source : pipe.writes = true → Resident s.external x data ∧
      x.toNat + data.length + 16 ≤ (stackPtr s).toNat) :
    Invocation img s a i j vs pipe x data := by
  have caller : CoreTransfer.Caller a := by rw [CoreTransfer.Caller,entry.bank.top]; exact outside
  have params : Inputs pipe a x data :=
    ⟨(call.keep.dword 7 (by decide)).trans args.fd,(call.keep 6 (by decide)).trans args.buf,
      (call.keep.dword 2 (by decide)).trans args.length,args.small⟩
  have pos : CoreTransfer.Here a 0 := from_image entry.image entry.mapped installed entry.ready
    entry.rip entry.wide
  refine ⟨p,entry,call,caller,params,fun rs =>
    transfer_checked pos (transferRoom entry small) params ?_ rs⟩
  intro writes
  obtain ⟨dataAt,low⟩ := source writes
  obtain ⟨eight,delta⟩ := down p call
  have first := delta.resident dataAt (by omega) (Nat.le_of_lt (stackPtr a).isLt)
  have depth := (pushRange entry.bank).2
  refine ⟨first,?_⟩
  let b := { a with external := memStore a.external (pushAddr a) (gpr a 5) }
  have ch := spillChange (t := b) (v := gpr a 5) entry.bank rfl
  exact ch.resident first (by omega) (Nat.le_of_lt (pushAddr a).isLt)

end JobChannel.Controller
