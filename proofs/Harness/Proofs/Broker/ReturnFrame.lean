import Harness.Proofs.Broker.Push

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {i j k n : Nat} {vs : List Word}

structure Returned (s t : X86.State σ) (lo : Nat := endText) : Prop where
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  rsp : stackPtr t = stackPtr s + 8
  saved : ∀ r ∈ preserved, gpr t r = gpr s r
  delta : Change s t lo (stackPtr s + 8).toNat

theorem Returned.byteRange (h : Returned s t i) (cut : j ≤ i) : Returned s t j :=
  ⟨h.ready,h.rip,h.rsp,h.saved,h.delta.expand cut (Nat.le_refl _)⟩

structure Frame (img : ByteArray) (s t : X86.State σ)
    (i j k n : Nat) (vs : List Word) : Prop where
  caller : Position img s i (n+1) vs
  callee : Position img t j n (pcAt k :: vs)
  call : Descent s t 1

theorem Descent.one (d : Descent s t 1) : stackPtr t + 8 = stackPtr s := by
  have h : (stackPtr t).toNat + 8 = (stackPtr s).toNat := d.rsp
  have l := (stackPtr s).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add_of_lt] <;>
    simp only [show (8 : Word).toNat = 8 by rfl] <;> omega

variable [Separate σ]

theorem Frame.after (f : Frame img s t i j k n vs) (r : Returned t u) :
    Position img u k (n+1) vs := by
  have ch := r.delta
  rw [f.call.one] at ch
  exact f.caller.restore ((f.call.delta.expand (by decide : endText ≤ floor)
    (Nat.le_refl _)).then ch) (Nat.le_refl _) (Nat.le_refl _) r.ready
    (r.rip.trans f.callee.bank.top) (r.rsp.trans f.call.one)

end Binary

end JobChannel.Broker.Linked
