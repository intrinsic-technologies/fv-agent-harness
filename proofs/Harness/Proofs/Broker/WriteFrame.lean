import Harness.Proofs.Broker.Writer
import Harness.Proofs.Broker.Pop
import Harness.Proofs.Broker.Calls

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

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n : Nat}
  {origin last : X86.State σ} {fd : Word32} {raw body : Bytes}
  {rs : List Harness.Outcome} {log : List Offer} {ra : Word}
variable {vs : List Word} {k lo : Nat} {x : Word}

def LoopAddress (x : Word) := 0x100000515 ≤ x.toNat ∧ x.toNat < 0x1000005d9

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem untouchedSP {j : Reg} (r : j ∈ preserved) : j ≠ 4 :=
  (show ∀ j ∈ preserved, j ≠ 4 by decide) j r

theorem singleKept (h : Keep s t [4]) : Kept s t :=
  fun j member => h _ (by simpa using untouchedSP member)

theorem thenKept (h : Kept s t) (g : Kept t u) : Kept s u :=
  fun j ok => (g j ok).trans (h j ok)

omit [PhysicalMemory σ] in
theorem atLoop (target : LoopAddress x) (ip : t.RIP = x) : inside t := by rw [inside,ip]; exact target

end

theorem Frame.sp (a : Frame img s t i j k n vs) (r : Returned t u lo) :
    stackPtr u = stackPtr s := r.rsp.trans a.call.one

theorem Frame.kept (a : Frame img s t i j k n vs) (r : Returned t u lo) : Kept s u :=
  thenKept (singleKept a.call.saved) r.saved

theorem Frame.change (a : Frame img s t i j k n vs) (r : Returned t u floor) :
    Change s u floor (stackPtr s).toNat := by
  have d := r.delta
  rw [a.call.one] at d
  exact a.call.delta.then d

theorem Frame.comeBack [Separate σ] (a : Frame img s t i j k n vs)
    (r : Returned t u floor) : Position img u k (n+1) vs :=
  a.after (r.byteRange (by decide))

theorem Frame.enter (a : Frame img s t i j k n vs)
    (h : Cursor code origin s i)
    (range : (pcAt code.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt code.base).toNat + code.bytes.length := by decide) :
    LocalPath code origin t :=
  h.route.join (.cons (by rw [Member,h.rip]; exact range) a.call.single (.nil _))

theorem portAt (p : Position img s i n (ra::vs)) (target : LoopAddress ra) :
    (stackTop s).toNat < memoryLimit σ :=
  by rw [p.bank.top]; exact Nat.lt_of_lt_of_le target.2 (Nat.le_trans (by decide) p.wide)

theorem keptData (ch : Change s t floor lo) (buf : Resident s.external wireBase raw)
    (bound : raw.length ≤ 2097152+26) : Resident t.external wireBase raw := by
  apply ch.resident buf _ (by decide)
  change 0x100003050 + raw.length ≤ 0x100300000
  omega

def success (b : Word32) := if b = 1 then 1#32 else 0#32

omit [Bindings] in
theorem successful {b : Word32} : success b ≠ 0 ↔ b = 1 := by
  by_cases ok : b = 1 <;> simp [success,ok]

omit [Bindings] in
theorem byteStatus (b : Word32) :
    (mergeGPR 8 (if b == 1 then 1 else 0) 0).setWidth 32 = success b := by
  by_cases ok : b = 1
  · subst b; rfl
  · rw [beq_eq_false_iff_ne.mpr ok,success,ite_eq_right ok]
    rfl

end Binary

end JobChannel.Broker.Linked
