import Harness.Proofs.Broker.SealWidth
import Harness.Proofs.Broker.SealLength
import Harness.Proofs.Broker.SealStores
import Harness.Proofs.Broker.HeaderValues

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

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {w : Bool} {z : Word32} {k : Nat}

def digitInit (w : Bool) : Nat := if w then 0x1d5 else 0x1f2
def digitStart (w : Bool) : Nat := if w then 0x1de else 0x1fb
def digitStore (w : Bool) : Nat := if w then 0x1e2 else 0x1ff
def digitTail (w : Bool) : Nat := if w then 0x1e5 else 0x202
def digitEnd (w : Bool) : Nat := if w then 0x1f2 else 0x20f
def digitPC (w : Bool) (k : Nat) : Nat := if k < 4 then digitStart w else digitEnd w
def digitReg (w : Bool) : Reg := if w then 6 else 0
def digitBase (w : Bool) : Word := if w then 0x100003056 else 0x10000305a

omit [DataModel σ] in
theorem digitFirst (h : Cursor sealCode origin s (digitInit w)) :
    ∃ a b : X86.State σ, Cursor sealCode origin b (digitStart w) ∧
      gpr a = setReg (gpr s) 2 (digitBase w) ∧
      gpr b = setReg (gpr a) 1 ((dword a 1 ^^^ dword a 1).setWidth 64) := by
  cases w
  · obtain ⟨a,ha,ea⟩ := at1f2 h
    obtain ⟨b,hb,eb⟩ := at1f9 ha
    exact ⟨a,b,hb,ea,eb⟩
  · obtain ⟨a,ha,ea⟩ := at1d5 h
    obtain ⟨b,hb,eb⟩ := at1dc ha
    exact ⟨a,b,hb,ea,eb⟩

omit [DataModel σ] in
theorem digitShift (h : Cursor sealCode origin s (digitStart w)) :
    ∃ a b : X86.State σ, Cursor sealCode origin b (digitStore w) ∧
      gpr a = setReg (gpr s) 7 ((dword s (digitReg w)).setWidth 64) ∧
      gpr b = setReg (gpr a) 7 ((dword a 7 >>> shiftCount 32 (octet a 1)).setWidth 64) := by
  cases w
  · obtain ⟨a,ha,ea⟩ := at1fb h
    obtain ⟨b,hb,eb⟩ := at1fd ha
    exact ⟨a,b,hb,ea,eb⟩
  · obtain ⟨a,ha,ea⟩ := at1de h
    obtain ⟨b,hb,eb⟩ := at1e0 ha
    exact ⟨a,b,hb,ea,eb⟩

theorem digitPut (h : Site sealCode s (digitStore w)) (ok : DataWritable s (gpr s 2 + 0) 1) :
    ∃ t, PutByte s t (digitTail w) (gpr s 2 + 0) (octet s 7) := by
  cases w
  · exact at1ff h ok
  · exact at1e2 h ok

theorem digitAfter (h : Cursor sealCode origin s (digitTail w)) :
    ∃ a t : X86.State σ, Cursor sealCode origin t (if !(gpr a 1 == 32) then digitStart w else digitEnd w) ∧
      gpr a = setReg (gpr s) 1 (gpr s 1 + 8) ∧ gpr t = setReg (gpr a) 2 (gpr a 2 + 1) := by
  cases w
  · obtain ⟨a,ha,ea⟩ := at202 h
    obtain ⟨b,hb,eb⟩ := at206 ha
    obtain ⟨u,hu,eu,f⟩ := at209 hb
    obtain ⟨t,ht,et⟩ := at20d hu
    rw [f,eb,show setReg (gpr a) 2 (gpr a 2 + 1) 1 = gpr a 1 by rfl] at ht
    exact ⟨a,t,ht,ea,et.trans (eu.trans eb)⟩
  · obtain ⟨a,ha,ea⟩ := at1e5 h
    obtain ⟨b,hb,eb⟩ := at1e9 ha
    obtain ⟨u,hu,eu,f⟩ := at1ec hb
    obtain ⟨t,ht,et⟩ := at1f0 hu
    rw [f,eb,show setReg (gpr a) 2 (gpr a 2 + 1) 1 = gpr a 1 by rfl] at ht
    exact ⟨a,t,ht,ea,et.trans (eu.trans eb)⟩

end Binary

end JobChannel.Broker.Linked
