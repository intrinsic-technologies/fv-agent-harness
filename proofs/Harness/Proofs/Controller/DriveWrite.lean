import Harness.Proofs.Controller.DriveAlong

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
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

structure Written (img : ByteArray) (s t : X86.State σ) (j : Nat) (d raw : Bytes) : Prop
    extends Back img s t j where
  value : gpr t 0 = success d.length raw.length
  ok : d.length + raw.length ≤ maxRequest → Buffer t (d ++ raw)

theorem Written.yes (p : Written img s t j d raw) (h : d.length + raw.length ≤ maxRequest) :
    gpr t 0 = 1 := by rw [p.value,success,ite_eq_left h]

def Invoke (img : ByteArray) (s : X86.State σ) (i j : Nat) : Prop :=
  FrameAt img s i 2 [] → ∃ a, FrameAt img a 0x460 1 [pcAt j] ∧ Compiled.Pushed s a 0x460 (pcAt j)

variable [Separate σ] [StackModel σ]

theorem write (p : At img s i sp) (f : appendCode.found img) (enter : Invoke img s i j)
    (buf : Buffer s d) (arg : gpr s 7 = x) (len : dword s 6 = word32 raw.length)
    (small : raw.length < 2^32) (input : Supply s x raw.length raw)
    (room : bottom.toNat+16 ≤ sp.toNat := by decide)
    (high : sp.toNat ≤ 0x103ff0000 := by decide)
    (inside : internal (pcAt i).toNat := by decide) (low : (pcAt j).toNat < 0x100100000 := by decide)
    (dead : Compiled.incoming (pcAt j) = 0 := by kernel_rfl) :
    ∃ t, Written img s t j d raw := by
  have start : 0x103fef000+8*2 ≤ sp.toNat :=
    Nat.le_trans (by decide : 0x103fef000+8*2 ≤ bottom.toNat+16) room
  have frame := p.frame 2 start high
  obtain ⟨a,pa,call⟩ := enter frame
  obtain ⟨t,back,h,here⟩ := callAppend frame f pa call buf arg len small input
    (by rw [p.depth]; exact room) inside low dead
  refine ⟨t,back,h.value.result,fun fit => ?_⟩
  have end_ := h.buffer here
  rw [after,ite_eq_left fit] at end_
  exact end_

theorem makeRoom (p : At img s i recordSP) (f : appendCode.found img)
    (enter : Invoke img s i j) (buf : Buffer s d) (arg : gpr s 7 = 0)
    (len : dword s 6 = word32 n) (small : n < 2^32)
    (inside : internal (pcAt i).toNat := by decide) (low : (pcAt j).toNat < 0x100100000 := by decide)
    (dead : Compiled.incoming (pcAt j) = 0 := by kernel_rfl) :
    ∃ t gap, List.length gap = n ∧ Written img s t j d gap := by
  have frame := p.frame 2
  obtain ⟨a,pa,call⟩ := enter frame
  obtain ⟨t,back,h,here⟩ := callAppend frame f pa call buf arg len small (.reserve s n)
    (by rw [p.depth]; decide) inside low dead
  by_cases fit : d.length+n ≤ maxRequest
  · obtain ⟨gap,sz,post⟩ := spaceFor h here (p.space.move back.delta.change) fit
    exact ⟨t,gap,sz,back,by rw [sz,h.value.result],fun _ => post⟩
  · exact ⟨t,List.replicate n 0,List.length_replicate,back,
      by rw [List.length_replicate,h.value.result],fun no =>
        (fit (by rw [List.length_replicate] at no; exact no)).elim⟩

end Writing

end JobChannel.Controller
