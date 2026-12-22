import Harness.Proofs.Broker.Wipe
import Harness.Proofs.Broker.SizeValues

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
variable {k : Nat} {ra : Word}
variable [StackModel σ] [Separate σ] {m : Nat}

structure Cleared (img : ByteArray) (s t : X86.State σ) (j m : Nat) (vs : List Word)
    (x : Word) (n : Nat) : Prop where
  path : Walk s t
  pos : Position img t j m vs
  sp : stackPtr t = stackPtr s
  saved : Kept s t
  delta : Change s t x.toNat (stackPtr s).toNat
  zeros : Resident t.external x (List.replicate n 0)

omit [StackModel σ] [Separate σ] in
theorem Position.oneSlot (p : Position img s i n (ra :: vs)) (room : 1 ≤ n) :
    Position img s i 1 [ra] :=
  ⟨p.file,p.mapped,p.wide,p.ready,p.rip,⟨p.bank.free.fewer room,
    p.bank.used.1,p.bank.used.2.1,by trivial⟩⟩

theorem Frame.wiped (f : Frame img s t i 0x5f0 j m vs) (code : wipeCode.found img)
    (space : WritableRange s x n) (apart : x.toNat+n ≤ floor ∨ (stackPtr s).toNat ≤ x.toNat)
    (addr : gpr s 7 = x) (len : (gpr s 6).toNat = n)
    (returnable : (pcAt j).toNat < 0x100100000 := by decide) (room : 1 ≤ m := by decide) :
    ∃ u, LocalPath wipeCode t u ∧ Wiped t u x n := by
  have width := Nat.lt_of_lt_of_le returnable f.callee.wide
  have offset : (stackPtr t).toNat + 8 = (stackPtr s).toNat := f.call.rsp
  exact wipe code (f.callee.oneSlot room) width (space.move f.call.delta)
    (by omega) ((f.call.saved 7 (by decide)).trans addr) (by rw [f.call.saved 6 (by decide),len])

theorem wipeGlobal (code : wipeCode.found img)
    (before : Cursor entryCode origin s i) (keep : Stable origin s)
    (f : Frame img s t i 0x5f0 j m vs) (space : WritableRange origin x n)
    (bound : x.toNat+n ≤ floor) (addr : gpr s 7 = x) (len : (gpr s 6).toNat = n)
    (returnable : (pcAt j).toNat < 0x100100000 := by decide) (room : 1 ≤ m := by decide) :
    ∃ u, Cleared img origin u j (m+1) vs x n := by
  have a : Change origin s x.toNat (stackPtr origin).toNat := .still before.mem
  obtain ⟨u,path,post⟩ := f.wiped code (space.move a) (.inl bound) addr len returnable room
  have sp := keep.stack
  have endAt := f.caller.bank.free.low
  have top : (stackPtr t).toNat+8 = (stackPtr s).toNat := f.call.rsp
  have ch := post.change (lo := x.toNat) (hi := (stackPtr s).toNat) (by omega)
    (by omega) (Nat.le_refl _) (by omega)
  have ret : Returned t u x.toNat :=
    ⟨post.ready,post.rip,post.rsp,post.saved,by rw [f.call.one]; exact ch⟩
  have step := (f.call.delta.expand (by omega : x.toNat ≤ floor) (Nat.le_refl _)).then ch
  rw [sp] at step
  exact ⟨u,before.path.join ((walk_one f.call.single).join path.path),
    f.after (ret.byteRange space.start),(f.sp ret).trans sp,thenKept keep.saved (f.kept ret),
    a.then step,post.zeroed⟩

end Binary

end JobChannel.Broker.Linked
