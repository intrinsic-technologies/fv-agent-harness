import Harness.Proofs.Broker.Stack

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

def endText : Nat := 0x100003000

structure BinaryFile (img : ByteArray) : Prop where
  image : EntryImage img
  small : fileSize img ≤ 0x3000
  entry : entryCode.found img
  size : lengthCode.found img
  loop : installed img

instance (img : ByteArray) : Decidable (BinaryFile img) :=
  decidable_of_iff (EntryImage img ∧ fileSize img ≤ 0x3000 ∧ entryCode.found img ∧
    lengthCode.found img ∧ installed img)
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun f => ⟨f.image,f.small,f.entry,f.size,f.loop⟩⟩

variable [DataModel σ] {img : ByteArray} {v : Word} {vs : List Word} {i j n lo hi : Nat}

structure Position (img : ByteArray) (s : X86.State σ) (i n : Nat)
    (vs : List Word) : Prop where
  file : BinaryFile img
  mapped : Mapped img s
  wide : 0x100100000 ≤ memoryLimit σ
  ready : ReadyToStep s
  rip : s.RIP = pcAt i
  bank : Bank s n vs

def driveCode : Region := ⟨0x50a,image⟩

theorem Position.site {c : Region} (p : Position img s i n vs) (slice : c.found img) :
    Site c s i := found p.file.image p.mapped slice p.ready p.rip p.wide

theorem Position.entry (p : Position img s i n vs) : Site entryCode s i :=
  p.site p.file.entry

theorem Position.drive (p : Position img s i n vs) : Site driveCode s i :=
  p.site p.file.loop

theorem Position.readOnly {c : Region} (p : Position img s i n vs)
    (h : Cursor c s t j) (sp : stackPtr t = stackPtr s) :
    Position img t j n vs := by
  refine ⟨p.file,?_,p.wide,h.ready,h.rip,p.bank.same sp h.mem⟩
  intro k hk
  rw [h.mem]
  exact p.mapped k hk

variable [Separate σ]

theorem BinaryFile.next (f : BinaryFile img) (mapped : Mapped img s)
    (ch : Change s t lo hi) (cut : endText ≤ lo) : Mapped img t := by
  apply (ch.expand (a := endText) (b := hi) cut (Nat.le_refl _)).mapped mapped _ (by decide)
  have off := f.image.2.2.2.2.1
  rw [off]
  have small := f.small
  change 0x100000000 + fileSize img ≤ 0x100003000
  omega

theorem Position.restore (p : Position img s i n vs) (ch : Change s t lo hi)
    (cut : endText ≤ lo) (bound : hi ≤ (stackPtr s).toNat)
    (ok : ReadyToStep t) (ip : t.RIP = pcAt j) (sp : stackPtr t = stackPtr s) :
    Position img t j n vs :=
  ⟨p.file,p.file.next p.mapped ch cut,p.wide,ok,ip,p.bank.next sp ch bound⟩

theorem saved_change (b : Bank s (n+1) vs) (m : t.external = memStore s.external (pushAddr s) v) :
    Change s t floor (stackPtr s).toNat := by
  have lo : floor+8 ≤ (stackPtr s).toNat := b.free.1
  have pos : (8 : Word) ≤ stackPtr s := by
    change 8 ≤ (stackPtr s).toNat
    omega
  have eq : (pushAddr s).toNat = (stackPtr s).toNat-8 := BitVec.toNat_sub_of_le pos
  have lim := (stackPtr s).isLt
  apply (store m (by change (pushAddr s).toNat + 8 ≤ 2^64;omega)).expand
  · omega
  · change (pushAddr s).toNat + 8 ≤ _
    omega

theorem Bank.push (b : Bank s (n+1) vs) (m : t.external = memStore s.external (pushAddr s) v)
    (sp : stackPtr t = pushAddr s) (atSlot : memLoad t.external (pushAddr s) 64 = v) :
    Bank t n (v::vs) := by
  have ch := saved_change b m
  have add : pushAddr s + 8 = stackPtr s := BitVec.sub_add_cancel _ _
  refine ⟨by rw [sp]; exact b.free.2.2.2.move ch,?_⟩
  rw [sp,Upper,add]
  exact ⟨ch.read b.free.2.2.1,atSlot,b.used.move ch (Nat.le_refl _)⟩

end Binary

end JobChannel.Broker.Linked
