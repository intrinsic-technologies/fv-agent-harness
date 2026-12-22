import Harness.Proofs.Controller.RecordTables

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
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes} {l : Label}

open Parsing

structure IdRefs (s : X86.State σ) (k : Nat) (raw : Bytes) : Prop where
  key : KeyAt s k raw
  len : gpr s 3 = idByte k 0
  ptr : gpr s 12 = idByte k 1

variable [Separate σ] [StackModel σ]

theorem put8f1 (f : Routines img ed) (args : IdRefs origin k raw) :
    Piece img ed origin 0x8f1 0x904 raw := by
  intro s d p r delta fixed buf
  have h := keyMove delta args.key
  have bound : raw.length ≤ 64 := h.fits.2
  have src := idInput p.space h
  have x : gpr s 3 + 0 = idByte k 0 := by rw [plus_zero,fixed 3 (by decide),args.len]
  obtain ⟨a,pa,ea⟩ := at8f1 (p.start f.record)
    (by rw [x]; exact (idPort p.space h.limit (by decide)).1)
  rw [x,h.length,widenByte (by omega)] at ea
  obtain ⟨b,pb,eb⟩ := at8f4 pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = idByte k 1 := by
    rw [eb,ea]; exact (fixed 12 (by decide)).trans args.ptr
  have len : dword b 6 = word32 raw.length := by rw [dword,eb,ea]; exact shrink32 (by omega)
  obtain ⟨z,w⟩ := write (j := 0x8fc) prev.last f.append (invoke8f7 f.record)
    (unchanged buf pb.mem) arg len (by omega) (src.move prev.delta).supply
  obtain ⟨t,pt⟩ := w.test prev.last f.record check8fc
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

theorem put97f (f : Routines img ed) (args : IdRefs origin k raw) :
    Piece img ed origin 0x97f 0x98e raw := by
  intro s d p r delta fixed buf
  have h := keyMove delta args.key
  have bound : raw.length ≤ 64 := h.fits.2
  have src := idInput p.space h
  have x : gpr s 3 + 0 = idByte k 0 := by rw [plus_zero,fixed 3 (by decide),args.len]
  obtain ⟨a,pa,ea⟩ := at97f (p.start f.record)
    (by rw [x]; exact (idPort p.space h.limit (by decide)).1)
  rw [x,h.length,widenByte (by omega)] at ea
  obtain ⟨b,pb,eb⟩ := at982 pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = idByte k 1 := by
    rw [eb,ea]; exact (fixed 12 (by decide)).trans args.ptr
  have len : dword b 6 = word32 raw.length := by rw [dword,eb,ea]; exact shrink32 (by omega)
  obtain ⟨z,w⟩ := write (j := 0x98a) prev.last f.append (invoke985 f.record)
    (unchanged buf pb.mem) arg len (by omega) (src.move prev.delta).supply
  obtain ⟨t,pt⟩ := w.test prev.last f.record check98a
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

end Writing

end JobChannel.Controller
