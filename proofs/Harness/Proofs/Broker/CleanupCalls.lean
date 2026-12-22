import Harness.Proofs.Broker.WipeFrame
import Harness.Proofs.Broker.Addresses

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

theorem wipeAt60 (f : entryCode.found img) (p : Position img s 0x60 (n+1) vs) :
    ∃ t, Frame img s t 0x60 0x5f0 0x65 n vs := by
  obtain ⟨a,pa,da⟩ := direct (c := entryCode) p f 0x5f0 0x65 0x58b
    rfl rfl rfl rfl (by decide)
  exact ⟨a,p,pa,da⟩

theorem wipeAt71 (f : entryCode.found img) (p : Position img s 0x71 (n+1) vs) :
    ∃ t, Frame img s t 0x71 0x5f0 0x76 n vs := by
  obtain ⟨a,pa,da⟩ := direct (c := entryCode) p f 0x5f0 0x76 0x57a
    rfl rfl rfl rfl (by decide)
  exact ⟨a,p,pa,da⟩

structure CleanSpace (s : X86.State σ) : Prop where
  launch : WritableRange s keyBase 73
  record : WritableRange s wireBase (2097152+26)

omit [StackModel σ] [Separate σ] in
theorem CleanSpace.move (h : CleanSpace s) (ch : Change s t lo hi) : CleanSpace t :=
  ⟨h.launch.move ch,h.record.move ch⟩

theorem eraseLaunch (p : Position img s 0x54 9 vs) (code : wipeCode.found img)
    (space : CleanSpace s) : ∃ t, Cleared img s t 0x65 9 vs keyBase 73 := by
  obtain ⟨a,ha,ea⟩ := at54 p.entry.start
  obtain ⟨b,hb,eb⟩ := at5b ha
  have k := ((Stable.start s).write ea).write eb
  obtain ⟨t,f⟩ := wipeAt60 (n := 8) p.file.entry (p.readOnly hb k.stack)
  exact wipeGlobal code hb k f space.launch (by decide) (by rw [eb,ea]; rfl)
    (by rw [eb]; rfl)

theorem eraseWire (p : Position img s 0x65 9 vs) (code : wipeCode.found img)
    (space : CleanSpace s) : ∃ t, Cleared img s t 0x76 9 vs wireBase (2097152+26) := by
  obtain ⟨a,ha,ea⟩ := at65 p.entry.start
  obtain ⟨b,hb,eb⟩ := at6c ha
  have k := ((Stable.start s).write ea).write eb
  obtain ⟨t,f⟩ := wipeAt71 (n := 8) p.file.entry (p.readOnly hb k.stack)
  exact wipeGlobal code hb k f space.record (by decide) (by rw [eb,ea]; rfl)
    (by rw [eb]; rfl)

end Binary

end JobChannel.Broker.Linked
