import Harness.Proofs.Controller.PlanExit
import Harness.Proofs.Controller.ReplyBodySites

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

namespace Dispatch
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes}
variable {cnt turn before current num : Nat} {args extra prior history : Bytes}
  {batch todo xs : List Harness.Item} {records : List Harness.Record} {entry : Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing

structure Driver (img : ByteArray) (ed : Edition) : Prop where
  writers : Routines img ed
  loop : prefixCode.found img
  input : inputMain.found img

variable [StackModel σ]

theorem limitExit (p : At img s 0x70 driveSP) (f : Driver img ed) (old : Saved s origin) :
    ∃ t, Exit img s t 3 := by
  obtain ⟨a,pa,ea⟩ := at70 (p.start f.loop)
  obtain ⟨b,pb,eb⟩ := at73 pa
  rw [BitVec.xor_self] at ea
  have prev := p.read pb (by rw [eb,ea]; rfl)
  obtain ⟨t,x⟩ := finish (rc := 3) prev.last f.writers f.loop (old.move prev.delta)
    (by rw [dword,eb]; rfl) (by rw [octet,eb,ea]; rfl)
  exact ⟨t,x.prepend prev.route⟩

theorem stopInput (p : At img s 0x1b9 driveSP) (f : Driver img ed) (old : Saved s origin)
    (v : (dword s 13).setWidth 64 = rc) : ∃ t, Exit img s t rc := by
  obtain ⟨a,pa,ea⟩ := at1b9 (p.start f.input)
  obtain ⟨b,pb,eb⟩ := at1bc pa
  rw [BitVec.xor_self] at ea
  have prev := p.read pb (by rw [eb,ea]; rfl)
  obtain ⟨t,x⟩ := finish (rc := rc) prev.last f.writers f.loop (old.move prev.delta)
    (by rw [dword,eb,ea]; exact v) (by rw [octet,eb,ea]; rfl)
  exact ⟨t,x.prepend prev.route⟩

theorem earlyExit (p : At img s 0x1cb driveSP) (f : Driver img ed) (old : Saved s origin)
    (v : (dword s 0).setWidth 64 = rc) : ∃ t, Exit img s t rc := by
  obtain ⟨a,pa,ea⟩ := at1cb (p.start f.writers.drive)
  obtain ⟨b,pb,eb⟩ := at1ce pa
  obtain ⟨c,pc,ec⟩ := at1d1 pb
  rw [BitVec.xor_self] at eb
  have prev := p.read pc (by rw [ec,eb,ea]; rfl)
  have val : (dword c 13).setWidth 64 = rc := by
    rw [dword,ec,eb,ea]
    change (((dword s 0).setWidth 64).setWidth 32).setWidth 64 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
    exact v
  obtain ⟨t,x⟩ := finish prev.last f.writers f.loop (old.move prev.delta) val
    (by rw [octet,ec,eb,ea]; rfl)
  exact ⟨t,x.prepend prev.route⟩

end Dispatch

end JobChannel.Controller
