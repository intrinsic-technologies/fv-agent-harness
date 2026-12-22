import Harness.Proofs.Controller.ResultDecision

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
  {batch todo xs : List Harness.Item} {records : List Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing
variable {record : Harness.Record} {frame : Harness.Frame} {remaining : List Harness.Item}
variable {r : ReplyHead} {beg hst zst : X86.State σ} {first tailSignals : List Signal}

variable [StackModel σ]

theorem stopResult (p : At img s 0x3e4 driveSP) (f : Driver img ed) (old : Saved s origin)
    (ret : gpr s 2 = rc) (bad : rc = 1 ∨ rc = 2) : ∃ t, Exit img s t rc := by
  obtain ⟨a,pa,ea,fa⟩ := at3e4 (p.start f.writers.drive)
  obtain ⟨b,pb,eb⟩ := at3e6 pa
  have test : cond a 4 = false := by rw [fa,dword,ret]; rcases bad with rfl|rfl <;> rfl
  rw [test] at pb
  obtain ⟨c,pc,ec⟩ := at3e8 pb
  obtain ⟨u,pu,eu⟩ := at3eb pc
  rw [BitVec.xor_self] at ec
  have path := p.read pu (by rw [eu,ec,eb,ea]; rfl)
  have val : gpr u 2 = rc := by rw [eu,ec,eb,ea]; exact ret
  obtain ⟨t,last⟩ := stopRow (rc := rc) path.last f (old.move path.delta)
    (by rw [dword,val]; rcases bad with rfl|rfl <;> rfl) (by rw [octet,eu,ec]; rfl)
  exact ⟨t,last.prepend path.route⟩

omit [StackModel σ] in
theorem afterResultHeader (p : At img s 0x3a7 driveSP) (f : Program img ed)
    (fail : Bool) (ret : gpr s 0 = if fail then 2 else 0) :
    ∃ t, Compiled.Cursor dispatchCode s t (if fail then 0x3e4 else 0x3b0) ∧
      gpr t 4 = gpr s 4 ∧ Fixed s t ∧ gpr t 2 = 2 := by
  obtain ⟨a,pa,ea⟩ := at3a7 (p.start f.writers.drive)
  obtain ⟨b,pb,eb,fb⟩ := at3ac pa
  obtain ⟨t,pt,et⟩ := at3ae pb
  have val : gpr a 0 = if fail then 2 else 0 := by rw [ea]; exact ret
  have branch : cond b 5 = fail := by rw [fb,dword,val]; cases fail <;> rfl
  rw [branch] at pt
  exact ⟨t,pt,by rw [et,eb,ea]; rfl,(((Fixed.refl s).write ea).same eb).same et,
    by rw [et,eb,ea]; rfl⟩

theorem failResultHeader (p : At img s 0x3a7 driveSP) (f : Program img ed) (old : Saved s origin)
    (ret : gpr s 0 = 2) : ∃ t, Exit img s t 2 := by
  obtain ⟨a,pa,sp,_,rc⟩ := afterResultHeader p f true ret
  have path := p.read pa sp
  obtain ⟨t,last⟩ := stopResult path.last f.toDriver (old.move path.delta) rc (.inr rfl)
  exact ⟨t,last.prepend path.route⟩

theorem failResultBody (p : At img s 0x3e2 driveSP) (f : Program img ed) (old : Saved s origin)
    (ret : gpr s 0 = 2) : ∃ t, Exit img s t 2 := by
  obtain ⟨a,pa,ea⟩ := at3e2 (p.start f.writers.drive)
  have path := p.read pa (by rw [ea]; rfl)
  obtain ⟨t,last⟩ := stopResult (rc := 2) path.last f.toDriver (old.move path.delta)
    (by rw [ea,dword,ret]; rfl) (.inr rfl)
  exact ⟨t,last.prepend path.route⟩

end Dispatch

end JobChannel.Controller
