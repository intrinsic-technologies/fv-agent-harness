import Harness.Proofs.Controller.CommandBody
import Harness.Proofs.Controller.ResultHeaderSites
import Harness.Proofs.Controller.ResultBodySites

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

theorem Scratch.saved (m : Scratch s t) (h : Saved s origin) : Saved t origin :=
  Upper.move h m.change (by decide)

variable [StackModel σ]

theorem exitRow (p : At img s 0x438 driveSP) (f : Driver img ed) (old : Saved s origin)
    (val : (dword s 2).setWidth 64 = rc) (stop : octet s 15 = 0) :
    ∃ t, Exit img s t rc := by
  obtain ⟨a,pa,ea⟩ := at438 (p.start f.writers.drive)
  obtain ⟨b,pb,eb⟩ := at43b pa
  have path := p.read pb (by rw [eb,ea]; rfl)
  obtain ⟨t,post⟩ := finish (rc := rc) path.last f.writers f.loop (old.move path.delta)
    (by rw [dword,eb,ea]; exact (congrArg (BitVec.setWidth 64) (low32 _)).trans val) (by rw [octet,eb,ea]; exact stop)
  exact ⟨t,post.prepend path.route⟩

theorem stopRow (p : At img s 0x3f0 driveSP) (f : Driver img ed) (old : Saved s origin)
    (val : (dword s 2).setWidth 64 = rc) (stop : octet s 15 = 0) :
    ∃ t, Exit img s t rc := by
  obtain ⟨a,pa,ea,fa⟩ := at3f0 (p.start f.writers.drive)
  obtain ⟨b,pb,eb⟩ := at3f3 pa
  rw [fa,stop] at pb
  have path := p.same pb (eb.trans ea)
  obtain ⟨t,post⟩ := exitRow (rc := rc) path.last f (old.move path.delta)
    (by rw [dword,eb,ea]; exact val) (by rw [octet,eb,ea]; exact stop)
  exact ⟨t,post.prepend path.route⟩

omit [StackModel σ] in
theorem afterWrite (p : At img s 0x38a driveSP) (f : Driver img ed)
    (fail : Bool) (ret : gpr s 0 = if fail then 2 else 0) (code : gpr s 2 = 2) :
    ∃ t, At img t (if fail then 0x3f0 else 0x391) driveSP ∧ CheckedTravel s t ∧
      t.external = s.external ∧ gpr t = setReg (gpr s) 15 0 ∧ gpr t 2 = 2 := by
  obtain ⟨a,pa,ea⟩ := at38a (p.start f.writers.drive)
  obtain ⟨b,pb,eb,fb⟩ := at38d pa
  obtain ⟨t,pt,et⟩ := at38f pb
  have branch : cond b 5 = fail := by
    rw [fb,dword,ea]
    change (!(dword s 0 == 0)) = fail
    rw [dword,ret]; cases fail <;> decide
  rw [branch] at pt
  rw [BitVec.xor_self] at ea
  have path := p.read pt (by rw [et,eb,ea]; rfl)
  exact ⟨t,path.last,path.route,pt.mem,et.trans (eb.trans ea),by rw [et,eb,ea]; exact code⟩

theorem writeFail (p : At img s 0x38a driveSP) (f : Driver img ed) (old : Saved s origin)
    (ret : gpr s 0 = 2) (code : gpr s 2 = 2) : ∃ t, Exit img s t 2 := by
  obtain ⟨a,pa,path,mem,ea,ca⟩ := afterWrite p f true ret code
  obtain ⟨t,post⟩ := stopRow (rc := 2) pa f ((Scratch.still mem).saved old)
    (by rw [dword,ca]; rfl) (by rw [octet,ea]; rfl)
  exact ⟨t,post.prepend path⟩

end Dispatch

end JobChannel.Controller
