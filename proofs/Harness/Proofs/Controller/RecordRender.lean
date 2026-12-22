import Harness.Proofs.Controller.RecordReserve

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

variable [StackModel σ] [Separate σ]

theorem quoteResult (p : At img s 0x9b6 recordSP) (f : Routines img ed)
    (r : Constants s ed) (h : ResultArgs s false out) (buf : Buffer s d) :
    ∃ t, Checked img s t recordSP 0x9c9 0x9da d (Harness.escape out) := by
  have src := (InData.result h.output.fit).stable p.space (h.output.data rfl)
  obtain ⟨a,pa,ea⟩ := at9b6 (p.start f.record)
  have prev := p.read pa (by rw [ea]; rfl)
  have loc : gpr a 5 + (-44#64) = countAddr := by
    rw [ea]; change gpr s 5 + (-44#64) = _
    rw [h.bp]; rfl
  obtain ⟨b,pb,eb⟩ := at9bd pa
    (by rw [loc]; exact prev.last.space.stack.read _ _)
  have small : out.length < 2^32 := Nat.lt_of_le_of_lt h.output.fit (by decide)
  rw [loc,pa.mem,h.count,widen32 small] at eb
  have path := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = resultAddr := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 out.length := by rw [dword,eb]; exact shrink32 small
  obtain ⟨z,w⟩ := writeEscape (j := 0x9c5) path.last f (r.move path.delta)
    (invoke9c0 f.record) (unchanged buf pb.mem) arg len small (src.move path.delta)
  obtain ⟨t,pt⟩ := w.test path.last f.record check9c5
  exact ⟨t,pt.before path (((Fixed.refl s).write ea).write eb)⟩

theorem outputBytes (p : At img s 0x9a3 recordSP) (f : Routines img ed)
    (r : Constants s ed) (h : ResultArgs s mode out) (buf : Buffer s d) :
    ∃ t gap, Gap mode out gap ∧ Checked img s t recordSP 0x9c9 0x9da d gap := by
  obtain ⟨a,pa,ea,fa⟩ := at9a3 (p.start f.record)
  obtain ⟨b,pb,eb⟩ := at9a6 pa
  rw [fa,h.flag] at pb
  have prev := p.same pb (eb.trans ea)
  have regs := (Fixed.refl s).same (eb.trans ea)
  cases mode with
  | false =>
    obtain ⟨t,q⟩ := quoteResult prev.last f (r.move prev.delta) (h.keep prev.delta regs)
      (unchanged buf pb.mem)
    exact ⟨t,Harness.escape out,rfl,q.before prev regs⟩
  | true =>
    obtain ⟨t,gap,sz,q⟩ := reserveResult (out := out) prev.last f (unchanged buf pb.mem)
    exact ⟨t,gap,sz,q.before prev regs⟩

end Writing

end JobChannel.Controller
