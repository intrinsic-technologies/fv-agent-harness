import Harness.Proofs.Controller.RecordBody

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

theorem oneValue (h : ByteSource s x [ch]) : memLoad s.external x 8 = ch.toBitVec := by
  have one : memLoad s.external (bump x 0) 8 = ch.toBitVec :=
    (resident8 h.data 0 (by simp)).trans (congrArg UInt8.toBitVec rfl)
  rw [bump_zero] at one
  exact one

omit [Bindings] in
theorem nameOffset (ed : Edition) (tool : Harness.Tool) :
    let v := (word32 tool.tag.toNat).setWidth 64
    constantAt ed 0x1a70 + ((v + (v <<< 1) + 0) <<< 2) = toolAddr ed tool := by
  cases ed <;> cases tool <;> simp only [toolAddr, constantAt, Edition.isCompact, Bool.false_eq_true, ite_true, ite_false] <;> decide

variable [Separate σ] [StackModel σ]

theorem put91d (f : Routines img ed) (args : RowRefs origin idx pos seen (.call call)) :
    Piece img ed origin 0x91d 0x941 (shortName call.tool) := by
  intro s d p r delta fixed buf
  have h := args.move delta fixed
  have x : gpr s 15 + 0 = field idx 0 := by rw [plus_zero,h.row]
  obtain ⟨a,pa,ea⟩ := at91d (p.start f.record)
    (by rw [x]; exact (InData.field h.limit).read p.space)
  rw [x,h.record.code,kind] at ea
  obtain ⟨b,pb,eb⟩ := at920 pa
  obtain ⟨c,pc,ec⟩ := at924 pb
  obtain ⟨v,pv,ev⟩ := at92b pc
  have base : gpr c 1 + (gpr c 0 <<< 2) = toolAddr ed call.tool := by
    rw [ec,eb,ea]; exact nameOffset ed call.tool
  have slot : gpr v 1 + (gpr v 0 <<< 2) + 11 = bump (toolAddr ed call.tool) 11 := by
    rw [ev]; exact congrArg (fun x : Word => x+11) base
  have pv' := p.read pv (by rw [ev,ec,eb,ea]; rfl)
  have str := ((r.move pv'.delta).lengths call.tool).source
  have size : memLoad v.external (bump (toolAddr ed call.tool) 11) 8 =
      (shortName call.tool).length.toUInt8.toBitVec := oneValue str
  have bound : (shortName call.tool).length < 256 := by
    exact (show ∀ t : Harness.Tool, (shortName t).length < 256 by intro t; cases t <;> decide) _
  obtain ⟨w,pw,ew⟩ := at92f pv (by rw [slot]; simpa only [bump_zero] using str.read 0 (by simp))
  rw [slot,size,widenByte bound] at ew
  have prev := p.read pw (by rw [ew,ev,ec,eb,ea]; rfl)
  have arg : gpr w 7 = toolAddr ed call.tool := by rw [ew,ev,base,plus_zero]; rfl
  have len : dword w 6 = word32 (shortName call.tool).length := by
    rw [dword,ew]; exact shrink32 (by omega)
  obtain ⟨z,q⟩ := write (j := 0x939) prev.last f.append (invoke934 f.record)
    (unchanged buf pw.mem) arg len (by omega) ((r.move prev.delta).names call.tool).supply
  obtain ⟨t,pt⟩ := q.test prev.last f.record check939
  have keep := ((((Fixed.refl s).write ea).write eb).write ec).write ev
  exact ⟨t,pt.before prev (keep.write ew)⟩

end Writing

end JobChannel.Controller
