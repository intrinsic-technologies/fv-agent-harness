import Harness.Proofs.Controller.ReplyFields
import Harness.Proofs.Controller.ReplyTagSites
import Harness.Proofs.Controller.Frame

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

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
variable {r : ReplyHead} {ed : Edition} {cfg : Harness.Config}

instance (r : ReplyHead) : Decidable r.failure := by unfold ReplyHead.failure; infer_instance
instance (r : ReplyHead) : Decidable r.accept := by unfold ReplyHead.accept; infer_instance

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem tagSame (x y : UInt8) (h : x = y) : (x.toBitVec == y.toBitVec) = true :=
  beq_iff_eq.mpr (congrArg UInt8.toBitVec h)

theorem tagDifferent (x y : UInt8) (h : x ≠ y) : (x.toBitVec == y.toBitVec) = false :=
  beq_eq_false_iff_ne.mpr (fun e => h (UInt8.toBitVec_inj.mp e))

theorem countZero (size : gpr s 7 = word n) (small : n < 2^32) :
    (dword s 7 == 0) = decide (n = 0) := by
  rw [dword,size,shrink32 small]
  by_cases z : n = 0
  · subst n; rfl
  · have ne : word32 n ≠ 0 := by
      intro e
      have val := congrArg BitVec.toNat e
      rw [natWord32 small] at val
      exact z val
    rw [beq_eq_false_iff_ne.mpr ne,decide_eq_false z]

end

theorem isFailure (f : inputMain.found img) (p : FrameAt img s 0x164 2 vs)
    (tag : octet s 0 = r.tag.toBitVec) (size : gpr s 7 = word r.size) :
    ∃ t, Compiled.Cursor inputMain s t (if r.failure then 0x1b0 else 0x16c) ∧ gpr t = gpr s := by
  obtain ⟨a,ha,ea,test⟩ := at164 (Compiled.start (p.site f))
  obtain ⟨b,hb,eb⟩ := at166 ha
  rw [test,tag] at hb
  rw [ea] at eb
  by_cases eq : r.tag = 0x12
  · have matchTag : (r.tag.toBitVec == 0x12) = true := tagSame _ 0x12 eq
    rw [matchTag,ite_eq_right (by decide)] at hb
    obtain ⟨c,hc,ec,zero⟩ := at168 hb
    obtain ⟨t,ht,et⟩ := at16a hc
    rw [zero,countZero ((congrFun eb 7).trans size) r.small] at ht
    simp only [decide_eq_true_eq] at ht
    simp only [ReplyHead.failure,eq,true_and]
    exact ⟨t,ht,et.trans (ec.trans eb)⟩
  · have miss : (r.tag.toBitVec == 0x12) = false := tagDifferent _ 0x12 eq
    rw [miss,ite_eq_left (by decide)] at hb
    simp only [ReplyHead.failure,eq,false_and,↓reduceIte]
    exact ⟨b,hb,eb⟩

theorem validSize (f : inputMain.found img) (p : FrameAt img s 0x176 2 vs)
    (size : gpr s 7 = word r.size) :
    ∃ t, Compiled.Cursor inputMain s t (if JobChannel.fits replyMax r.size then 0x183 else 0x1b0) ∧
      Keep s t [0] := by
  obtain ⟨a,ha,ea⟩ := at176 (Compiled.start (p.site f))
  obtain ⟨b,hb,eb,test⟩ := at17c ha
  obtain ⟨t,ht,et⟩ := at181 hb
  have d : dword a 0 = (word r.size + (-0x100001#64)).setWidth 32 := by
    rw [dword,ea,size]; exact low32 _
  simp only [test,d,decide_eq_true_eq,replyBound r.small,ite_not] at ht
  refine ⟨t,ht,?_⟩
  intro j off
  rw [et,eb,ea]
  simp only [List.mem_singleton] at off
  simp only [setReg,off,↓reduceIte]

end JobChannel.Controller
