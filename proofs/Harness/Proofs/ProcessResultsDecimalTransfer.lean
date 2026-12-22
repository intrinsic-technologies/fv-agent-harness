import Harness.Proofs.ProcessResultsDecimalAppend

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)

variable {b : Copy} {s t a v : CPU} {xs bs : Bytes} {src : Word} {pc : Nat}

def work : List Reg := [0,1,2,6,8,9,10,11]

structure Start (b : Copy) (s a : CPU) (xs bs : Bytes) : Prop where
  route : ToolsTrace.LocalPath b.code s a
  mark : Marked s a xs bs
  site : Binary.Site b.code a (if (clipped xs bs).length = 0 then b.done else b.head)
  count : gpr a b.count = word (clipped xs bs).length
  keep : Keep s a work
  args : 0 < (clipped xs bs).length → gpr a b.src = gpr s b.src ∧
    gpr a b.dst = dest xs ∧ gpr a b.index = 0

structure Written (c : Region) (pc : Nat) (s t : CPU) (out : Bytes) : Prop where
  route : ToolsTrace.LocalPath c s t
  site : Binary.Site c t pc
  buf : Accum t out
  frame : Changed s.external t.external updates
  keep : Keep s t work

private theorem transfer (cert : Certified b) (h : Start b s a xs bs)
    (old : Accum s xs) (data : Resident s.external (gpr s b.src) bs)
    (lo : 0x103ef0000 ≤ (gpr s b.src).toNat)
    (hi : (gpr s b.src).toNat + bs.length ≤ 0x103ff0000) :
    ∃ v, Copied b a v (dest xs) (clipped xs bs) := by
  have site := h.site
  by_cases empty : (clipped xs bs).length = 0
  · rw [ite_eq_left empty] at site
    have nil := List.length_eq_zero_iff.mp empty
    exact ⟨a,.nil _,site,by rw [nil]; exact Resident.nil,.refl,fun _ _ _ => rfl⟩
  · rw [ite_eq_right empty] at site
    have pos : 0 < (clipped xs bs).length := by omega
    have d := dest_nat xs
    have f : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    have sat := saturation xs bs
    have limit := maxUsed (xs ++ bs)
    have size := length_eq xs bs
    obtain ⟨read,write,index⟩ := h.args pos
    have bytes := h.mark.frame.bytes data (by omega) (by unfold SpanAt; intros; omega)
    exact Inputs.copy (src := gpr s b.src) cert
      ⟨h.mark.frame.live old.descriptor.image,bytes.take (16384 - used xs),
        .inr (by omega),.inl (by omega),by omega,.inl (by omega),read,write,h.count⟩
      site index pos

theorem Start.finish (cert : Certified b) (scratch : ∀ j, j ∉ work → b.free j)
    (h : Start b s a xs bs) (old : Accum s xs) (ptr : gpr s 7 = 0x10000c000)
    (data : Resident s.external (gpr s b.src) bs)
    (lo : 0x103ef0000 ≤ (gpr s b.src).toNat)
    (hi : (gpr s b.src).toNat + bs.length ≤ 0x103ff0000) :
    ∃ t, Written b.code b.next s t (xs ++ bs) := by
  obtain ⟨v,copy⟩ := transfer cert h old data lo hi
  have arg : gpr v 7 = 0x10000c000 := by
    rw [copy.keep _ cert.arg.1 cert.arg.2,h.keep 7 (by unfold work; decide),ptr]
  have mem := copy.change.live (h.mark.frame.live old.descriptor.image)
  obtain ⟨t,w⟩ := cert.increment copy.finish mem arg
  have total : memLoad v.external 0x10000c008 64 + gpr v b.count =
      word (used (xs ++ bs)) := by
    rw [copy.keep _ cert.count.1 cert.count.2,h.count,h.mark.currentCount old copy.change,
      ← saturation]
    exact (BitVec.ofNat_add ..).symm
  rw [total] at w
  obtain ⟨buf,frame⟩ := complete old h.mark copy.change copy.buffer w
  refine ⟨t,(h.route.join copy.path).join (w.path copy.finish.tracked cert.range),
    ⟨w.ready,w.rip,wide,buf.descriptor.image.code cert.found⟩,buf,frame,?_⟩
  intro j hj
  rw [w.regs,copy.keep j (scratch j hj).1 (scratch j hj).2,h.keep j hj]

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
