import Harness.Proofs.ProcessResultsDecimalBody
import Harness.Proofs.ProcessResultsDecimalMinusStep
import Harness.Proofs.ProcessResultsDecimalMinusCapacity
import Harness.Proofs.ProcessResultsDecimalMinusCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)
open ServiceElf.Http (decimal)
open ServiceElf.Buffer.Decimal (num amount)
variable {s t root origin : CPU} {xs : Bytes}

private theorem x1444 (h : ToolsTrace.Cursor minusCode origin s 0x1444) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1447 ∧ gpr t = setReg (gpr s) 6 (-(gpr s 6)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1447
    (neg_r64_effect_step 0x100001444 0x48 0xde (by decide) (by decide) (by decide))
    (neg_r64_effect_exact 0x100001444 0x48 0xde (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)

private theorem x1447 (h : ToolsTrace.Cursor minusCode origin s 0x1447) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x144b ∧ gpr t = setReg (gpr s) 9 (gpr s 5 + (-11#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x144b
    (lea_r64_effect_step 0x100001447 0x4c (by decide) 1 (.base 5 (.d8 0xf5)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001447 0x4c (by decide) 1 (.base 5 (.d8 0xf5)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)

private theorem x144b (h : ToolsTrace.Cursor minusCode origin s 0x144b) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x144e ∧ gpr t = setReg (gpr s) 10 (((dword s 10) ^^^ (dword s 10)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x144e
    (xor_r32_r32_rex_effect_step 0x10000144b 0x45 0xd2 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000144b 0x45 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)

private theorem x144e (h : ToolsTrace.Cursor minusCode origin s 0x144e) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1458 ∧ gpr t = setReg (gpr s) 11 (0xcccccccccccccccd) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1458
    (mov_r64_imm64_effect_step 0x10000144e 0x49 0xbb (by decide) (by decide) 0xcccccccccccccccd)
    (mov_r64_imm64_effect_exact 0x10000144e 0x49 0xbb (by decide) (by decide) 0xcccccccccccccccd)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 11) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl)

private theorem x1458 (h : ToolsTrace.Cursor minusCode origin s 0x1458) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1460 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1460
    (nop_m_effect_step 0x100001458 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100001458 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem minusBody (liftStack : Lift) (room : ToolsShared.Room root)
    (h : Binary.Site minusCode s 0x1444) (old : Accum s xs)
    (arg : gpr s 7 = 0x10000c000) (bp : (gpr s 5).toNat + 16 = (stackPtr root).toNat)
    (stride : gpr s 1 = 0x100000000)
    (off : gpr s 8 = word (used xs)) :
    ∃ t, Body root s t minusCode 0x14e5 (xs ++ decimal (-(gpr s 6)).toNat) signedWork := by
  obtain ⟨u,pu,gu⟩ := x1444 h.tracked
  obtain ⟨a,pa,ga⟩ := x1447 pu
  obtain ⟨b,pb,gb⟩ := x144b pa
  obtain ⟨d,pd,gd⟩ := x144e pb
  obtain ⟨v,pv,gv⟩ := x1458 pd
  let n := (-(gpr s 6)).toNat
  have small : n < 2^64 := (-(gpr s 6)).isLt
  have input : gpr v 6 = num n := by
    rw [gv,gd,gb,ga,gu]
    change -(gpr s 6) = BitVec.ofNat 64 (-(gpr s 6)).toNat
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have end_ : (gpr v 9).toNat + 27 = (stackPtr root).toNat := by
    rw [gv,gd,gb,ga,gu]
    exact endPointer room bp
  have pos := (digitsBound n small).1
  have size := (digitsBound n small).2
  have bounds := room
  unfold ToolsShared.Room at bounds
  have buf : Accum v xs := old.same pv.mem
  obtain ⟨w,res⟩ := digits minusIteration (by decide) (by decide)
    (i := 0) pv.toSite buf.descriptor.image small input
    (by rw [gv,gd,gb,ga,gu]; rfl) (by rw [gv,gd,gb,ga,gu]; exact stride)
    (by rw [gv,gd,gb,ga,gu,BitVec.xor_self]; rfl)
    (by change 0x103ef0000 + (decimal n).length ≤ (gpr v 9).toNat; omega)
    (by change (gpr v 9).toNat ≤ _; omega)
  have start : (gpr w 9).toNat + (decimal n).length = (gpr v 9).toNat := res.ptr
  have delta : Changed v.external w.external (SpanAt (gpr w 9) (decimal n).length) := res.frame
  have mem := liftStack buf delta (by unfold SpanAt; intros; omega)
  have ptr : gpr w 7 = 0x10000c000 := by rw [res.regs 7 (by decide),gv,gd,gb,ga,gu]; exact arg
  have length : gpr w 10 = amount (decimal n).length := by
    have := res.count
    rw [Nat.zero_add] at this
    exact this
  obtain ⟨x,sel⟩ := minusStart res.site mem ptr
    (by rw [res.regs 8 (by decide),gv,gd,gb,ga,gu]; exact off)
    length pos size
  obtain ⟨t,write⟩ := sel.finish minusCertified (by unfold work Copy.free; decide) mem ptr
    res.data (by change 0x103ef0000 ≤ (gpr w 9).toNat; omega)
    (by change (gpr w 9).toNat + (decimal n).length ≤ _; omega)
  refine ⟨t,((pv.route.join res.route).join write.route),write.site,write.buf,?_,?_⟩
  · rw [← pv.mem]
    exact (delta.widen (Q := bodyWrites root) (by
      intro j hj
      left
      unfold Spills
      unfold SpanAt at hj
      omega)).trans (write.frame.widen (fun _ hit => Or.inr hit))
  · intro j hj
    have free : ∀ j, j ∉ signedWork → j ∉ work ∧ j ∉ minusLoop.scratch ∧
        j ≠ 9 ∧ j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 6 := by unfold signedWork work; decide
    obtain ⟨hw,hr,hp,hc,hf,hk⟩ := free j hj
    rw [write.keep j hw,res.regs j hr,gv,gd,gb,ga,gu]
    simp only [setReg,hp,hc,hf,hk,ite_false]

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
