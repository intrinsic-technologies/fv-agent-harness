import Harness.Proofs.ProcessResultsDecimalBody
import Harness.Proofs.ProcessResultsDecimalSignedStep
import Harness.Proofs.ProcessResultsDecimalSignedCapacity
import Harness.Proofs.ProcessResultsDecimalSignedCopy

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

private theorem x134c (h : ToolsTrace.Cursor signedCode origin s 0x134c) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1350 ∧ gpr t = setReg (gpr s) 8 (gpr s 5 + (-11#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1350
    (lea_r64_effect_step 0x10000134c 0x4c (by decide) 0 (.base 5 (.d8 0xf5)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000134c 0x4c (by decide) 0 (.base 5 (.d8 0xf5)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)

private theorem x1350 (h : ToolsTrace.Cursor signedCode origin s 0x1350) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1353 ∧ gpr t = setReg (gpr s) 9 (((dword s 9) ^^^ (dword s 9)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1353
    (xor_r32_r32_rex_effect_step 0x100001350 0x45 0xc9 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001350 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl)

private theorem x1353 (h : ToolsTrace.Cursor signedCode origin s 0x1353) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x135d ∧ gpr t = setReg (gpr s) 10 (0xcccccccccccccccd) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x135d
    (mov_r64_imm64_effect_step 0x100001353 0x49 0xba (by decide) (by decide) 0xcccccccccccccccd)
    (mov_r64_imm64_effect_exact 0x100001353 0x49 0xba (by decide) (by decide) 0xcccccccccccccccd)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)

private theorem x135d (h : ToolsTrace.Cursor signedCode origin s 0x135d) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1360 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1360
    (nop_m_effect_step 0x10000135d [] (by decide) (by decide) (.base 0 .none) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x10000135d [] (by decide) (by decide) (.base 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem signedBody (liftStack : Lift) (room : ToolsShared.Room root)
    (h : Binary.Site signedCode s 0x134c) (old : Accum s xs)
    (arg : gpr s 7 = 0x10000c000) (bp : (gpr s 5).toNat + 16 = (stackPtr root).toNat)
    (stride : gpr s 1 = 0x100000000) :
    ∃ t, Body root s t signedCode 0x13e4 (xs ++ decimal (gpr s 6).toNat) work := by
  obtain ⟨a,pa,ga⟩ := x134c h.tracked
  obtain ⟨b,pb,gb⟩ := x1350 pa
  obtain ⟨d,pd,gd⟩ := x1353 pb
  obtain ⟨v,pv,gv⟩ := x135d pd
  let n := (gpr s 6).toNat
  have small : n < 2^64 := (gpr s 6).isLt
  have input : gpr v 6 = num n := by
    rw [gv,gd,gb,ga]
    change gpr s 6 = BitVec.ofNat 64 (gpr s 6).toNat
    simp
  have end_ : (gpr v 8).toNat + 27 = (stackPtr root).toNat := by
    rw [gv,gd,gb,ga]
    exact endPointer room bp
  have pos := (digitsBound n small).1
  have size := (digitsBound n small).2
  have bounds := room
  unfold ToolsShared.Room at bounds
  have buf : Accum v xs := old.same pv.mem
  obtain ⟨w,res⟩ := digits signedIteration (by decide) (by decide)
    (i := 0) pv.toSite buf.descriptor.image small input
    (by rw [gv,gd,gb,ga]; rfl) (by rw [gv,gd,gb,ga]; exact stride)
    (by rw [gv,gd,gb,ga,BitVec.xor_self]; rfl)
    (by change 0x103ef0000 + (decimal n).length ≤ (gpr v 8).toNat; omega)
    (by change (gpr v 8).toNat ≤ _; omega)
  have start : (gpr w 8).toNat + (decimal n).length = (gpr v 8).toNat := res.ptr
  have delta : Changed v.external w.external (SpanAt (gpr w 8) (decimal n).length) := res.frame
  have mem := liftStack buf delta (by unfold SpanAt; intros; omega)
  have ptr : gpr w 7 = 0x10000c000 := by rw [res.regs 7 (by decide),gv,gd,gb,ga]; exact arg
  have length : gpr w 9 = amount (decimal n).length := by
    have := res.count
    rw [Nat.zero_add] at this
    exact this
  obtain ⟨x,sel⟩ := signedStart res.site mem ptr
    length pos size
  obtain ⟨t,write⟩ := sel.finish signedCertified (by unfold work Copy.free; decide) mem ptr
    res.data (by change 0x103ef0000 ≤ (gpr w 8).toNat; omega)
    (by change (gpr w 8).toNat + (decimal n).length ≤ _; omega)
  refine ⟨t,((pv.route.join res.route).join write.route),write.site,write.buf,?_,?_⟩
  · rw [← pv.mem]
    exact (delta.widen (Q := bodyWrites root) (by
      intro j hj
      left
      unfold Spills
      unfold SpanAt at hj
      omega)).trans (write.frame.widen (fun _ hit => Or.inr hit))
  · intro j hj
    have free : ∀ j, j ∉ work → j ∉ work ∧ j ∉ signedLoop.scratch ∧
        j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 10 := by unfold work; decide
    obtain ⟨hw,hr,hp,hc,hf⟩ := free j hj
    rw [write.keep j hw,res.regs j hr,gv,gd,gb,ga]
    simp only [setReg,hp,hc,hf,ite_false]

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
