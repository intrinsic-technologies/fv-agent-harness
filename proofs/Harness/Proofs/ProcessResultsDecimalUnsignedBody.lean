import Harness.Proofs.ProcessResultsDecimalBody
import Harness.Proofs.ProcessResultsDecimalUnsignedStep
import Harness.Proofs.ProcessResultsDecimalUnsignedCapacity
import Harness.Proofs.ProcessResultsDecimalUnsignedCopy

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

private theorem x1278 (h : ToolsTrace.Cursor unsignedCode origin s 0x1278) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x127c ∧ gpr t = setReg (gpr s) 1 (gpr s 5 + (-11#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x127c
    (lea_r64_effect_step 0x100001278 0x48 (by decide) 1 (.base 5 (.d8 0xf5)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001278 0x48 (by decide) 1 (.base 5 (.d8 0xf5)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)

private theorem x127c (h : ToolsTrace.Cursor unsignedCode origin s 0x127c) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x127f ∧ gpr t = setReg (gpr s) 8 (((dword s 8) ^^^ (dword s 8)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x127f
    (xor_r32_r32_rex_effect_step 0x10000127c 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000127c 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)

private theorem x127f (h : ToolsTrace.Cursor unsignedCode origin s 0x127f) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x1289 ∧ gpr t = setReg (gpr s) 9 (0xcccccccccccccccd) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1289
    (mov_r64_imm64_effect_step 0x10000127f 0x49 0xb9 (by decide) (by decide) 0xcccccccccccccccd)
    (mov_r64_imm64_effect_exact 0x10000127f 0x49 0xb9 (by decide) (by decide) 0xcccccccccccccccd)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)

private theorem x1289 (h : ToolsTrace.Cursor unsignedCode origin s 0x1289) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x1293 ∧ gpr t = setReg (gpr s) 10 (0x100000000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1293
    (mov_r64_imm64_effect_step 0x100001289 0x49 0xba (by decide) (by decide) 0x100000000)
    (mov_r64_imm64_effect_exact 0x100001289 0x49 0xba (by decide) (by decide) 0x100000000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)

private theorem x1293 (h : ToolsTrace.Cursor unsignedCode origin s 0x1293) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12a0 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12a0
    (nop_m_effect_step 0x100001293 [0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100001293 [0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem unsignedBody (liftStack : Lift) (room : ToolsShared.Room root)
    (h : Binary.Site unsignedCode s 0x1278) (old : Accum s xs)
    (arg : gpr s 7 = 0x10000c000) (bp : (gpr s 5).toNat + 16 = (stackPtr root).toNat) :
    ∃ t, Body root s t unsignedCode 0x1324 (xs ++ decimal (gpr s 6).toNat) work := by
  obtain ⟨a,pa,ga⟩ := x1278 h.tracked
  obtain ⟨b,pb,gb⟩ := x127c pa
  obtain ⟨d,pd,gd⟩ := x127f pb
  obtain ⟨e,pe,ge⟩ := x1289 pd
  obtain ⟨v,pv,gv⟩ := x1293 pe
  let n := (gpr s 6).toNat
  have small : n < 2^64 := (gpr s 6).isLt
  have input : gpr v 6 = num n := by
    rw [gv,ge,gd,gb,ga]
    change gpr s 6 = BitVec.ofNat 64 (gpr s 6).toNat
    simp
  have end_ : (gpr v 1).toNat + 27 = (stackPtr root).toNat := by
    rw [gv,ge,gd,gb,ga]
    exact endPointer room bp
  have pos := (digitsBound n small).1
  have size := (digitsBound n small).2
  have bounds := room
  unfold ToolsShared.Room at bounds
  have buf : Accum v xs := old.same pv.mem
  obtain ⟨w,res⟩ := digits unsignedIteration (by decide) (by decide)
    (i := 0) pv.toSite buf.descriptor.image small input
    (by rw [gv,ge,gd,gb,ga]; rfl) (by rw [gv,ge,gd,gb,ga]; rfl)
    (by rw [gv,ge,gd,gb,ga,BitVec.xor_self]; rfl)
    (by change 0x103ef0000 + (decimal n).length ≤ (gpr v 1).toNat; omega)
    (by change (gpr v 1).toNat ≤ _; omega)
  have start : (gpr w 1).toNat + (decimal n).length = (gpr v 1).toNat := res.ptr
  have delta : Changed v.external w.external (SpanAt (gpr w 1) (decimal n).length) := res.frame
  have mem := liftStack buf delta (by unfold SpanAt; intros; omega)
  have ptr : gpr w 7 = 0x10000c000 := by rw [res.regs 7 (by decide),gv,ge,gd,gb,ga]; exact arg
  have length : gpr w 8 = amount (decimal n).length := by
    have := res.count
    rw [Nat.zero_add] at this
    exact this
  obtain ⟨x,sel⟩ := unsignedStart res.site mem ptr
    length pos size
  obtain ⟨t,write⟩ := sel.finish unsignedCertified (by unfold work Copy.free; decide) mem ptr
    res.data (by change 0x103ef0000 ≤ (gpr w 1).toNat; omega)
    (by change (gpr w 1).toNat + (decimal n).length ≤ _; omega)
  refine ⟨t,((pv.route.join res.route).join write.route),write.site,write.buf,?_,?_⟩
  · rw [← pv.mem]
    exact (delta.widen (Q := bodyWrites root) (by
      intro j hj
      left
      unfold Spills
      unfold SpanAt at hj
      omega)).trans (write.frame.widen (fun _ hit => Or.inr hit))
  · intro j hj
    have free : ∀ j, j ∉ work → j ∉ work ∧ j ∉ unsignedLoop.scratch ∧
        j ≠ 1 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 10 := by unfold work; decide
    obtain ⟨hw,hr,hp,hc,hf,hk⟩ := free j hj
    rw [write.keep j hw,res.regs j hr,gv,ge,gd,gb,ga]
    simp only [setReg,hp,hc,hf,hk,ite_false]

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
