import Kernel.Proofs.RoleLoaderValidateSlot
import Kernel.Proofs.ProcRecoveryBytes
import Kernel.Proofs.ProcRecoveryElf
import Kernel.Proofs.ProcRecoveryStaged
import Kernel.Proofs.ProcRecoveryPresent
import Kernel.Proofs.ProcRecoveryPreserve
import Kernel.Proofs.ProcRecoveryValidateCopy
import Kernel.Proofs.ProcRecoveryValidateBoot
import Kernel.Proofs.ProcRecoveryScanStartSites
import Kernel.Proofs.ProcRecoveryScanStart
import Kernel.Proofs.ProcRecoveryScanFields
import Kernel.Proofs.ProcRecoveryCheckSites
import Kernel.Proofs.ProcRecoveryCheckFrame
import Kernel.Proofs.ProcRecoveryScanAcc
import Kernel.Proofs.ProcRecoveryScanLoadSites
import Kernel.Proofs.ProcRecoveryCheckBlocks
import Kernel.Proofs.ProcRecoveryCheckCalls
import Kernel.Proofs.ProcRecoveryScanCall
import Kernel.Proofs.ProcRecoveryCheckScan
import Kernel.Proofs.ProcRecoveryCheck
import Kernel.Proofs.ProcRecoveryScanChecked
import Kernel.Proofs.ProcRecoveryScanExitSites
import Kernel.Proofs.ProcRecoveryScanAdvance
import Kernel.Proofs.ProcRecoveryScanReload
import Kernel.Proofs.ProcRecoveryScanMark
import Kernel.Proofs.ProcRecoveryScanFold
import Kernel.Proofs.ProcRecoveryScanDispatch
import Kernel.Proofs.ProcRecoveryScanBranches
import Kernel.Proofs.ProcRecoveryScanStep
import Kernel.Proofs.ProcRecoveryScanLoop
import Kernel.Proofs.ProcRecoveryScanBoot
import Kernel.Proofs.ProcRecoveryScanGeneric
import Kernel.Proofs.ProcRecoveryScanRun
import Kernel.Proofs.ProcRecoveryScanExact
import Kernel.Proofs.ProcRecoveryScanDecision
import Kernel.Proofs.ProcRecoveryScanStagedTable
import Kernel.Proofs.ProcRecoveryScanWrite
import Kernel.Proofs.ProcRecoveryValidateFinish
import Kernel.Proofs.ProcRecoveryValidateGeneric
import Kernel.Proofs.SlotModelReuse
import Kernel.Proofs.SlotStackCert

namespace Kernel.Proofs.Direct.SlotModel

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
slot_rule ProcRecovery.FileBytes.sub
slot_rule ProcRecovery.FileBytes.read32
slot_rule ProcRecovery.FileBytes.read64
slot_rule ProcRecovery.headerAccepted_iff
slot_rule ProcRecovery.HeaderAccepted.segment_end
slot_rule ProcRecovery.TableBytes.atIndex
slot_rule ProcRecovery.TableBytes.fields
slot_rule ProcRecovery.TableBytes.valid
slot_rule ProcRecovery.header_frame
slot_rule ProcRecovery.row_frame
slot_rule ProcRecovery.table_frame
slot_rule ProcRecovery.validated_frame
slot_rule ProcRecovery.size_frame
slot_rule ProcRecovery.Validate.Caller.frame
slot_rule ProcRecovery.Validate.Caller.restore
slot_rule ProcRecovery.Scan.ip206040
slot_rule ProcRecovery.Scan.ip206048
slot_rule ProcRecovery.Scan.ip20604c
slot_rule ProcRecovery.Scan.ip206052
slot_rule ProcRecovery.Scan.ip206054
slot_rule ProcRecovery.Scan.ip206058
slot_rule ProcRecovery.Scan.ip206060
slot_rule ProcRecovery.Scan.ip206066
slot_rule ProcRecovery.Scan.ip20606c
slot_rule ProcRecovery.Scan.ip206072
slot_rule ProcRecovery.Scan.ip206074
slot_rule ProcRecovery.Scan.ip206078
slot_rule ProcRecovery.Scan.ip20607f
slot_rule ProcRecovery.Scan.ip206082
slot_rule ProcRecovery.Scan.ip206086
slot_rule ProcRecovery.Scan.ip20608a
slot_rule ProcRecovery.Scan.ip20608e
slot_rule ProcRecovery.Scan.ip206092
slot_rule ProcRecovery.Scan.ip206094
slot_rule ProcRecovery.Scan.ip206097
slot_rule ProcRecovery.Scan.ip20609a
slot_rule ProcRecovery.Scan.ip20609c
slot_rule ProcRecovery.Scan.ip2060a1
slot_rule ProcRecovery.Scan.ip2060a6
slot_rule ProcRecovery.Scan.ip2060ab
slot_rule ProcRecovery.Scan.ip2060ae
slot_rule ProcRecovery.Scan.tested
slot_rule ProcRecovery.Scan.test
slot_rule ProcRecovery.Scan.counters
slot_rule ProcRecovery.Scan.locals
slot_rule ProcRecovery.Scan.start
slot_rule ProcRecovery.Scan.dword_at
slot_rule ProcRecovery.Scan.Values.low
slot_rule ProcRecovery.Scan.Fixed.frame
slot_rule ProcRecovery.Scan.Values.frame
slot_rule ProcRecovery.Scan.scratch_frame
slot_rule ProcRecovery.Check.ip206250
slot_rule ProcRecovery.Check.ip206251
slot_rule ProcRecovery.Check.ip206254
slot_rule ProcRecovery.Check.ip206258
slot_rule ProcRecovery.Check.ip20625c
slot_rule ProcRecovery.Check.ip206263
slot_rule ProcRecovery.Check.ip206266
slot_rule ProcRecovery.Check.ip206268
slot_rule ProcRecovery.Check.ip20626b
slot_rule ProcRecovery.Check.ip206271
slot_rule ProcRecovery.Check.ip206273
slot_rule ProcRecovery.Check.ip206276
slot_rule ProcRecovery.Check.ip206278
slot_rule ProcRecovery.Check.ip20627c
slot_rule ProcRecovery.Check.ip206286
slot_rule ProcRecovery.Check.ip206289
slot_rule ProcRecovery.Check.ip206290
slot_rule ProcRecovery.Check.ip206292
slot_rule ProcRecovery.Check.ip20629f
slot_rule ProcRecovery.Check.ip2062a2
slot_rule ProcRecovery.Check.ip2062a4
slot_rule ProcRecovery.Check.ip2062a7
slot_rule ProcRecovery.Check.ip2062aa
slot_rule ProcRecovery.Check.ip2062ac
slot_rule ProcRecovery.Check.ip2062ad
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Check (Active Address AtLimit Caller Exit Post Sizes big cost early empty endVal kept offsetBad outside overflow pushed returned scanCost scratch shortFile tailCost target valid)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s ph size : Addr} {x y z : View} {ok : Bool}
theorem Caller.stack (h : Direct.ProcRecovery.Check.Caller s ph size x) : Inside Workspace s 40 := by
  have := h.low
  have := h.high
  exact ⟨by omega,by omega,fun p lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Check (Active Address AtLimit Caller Exit Post Sizes big cost early empty endVal kept offsetBad outside overflow pushed returned scanCost scratch shortFile tailCost target valid)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s ph size : Addr} {x y z : View} {ok : Bool}
theorem Caller.saved (h : Direct.ProcRecovery.Check.Caller s ph size x) : Inside Workspace s 8 :=
  ⟨by have := h.high; omega,(SlotModel.ProcRecovery.Check.Caller.stack h).2.1,fun p lo hi => (SlotModel.ProcRecovery.Check.Caller.stack h).2.2 p lo (by omega)⟩

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Check (Active Address AtLimit Caller Exit Post Sizes big cost early empty endVal kept offsetBad outside overflow pushed returned scanCost scratch shortFile tailCost target valid)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s ph size : Addr} {x y z : View} {ok : Bool}
theorem Caller.field (h : Direct.ProcRecovery.Check.Caller s ph size x) (d : Nat) (fit : d ≤ 48) :
    Inside Inputs (ph + bump d) 8 ∧ Separate s 8 (ph + bump d) 8 := by
  have := h.first
  have := h.last
  have := h.low
  have := h.high
  have pos : (ph + bump d).toNat = ph.toNat + d := addr_sum _ _ (by omega)
  refine ⟨⟨by omega,by omega,fun p lo hi => .inl (.inl ⟨by omega,by omega⟩)⟩,?_⟩
  unfold Separate
  omega

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Check.Caller.read
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Check (Active Address AtLimit Caller Exit Post Sizes big cost early empty endVal kept offsetBad outside overflow pushed returned scanCost scratch shortFile tailCost target valid)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s ph size : Addr} {x y z : View} {ok : Bool}
theorem restore (h : Direct.ProcRecovery.Check.Caller s ph size x)
    (a : Direct.ProcRecovery.Check.Exit s ph x ok y) :
    Cert 2 y (Direct.ProcRecovery.Check.Post s ph x ok) := by
  obtain ⟨old,get⟩ := h.savedWords ok
  rw [← a.mem] at old get
  have top : Inside Inputs s 8 :=
    (SlotModel.ProcRecovery.Check.Caller.saved h).mono fun _ => Workspace.input
  have next : Inside Inputs (s + 8) 8 :=
    ((SlotModel.ProcRecovery.Check.Caller.stack h).sub 8 8 (by decide)).mono fun _ => Workspace.input
  apply Cert.atPc a.pc
  (refine Cert.issue ip2062ac ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_normalize; done)
   all_goals try direct_normalize)
  · rw [a.sp]; exact top
  refine Cert.retTo ip2062ad 0x2060cc (by decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,a.sp] using next
  · simpa [View.sp,View.reg,a.sp] using get
  apply Cert.done
  refine ⟨rfl,?_,?_,a.mem,?_⟩
  · simp [View.put,View.sp,View.reg,a.sp,BitVec.add_assoc]
  · intro j hj keep
    simp at keep
    obtain ⟨na,nc,sp,si,di,r8⟩ := keep
    by_cases bp : j = 5
    · subst j
      simp [View.put,a.sp,old]
    · simp [View.put,Ne.symm sp,Ne.symm bp]
      exact a.regs j hj (by simp [Direct.ProcRecovery.Check.scratch,na,nc,sp,bp,si,di,r8])
  · simpa [View.put] using a.val

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check
namespace Kernel.Proofs.Direct.SlotModel
slot_rule ProcRecovery.Check.reject
slot_rule ProcRecovery.Check.accept
slot_rule ProcRecovery.Scan.cover_value
slot_rule ProcRecovery.Scan.higher_value
slot_rule ProcRecovery.Scan.higher_nat
slot_rule ProcRecovery.Scan.Acc.Bounds.skip
slot_rule ProcRecovery.Scan.Acc.Bounds.update
slot_rule ProcRecovery.Scan.Acc.Bounds.success
slot_rule ProcRecovery.Scan.ip2060b0
slot_rule ProcRecovery.Scan.ip2060b4
slot_rule ProcRecovery.Scan.ip2060bc
slot_rule ProcRecovery.Scan.ip2060c0
slot_rule ProcRecovery.Scan.ip2060c3
slot_rule ProcRecovery.Scan.ip2060c7
slot_rule ProcRecovery.Scan.ip2060cc
slot_rule ProcRecovery.Scan.ip2060d1
slot_rule ProcRecovery.Scan.ip2060d4
slot_rule ProcRecovery.Scan.ip2060d6
slot_rule ProcRecovery.Scan.ip2060db
slot_rule ProcRecovery.Scan.ip2060e0
slot_rule ProcRecovery.Scan.ip2060e4
slot_rule ProcRecovery.Scan.ip2060e8
slot_rule ProcRecovery.Scan.ip2060eb
slot_rule ProcRecovery.Scan.ip2060ef
slot_rule ProcRecovery.Scan.ip2060f1
slot_rule ProcRecovery.Scan.ip2060f7
slot_rule ProcRecovery.Scan.ip2060fb
slot_rule ProcRecovery.Scan.ip2060fe
slot_rule ProcRecovery.Scan.ip206101
slot_rule ProcRecovery.Scan.ip206105
slot_rule ProcRecovery.Scan.ip206109
slot_rule ProcRecovery.Scan.ip20610c
slot_rule ProcRecovery.Scan.ip206110
slot_rule ProcRecovery.Scan.ip206114
slot_rule ProcRecovery.Scan.ip206117
slot_rule ProcRecovery.Scan.ip206119
slot_rule ProcRecovery.Scan.ip20611c
slot_rule ProcRecovery.Scan.ip206120
slot_rule ProcRecovery.Scan.ip206124
slot_rule ProcRecovery.Scan.ip206128
slot_rule ProcRecovery.Check.valid_iff
slot_rule ProcRecovery.Check.start
slot_rule ProcRecovery.Check.testSize
slot_rule ProcRecovery.Check.fileBound
slot_rule ProcRecovery.Check.addressBound
slot_rule ProcRecovery.Check.setLimit
slot_rule ProcRecovery.Check.endBound
slot_rule ProcRecovery.Check.Caller.atRow
slot_rule ProcRecovery.Check.Post.frame
slot_rule ProcRecovery.Check.Post.success
slot_rule ProcRecovery.Scan.Called.frame
slot_rule ProcRecovery.Scan.Called.dil
slot_rule ProcRecovery.Scan.setup
slot_rule ProcRecovery.Scan.segmentArgs
slot_rule ProcRecovery.Scan.segment
slot_rule ProcRecovery.Check.ip20626d
slot_rule ProcRecovery.Check.offsetBound
slot_rule ProcRecovery.Check.valid_eq
slot_rule ProcRecovery.Check.scan
slot_rule ProcRecovery.Check.ip20629c
slot_rule ProcRecovery.Check.remaining
slot_rule ProcRecovery.Check.finish
slot_rule ProcRecovery.Check.run
slot_rule ProcRecovery.Check.accepted
slot_rule ProcRecovery.Scan.Called.scratch
slot_rule ProcRecovery.Scan.Called.valid
slot_rule ProcRecovery.Scan.Called.returned
slot_rule ProcRecovery.Scan.accepted
slot_rule ProcRecovery.Scan.checkRow
slot_rule ProcRecovery.Scan.ip20612c
slot_rule ProcRecovery.Scan.ip20612f
slot_rule ProcRecovery.Scan.ip206131
slot_rule ProcRecovery.Scan.ip206134
slot_rule ProcRecovery.Scan.ip206138
slot_rule ProcRecovery.Scan.ip20613c
slot_rule ProcRecovery.Scan.ip206140
slot_rule ProcRecovery.Scan.ip206143
slot_rule ProcRecovery.Scan.ip206146
slot_rule ProcRecovery.Scan.ip20614a
slot_rule ProcRecovery.Scan.ip206150
slot_rule ProcRecovery.Scan.ip206154
slot_rule ProcRecovery.Scan.ip206157
slot_rule ProcRecovery.Scan.ip20615b
slot_rule ProcRecovery.Scan.ip20615e
slot_rule ProcRecovery.Scan.ip206162
slot_rule ProcRecovery.Scan.ip206169
slot_rule ProcRecovery.Scan.ip206170
slot_rule ProcRecovery.Scan.ip206173
slot_rule ProcRecovery.Scan.ip206175
slot_rule ProcRecovery.Scan.ip206179
slot_rule ProcRecovery.Scan.ip206182
slot_rule ProcRecovery.Scan.ip206185
slot_rule ProcRecovery.Scan.ip206187
slot_rule ProcRecovery.Scan.ip20618b
slot_rule ProcRecovery.Scan.ip20618e
slot_rule ProcRecovery.Scan.ip206192
slot_rule ProcRecovery.Scan.ip206196
slot_rule ProcRecovery.Scan.status
slot_rule ProcRecovery.Scan.fail
slot_rule ProcRecovery.Scan.more
slot_rule ProcRecovery.Scan.again
slot_rule ProcRecovery.Scan.increment
slot_rule ProcRecovery.Scan.advance
slot_rule ProcRecovery.Scan.route
slot_rule ProcRecovery.Scan.reload
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Scan (Acc Base Bottom Called Checked Complete Counted Cursor Decision End Fixed Flags Folded GPrefixA Head Loaded Marked Next Prefix Routed Rows ScanRejected Seed Selected Stored Tested Values Waiting Written accG aligned banned checkCost cover errors first flag higher loopG marked outside prepared publish recorded rowCost rowCostG rowStops rowType saved scanCost scanCostG spent stable startMem successor totals types zeroByte)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src info entry : Addr} {x y z : View} {i : Nat} {ok bad : Bool} {n : BitVec 16}
theorem failed (stack : Inside Workspace s 160) (c : Direct.ProcRecovery.Scan.Checked s src info i x false y)
    (l : Direct.ProcRecovery.Scan.Fixed s src entry n x.ram) :
    Cert 10 y (fun z => Direct.ProcRecovery.Scan.End s info true z ∧ Frame (Direct.ProcRecovery.Scan.stable s) x.ram z.ram) := by
  refine (route c).bind (m := 7) fun z a => ?_
  have fields : Direct.ProcRecovery.Scan.Fixed s src entry n z.ram := by
    rw [a.mem]
    exact SlotModel.ProcRecovery.Scan.Fixed.frame l stack (c.frame.mono fun _ h => .inr (.inl h))
  have st : Inside Inputs s 160 := stack.mono fun _ => Workspace.input
  refine (reload (bad := true) st a.toWaiting a.pc a.code fields).bind (m := 2) ?_
  rintro u ⟨b,mem⟩
  refine (fail b).weaken fun v r => ⟨r.1,?_⟩
  rw [r.2,mem,a.mem]
  exact c.frame

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Scan.fetch
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Scan (Acc Base Bottom Called Checked Complete Counted Cursor Decision End Fixed Flags Folded GPrefixA Head Loaded Marked Next Prefix Routed Rows ScanRejected Seed Selected Stored Tested Values Waiting Written accG aligned banned checkCost cover errors first flag higher loopG marked outside prepared publish recorded rowCost rowCostG rowStops rowType saved scanCost scanCostG spent stable startMem successor totals types zeroByte)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src info entry : Addr} {x y : View} {i : Nat} {n : BitVec 16} {a : Acc}
theorem mark (stack : Inside Workspace s 160) (c : Direct.ProcRecovery.Scan.Loaded s src info i x y)
    (l : Direct.ProcRecovery.Scan.Fixed s src entry n y.ram) (v : Direct.ProcRecovery.Scan.Values s a y.ram) :
    Cert 10 y (Direct.ProcRecovery.Scan.Marked s (Direct.ProcRecovery.Check.endVal x.ram (phAt i)) (a.update entry x.ram i) y) := by
  have st : Inside Inputs s 160 := stack.mono fun _ => Workspace.input
  have top : memLoad y.ram (s+48#64) 64 = Direct.ProcRecovery.Check.endVal x.ram (phAt i) := c.last
  have point : memLoad y.ram (s+72#64) 64 = entry := l.point
  have seen : memLoad y.ram (s+88#64) 64 = Direct.ProcRecovery.Scan.flag a.found := v.found
  apply Cert.atPc c.pc
  (refine Cert.issue ip2060e0 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_wide; done)
   all_goals try direct_wide)
  · simp [c.bp,BitVec.add_assoc]; exact st.sub 48 8 (by decide)
  (refine Cert.issue ip2060e4 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_wide; done)
   all_goals try direct_wide)
  · simp [c.bp,BitVec.add_assoc]; exact st.sub 72 8 (by decide)
  (refine Cert.issue ip2060e8 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [c.bp,BitVec.add_assoc,top,point]; done)
   all_goals try direct_regs [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,c.bp,BitVec.add_assoc,top,point])
  (refine Cert.issue ip2060eb ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_wide; done)
   all_goals try direct_wide)
  · simp [c.bp,BitVec.add_assoc]; exact st.sub 88 8 (by decide)
  (refine Cert.issue ip2060ef ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [c.bp,BitVec.add_assoc,seen]; done)
   all_goals try direct_regs [c.bp,BitVec.add_assoc,seen])
  (refine Cert.issue ip2060f1 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [Form.subImm8,Form.imm32X,Form.mulImm32,Form.shiftCL,Form.storeImm8,Form.storeImm32,Form.store32X,Form.cmpMem8,Form.orMem64,Form.mul_value,Form.sub_value]; done)
   all_goals try direct_regs [Form.subImm8,Form.imm32X,Form.mulImm32,Form.shiftCL,Form.storeImm8,Form.storeImm32,Form.store32X,Form.cmpMem8,Form.orMem64,Form.mul_value,Form.sub_value])
  (refine Cert.issue ip2060f7 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [PrepMap.cmov32X]; done)
   all_goals try direct_regs [PrepMap.cmov32X])
  (refine Cert.issue ip2060fb ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [c.va]; done)
   all_goals try direct_regs [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,c.va])
  (refine Cert.issue ip2060fe ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [PrepMap.cmov32]; done)
   all_goals try direct_regs [PrepMap.cmov32])
  slot_step ip206101 with [c.bp,BitVec.add_assoc]
  · exact stack.sub 88 8 (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨b,d,e,f,g⟩ := keep
    simp [Ne.symm b,Ne.symm d,Ne.symm e,Ne.symm f,Ne.symm g]
  · have eq := cover_value a.found entry (phVa x.ram (phAt i)) (Direct.ProcRecovery.Check.endVal x.ram (phAt i))
    simp [cmovSpec] at eq
    simp [Direct.ProcRecovery.Scan.marked,Direct.ProcRecovery.Scan.Acc.update,c.bp,BitVec.add_assoc,eq]

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Scan.recorded_values
slot_rule ProcRecovery.Scan.recorded_frame
slot_rule ProcRecovery.Scan.Marked.high
slot_rule ProcRecovery.Scan.Marked.inc
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Scan (Acc Base Bottom Called Checked Complete Counted Cursor Decision End Fixed Flags Folded GPrefixA Head Loaded Marked Next Prefix Routed Rows ScanRejected Seed Selected Stored Tested Values Waiting Written accG aligned banned checkCost cover errors first flag higher loopG marked outside prepared publish recorded rowCost rowCostG rowStops rowType saved scanCost scanCostG spent stable startMem successor totals types zeroByte)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src info entry last : Addr} {x y z : View} {m : Ram} {i : Nat}
  {n : BitVec 16} {a b : Acc}
theorem storeTotals {old : Addr} {count : Nat} (stack : Inside Workspace s 160)
    (pc : x.pc = 0x206105) (bp : x.regs[5] = s+144)
    (high : memLoad x.ram (s+80#64) 64 = old) (top : x.regs[1] = last)
    (inc : memLoad (memStore x.ram (s+80#64) (Direct.ProcRecovery.Scan.higher old last)) (s+96#64) 32 + 1#32 =
      BitVec.ofNat 32 count) :
    Cert 6 x (Direct.ProcRecovery.Scan.Stored s (Direct.ProcRecovery.Scan.higher old last) count x) := by
  have st : Inside Inputs s 160 := stack.mono fun _ => Workspace.input
  have pick := higher_value old last
  simp [cmovSpec] at pick
  apply Cert.atPc pc
  (refine Cert.issue ip206105 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_wide; done)
   all_goals try direct_wide)
  · simp [bp,BitVec.add_assoc]; exact st.sub 80 8 (by decide)
  (refine Cert.issue ip206109 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [bp,BitVec.add_assoc,high,top]; done)
   all_goals try direct_regs [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,bp,BitVec.add_assoc,high,top])
  (refine Cert.issue ip20610c ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [top,pick]; done)
   all_goals try direct_regs [top,pick])
  slot_step ip206110 with [bp,BitVec.add_assoc]
  · exact stack.sub 80 8 (by decide)
  (refine Cert.issue ip206114 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [FsRecovery.Fork.incMem32,bp,BitVec.add_assoc]; done)
   all_goals try direct_regs [FsRecovery.Fork.incMem32,bp,BitVec.add_assoc])
  · exact stack.sub 96 4 (by decide)
  (refine Cert.issue ip206117 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_normalize; done)
   all_goals try direct_normalize)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [Form.xor_self]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [inc]

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Scan.finishMark
slot_rule ProcRecovery.Scan.banned_iff
slot_rule ProcRecovery.Scan.Cursor.keep
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Scan (Acc Base Bottom Called Checked Complete Counted Cursor Decision End Fixed Flags Folded GPrefixA Head Loaded Marked Next Prefix Routed Rows ScanRejected Seed Selected Stored Tested Values Waiting Written accG aligned banned checkCost cover errors first flag higher loopG marked outside prepared publish recorded rowCost rowCostG rowStops rowType saved scanCost scanCostG spent stable startMem successor totals types zeroByte)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src info : Addr} {i : Nat} {x y z : View} {n : BitVec 16}
theorem classify (c : Direct.ProcRecovery.Scan.Head s src info n i x) (hi : i < 16) : Cert 5 x (Direct.ProcRecovery.Scan.Tested i x) := by
  have pos : (phAt i).toNat = 0x6295c0 + 56 * i := phdr0_toNat_eq hi
  have inside : Inside Inputs (phAt i) 4 :=
    ⟨by omega,by omega,fun _ l u => .inl (.inl ⟨by omega,by omega⟩)⟩
  have cmp (t : BitVec 32) :
      condHolds 5#4 (cmpSpec (t &&& 0xfffffffe#32) 2#32) = !Direct.ProcRecovery.Scan.banned t := by
    change condHolds 5 (cmpSpec (t &&& 0xfffffffe) 2) = _
    rw [condHolds_5,cmpSpec_ZF]
    rfl
  apply Cert.atPc c.pc
  (refine Cert.issue ip20608e ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [RandomRun.load32X,c.row]; done)
   all_goals try direct_regs [RandomRun.load32X,c.row])
  · exact inside
  (refine Cert.issue ip206092 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [Form.move32]; done)
   all_goals try direct_regs [Form.move32])
  (refine Cert.issue ip206094 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [PrepMap.and32Imm8,UserAlloc.and_value]; done)
   all_goals try direct_regs [PrepMap.and32Imm8,UserAlloc.and_value])
  (refine Cert.issue ip206097 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [Form.cmp32]; done)
   all_goals try direct_regs [Form.cmp32])
  (refine Cert.jcc ip20609a 0x2060a6 0x20609c (by decide +kernel) (by decide) (by decide) rfl ?_
   all_goals try direct_normalize)
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · simp [cmp,Direct.ProcRecovery.Scan.rowType,phType]
    by_cases b : Direct.ProcRecovery.Scan.banned (memLoad x.ram (phAt i) 32) = true
    · simp [b]
    · simp [Bool.eq_false_iff.mpr b]
  · simp [Direct.ProcRecovery.Scan.rowType,phType]
  · intro j hj free
    have a : 1 ≠ j := fun e => free (by simp [e])
    have b : 2 ≠ j := fun e => free (by simp [e])
    simp [a,b]

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Scan.bad
slot_rule ProcRecovery.Scan.eligible
slot_rule ProcRecovery.Scan.dispatch
slot_rule ProcRecovery.Scan.reject
slot_rule ProcRecovery.Scan.skipRow
slot_rule ProcRecovery.Scan.rejectRow
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Scan (Acc Base Bottom Called Checked Complete Counted Cursor Decision End Fixed Flags Folded GPrefixA Head Loaded Marked Next Prefix Routed Rows ScanRejected Seed Selected Stored Tested Values Waiting Written accG aligned banned checkCost cover errors first flag higher loopG marked outside prepared publish recorded rowCost rowCostG rowStops rowType saved scanCost scanCostG spent stable startMem successor totals types zeroByte)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src info entry ret : Addr} {x y z w : View} {n : BitVec 16} {i : Nat}
  {a b : Acc}
theorem resume (stack : Inside Workspace s 160) (r : Direct.ProcRecovery.Scan.Folded s src info i b x y)
    (l : Direct.ProcRecovery.Scan.Fixed s src entry n x.ram) (hi : i < n.toNat) (small : n.toNat ≤ 16) :
    Cert 15 y (Direct.ProcRecovery.Scan.Next s src info entry n i b x.ram) := by
  have f : Frame (fun p => ¬ Direct.ProcRecovery.Scan.totals s p) x.ram y.ram := by
    rw [r.mem]
    exact recorded_frame stack
  have keep : Frame (Direct.ProcRecovery.Scan.outside s) x.ram y.ram := by
    refine f.mono ?_
    intro p h
    unfold Direct.ProcRecovery.Scan.outside Window at h
    unfold Direct.ProcRecovery.Scan.totals Window
    omega
  have fixed : Direct.ProcRecovery.Scan.Fixed s src entry n y.ram := by
    refine SlotModel.ProcRecovery.Scan.Fixed.frame l stack (f.mono ?_)
    intro p h
    unfold Direct.ProcRecovery.Scan.saved Window at h
    unfold Direct.ProcRecovery.Scan.totals Window
    omega
  have values : Direct.ProcRecovery.Scan.Values s b y.ram := by rw [r.mem]; exact recorded_values stack
  have st : Inside Inputs s 160 := stack.mono fun _ => Workspace.input
  refine (reload (bad := false) st r.toWaiting r.pc r.code fixed).bind (m := 10) ?_
  rintro z ⟨a,mem⟩
  refine (advance a hi small).weaken fun _ q => ⟨q.1,?_,?_,?_⟩
  · rw [q.2,mem]; exact fixed
  · rw [q.2,mem]; exact values
  · rw [q.2,mem]; exact keep

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Scan.fold
slot_rule ProcRecovery.Scan.loadRow
slot_rule ProcRecovery.Scan.check_rows
slot_rule ProcRecovery.Scan.gcycleA
slot_rule ProcRecovery.Scan.zero_eq
slot_rule ProcRecovery.Scan.flags
slot_rule ProcRecovery.Scan.decideExit
slot_rule ProcRecovery.Scan.decision
slot_rule ProcRecovery.Scan.errors_eq
slot_rule ProcRecovery.Scan.Complete.accept
slot_rule ProcRecovery.Scan.giterateA
slot_rule ProcRecovery.Scan.rejectG
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Scan (Acc Base Bottom Called Checked Complete Counted Cursor Decision End Fixed Flags Folded GPrefixA Head Loaded Marked Next Prefix Routed Rows ScanRejected Seed Selected Stored Tested Values Waiting Written accG aligned banned checkCost cover errors first flag higher loopG marked outside prepared publish recorded rowCost rowCostG rowStops rowType saved scanCost scanCostG spent stable startMem successor totals types zeroByte)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src info entry high ret : Addr} {n : BitVec 16} {a : Acc}
  {x y z w : View} {m : Ram}
theorem destination (h : Direct.ProcRecovery.Validate.Caller s ret src info w) : Inside Workspace info 20 := by
  have := h.low
  have := h.afterSp
  have := h.separate
  have := h.fits
  exact ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Scan.count32
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Scan (Acc Base Bottom Called Checked Complete Counted Cursor Decision End Fixed Flags Folded GPrefixA Head Loaded Marked Next Prefix Routed Rows ScanRejected Seed Selected Stored Tested Values Waiting Written accG aligned banned checkCost cover errors first flag higher loopG marked outside prepared publish recorded rowCost rowCostG rowStops rowType saved scanCost scanCostG spent stable startMem successor totals types zeroByte)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src info entry high ret : Addr} {n : BitVec 16} {a : Acc}
  {x y z w : View} {m : Ram}
theorem write (h : Direct.ProcRecovery.Validate.Caller s ret src info w) (c : Direct.ProcRecovery.Scan.Complete s src info entry n a x)
    (d : Direct.ProcRecovery.Scan.Decision s info x y) : Cert 5 y (Direct.ProcRecovery.Scan.Written s info entry a.high n x) := by
  have pc : y.pc = 0x206187 := by rw [d.pc,ite_eq_left c.accept]
  have stack : Inside Inputs s 160 := (SlotModel.ProcRecovery.Validate.Caller.localArea h).mono fun _ => Workspace.input
  have area := destination h
  have point : memLoad y.ram (s+72#64) 64 = entry := by rw [d.mem]; exact c.fixed.point
  have brk := d.brk.trans (congrArg Direct.ProcRecovery.Scan.aligned c.values.high)
  have count := congrArg (BitVec.setWidth 32) (d.count.trans c.fixed.count)
  have len := count.trans (count32 n)
  apply Cert.atPc pc
  (refine Cert.issue ip206187 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_wide; done)
   all_goals try direct_wide)
  · simp [d.bp,BitVec.add_assoc]; exact stack.sub 72 8 (by decide)
  slot_step ip20618b with [BitVec.add_assoc]
  · rw [d.dest]
    exact ⟨by have := area.1; omega,area.2.1,fun _ l u => area.2.2 _ l (by omega)⟩
  slot_step ip20618e with [BitVec.add_assoc]
  · rw [d.dest]; exact area.sub 8 8 (by decide)
  (refine Cert.issue ip206192 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [Form.store32X,d.bp,BitVec.add_assoc,point,d.dest,brk,len]; done)
   all_goals try direct_regs [Form.store32X,d.bp,BitVec.add_assoc,point,d.dest,brk,len])
  · exact area.sub 16 4 (by decide)
  (refine Cert.issue ip206196 ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_normalize; done)
   all_goals try direct_normalize)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simpa using d.sp
  · simp [Form.xor_self]
  · simp [Direct.ProcRecovery.Scan.publish,d.mem]

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Scan.publish_frame
slot_rule ProcRecovery.Scan.publish_fields
slot_rule ProcRecovery.Scan.Written.valid
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Scan (Acc Base Bottom Called Checked Complete Counted Cursor Decision End Fixed Flags Folded GPrefixA Head Loaded Marked Next Prefix Routed Rows ScanRejected Seed Selected Stored Tested Values Waiting Written accG aligned banned checkCost cover errors first flag higher loopG marked outside prepared publish recorded rowCost rowCostG rowStops rowType saved scanCost scanCostG spent stable startMem successor totals types zeroByte)
open Kernel.Proofs.Direct.ProcRecovery (Candidate CopyStep FileBytes HeaderAccepted HeaderBytes TableBytes copyCount imul32Imm8X movzx16 movzx16X neg64 oob pageChunk phAt scratch test16X workspaceLog)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src info entry high ret : Addr} {n : BitVec 16} {a : Acc}
  {x y z w : View} {m : Ram}
theorem finish (h : Direct.ProcRecovery.Validate.Caller s ret src info w) (c : Direct.ProcRecovery.Scan.Complete s src info entry n a x) :
    Cert 18 x (Direct.ProcRecovery.Scan.Written s info entry a.high n x) :=
  (decision ((SlotModel.ProcRecovery.Validate.Caller.localArea h).mono fun _ => Workspace.input) c.exit).bind (m := 5) fun _ d => write h c d

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Validate.restoreSuccessGen
slot_rule ProcRecovery.Validate.finishFrom
end Kernel.Proofs.Direct.SlotModel
