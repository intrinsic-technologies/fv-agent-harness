import Kernel.Proofs.FlowCertTransportEarlyColdLog
import Kernel.Proofs.LoaderBoundaryDirectionSites
import Kernel.Proofs.LoaderBoundaryLoggedCounters

namespace Kernel.Proofs.Direct.NetRun.Early.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open LoaderBoundary
open LoaderBoundary.Direction (Marked)
open EntryRestore.Handoff (StringReady)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip200e28
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip200e2e
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip200e31
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip20817b
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip20817e
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip208180
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip208183
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip20818b
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip20818d
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip208191
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip208194
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip20819d
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.DwordCompare.ip208188
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.DwordCompare.ip208196

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c model : PlatformState} {x : View} {i j k n m : Nat}
  {Q R : View → Prop} {S : Resume.Post}

theorem pidJournal (v : BitVec 32) : Early.Journal (Write.store 0x20d1f4 v).journal :=
  ⟨pidLog v, Early.Journal.avoid (by unfold BudgetSep; decide)⟩

theorem allocate {x : View} (ip : x.pc = 0x200e28) :
    LowGuard 3 x (Allocated 0x200e37 x) := by
  apply Log.atPc ip
  refine .issue (dirOfDirect Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip200e28)
    rfl LoaderBoundary.counter (fun _ => .nil) fun _ => ?_
  refine .issue (dirOfDirect Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip200e2e)
    rfl trivial (fun _ => .nil) fun _ => ?_
  refine .issue Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip200e31 rfl LoaderBoundary.nextPid (fun _ => pidJournal _) fun _ => .done ?_
  direct_regs [Direct.Form.load32,PrepMap.lea32,leaSpec,LoaderBoundary.Form.store32]
  exact updated_allocated 0x200e37 x

theorem LowGuard.fall {n : Nat} {x : View} {Q : View → Prop} {pc : Addr}
    {cc : BitVec 4} {disp : BitVec 8} (site : Early.Site (Marked Direct.Site) pc (Direct.Form.jcc cc disp))
    (ip : x.pc = pc) (no : condHolds cc (StatusFlags.ofRFLAGS x.flags) = false)
    (rest : LowGuard n ⟨pc+2,x.regs,x.flags,x.ram⟩ Q) : LowGuard (n+1) x Q := by
  refine .issue (dirOfDirect site) ip (fun h => (Bool.noConfusion (no.symm.trans h))) (fun _ => .nil) fun _ => ?_
  simp only [Direct.Form.jcc,Effect.apply,Write.ram,ip,no,Bool.false_eq_true,ite_false]
  exact rest

theorem checkDescriptor {w : InitialWorld} {x : View} (role : RoleLoader.Role)
    (img : RoleLoader.Image w role x.ram) (pc : x.pc = 0x20817b)
    (di : x.regs[7] = BitVec.ofNat 64 role.slot.val) (si : x.regs[6] = role.desc) :
    LowGuard 11 x (Descriptor w role x) := by
  let lo := memLoad x.ram role.desc 32
  let hi := memLoad x.ram (role.desc + 4) 32
  have src : lo = BitVec.ofNat 32 role.source.toNat := img.low.ram rfl
  have base : lo.setWidth 64 = role.source := by rw [src]; cases role <;> rfl
  have checks := img.arguments
  have nonempty : condHolds 6 (subSpec hi lo).2 = false := by
    change condHolds 6 (cmpSpec hi lo) = false
    rw [PrepParams.cmp_jbe,decide_eq_false_iff_not]
    exact Nat.not_le.mpr checks.2.1
  have limit : condHolds 3 (cmpSpec (hi-lo) 0x180001) = false := by
    rw [PrepParams.cmp_jae,decide_eq_false_iff_not]
    exact Nat.not_le.mpr checks.2.2.2
  have len : (hi-lo).setWidth 64 = BitVec.ofNat 64 (role.bytes w).size := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,show (hi-lo).toNat = _ from checks.2.2.1]
  apply Log.atPc pc
  refine .issue Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip20817b rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside LoaderBoundary.Inputs (x.regs[6] + 0) 4
    rw [si]
    exact (descriptor role).sub 0 4 (by decide)
  refine .issue (dirOfDirect Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip20817e) rfl trivial (fun _ => .nil) fun _ => ?_
  refine .issue (dirOfDirect Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip208180) rfl trivial (fun _ => .nil) fun _ => ?_
  refine .issue (dirOfDirect Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip208183) rfl trivial (fun _ => .nil) fun _ => ?_
  refine .issue (dirOfDirect Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.DwordCompare.ip208188) rfl trivial (fun _ => .nil) fun _ => ?_
  refine LowGuard.fall Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip20818b rfl ?_ ?_
  · direct_regs [LoaderBoundary.Form.load32X,PrepPci.shl32,PrepMemory.addEax,PrepMap.cmpReg32X,
      StatusFlags.ofRFLAGS_store,shiftValue,si,di,img.low.ram rfl]
    cases role <;> rfl
  direct_regs [LoaderBoundary.Form.load32X,PrepPci.shl32,PrepMemory.addEax,PrepMap.cmpReg32X,
    shiftValue,si,di]
  refine .issue Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip20818d rfl ?_ (fun _ => .nil) fun _ => ?_
  · direct_regs [LoaderBoundary.Form.load32X,si]
    exact (descriptor role).sub 4 4 (by decide)
  refine .issue (dirOfDirect Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip208191) rfl trivial (fun _ => .nil) fun _ => ?_
  refine LowGuard.fall Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip208194 rfl ?_ ?_
  · direct_regs [LoaderBoundary.Form.load32X,PrepMap.sub32X,si,StatusFlags.ofRFLAGS_store]
    exact nonempty
  refine .issue (dirOfDirect Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.DwordCompare.ip208196) rfl trivial (fun _ => .nil) fun _ => ?_
  refine LowGuard.fall Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.LoaderBoundary.ip20819d rfl ?_ (.done ?_)
  · direct_regs [LoaderBoundary.Form.load32X,PrepMap.sub32X,PrepMap.cmpImm32X,si,StatusFlags.ofRFLAGS_store]
    exact limit
  direct_regs [LoaderBoundary.Form.load32X,PrepMap.sub32X,PrepMap.cmpImm32X,si]
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
    cases role <;> rfl
  · simpa using base
  · simp
    exact len
  · intro j hj h0 h15 h12
    simp [Ne.symm h0,Ne.symm h15,Ne.symm h12]

end Kernel.Proofs.Direct.NetRun.Early.Cold
