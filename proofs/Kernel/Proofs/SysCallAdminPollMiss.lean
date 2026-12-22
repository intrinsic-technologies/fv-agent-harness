import Kernel.Proofs.SysCallAdminPollHead
import Kernel.Proofs.SysCallAdminPollStart
import Kernel.Proofs.SysCallAdminPollTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open Kernel.Proofs.Direct.NicAdmin.Submit (DeadlineCheck deadline)
open Kernel.Proofs.Direct.NicAdmin.Probe (count)
open Kernel.Proofs.Direct.NanoTime (CallPost mhz)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {pc pc0 : Addr} {K : Addr → Prop} {x y z : View} {h : Nat}

theorem PAt.same (inv : PAt w e z h pc0 b) (rc : HighCert.Ready w e c) (kc : KernelState c)
    (ip : y.pc = pc) (my : Matches y (view c)) (regs : y.regs = (view b).regs)
    (ram : y.ram = (view b).ram) : PAt w e z h pc c :=
  PAt.ofMatch inv rc kc ip my (by rw [regs]) (by rw [regs]) (by rw [regs]) (by rw [regs])
    (by rw [regs]) (by rw [regs]) (by rw [ram]; exact .refl _)

theorem PAt.rate (inv : PAt w e z h pc b) (nz : mhz z.ram ≠ 0) : mhz (view b).ram ≠ 0 := by
  have hm := Direct.NanoTime.mhz_input
  have m1 : memLoad b.cpu.external 0x20d200 64 = memLoad z.ram 0x20d200 64 :=
    inv.frame.load ⟨hm.1,hm.2.1,fun p lo hi => ⟨hm.2.2 p lo hi,fun w => by
      unfold Window at w; simp at lo hi; omega⟩⟩
  unfold Direct.NanoTime.mhz at nz ⊢
  change memLoad b.cpu.external 0x20d200 64 ≠ 0
  rw [m1]
  exact nz

omit [Kernel.Proofs.NetworkConfig] in
theorem deadlineA (ip : x.pc = 0x209e61) : OtherCert K 5 x (DeadlineCheck x) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ ip209e61 rfl unchanged rfl) with [UserMap.sub64,Form.sub_value]
  slot_avoid_step (markOther _ _ ip209e64 rfl unchanged rfl) with
    [NicAdmin.Probe.budgetSub,Form.sub_value]
  slot_avoid_step (markOther _ _ ip209e68 rfl unchanged rfl) with
    [PrepCert.Form.setByte,PrepParams.byteWrite]
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e6b rfl unchanged rfl) with [Form.cmp64]
  refine AvoidCert.jcc32 (markOther _ _ NicAdmin.Submit.ip209e6e rfl unchanged rfl) 0x209f16
    0x209e74 (by decide) (by decide) (by decide) rfl ?_
  refine AvoidCert.done ⟨?_,?_,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_jae,decide_eq_true_eq,deadline] <;> rfl
  · simp [PrepParams.low_byte,NicAdmin.Probe.borrow]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2]

omit [Kernel.Proofs.NetworkConfig] in
theorem retryPA (ip : x.pc = 0x209e74) :
    OtherCert K 2 x (fun y => (y.pc = 0x209e50 ∧ x.regs[1].setWidth 8 = 0 ∨
        y.pc = 0x209e78 ∧ x.regs[1].setWidth 8 ≠ 0) ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ ip209e74 rfl unchanged rfl) with [Form.test8,Form.legacyByte]
  refine AvoidCert.jcc (markOther _ _ NicAdmin.Submit.ip209e76 rfl unchanged rfl) 0x209e50 0x209e78
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  dsimp only
  split
  · rename_i hz
    left
    refine ⟨rfl,?_⟩
    simpa [TxComplete.zf8,TxComplete.byte1] using hz
  · rename_i hz
    right
    refine ⟨rfl,?_⟩
    simpa [TxComplete.zf8,TxComplete.byte1] using hz

omit [Kernel.Proofs.NetworkConfig] in
theorem exhaustedA (ip : x.pc = 0x209e78) :
    OtherCert K 1 x (fun y => y.pc = 0x209f16 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc ip
  exact .issue (markOther _ _ NicAdmin.Submit.ip209e78 rfl unchanged rfl) rfl
    (by change (0x209f16 : Addr).toNat < 2^30; decide) (fun _ => .nil) fun _ => .done ⟨rfl,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem missTickPA (hK : ∀ q, K q → ¬ PollArea q) (ip : x.pc = 0x209e5c)
    (sp : x.regs[4] = 0x123fe00) (nz : mhz x.ram ≠ 0) :
    OtherCert K 24 x (fun y => ∃ c tick, CallPost 0x123fde8 0x209e61 x tick c ∧
      DeadlineCheck c y) :=
  (Clock.invokeA (fun q k => PollArea.clock (hK q k)) site209e5c rfl rfl ip sp nz).bind (k := 5)
    fun c ⟨tick,post⟩ => (deadlineA post.pc).weaken fun _ hy => ⟨c,tick,post,hy⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
