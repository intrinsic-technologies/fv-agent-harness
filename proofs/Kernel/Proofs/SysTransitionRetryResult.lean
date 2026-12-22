import Kernel.Proofs.SysTransitionRetryWrite
import Kernel.Proofs.SysTransitionTrapGuard
import Kernel.Proofs.SysTransitionRetryRead
import Kernel.Proofs.UserFaultCheckedSwitchReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (RetryReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {D P : Addr → Prop} {Q : View → Prop}
  {a c : PlatformState} {sp : Addr}

structure Returning (sp : Addr) (P : Addr → Prop) (x y : View) : Prop where
  pc : y.pc = 0x20858a
  rsp : y.regs[4] = sp + 8
  keep : RetrySaves x y
  stack : Frame (RetryStack sp) x.ram y.ram
  untouched : Frame P x.ram y.ram
  cur : Inside P 0x20d1f0 4
  word : ∀ u, Inside P (rootAddr u) 8

theorem retryReturnOfResult (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (back : UserRun.TrapBacked a.cpu.external) (inputs : ∀ p, P p → Inputs p)
    (res : HighCert.TrapResult D w e a Q c) (ret : ∀ y, Q y → Returning sp P (view a) y) :
    RetryReturn w e sp a c := by
  obtain ⟨post,sc,kb,db,cb,backing,y,out,rel,_⟩ := res
  have r := ret y out
  have regs : (view c).regs = y.regs := rel.regs
  have mem : Frame Inputs y.ram (view c).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  refine ⟨post.toReady,fun q hq => backing q (back q hq),sc,kb,db,cb,rel.pc.trans r.pc,
    by rw [regs]; exact r.rsp,?_,?_,?_⟩
  · intro j hj saved
    rw [regs]
    exact r.keep j hj saved
  · exact r.stack.trans (mem.mono fun _ hp => RetryStack.input st hp)
  · intro u old
    have untouched : Frame P a.cpu.external c.cpu.external :=
      r.untouched.trans (mem.mono fun _ hp => inputs _ hp)
    exact old.carry untouched r.cur (r.word u) (old.tables.kept kb)

end Kernel.Proofs.Direct.SlotModel.SysTransition
